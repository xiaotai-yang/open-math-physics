import Gibbs.CKG.Output
import Gibbs.Geometry.Interactions
import Gibbs.Geometry.Pauli

/-!
# The model and its two uniformity conventions

Each member of a family carries its own interaction table. No relation between
different members is assumed. Open restriction retains the table and rebuilds
the Gibbs state and the exact CKG generator from the terms inside the cube.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs

structure Sample (d : ℕ) where
  sites : Region d
  cube : IsCube sites
  D : Interaction d
  herm : HermitianOn sites D

abbrev Family (d : ℕ) := Set (Sample d)
variable {d : ℕ} {F G : Family d}

namespace Sample

variable (S : Sample d)
abbrev Space := Bits S.sites

def energy := Energy.ofHermitian (total S.sites S.D) S.herm.total
def target : State S.Space := S.energy.gibbs
def sampler : Generator S.Space := CKG.generator S.energy (onsite S.sites)
def size := S.sites.card

@[simp] lemma card_space : Fintype.card S.Space = 2 ^ S.size := card_bits _
@[simp] lemma energy_mat : S.energy.mat = total S.sites S.D := Energy.ofHermitian_mat _ _

lemma size_pos : 0 < S.size := Finset.card_pos.mpr S.cube.nonempty
lemma faithful : S.target.Faithful := S.energy.faithful
lemma unital : S.sampler 1 = 0 := CKG.unital _ _
lemma stationary : Stationary S.sampler S.target := CKG.stationary _ _ (onsite_hermitian _)

lemma detailed_balance (A B : Op S.Space) :
    kms S.energy.root A (S.sampler B) = kms S.energy.root (S.sampler A) B :=
  CKG.balance _ _ (onsite_hermitian _) _ _

lemma exists_output (ρ : State S.Space) {t : ℝ} (ht : 0 ≤ t) :
    ∃ σ, Evolves S.sampler t ρ σ := CKG.output _ _ _ ht

def cut (Q : Region d) (h : IsCube Q) (u : Q ⊆ S.sites) : Sample d :=
  ⟨Q, h, S.D, S.herm.restrict u⟩

lemma cut_energy (Q : Region d) (h : IsCube Q) (u : Q ⊆ S.sites) :
    localOp u (S.cut Q h u).energy.mat = ∑ X ∈ supports Q, term S.sites S.D X := by
  rw [energy_mat]
  exact total_restrict u S.D

def change (V : Interaction d) (hv : HermitianOn S.sites V) : Sample d :=
  ⟨S.sites, S.cube, S.D + V, S.herm.add hv⟩

lemma change_energy (V : Interaction d) (hv : HermitianOn S.sites V) :
    (S.change V hv).energy.mat = S.energy.mat + total S.sites V := by
  rw [energy_mat, energy_mat]
  exact total_add _ _ _

end Sample

/-- The original sample itself is allowed as a subcube. -/
def localize (F : Family d) : Family d :=
  {T | ∃ S ∈ F, T.sites ⊆ S.sites ∧ T.D = S.D}

lemma subset_localize (F : Family d) : F ⊆ localize F :=
  fun S h => ⟨S,h,Subset.refl _,rfl⟩

lemma cut_mem {S : Sample d} (hS : S ∈ F) {Q : Region d} (h : IsCube Q)
    (u : Q ⊆ S.sites) : S.cut Q h u ∈ localize F :=
  ⟨S,hS,u,rfl⟩

lemma localize_mono (h : F ⊆ G) : localize F ⊆ localize G := by
  rintro T ⟨S,hS,u,k⟩
  exact ⟨S,h hS,u,k⟩

@[simp] lemma localize_idem (F : Family d) : localize (localize F) = localize F := by
  apply Set.Subset.antisymm _ (subset_localize _)
  rintro T ⟨S,⟨U,hU,v,b⟩,u,k⟩
  exact ⟨U,hU,u.trans v,k.trans b⟩

structure Bounds (F : Family d) (R : ℕ) (J : ℝ) : Prop where
  nonneg : 0 ≤ J
  range : ∀ S ∈ F, RangeOn S.sites S.D R
  incident : ∀ S ∈ F, Incident S.sites S.D J

def Regular (F : Family d) := ∃ R J, Bounds F R J

lemma Bounds.weaken {R : ℕ} {J : ℝ} (h : Bounds F R J) (u : G ⊆ F) : Bounds G R J :=
  ⟨h.nonneg, fun S k => h.range S (u k), fun S k => h.incident S (u k)⟩

lemma Bounds.localize {R : ℕ} {J : ℝ} (h : Bounds F R J) : Bounds (Gibbs.localize F) R J := by
  refine ⟨h.nonneg, ?_, ?_⟩
  · rintro T ⟨S,hS,u,k⟩
    rw [k]
    exact (h.range S hS).restrict u
  · rintro T ⟨S,hS,u,k⟩
    rw [k]
    exact (h.incident S hS).restrict u

lemma Regular.localize (h : Regular F) : Regular (Gibbs.localize F) := by
  obtain ⟨R,J,b⟩ := h
  exact ⟨R,J,b.localize⟩

/-- The radius is in incident norm. It is uniform over F at fixed new range. -/
def perturb (F : Family d) (R : ℕ) (δ : ℝ) : Family d :=
  {T | ∃ S ∈ F, ∃ V : Interaction d, ∃ hv : HermitianOn S.sites V,
    RangeOn S.sites V R ∧ Incident S.sites V δ ∧ T = S.change V hv}

lemma Bounds.perturb {R R' : ℕ} {J δ : ℝ} (h : Bounds F R J) (hd : 0 ≤ δ) :
    Bounds (Gibbs.perturb F R' δ) (max R R') (J + δ) := by
  refine ⟨add_nonneg h.nonneg hd, ?_, ?_⟩
  · rintro T ⟨S,hS,V,hv,r,_,rfl⟩
    exact (h.range S hS).add r
  · rintro T ⟨S,hS,V,hv,_,i,rfl⟩
    exact (h.incident S hS).add i

lemma Regular.perturb (h : Regular F) {R : ℕ} {δ : ℝ} (hd : 0 ≤ δ) :
    Regular (Gibbs.perturb F R δ) := by
  obtain ⟨R',J,b⟩ := h
  exact ⟨_,_,b.perturb hd⟩

end Gibbs
