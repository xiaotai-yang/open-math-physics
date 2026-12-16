import Gibbs.Static.Boundary

/-!
# Moving distant perturbations into an arbitrary exterior

The same argument applies to comparing two Gibbs states and deleting a cut.
-/
noncomputable section
open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator
namespace Gibbs

variable {d : ℕ} {Λ I X : Region d} {D : Interaction d}

def Away (I : Region d) (U : Op (Bits Λ)) :=
  ∀ h : I ⊆ Λ, ∀ A, Commute U (localOp h A)

lemma Away.neg {U : Op (Bits Λ)} (h : Away I U) : Away I (-U) :=
  fun k A => (h k A).neg_left

lemma Away.add {U V : Op (Bits Λ)} (h : Away I U) (k : Away I V) : Away I (U+V) :=
  fun u A => (h u A).add_left (k u A)

lemma Away.sum {β : Type*} (s : Finset β) {U : β → Op (Bits Λ)}
    (h : ∀ i ∈ s, Away I (U i)) : Away I (∑ i ∈ s, U i) :=
  fun k A => Commute.sum_left s U _ fun i hi => h i hi k A

lemma term_away (u : X ⊆ Λ) (a : Disjoint X I) : Away I (term Λ D X) := by
  intro h A
  rw [term_eq u]
  exact localOp_disjoint u h a _ _

lemma sum_hermitian (hd : HermitianOn Λ D) {s : Finset (Region d)} (u : s ⊆ supports Λ) :
    (∑ X ∈ s, term Λ D X).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  refine sum_congr rfl fun X hx => ?_
  rw [term_eq (mem_supports.mp (u hx)).2]
  exact (embed_hermitian _ (hd _ (u hx))).eq

/-- The far part can have a large total norm. Only the remainder is charged. -/
theorem split_perturbation {J : ℝ} (hd : HermitianOn Λ D) (b : Incident Λ D J)
    (i : I ⊆ Λ) : ∃ U : Op (Bits Λ), U.IsHermitian ∧ Away I U ∧
      ‖total Λ D - U‖ ≤ J * I.card := by
  let s := (supports Λ).filter (fun X => Disjoint X I)
  let t := (supports Λ).filter (fun X => ¬Disjoint X I)
  have u : s ⊆ supports Λ := filter_subset _ _
  refine ⟨∑ X ∈ s, term Λ D X, sum_hermitian hd u, ?_, ?_⟩
  · exact Away.sum s fun X hx => term_away (mem_supports.mp (u hx)).2 (mem_filter.mp hx).2
  · have k : (∑ X ∈ s, term Λ D X) + ∑ X ∈ t, term Λ D X = total Λ D :=
      sum_filter_add_sum_filter_not _ _ _
    rw [← k, add_sub_cancel_left]
    exact b.norm_sum i t (filter_subset _ _) fun X hx => (mem_filter.mp hx).2

namespace Exterior

def absorb (E : Exterior Λ I) (U : Op (Bits Λ)) (h : U.IsHermitian) (k : Away I U) :
    Exterior Λ I where
  m := E.m
  V := (U ⊗ₖ (1 : Op (Bath E.m))) + E.V
  herm := (embed_hermitian (leftOp _ _) h).add E.herm
  off := fun i A => ((k i A).map (leftOp (Bits Λ) (Bath E.m))).add_left (E.off i A)

lemma absorb_value (E : Exterior Λ I) (U : Op (Bits Λ)) (h : U.IsHermitian) (k : Away I U)
    (D K : Energy (Bits Λ)) (e : K.mat = D.mat + U) (A : Op (Bits Λ)) :
    (E.absorb U h k).value D A = E.value K A := by
  have p : ((E.absorb U h k).energy D).mat = (E.energy K).mat := by
    rw [energy_mat, energy_mat, e, add_kronecker, add_assoc]
    rfl
  exact Energy.mean_eq_of_mat_eq (E.energy K) p (A ⊗ₖ (1 : Op (Bath E.m)))

end Exterior

variable {S : Sample d} {i : I ⊆ S.sites} {r : ℕ} {δ : ℝ}

lemma InsensitiveAt.shift (b : InsensitiveAt S I i r δ)
    (E : Exterior S.sites (hood S.sites I r)) (K : Energy S.Space)
    (k : Away (hood S.sites I r) (K.mat - S.energy.mat)) (A : Op (Bits I)) :
    ‖E.value K (localOp i A) - S.target.mean (localOp i A)‖ ≤ δ * ‖A‖ := by
  have h := K.hermitian.sub S.energy.hermitian
  have z := b (E.absorb _ h k) A
  rw [Exterior.absorb_value _ _ _ _ _ K (by abel)] at z
  exact z

lemma InsensitiveAt.physical (b : InsensitiveAt S I i r δ) (K : Energy S.Space)
    (k : Away (hood S.sites I r) (K.mat - S.energy.mat)) (A : Op (Bits I)) :
    ‖K.gibbs.mean (localOp i A) - S.target.mean (localOp i A)‖ ≤ δ * ‖A‖ := by
  have z := b.shift (Exterior.none _ _ 0) K k A
  rwa [Exterior.none_value] at z

end Gibbs
