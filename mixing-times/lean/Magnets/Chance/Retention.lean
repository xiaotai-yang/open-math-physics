import Magnets.Chance.Coins

/-! # Dilution by independent draws and by column orbits -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}

variable {Λ : Region d}

def stepIn (E : Finset (Edge d)) (x y : Site d) :=
  (x,y) ∈ E ∨ (y,x) ∈ E

def linked (E : Finset (Edge d)) := Relation.ReflTransGen (stepIn E)

/-- The finite event of reaching the sphere of radius r+1 about the origin. -/
def arm (r : ℕ) (E : Finset (Edge d)) :=
  ∃ y : Site d, linked E 0 y ∧ ¬ Near r 0 y

def percolates (d : ℕ) (p : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ r, δ ≤ chance p (axial (ball (0 : Site d) (r+1))) (arm r)

/-- The critical probability on the infinite axial lattice, defined via the
probability of reaching arbitrarily large distances. We adjoin 1 so this
convention also applies in dimension zero. -/
def pc (d : ℕ) := sInf (insert (1:ℝ) {p | p ∈ Set.Icc 0 1 ∧ percolates d p})

lemma pc_le_one (d : ℕ) : pc d ≤ 1 := by
  apply csInf_le _ (Set.mem_insert _ _)
  refine ⟨0,?_⟩
  rintro p (rfl|h)
  · norm_num
  · exact h.1.1

lemma no_percolation (l : 0 ≤ p) (h : p < pc d) : ¬percolates d p := by
  intro g
  apply h.not_ge
  apply csInf_le _ (Set.mem_insert_of_mem _ (show p ∈
    {p | p ∈ Set.Icc 0 1 ∧ percolates d p} from ⟨⟨l,h.le.trans (pc_le_one _)⟩,g⟩))
  refine ⟨0,?_⟩
  rintro q (rfl|b)
  · norm_num
  · exact b.1.1

inductive Law
  | iid
  | column
deriving DecidableEq, Fintype

/-- Last coordinate is vertical. Subtract the height of the starting
point from both endpoints, keeping a vertical bond distinct from a planar one. -/
def anchor (x y : Site d) : Site d := fun i =>
  if i.val+1 = d then y i - x i else y i

def key (l : Law) (e : Edge d) : Edge d :=
  match l with
  | .iid => e
  | .column => (anchor e.1 e.1,anchor e.1 e.2)

def keys (Λ : Region d) (l : Law) := (axial Λ).image (key l)

def retained (Λ : Region d) (l : Law) (F : Finset (Edge d)) :=
  (axial Λ).filter fun e => key l e ∈ F

lemma mem_retained {l : Law} {e : Edge d} {F : Finset (Edge d)} :
    e ∈ retained Λ l F ↔ e ∈ axial Λ ∧ key l e ∈ F := mem_filter

lemma retained_subset (Λ : Region d) (l : Law) (F : Finset (Edge d)) :
    retained Λ l F ⊆ axial Λ := filter_subset _ _

@[simp] lemma keys_iid (Λ : Region d) : keys Λ .iid = axial Λ := image_id

lemma retained_iid {F : Finset (Edge d)} (s : F ⊆ axial Λ) :
    retained Λ .iid F = F := by
  ext e
  exact (mem_retained.trans ⟨fun a => a.2, fun h => ⟨s h,h⟩⟩)

def directions (l : Law) (d : ℕ) :=
  match l with
  | .iid => d
  | .column => d-1

end Magnets
