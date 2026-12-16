import Gibbs.Locality.Pinch

/-!
# Localization by single-site averages

The X and Z reflections suffice. Applying an average to a previously
localized approximation costs at most the original oscillation at that site.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {α : Type*} [DecidableEq α] {Λ Z W : Finset α}

lemma onsite_disjoint (x : Λ) (a : Axis) (h : Z ⊆ Λ) (hx : x.val ∉ Z) (A : Op (Bits Z)) :
    Commute (localOp h A) (onsite Λ (x,a)) :=
  localOp_disjoint h (singleton_subset_iff.mpr x.property)
    (disjoint_singleton_right.mpr hx) A _

lemma onsite_commute {x y : Λ} (h : x.val ≠ y.val) (a b : Axis) :
    Commute (onsite Λ (x,a)) (onsite Λ (y,b)) :=
  localOp_disjoint (singleton_subset_iff.mpr x.property)
    (singleton_subset_iff.mpr y.property) (disjoint_singleton.mpr h) _ _

lemma onsite_anti (x : Λ) :
    onsite Λ (x,2) * onsite Λ (x,0) = -(onsite Λ (x,0) * onsite Λ (x,2)) := by
  have e : pauli 2 * pauli 0 = -(pauli 0 * pauli 2) := by
    ext i j : 1
    cases i <;> cases j <;> simp [pauli, Matrix.mul_apply]
  unfold onsite
  rw [← map_mul, ← map_mul, e, map_neg]

def CentralAt (x : Λ) (A : Op (Bits Λ)) :=
  Commute A (onsite Λ (x,0)) ∧ Commute A (onsite Λ (x,2))

def Central (Z : Finset α) (A : Op (Bits Λ)) :=
  ∀ x : Λ, x.val ∈ Z → CentralAt x A

def twirl (x : Λ) : Op (Bits Λ) →L[ℂ] Op (Bits Λ) :=
  (pinch (onsite Λ (x,2))).comp (pinch (onsite Λ (x,0)))

lemma twirl_norm (x : Λ) (A : Op (Bits Λ)) : ‖twirl x A‖ ≤ ‖A‖ :=
  (pinch_norm (onsite_norm Λ (x,2)) _).trans (pinch_norm (onsite_norm Λ (x,0)) A)

lemma CentralAt.fixed {x : Λ} {A : Op (Bits Λ)} (h : CentralAt x A) : twirl x A = A := by
  rw [twirl, ContinuousLinearMap.comp_apply, pinch_self (onsite_square _ _) h.1,
    pinch_self (onsite_square _ _) h.2]

lemma twirl_central (x : Λ) (A : Op (Bits Λ)) : CentralAt x (twirl x A) :=
  ⟨commute_pinch_anti (commute_pinched (onsite_square _ (x,0)) A) (onsite_anti x),
    commute_pinched (onsite_square _ (x,2)) _⟩

lemma CentralAt.twirl_other {x y : Λ} {A : Op (Bits Λ)} (h : CentralAt y A)
    (k : x.val ≠ y.val) : CentralAt y (twirl x A) := by
  have a := onsite_commute (x := x) (y := y) k
  exact ⟨commute_pinch (commute_pinch h.1 (a 0 0)) (a 2 0),
    commute_pinch (commute_pinch h.2 (a 0 2)) (a 2 2)⟩

def osc (Λ : Finset α) (i : α) : Op (Bits Λ) →L[ℂ] Op (Bits Λ) :=
  if h : i ∈ Λ then 1 - twirl (⟨i,h⟩ : Λ) else 0

lemma osc_apply (x : Λ) (A : Op (Bits Λ)) : osc Λ x.val A = A - twirl x A := by
  rw [osc, dif_pos x.property]
  rfl

lemma osc_norm (i : α) (hi : i ∈ Λ) (A : Op (Bits Λ)) :
    ‖osc Λ i A‖ ≤ 2 * ‖A‖ := by
  rw [osc_apply (⟨i,hi⟩ : Λ), two_mul]
  exact (norm_sub_le _ _).trans (by gcongr; exact twirl_norm _ _)

lemma Central.osc_eq_zero {A : Op (Bits Λ)} (h : Central Z A) {i : α} (hi : i ∈ Z) :
    osc Λ i A = 0 := by
  by_cases hi' : i ∈ Λ
  · rw [osc_apply (⟨i,hi'⟩ : Λ), (h _ hi).fixed, sub_self]
  · simp [osc, hi']

lemma osc_off (h : Z ⊆ Λ) (A : Op (Bits Z)) {i : α} (hi : i ∉ Z) :
    osc Λ i (localOp h A) = 0 := by
  apply Central.osc_eq_zero (Z := {i}) _ (mem_singleton_self i)
  intro x hx
  have k : x.val ∉ Z := (mem_singleton.mp hx).symm ▸ hi
  exact ⟨onsite_disjoint x 0 h k A, onsite_disjoint x 2 h k A⟩

theorem central_approximation (h : Z ⊆ Λ) (A : Op (Bits Λ)) :
    ∃ B : Op (Bits Λ), Central Z B ∧ ‖A - B‖ ≤ ∑ i ∈ Z, ‖osc Λ i A‖ := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨A, fun x hx => (notMem_empty _ hx).elim, by simp⟩
  | @insert i Z hi ih =>
    obtain ⟨B,hB,k⟩ := ih (subset_trans (subset_insert _ _) h)
    let x : Λ := ⟨i,h (mem_insert_self _ _)⟩
    refine ⟨twirl x B, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with e|e
      · have q : y = x := Subtype.ext e
        rw [q]
        exact twirl_central _ _
      · exact (hB y e).twirl_other (fun a => hi (show x.val ∈ Z from a.symm ▸ e))
    · rw [sum_insert hi, osc_apply x]
      apply (norm_sub_le_norm_sub_add_norm_sub A (twirl x A) _).trans
      rw [← map_sub]
      exact add_le_add le_rfl ((twirl_norm _ _).trans k)

end Gibbs
