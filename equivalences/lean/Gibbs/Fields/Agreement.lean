import Gibbs.Fields.Coefficients

/-! # Matching all small sets forces high-order agreement on every support -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
theorem Same.order (h : Same wt b c m) (A : Finset ι) :
    Vanishes m (fun z => Z wt b A z - Z wt c A z) := by
  refine ⟨fun z => ∑ S ∈ A.powerset, activity z ^ (S.card - m) *
    (moment wt b S - moment wt c S),?_,?_⟩
  · unfold activity
    fun_prop
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  rw [expansion,expansion,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [← mul_sub,← mul_assoc,← pow_add]
  rcases lt_or_ge S.card m with l|l
  · simp [h S l]
  rw [Nat.add_sub_of_le l]

lemma Same.ratios (h : Same wt b c m) (A : Finset ι) (i : ι)
    (x : Z wt b A 0 ≠ 0) (y : Z wt c A 0 ≠ 0) :
    Vanishes m (fun z => step wt b A i z - step wt c A i z) :=
  quotient (h.order (insert i A)) (h.order A)
    (diff ..).continuousAt (diff ..).continuousAt (diff ..).continuousAt x y

end Gibbs.Fields
