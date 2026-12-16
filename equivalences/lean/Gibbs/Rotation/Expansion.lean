import Gibbs.Rotation.Cross

/-! # The first-order term is independent of the order of the gates -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

lemma Run.expansion (h : Run D Λ z b δ P U) (j : Local D i A)
    (x : 0 < z) (k : Small I (M*z)) :
    ‖act U A - A - ∑ p ∈ P, first (b p) A‖ ≤
      (touches Λ z P I).card * (cost d M * δ^2 * ‖A‖) := by
  induction h with
  | start => simp [touches,act_one]
  | @step p P U V m h v l g t =>
    rw [sum_insert m,act_mul]
    by_cases w : Disjoint I (wide Λ z p)
    · have e : first (b p) A = 0 := sub_eq_zero.mpr (l.commutes j w.symm).eq
      rwa [act_idle v.unit (g.commutes j w.symm),e,zero_add,no_touch w]
    have e : act U (act V A) - A - (first (b p) A + ∑ q ∈ P, first (b q) A) =
        (act U A - A - ∑ q ∈ P, first (b q) A) +
          (act U (act V A - A) - first (b p) A) := by
      rw [act_sub]
      abel
    rw [e,yes_touch w m,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add t (cross h v l j w x k))

lemma Run.error (h : Run D Λ z b δ P U) (j : Local D i A)
    (x : 0 < z) (k : Small I (M*z)) :
    ‖act U A - A - ∑ p ∈ P, first (b p) A‖ ≤
      count d M * (cost d M * δ^2 * ‖A‖) :=
  (h.expansion j x k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (touch_card x k))
    (by unfold cost; positivity))

end Rotation
end Gibbs
