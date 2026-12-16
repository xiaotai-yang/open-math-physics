import Gibbs.Dilute.Paths

/-! # Two-copy cancellation and the finite correlation bound -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}
variable {X Y : α → Prop} {w : Finset α → ℝ} {a b c : Finset α → ℂ}
open scoped Classical
variable {p m z : α → ℝ} {t : ℝ}

omit [DecidableEq α] in
lemma Positive.cx_dom (l : Positive S w) : Dom S (cx w) w := by
  intro T i
  dsimp [cx]
  rw [Complex.norm_real,Real.norm_of_nonneg (l T i)]

omit [DecidableEq α] in
lemma Z_cx (w : Finset α → ℝ) (S : Finset α) : Z (cx w) S = ((Z w S : ℝ) : ℂ) := by
  simp only [Z,cx,Complex.ofReal_sum]

lemma Tests.compare (d : Tests G S X Y w a b c) :
    ‖Z c S * ((Z w S : ℝ) : ℂ) - Z a S * Z b S‖ ≤
      2 * ∑ U ∈ S.powerset with Joined G X Y U, fuse w w U := by
  rw [← Z_cx,← Z_fuse,← Z_fuse,Z,Z,← sum_sub_distrib,sum_filter,mul_sum]
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun U i => ?_
  have s := mem_powerset.mp i
  by_cases j : Joined G X Y U
  · rw [if_pos j,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (d.joint.fuse d.positive.cx_dom _ s) (d.first.fuse d.second _ s))
  · rw [if_neg j,d.cancel s j,sub_self,norm_zero,mul_zero]

theorem Tests.correlation (d : Tests G S X Y w a b c) (l : Budget G S p m)
    (g : Span G S m X Y t) (k : Major S w z)
    (n : ∀ x ∈ S, 0 ≤ z x) (u : ∀ x ∈ S, z x ≤ 1)
    (h : ∀ x ∈ S, 3 * z x * Real.exp (2*m x) ≤ p x) :
    ‖Z c S * ((Z w S : ℝ) : ℂ) - Z a S * Z b S‖ ≤
      2 * (Real.exp (-t) * (∑ x ∈ S with X x, p x)) * (Z w S * Z w S) := by
  have r := l.connection g (d.factors.fuse d.factors) d.positive.fuse
    (d.positive.doubled_major k u) (fun _ i => mul_nonneg (by norm_num) (n _ i)) h
  rw [Z_fuse] at r
  rw [mul_assoc (2:ℝ)]
  exact d.compare.trans (mul_le_mul_of_nonneg_left r (by norm_num))


end Gibbs.Dilute
