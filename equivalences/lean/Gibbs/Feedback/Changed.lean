import Gibbs.Feedback.Retained

/-! # Small disturbance of a changed piece by averaging the same recursion -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
variable {n : ℕ}

lemma step_bound (a : m A X X ≤ 1) (v : 0 ≤ t)
    (u : |m A Z X - m B Z X| ≤ c) :
    2*t*|change A B X Y Z| ≤ m A (Y-Z) (Y-Z) + (t^2 + 2*t*c) := by
  have e : change A B X Y Z = m A (Y-Z) X + (m A Z X - m B Z X) := by
    rw [change,sub_m]
    ring
  rw [e]
  have w : 0 ≤ 2*t := by positivity
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) w).trans
  rw [mul_add]
  linarith [young A (Y-Z) X t,mul_le_mul_of_nonneg_left u w,
    mul_le_mul_of_nonneg_left a (sq_nonneg t)]

private lemma accounting {a b d e x y z u t : ℝ}
    (p : 0 ≤ d) (q : 0 ≤ u)
    (h : 2*t*a ≤ x+b)
    (i : 2*(u*t)*a ≤ z+(u*t)^2*d + (y+u*b+u^3*t^2*d))
    (k : x+y+z ≤ e) :
    2*((u+1)*t)*a ≤ e+(u+1)*b+(u+1)^3*t^2*d := by
  have w := mul_nonneg (show 0 ≤ 2*u^2+3*u+1 by positivity) (mul_nonneg (sq_nonneg t) p)
  linarith

theorem changed [Nonempty μ] (h : Tower A B S n Q) (p : A.PosDef) (q : B.PosDef)
    (x : m A X X ≤ 1) (u : ∀ Z, ‖Z‖ ≤ 1 → |m A Z X - m B Z X| ≤ c)
    (v : 0 ≤ t) (y : ‖Y‖ ≤ 1) :
    2*((n:ℝ)*t)*|change A B X Y (Q Y)| ≤
      loss A B Y (Q Y) + n*(t^2+2*t*c) + (n:ℝ)^3*t^2*D A B X X := by
  induction h generalizing Y with
  | start g => simpa using g.paid Y
  | @step j R U L M _ f k e ih =>
    have z := (f.bound Y).trans y
    rw [Nat.cast_succ]
    refine accounting (y := loss A B (U Y) (R (U Y))) (z := D A B (U Y) (U Y))
      (positive p q X) (Nat.cast_nonneg j)
      (step_bound (Y := Y) x v (u _ z)) ?_ ?_
    · rw [telescope k (e Y)]
      apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 2*(j*t))).trans
      rw [mul_add]
      exact add_le_add (youngD p q (U Y) X (j*t)) (ih z)
    · linarith [balance k (e Y),m_pos B (R (U Y) - U Y),positive p q (U Y)]

end Gibbs.Feedback
