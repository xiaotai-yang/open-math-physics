import Gibbs.Feedback.Balance

/-! # Tests fixed at the first stage cost only the increment of the KMS form -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
variable [Nonempty μ] {n : ℕ}

lemma Link.paid (p : Link A B T S) (Y : Op μ) : 0 ≤ loss A B Y (S Y) :=
  sub_nonneg.mpr (p.flip.contract Y)

lemma Tower.paid (h : Tower A B S n Q) (p : A.PosDef) (q : B.PosDef) (Y : Op μ) :
    0 ≤ loss A B Y (Q Y) := by
  induction h generalizing Y with
  | start g => exact g.paid Y
  | @step j R U L M _ _ k e ih =>
    have z := balance k (e Y)
    linarith [ih (U Y),m_pos A (Y-U Y),m_pos B (R (U Y) - U Y),positive p q (U Y)]

theorem retained (h : Tower A B S n Q) (p : A.PosDef) (q : B.PosDef)
    (g : Link A B T S) (x : T X = X) (v : 0 ≤ t) (Y : Op μ) :
    2*t*|change A B X Y (Q Y)| ≤ loss A B Y (Q Y) + n*t^2*D A B X X := by
  induction h generalizing Y with
  | start k =>
    have a := g.adj Y X
    rw [x] at a
    simp only [change,a,sub_self,abs_zero,mul_zero,Nat.cast_zero,zero_mul,add_zero]
    exact k.paid _
  | @step j R U L M _ _ k e ih =>
    rw [telescope k (e Y),Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 2*t)).trans
    rw [mul_add]
    apply (add_le_add (youngD p q (U Y) X t) (ih (U Y))).trans
    linarith [balance k (e Y),m_pos A (Y-U Y),m_pos B (R (U Y) - U Y),positive p q (U Y)]

end Gibbs.Feedback

