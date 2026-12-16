import Gibbs.Feedback.Reset

/-! # A telescoping inequality independent of the number of pieces -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
/-- Only two differences accumulate, the loss of the travelling test Y
and the increment of the fixed local test X. -/
def Cost (A B : Op μ) (S : Generator μ) (X : Op μ) (k ε : ℝ) :=
  ∀ Y, ‖Y‖ ≤ 1 → 2*k*|change A B X Y (S Y)| ≤
    loss A B Y (S Y) + k^4*(m B X X - m A X X) + ε

variable {k : ℝ}

theorem Cost.mono (h : Cost A B S X k a) (v : a ≤ b) : Cost A B S X k b :=
  fun Y y => (h Y y).trans (by gcongr)

lemma Cost.id (A X : Op μ) (k : ℝ) : Cost A A 1 X k 0 := by
  intro Y _
  simp [change,loss]

variable [Nonempty μ]

lemma Cost.chain (h : Cost A B S X k a) (g : Cost B C Q X k b) (p : UCP S) (u : 0 ≤ k) :
    Cost A C (Q*S) X k (a+b) := by
  intro Y y
  rw [ContinuousLinearMap.mul_apply,
    show change A C X Y (Q (S Y)) =
       change A B X Y (S Y) + change B C X (S Y) (Q (S Y)) from by unfold change;ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 2*k)).trans
  rw [mul_add]
  apply (add_le_add (h Y y) (g (S Y) ((p.bound _).trans y))).trans
  exact (by unfold loss;ring : _ = loss A C Y (Q (S Y)) + k^4*(m C X X - m A X X) + (a+b)).le

lemma Cost.fixed (h : Link A B T S) (x : T X = X) (k : ℝ) : Cost A B S X k 0 := by
  intro Y _
  have d := h.adj Y X
  rw [x] at d
  rw [change,d,sub_self,abs_zero,mul_zero,add_zero]
  exact add_nonneg (h.paid Y) (mul_nonneg (by positivity) (sub_nonneg.mpr (h.retains x)))

end Gibbs.Feedback
