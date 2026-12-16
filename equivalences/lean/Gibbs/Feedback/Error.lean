import Gibbs.Feedback.Stage

/-! # The same bound controls both directions of an exact change of state -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
variable {k : ℝ}

def risk (k b ε : ℝ) := 1 + ε + (k + k^4)*b

def Accurate (A B : Op μ) (T S : Generator μ) (X : Op μ) (k u : ℝ) :=
  k*m A (T X-X) (T X-X) ≤ u ∧ k*m B (S X-X) (S X-X) ≤ u

variable [Nonempty μ]

lemma Link.accurate (h : Link ρ.mat B T S) (v : 0 ≤ k)
    (x : ‖X‖ ≤ 1) (g : Cost ρ.mat B S X k ε)
    (w : m B X X - m ρ.mat X X ≤ b) :
    Accurate ρ.mat B T S X k (risk k b ε) := by
  have s : 2*k*change ρ.mat B X X (S X) ≤
      1 + k^4*(m B X X - m ρ.mat X X) + ε := by
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 2*k)).trans
    apply (g X x).trans
    have u := (le_abs_self _).trans (m_unit ρ x x)
    unfold loss
    linarith [m_pos B (S X)]
  unfold change at s
  have a : k*(m B X X + m ρ.mat X X - 2*m B (S X) X) ≤ risk k b ε := by
    unfold risk
    linarith [mul_le_mul_of_nonneg_left w (show 0 ≤ k+k^4 by positivity)]
  constructor
  · rw [m_diff,sym _ (T X) X,h.adj X X]
    apply le_trans _ a
    apply mul_le_mul_of_nonneg_left _ v
    linarith [h.contract X]
  · rw [m_diff]
    apply le_trans _ a
    apply mul_le_mul_of_nonneg_left _ v
    linarith [h.flip.contract X]

omit [Nonempty μ] in
lemma split_error (A X Y Z : Op μ) :
    m A (X-Z) (X-Z) ≤ 2*(m A (X-Y) (X-Y) + m A (Y-Z) (Y-Z)) := by
  have t := polarization A (X-Y) (Y-Z)
  rw [sub_m,m_sub,m_sub,m_diff,m_diff] at t
  rw [m_diff,m_diff,m_diff]
  linarith

lemma compose_error (h : Link A B T S) (v : 0 ≤ k)
    (j : k*m A (T X-X) (T X-X) ≤ a) (l : k*m B (P X-X) (P X-X) ≤ b) :
    k*m A ((T*P) X-X) ((T*P) X-X) ≤ 2*(a+b) := by
  rw [ContinuousLinearMap.mul_apply]
  have u := mul_le_mul_of_nonneg_left (h.contract (P X-X)) v
  rw [map_sub] at u
  linarith [mul_le_mul_of_nonneg_left (split_error A (T (P X)) (T X) X) v]

lemma exchange (h : Link A C T S) (g : Link B C P Q)
    (v : 0 ≤ k) (u : Accurate A C T S X k a) (w : Accurate B C P Q X k b) :
    Accurate A B (T*Q) (P*S) X k (2*(a+b)) := by
  exact ⟨compose_error h v u.1 w.2,(compose_error g v w.1 u.2).trans_eq (by ring)⟩

end Gibbs.Feedback
