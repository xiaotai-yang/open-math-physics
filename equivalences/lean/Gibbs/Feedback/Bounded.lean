import Gibbs.Feedback.Mass

/-! # KMS contraction by iterating a bounded map -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
/-- A positive gain at one point would persist forever and force the bounded
orbit to have arbitrarily large squared length. -/
theorem bounded (L : Op μ → Op μ) (h : ∀ X, ‖L X‖ ≤ ‖X‖)
    (A : Op μ)
    (e : ∀ X, 2*m A (L X) (L X) ≤ m A X (L X) + m A (L X) (L (L X)))
    (X : Op μ) : m A X (L X) ≤ m A X X := by
  by_contra! bad
  let t := m A X (L X) - m A X X
  have p : 0 < t := sub_pos.mpr bad
  have step (n : ℕ) :
      ∃ Y, ‖Y‖ ≤ ‖X‖ ∧ n*t ≤ m A Y Y ∧ t ≤ m A Y (L Y) - m A Y Y := by
    induction n with
    | zero => exact ⟨X,le_rfl,by simpa using m_pos A X,le_rfl⟩
    | succ n ih =>
      obtain ⟨Y,y,u,v⟩ := ih
      have r := polarization A Y (L Y)
      refine ⟨L Y,(h Y).trans y,?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul]
        linarith
      · linarith [e Y]
  obtain ⟨n,r⟩ := exists_nat_gt ((CkgGap.matHsNorm (root A))^2 * (‖X‖ * ‖X‖) / t)
  obtain ⟨Y,y,u,-⟩ := step n
  exact (not_le_of_gt ((div_lt_iff₀ p).mp r)) (u.trans ((le_abs_self _).trans
    ((mass A Y Y).trans (mul_le_mul_of_nonneg_left
      (mul_self_le_mul_self (norm_nonneg Y) y) (sq_nonneg _)))))

/-- A channel and its unital adjoint between the two real KMS forms. -/
structure Link (A B : Op μ) (T S : Generator μ) : Prop where
  fwd : UCP T
  rev : UCP S
  adj : ∀ X Y, m A X (T Y) = m B (S X) Y

theorem Link.flip (p : Link A B T S) : Link B A S T :=
  ⟨p.rev,p.fwd,fun X Y => by rw [sym,p.adj Y X |>.symm,sym]⟩

theorem Link.contract [Nonempty μ] (p : Link A B T S) (X : Op μ) :
    m A (T X) (T X) ≤ m B X X := by
  rw [p.adj,sym]
  refine bounded (fun Z => S (T Z)) (fun Y => (p.rev.bound _).trans (p.fwd.bound Y)) _ ?_ X
  intro Y
  have u := polarization A (T Y) (T (S (T Y)))
  rwa [p.adj,p.adj (T Y),sym B (S (T Y)) Y,p.adj,sym B (S (T (S (T Y)))) (S (T Y))] at u

end Gibbs.Feedback
