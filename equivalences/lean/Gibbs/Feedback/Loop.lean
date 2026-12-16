import Gibbs.Feedback.Merge

/-! # Feedback improves a channel and its reverse simultaneously -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
variable [Nonempty μ]

lemma compose_small (l : ‖L‖ < 1) (t : UCP T) : ‖L * T‖ < 1 :=
  (L.opNorm_comp_le T).trans_lt ((mul_le_of_le_one_right (norm_nonneg L) t.norm).trans_lt l)

/-- The forward and reverse equations use the same two branches. -/
theorem link_step (p : Link A B T S) (h : Merge A B L M) :
    ∃ P Q, Link A B P Q ∧
      (∀ X, P X = L (T (P X)) + M X) ∧ (∀ Y, Q Y = L Y + M (S (Q Y))) := by
  obtain ⟨P,f,F⟩ := normalize (h.left.mul p.fwd.cp) h.right (compose_small h.small p.fwd)
    (by rw [ContinuousLinearMap.mul_apply,p.fwd.one,h.sum])
  obtain ⟨Q,r,R⟩ := normalize (h.right.mul p.rev.cp) h.left (compose_small h.other p.rev)
    (by rw [ContinuousLinearMap.mul_apply,p.rev.one,add_comm,h.sum])
  have G (Y) : Q Y = L Y + M (S (Q Y)) := (R Y).trans (add_comm _ _)
  refine ⟨P,Q,⟨f,r,?_⟩,F,G⟩
  intro Y X
  have a := h.mix (Q Y) (T (P X)) X
  have b := h.mix (P X) Y (S (Q Y))
  rw [←show P X = L (T (P X)) + M X from F X,p.adj] at a
  rw [←G,sym,sym A,sym B] at b
  exact add_right_cancel (by rw [add_comm (m B (Q Y) X),← b,← a])

inductive Tower (A B : Op μ) (S₀ : Generator μ) : ℕ → Generator μ → Prop
  | start {T₀} (p : Link A B T₀ S₀) : Tower A B S₀ 0 S₀
  | step {n S Q L M} (prev : Tower A B S₀ n S) (u : UCP Q)
      (mix : Merge A B L M) (eq : ∀ Y, Q Y = L Y + M (S (Q Y))) :
      Tower A B S₀ (n+1) Q

omit [Nonempty μ] in
lemma Tower.ucp {n : ℕ} (g : Tower A B S n Q) : UCP Q := by
  cases g with
  | start p => exact p.rev
  | step _ p _ _ => exact p

theorem iterate (p : A.PosDef) (q : B.PosDef) (h : Link A B T S) (n : ℕ) :
    ∃ P Q, Link A B P Q ∧ Tower A B S n Q := by
  obtain ⟨L,M,k⟩ := merge p q
  induction n with
  | zero => exact ⟨T,S,h,.start h⟩
  | succ n ih =>
    obtain ⟨T',S',f,g⟩ := ih
    obtain ⟨P,Q,b,-,e⟩ := link_step f k
    exact ⟨P,Q,b,.step g b.rev k e⟩

end Gibbs.Feedback
