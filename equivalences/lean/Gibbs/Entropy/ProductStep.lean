import Gibbs.Entropy.Reset

/-!
# Adding one commuting reset

First measure the entropy loss of its full reset. The corresponding loss
after the other updates is no larger, by data processing. Mixing this last
reset with the identity multiplies its remaining loss by at most a.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L T : Generator ι} {ρ σ τ υ : State ι}
variable {P Q : Generator ι} {a : ℝ}

lemma Reset.after_blend (q : Reset Q) (a : ℝ) : blend a 1 Q * Q = Q := by
  apply ContinuousLinearMap.ext
  intro A
  rw [ContinuousLinearMap.mul_apply,blend_apply,ContinuousLinearMap.one_apply,
    ← ContinuousLinearMap.mul_apply Q Q,q.idem,← add_smul,
    ← Complex.ofReal_add,add_sub_cancel,Complex.ofReal_one,one_smul]

lemma Reset.partial_loss (q : Reset Q) (p : a ∈ Set.Icc (0:ℝ) 1)
    (f : Push Q ρ τ) (g : Push (blend a 1 Q) ρ σ) :
    σ.negEntropy - τ.negEntropy ≤ a * (ρ.negEntropy - τ.negEntropy) := by
  have e : Push Q σ τ := by
    intro A
    have z := g (Q A)
    rw [← ContinuousLinearMap.mul_apply,q.after_blend] at z
    exact (f A).trans z.symm
  rw [← q.loss e, ← q.loss f]
  exact State.mixture_entropy ((Push.ident ρ).mixture f g) p (q.retained.covered f)

structure Dissipates (P T : Generator ι) (a : ℝ) : Prop where
  reset : Reset P
  updates : Processes T
  after : T*P = P
  estimate : ∀ {ρ σ τ : State ι}, Push T ρ σ → Push P ρ τ →
    σ.negEntropy - τ.negEntropy ≤ a * (ρ.negEntropy - τ.negEntropy)

namespace Dissipates

lemma identity (a : ℝ) : Dissipates (1 : Generator ι) 1 a := by
  refine ⟨Reset.identity,Processes.id,one_mul _,?_⟩
  intro α β γ f g
  have h := Reset.identity.loss f
  have k := Reset.identity.loss g
  rw [State.entropy_congr (ρ := α) (σ := α) rfl (f.unique (Push.ident _)),State.entropy_self] at h
  rw [State.entropy_congr (ρ := α) (σ := α) rfl (g.unique (Push.ident _)),State.entropy_self] at k
  rw [← k,mul_zero]
  linarith

lemma entropy (h : Dissipates P T a) (f : Push T ρ σ) (g : Push P ρ τ) :
    σ.entropy τ ≤ a * ρ.entropy τ := by
  have u : Push P σ τ := by
    intro A
    have e := f (P A)
    rw [← ContinuousLinearMap.mul_apply,h.after] at e
    exact (g A).trans e.symm
  rw [h.reset.loss u,h.reset.loss g]
  exact h.estimate f g

theorem extend (h : Dissipates P T a) (q : Reset Q) (p : a ∈ Set.Icc (0:ℝ) 1)
    (cp : Commute P Q) (ct : Commute T Q) :
    Dissipates (P*Q) (T * blend a 1 Q) a := by
  refine ⟨h.reset.comp q cp,h.updates.comp (Processes.blend p Processes.id q.toProcesses),?_,?_⟩
  · rw [mul_assoc, cp.eq, ← mul_assoc (blend _ _ _),q.after_blend, ← mul_assoc,
      ct.eq,mul_assoc,h.after,cp.symm.eq]
  · intro α β γ f g
    obtain ⟨α',g₁⟩ := q.toProcesses.output α
    obtain ⟨μ,u⟩ := h.updates.output α
    obtain ⟨ν,v⟩ := q.toProcesses.output μ
    have w := u.swap v g₁ ct
    have k : Push P α' γ := by
      rw [cp.eq] at g
      exact fun X => (g X).trans (g₁ (P X)).symm
    have r := h.estimate w k
    have z := (h.updates.dpi (q.retained.covered g₁) u w).2
    rw [q.loss g₁,q.loss v] at z
    have l := q.partial_loss p v (σ := β) (fun X => (f X).trans (u _).symm)
    linarith [mul_le_mul_of_nonneg_left z p.1]

end Dissipates
end Gibbs
