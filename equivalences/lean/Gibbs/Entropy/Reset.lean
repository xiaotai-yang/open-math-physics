import Gibbs.Entropy.Channels

/-!
# Entropy loss under an averaging projection

A positive lower bound on the retained input handles singular states. The
number can depend on the entire system and never enters the entropy rate.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L T : Generator ι} {ρ σ τ υ : State ι}

def Retains (L : Generator ι) := ∃ c : ℝ, 0 < c ∧ ∀ (ρ : State ι) (A : Op ι),
    A.PosSemidef → c * (ρ.mean A).re ≤ (ρ.mean (L A)).re

lemma Retains.comp (p : Retains L) (q : Retains T) (ht : Positive T) : Retains (L*T) := by
  obtain ⟨a,ha,f⟩ := p
  obtain ⟨b,hb,g⟩ := q
  refine ⟨a*b,mul_pos ha hb,fun σ A h => ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (g σ A h) ha.le).trans (f σ _ (ht A h))

lemma Retains.covered (p : Retains L) (f : Push L ρ σ) : ρ.Covered σ := by
  obtain ⟨a,ha,g⟩ := p
  apply (ρ.covered_iff_bounded σ).mpr
  refine ⟨ρ.flux ρ 0 / a,fun X => ?_⟩
  rw [le_div_iff₀' ha]
  apply le_trans _ (ρ.endpoint_trial ρ ρ.covered_self ((a:ℂ) • X))
  have k := g ρ _ (posSemidef_self_mul_conjTranspose X)
  rw [← f] at k
  simp only [State.trial,zero_mul,sub_zero,one_mul,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,State.mean_smul,Complex.re_ofReal_mul]
  linarith [mul_le_mul_of_nonneg_left k ha.le]

structure Reset (L : Generator ι) : Prop extends Processes L where
  idem : L*L = L
  retained : Retains L
  fixes_log : ∀ ρ : State ι, Push L ρ ρ → L (ρ.eval log) = ρ.eval log

namespace Reset

lemma fixed (e : Reset L) (f : Push L ρ σ) : Push L σ σ := by
  intro A
  have h : L (L A) = L A := by
    rw [← ContinuousLinearMap.mul_apply, e.idem]
  exact (f A).trans ((f (L A)).trans (congrArg ρ.mean h)).symm

lemma identity : Reset (1 : Generator ι) := by
  refine ⟨Processes.id,one_mul _,⟨1,zero_lt_one,fun ρ A _ => ?_⟩,fun _ _ => rfl⟩
  rw [one_mul,ContinuousLinearMap.one_apply]

theorem comp (e : Reset L) (q : Reset T) (c : Commute L T) : Reset (L*T) := by
  refine ⟨e.toProcesses.comp q.toProcesses,?_,e.retained.comp q.retained q.positive,?_⟩
  · rw [mul_assoc, ← mul_assoc T L T,c.symm.eq,mul_assoc,q.idem,← mul_assoc,e.idem]
  · intro μ h
    have g₁ : Push L μ μ := by
      have k : L*T*L = L*T := by rw [mul_assoc, c.symm.eq, ← mul_assoc,e.idem]
      intro A
      exact (h A).trans ((h (L A)).trans (congrArg μ.mean
        (show (L*T) (L A) = (L*T) A by rw [← ContinuousLinearMap.mul_apply,k]))).symm
    have g₂ : Push T μ μ := by
      intro A
      exact (h A).trans ((h (T A)).trans (congrArg μ.mean (by
        rw [← ContinuousLinearMap.mul_apply,mul_assoc,q.idem]))).symm
    rw [ContinuousLinearMap.mul_apply,q.fixes_log μ g₂,e.fixes_log μ g₁]

theorem loss (e : Reset L) (f : Push L ρ σ) : ρ.entropy σ = ρ.negEntropy - σ.negEntropy := by
  rw [State.entropy,State.mean_diff,Complex.sub_re,State.log_self,← σ.log_self,
    f (σ.eval log),e.fixes_log σ (e.fixed f)]

end Reset
end Gibbs
