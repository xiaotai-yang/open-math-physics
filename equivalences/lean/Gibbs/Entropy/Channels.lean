import Gibbs.Entropy.DataProcessing
import Gibbs.Quantum.Additivity

/-!
# Channels and mixtures

States are given in spectral frames, so a channel specifies its output by
expectations. This keeps all statements independent of the chosen frames.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L T : Generator ι} {ρ σ τ υ : State ι}

/-- Output in the Schrödinger picture of a map written on observables. -/
def Push (L : Generator ι) (ρ σ : State ι) := ∀ A, σ.mean A = ρ.mean (L A)

lemma Push.ident (ρ : State ι) : Push 1 ρ ρ := fun _ => rfl

lemma Push.comp (f : Push L ρ σ) (g : Push T σ τ) : Push (L*T) ρ τ :=
  fun A => (g A).trans (f (T A))

lemma Push.unique (f : Push L ρ σ) (g : Push L ρ τ) : σ.mat = τ.mat :=
  State.mat_ext fun A => (f A).trans (g A).symm

lemma Push.swap (f : Push L ρ σ) (g : Push T σ υ) (k : Push T ρ τ) (c : Commute L T) :
    Push L τ υ := by
  intro A
  have e := f.comp g
  rw [c.eq] at e
  exact (e A).trans (k (L A)).symm

structure Processes (L : Generator ι) : Prop where
  positive : Positive L
  unital : L 1 = 1
  dpi : ∀ {ρ σ τ υ : State ι}, ρ.Covered σ → Push L ρ τ → Push L σ υ →
    τ.Covered υ ∧ τ.entropy υ ≤ ρ.entropy σ

lemma Processes.output (p : Processes L) (ρ : State ι) : ∃ σ, Push L ρ σ :=
  positive_unital_output p.positive p.unital ρ

lemma Processes.of_schwarz (p : Positive L) (u : L 1 = 1) (s : Schwarz L) : Processes L :=
  ⟨p,u,fun h f g => s.data_processing h f g⟩

lemma Processes.id : Processes (1 : Generator ι) := by
  refine of_schwarz (fun _ h => h) rfl ⟨fun A => rfl,fun A => ?_⟩
  rw [ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,sub_self]
  exact PosSemidef.zero

theorem Processes.comp (p : Processes L) (q : Processes T) : Processes (L*T) := by
  refine ⟨fun A h => p.positive _ (q.positive _ h),by
    rw [ContinuousLinearMap.mul_apply,q.unital,p.unital],?_⟩
  intro α β γ δ h f g
  obtain ⟨α',a⟩ := p.output α
  obtain ⟨β',b⟩ := p.output β
  obtain ⟨h',e⟩ := p.dpi h a b
  obtain ⟨h'',e'⟩ := q.dpi (τ := γ) (υ := δ) h'
    (fun X => (f X).trans (a (T X)).symm) (fun X => (g X).trans (b (T X)).symm)
  exact ⟨h'',e'.trans e⟩

def blend (a : ℝ) (L T : Generator ι) :=
  (a:ℂ) • L + ((1-a:ℝ):ℂ) • T

lemma blend_apply (a : ℝ) (L T : Generator ι) (X : Op ι) :
    blend a L T X = (a:ℂ) • L X + ((1-a:ℝ):ℂ) • T X := rfl

lemma Push.mixture {a : ℝ} (f : Push L ρ σ) (g : Push T ρ τ)
    (k : Push (blend a L T) ρ υ) : υ.Mixture a σ τ := by
  intro X
  rw [k, blend_apply, State.mean_add, State.mean_smul, State.mean_smul, f, g]

theorem Processes.blend {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (p : Processes L) (q : Processes T) : Processes (Gibbs.blend a L T) := by
  refine ⟨fun X hx => (psd_real_smul ha.1 (p.positive X hx)).add
    (psd_real_smul (sub_nonneg.mpr ha.2) (q.positive X hx)),?_,?_⟩
  · rw [blend_apply,p.unital,q.unital,← add_smul,← Complex.ofReal_add,add_sub_cancel,
      Complex.ofReal_one,one_smul]
  · intro α β γ δ h f g
    obtain ⟨α',a₁⟩ := p.output α
    obtain ⟨β',b₁⟩ := p.output β
    obtain ⟨α'',a₂⟩ := q.output α
    obtain ⟨β'',b₂⟩ := q.output β
    obtain ⟨h₁,k₁⟩ := p.dpi h a₁ b₁
    obtain ⟨h₂,k₂⟩ := q.dpi h a₂ b₂
    obtain ⟨u,k⟩ := State.joint_convexity (a₁.mixture a₂ f) (b₁.mixture b₂ g) ha h₁ h₂
    exact ⟨u,k.trans ((add_le_add (mul_le_mul_of_nonneg_left k₁ ha.1)
      (mul_le_mul_of_nonneg_left k₂ (sub_nonneg.mpr ha.2))).trans (le_of_eq (by ring)))⟩

end Gibbs
