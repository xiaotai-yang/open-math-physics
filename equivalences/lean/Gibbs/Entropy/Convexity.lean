import Gibbs.Entropy.Support

/-!
# Entropy comparisons and joint convexity

The same comparison of trial values proves the support assertion at zero
and the differential inequality in the open interval.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.State

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ σ : State ι} {τ υ : State κ}

theorem compare_trials (h : ρ.Covered σ)
    (k : ∀ t ∈ Set.Ico (0:ℝ) 1, ∀ X : Op κ, ∃ Y : Op ι, τ.trial υ t X ≤ ρ.trial σ t Y) :
    τ.Covered υ ∧ τ.entropy υ ≤ ρ.entropy σ := by
  have p : τ.Covered υ := by
    apply (τ.covered_iff_bounded υ).mpr
    refine ⟨ρ.flux σ 0,fun X => ?_⟩
    obtain ⟨Y,e⟩ := k _ (Set.left_mem_Ico.mpr zero_lt_one) X
    exact e.trans (ρ.endpoint_trial σ h Y)
  refine ⟨p,(τ.profile υ p).compare (ρ.profile σ h) ?_⟩
  intro t ht
  obtain ⟨Y,e⟩ := k t (Set.Ioo_subset_Ico_self ht) (τ.optimizer υ t)
  rw [τ.trial_max υ ht] at e
  exact e.trans (ρ.trial_le σ ht Y)

variable {ρ' σ' μ ν : State ι} {a : ℝ}

def Mixture (μ : State ι) (a : ℝ) (ρ σ : State ι) :=
  ∀ X, μ.mean X = (a:ℂ) * ρ.mean X + ((1-a:ℝ):ℂ) * σ.mean X

lemma Mixture.re (g : μ.Mixture a ρ σ) (X : Op ι) :
    (μ.mean X).re = a * (ρ.mean X).re + (1-a) * (σ.mean X).re := by
  rw [g,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]

lemma mixture_self (ρ : State ι) (a : ℝ) : ρ.Mixture a ρ ρ := by
  intro X
  rw [← add_mul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_mul]

lemma mixture_trial (g : μ.Mixture a ρ ρ') (k : ν.Mixture a σ σ') (t : ℝ) (X : Op ι) :
    μ.trial ν t X = a * ρ.trial σ t X + (1-a) * ρ'.trial σ' t X := by
  simp only [trial, g.re, k.re]
  ring

theorem joint_convexity (g : μ.Mixture a ρ ρ') (k : ν.Mixture a σ σ')
    (ha : a ∈ Set.Icc (0:ℝ) 1) (h : ρ.Covered σ) (h' : ρ'.Covered σ') :
    μ.Covered ν ∧ μ.entropy ν ≤ a*ρ.entropy σ + (1-a)*ρ'.entropy σ' := by
  have bound (t : ℝ) (X : Op ι) (p : ρ.trial σ t X ≤ ρ.flux σ t)
      (q : ρ'.trial σ' t X ≤ ρ'.flux σ' t) :
      μ.trial ν t X ≤ a * ρ.flux σ t + (1-a)*ρ'.flux σ' t := by
    rw [mixture_trial g k]
    exact add_le_add (mul_le_mul_of_nonneg_left p ha.1)
      (mul_le_mul_of_nonneg_left q (sub_nonneg.mpr ha.2))
  have z : μ.Covered ν := (μ.covered_iff_bounded ν).mpr
    ⟨_,fun X => bound 0 X (ρ.endpoint_trial σ h X) (ρ'.endpoint_trial σ' h' X)⟩
  refine ⟨z,(μ.profile ν z).compare ((ρ.profile σ h).average (ρ'.profile σ' h') a) ?_⟩
  intro t ht
  rw [← μ.trial_max ν ht]
  exact bound t _ (ρ.trial_le σ ht _) (ρ'.trial_le σ' ht _)

lemma mixture_entropy (g : μ.Mixture a ρ σ) (ha : a ∈ Set.Icc (0:ℝ) 1) (h : ρ.Covered σ) :
    μ.entropy σ ≤ a*ρ.entropy σ := by
  have z := (joint_convexity g (σ.mixture_self a) ha h σ.covered_self).2
  rwa [show σ.entropy σ = 0 by simp [entropy], mul_zero, add_zero] at z

end Gibbs.State
