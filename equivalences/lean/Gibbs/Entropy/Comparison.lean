import Gibbs.Entropy.Path

/-!
# Comparing entropy by comparing quadratic problems

The comparison argument also works against an average of paths. No
logarithm or inverse is taken on a joint system carrying a classical flag.
-/
noncomputable section
open Real Set
namespace Gibbs

structure Profile (D : ℝ) (q : ℝ → ℝ) where
  f : ℝ → ℝ
  at_zero : f 0 = D
  at_one : f 1 = 0
  cts : ContinuousOn f (Icc 0 1)
  slope : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f ((1 - q t)/(1-t)) t

def State.profile {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : State ι) (h : ρ.Covered σ) :
    Profile (ρ.entropy σ) (ρ.flux σ) :=
  ⟨ρ.along σ,ρ.along_zero σ,ρ.along_one σ,ρ.along_cts σ h,fun _ => ρ.along_slope σ h⟩

namespace Profile
variable {D E : ℝ} {q r : ℝ → ℝ}

theorem compare (p : Profile D q) (s : Profile E r)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, q t ≤ r t) : D ≤ E := by
  have u : MonotoneOn (fun t => p.f t - s.f t) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (p.cts.sub s.cts)
    · rw [interior_Icc]
      intro t ht
      exact ((p.slope t ht).sub (s.slope t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      change 0 ≤ deriv (p.f - s.f) t
      rw [((p.slope t ht).sub (s.slope t ht)).deriv]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right
        (sub_le_sub_left (h t ht) _) (sub_nonneg.mpr ht.2.le))
  simpa only [p.at_zero,s.at_zero,p.at_one,s.at_one,sub_self,sub_nonpos] using
    u (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

def average (p : Profile D q) (s : Profile E r) (a : ℝ) :
    Profile (a*D+(1-a)*E) (fun t => a*q t+(1-a)*r t) where
  f t := a*p.f t + (1-a)*s.f t
  at_zero := by rw [p.at_zero,s.at_zero]
  at_one := by rw [p.at_one,s.at_one]; ring
  cts := (continuousOn_const.mul p.cts).add (continuousOn_const.mul s.cts)
  slope t ht := by
    refine (((p.slope t ht).const_mul a).add ((s.slope t ht).const_mul (1-a))).congr_deriv ?_
    ring

def constant : Profile 0 (fun _ => 1) where
  f _ := 0
  at_zero := rfl
  at_one := rfl
  cts := continuousOn_const
  slope t _ := by simpa using hasDerivAt_const t (0:ℝ)

end Profile
end Gibbs
