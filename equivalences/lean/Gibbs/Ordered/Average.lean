import Gibbs.Ordered.Moment

/-! # A common estimate for averaging an ordered frequency difference -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}

structure Kernel (g : ℝ → ℂ) where
  time : ℝ → ℝ
  weight : ℝ → ℂ
  finite : ∀ u : ℝ, Integrable (fun z => weight z * phase u (time z)) onUnit
  eval : ∀ u : ℝ, (∫ z, weight z * phase u (time z) ∂onUnit) = g u
  decay : ∀ z ∈ Set.Ioo (0:ℝ) 1, ‖weight z‖ * exp (π*|time z|) ≤ majorant z

def window (u : ℝ) : ℂ := sechWeight u
def smooth (u : ℝ) : ℂ := ∫ z, phase u (logistic z) ∂onUnit

def window_kernel : Kernel window where
  time := clock
  weight z := CKG.weight z
  finite u := by
    simpa only [tilt,zero_mul,exp_zero,Complex.ofReal_one,one_mul] using
      (show Integrable (fun z => tilt 0 u z) onUnit from tilt_integrable (by simp) u)
  eval u := by
    simpa only [tilt,zero_mul,exp_zero,Complex.ofReal_one,one_mul] using integral_tilt u
  decay z _ := by rw [Complex.norm_real,Real.norm_of_nonneg (weight_pos z).le];exact clock_bound z

def smooth_kernel : Kernel smooth where
  time := logistic
  weight _ := 1
  finite u := by simpa using logistic_integrable u
  eval u := by simp [smooth]
  decay z h := by simpa using logistic_bound z h

def signal (y : κ → ℝ) (a : κ → ι → ℂ) (t : ℝ) (i : ι) :=
  ∑ j, phase (y j) t * a j i

def filterModes (g : ℝ → ℂ) (x : ι → ℝ) (y : κ → ℝ) (a : κ → ι → ℂ) (j : κ) (i : ι) :=
  g (x i + y j) * a j i

lemma phase_plus (x y t : ℝ) : phase (x+y) t = phase x t * phase y t := by
  rw [phase,phase,phase,←Complex.exp_add,Complex.ofReal_add,add_mul,add_mul]

variable {g : ℝ → ℂ}

def Kernel.output (k : Kernel g) (x : ι → ℝ) (y : κ → ℝ)
    (a : κ → ι → ℂ) (t z : ℝ) (i : ι) :=
  k.weight z * phase (x i) (k.time z) * signal y a (t+k.time z) i

omit [Fintype ι] in
lemma Kernel.term (k : Kernel g) (x : ι → ℝ) (y : κ → ℝ)
    (a : κ → ι → ℂ) (t z : ℝ) (i : ι) :
    k.output x y a t z i = ∑ j,
      (k.weight z * phase (x i+y j) (k.time z)) * (phase (y j) t*a j i) := by
  rw [Kernel.output,signal,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [phase_add,phase_plus]; ring

end Ordered
end Gibbs
