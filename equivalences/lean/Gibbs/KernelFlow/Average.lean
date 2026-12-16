import Gibbs.Trial.Filter
import Gibbs.TraceDual.Readout

/-! # A bounded integral on continuous functions on the unit interval -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.KernelFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}

abbrev Segment := Set.Icc (0:ℝ) 1

def clamp (t : ℝ) : Segment := Set.projIcc 0 1 zero_le_one t

lemma clamp_coe (h : t ∈ Set.uIcc (0:ℝ) 1) : (clamp t : ℝ) = t := by
  rw [Set.uIcc_of_le zero_le_one] at h
  rw [clamp,Set.projIcc_of_mem zero_le_one h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
lemma integrable (f : C(Segment,E)) :
    IntervalIntegrable (fun t => f (clamp t)) volume 0 1 :=
  (f.continuous.comp continuous_projIcc).intervalIntegrable _ _

def avgLinear : C(Segment,E) →ₗ[ℝ] E where
  toFun f := ∫ t in (0:ℝ)..1, f (clamp t)
  map_add' f g := intervalIntegral.integral_add (integrable f) (integrable g)
  map_smul' a _ := intervalIntegral.integral_smul a _

def average : C(Segment,E) →L[ℝ] E :=
  avgLinear.mkContinuous 1 fun f => by
    have m := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (f:=fun t => f (clamp t)) (fun t _ => f.norm_coe_le_norm (clamp t))
    rw [sub_zero,abs_one,mul_one] at m
    rw [one_mul]
    exact m

lemma avg_eq {f : C(Segment,E)} {g : ℝ → E}
    (h : ∀ t : Segment, f t = g t) : average f = ∫ t in (0:ℝ)..1, g t := by
  change (∫ t in (0:ℝ)..1, f (clamp t)) = _
  exact intervalIntegral.integral_congr fun t l => (h (clamp t)).trans (congrArg g (clamp_coe l))

end Gibbs.KernelFlow
