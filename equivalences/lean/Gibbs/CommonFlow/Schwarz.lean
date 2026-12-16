import Gibbs.CommonFlow.Defect

/-! # Positive squares imply the Schwarz inequality even without preservation of the identity -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.CommonFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}
open Production KernelFlow TraceDual
variable {L T₀ : Generator μ}

structure Good (L : Generator μ) : Prop where
  loss : ∃ B, HasLoss L B
  square : Square L
  star : ∀ A, (L A)ᴴ = L Aᴴ

variable (l : Good L)
include l

lemma Good.positive (h : 0 ≤ t) : Positive (flow L t) := by
  obtain ⟨_,u⟩ := l.loss
  exact u.flow h

lemma Good.adjoint (t : ℝ) (X : Op μ) :
    flow L t Xᴴ = (flow L t X)ᴴ := by
  let P := fun s => flow L s (flow L (t-s) X)ᴴ
  have d (s : ℝ) : HasDerivAt P 0 s := by
    have n : HasDerivAt (fun r => (flow L (t-r) X)ᴴ) (-(L (flow L (t-s) X))ᴴ) s := by
      have a := starMap.hasFDerivAt.comp_hasDerivAt s (backward L X t s)
      rw [map_neg] at a
      exact a
    have v := apply L n
    rw [l.star,add_neg_cancel,map_zero] at v
    exact v
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun _ => (0:Op μ))
    (a:=0) (b:=t) (fun s _ => d s) intervalIntegrable_const
  simpa only [P,sub_self,sub_zero,flow_zero,ContinuousLinearMap.one_apply,
    intervalIntegral.integral_zero,sub_eq_zero] using v.symm

local instance : CStarAlgebra (Op μ) where

theorem Good.schwarz (h : 0 ≤ t) : Schwarz (flow L t) := by
  refine ⟨l.adjoint t,fun A => ?_⟩
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => derivative L A t r)
    ((continuous L A t).intervalIntegrable 0 t)
  simp only [product,sub_self,sub_zero,flow_zero,ContinuousLinearMap.one_apply] at e
  rw [←Matrix.nonneg_iff_posSemidef,←e,intervalIntegral.integral_of_le h]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s u
  exact (l.positive u.1.le _ (l.square _)).nonneg

end Gibbs.CommonFlow
