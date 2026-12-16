import Gibbs.CommonFlow.Schwarz

/-! # Dual evolution and faithful denominators for short times -/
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

lemma pull (m : Schwarz L) (A : Op μ) : Trial.Pull L A (dual L A) := by
  intro X
  rw [Skew.symm,Skew.symm A,pair,pair,trace_mul_comm,TraceDual.read,m.star,trace_mul_comm]

lemma positive (m : Positive L) (k : S.PosSemidef) : (dual L S).PosSemidef := by
  apply psd_of_pairings
  intro X h
  rw [TraceDual.read]
  obtain ⟨A,a⟩ := CKG.psd_factor k
  rw [a,Matrix.mul_assoc,trace_mul_comm]
  exact ((m X h).mul_mul_conjTranspose_same A).trace_nonneg

lemma starts (L : Generator μ) (S : Op μ) :
    HasDerivAt (motion L S) (dual L S) 0 := by
  simpa only [TraceDual.starts] using TraceDual.derivative L S 0

lemma remains (l : Good L) (p : S.PosDef) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (motion L S t).PosDef := by
  have j : IsUnit (motion L S 0) := by rw [TraceDual.starts];exact p.isUnit
  have a := (starts L S).continuousAt.eventually (Units.isOpen.eventually_mem j)
  filter_upwards [self_mem_nhdsWithin, a.filter_mono nhdsWithin_le_nhds] with t r k
  exact (positive (l.positive (show (0:ℝ) < t from r).le) p.posSemidef).posDef_iff_isUnit.mpr k

lemma sign {f : ℝ → ℝ} (d : HasDerivAt f a 0) (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ f 0) :
    a ≤ 0 := by
  apply le_of_tendsto d.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,h] with t k z
  rw [zero_add,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (show (0:ℝ) < t from k).le)
    (sub_nonpos.mpr z)

end Gibbs.CommonFlow
