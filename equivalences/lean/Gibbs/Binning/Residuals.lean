import Gibbs.Binning.Cell

/-! # The same Bessel estimate for the squared Hilbert–Schmidt residuals -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


open CkgGap

lemma tr_int {f : ℝ → Op μ} (h : Integrable f) :
    (∫ v, (trace (f v)).re) = (trace (∫ v, f v)).re := by
  let L := (Matrix.traceLinearMap μ ℂ ℂ).toContinuousLinearMap
  exact (integral_re (L.integrable_comp h)).trans (congrArg Complex.re (L.integral_comp_comm h))

theorem squared {f : ℝ → Op μ} (h : Integrable f)
    (k : Integrable (fun v => (f v)ᴴ * f v)) :
    ∑ u ∈ B.points, matHsNorm (∫ v in B.cell u, f v)^2 ≤
      ∫ v, matHsNorm (f v)^2 := by
  have a := (Matrix.nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr (bessel B h k (volume_finite B) (volume_le B)))).trace_nonneg
  have w := (Complex.nonneg_iff.mp a).1
  rw [trace_sub,Complex.sub_re,sub_nonneg,trace_sum,Complex.re_sum] at w
  simp only [matHsNorm_sq,matHsNormSq,matInner]
  rw [tr_int k]
  exact w

def error (D : Energy μ) (P X : Op μ) (v : ℝ) :=
  Regularization.row D (jump D P v) X

lemma error_cost (D : Energy μ) (P X : Op μ) (u : ℝ) :
    error D P X u = vector D.freq (modes D P X) 0 u := by
  rw [error,vector_eq,←resolve,Energy.rotate,flow_zero,ContinuousLinearMap.one_apply,
    ←Rows.row_apply,←Rows.row_apply,jump,map_smul]

end Gibbs.Binning
