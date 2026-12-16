import Gibbs.MovingList.Band

/-! # One comparison for integrals over bounded frequency sets -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.MovingList
open CKG Rows Parent Alignment Double Regularization Binning FilteredList
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P A : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {s t u v b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}
  {B : Bins r δ}

lemma compare {I : Set ℝ} {X : ℝ → Op μ} {Y : ℝ → Op κ} {s t : ℝ}
    (m : volume I ≠ ⊤) (w : IntegrableOn X I) (z : IntegrableOn Y I)
    (k : ∀ u ∈ I, ‖f (moving D s t (X u))-moving G s t (Y u)‖ ≤ C) :
    ‖f (move D (∫ u in I, X u) s t)-move G (∫ u in I, Y u) s t‖ ≤
      C * volume.real I := by
  let L := (f.toLinearMap.comp (moving D s t)).toContinuousLinearMap
  let M := (moving G s t).toContinuousLinearMap
  change ‖L (∫ u in I, X u)-M (∫ u in I, Y u)‖ ≤ _
  rw [←L.integral_comp_comm w,←M.integral_comp_comm z,
    ←integral_sub (L.integrable_comp w) (M.integrable_comp z)]
  exact norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr m) k

def cutFactor (T : ℝ) := norming⁻¹ * (2*T) * factor T

lemma cutoff (k : Orbit f D P G Q b) (h : 0 ≤ b) (j : |s| ≤ 2)
    (l : 0 ≤ T) (t : ℝ) :
    ‖f (move D (cut D P T) s t)-move G (cut G Q T) s t‖ ≤
      cutFactor T * b * exp |t| := by
  have y := compare (f:=f) (D:=D) (G:=G) (s:=s) (t:=t)
    (ne_of_lt (measure_Icc_lt_top (a := -T) (b := T) (μ := volume)))
    (band_finite D P).integrableOn (band_finite G Q).integrableOn
    (fun u a => shifted k h j a t)
  rw [Real.volume_real_Icc,max_eq_left (by linarith)] at y
  change ‖f (moving D s t (cut D P T))-moving G s t (cut G Q T)‖ ≤ _
  rw [cut,cut,map_smul,map_smul,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr norming_pos.le)]
  exact (mul_le_mul_of_nonneg_left y (inv_nonneg.mpr norming_pos.le)).trans_eq
    (by rw [cutFactor];ring)

end Gibbs.MovingList
