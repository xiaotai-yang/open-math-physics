import ThermalSeparability.Receivers.Panel

/-!
# Purity as a finite reserve for a list of measurements

An affine function tangent to the reference purity at α makes the
accounting work on subnormalized states, including the zero outcome.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {R W A B : Type} [Fintype R] [Fintype W] [Fintype A] [Fintype B]
  [DecidableEq R] [DecidableEq W] [DecidableEq A] [DecidableEq B]

theorem density_scale {X : Op R} (h : X.PosSemidef) (hz : X ≠ 0) :
    ∃ ρ : State R, X = X.trace.re • ρ.mat ∧ 0 < X.trace.re := by
  have hr : (X.trace.re : ℂ) = X.trace := trace_real h.1
  have he : X.trace.re ≠ 0 := fun he =>
    hz (h.trace_eq_zero_iff.mp (by rw [←hr,he,Complex.ofReal_zero]))
  have hp := lt_of_le_of_ne (Complex.nonneg_iff.mp h.trace_nonneg).1 he.symm
  have hs : 0 ≤ ((X.trace.re⁻¹ : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨(inv_pos.mpr hp).le,rfl⟩
  have hv : (((X.trace.re⁻¹:ℝ):ℂ) • X).trace = 1 := by
    rw [trace_smul, smul_eq_mul]
    exact (congrArg (fun z => ((X.trace.re⁻¹:ℝ):ℂ)*z) hr.symm).trans
      (by rw [←Complex.ofReal_mul,inv_mul_cancel₀ he,Complex.ofReal_one])
  refine ⟨State.ofMatrix _ (h.smul hs) hv,?_,hp⟩
  rw [State.ofMatrix_mat]
  refine Eq.trans ?_ (Complex.coe_smul X.trace.re (((X.trace.re⁻¹:ℝ):ℂ) • X))
  rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ he,Complex.ofReal_one,one_smul]

omit [DecidableEq A] [DecidableEq B] in
theorem hs_scale (x : ℝ) (X : Matrix A B ℂ) :
    matHsNorm ((x:ℂ) • X) ^ 2 = x^2 * matHsNorm X ^ 2 := by
  rw [matHsNorm_sq, matHsNormSq_eq_sum,matHsNorm_sq, matHsNormSq_eq_sum]
  simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

theorem purity_le_one (ρ : State R) : matHsNorm ρ.mat ^ 2 ≤ 1 := by
  have h := mean_le_trace ρ ρ.psd
  rw [State.trace_mat, Complex.one_re] at h
  rw [matHsNorm_sq,matHsNormSq,matInner,ρ.psd.1]
  exact h

namespace Receivers

def Cap (C : ℝ) (f : Panel R W) : Prop :=
  ∀ ρ : State (R × W), f ρ.mat ≤ C * (1 - matHsNorm (left ρ).mat ^ 2)

def anchor (α : State R) (X : Op (R × W)) :=
  X.trace.re * (1+matHsNorm α.mat^2) - 2 * (trace (α.mat * matPtrace2 X)).re

theorem anchor_eq (ρ : State (R × W)) :
    anchor (left ρ) ρ.mat = 1 - matHsNorm (left ρ).mat ^ 2 := by
  rw [anchor,State.trace_mat,Complex.one_re,← left_mat,matHsNorm_sq,matHsNormSq,matInner,
    (left ρ).psd.1]
  ring

omit [DecidableEq W] in
theorem anchor_add (α : State R) (X Y : Op (R × W)) :
    anchor α (X+Y) = anchor α X + anchor α Y := by
  simp only [anchor,trace_add,Complex.add_re,matPtrace2_add,Matrix.mul_add]
  ring

omit [DecidableEq W] in
theorem anchor_scale (α : State R) (t : ℝ) (X : Op (R × W)) :
    anchor α (((t:ℂ)) • X) = t * anchor α X := by
  rw [anchor,trace_smul,matPtrace2_smul,Matrix.mul_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,anchor]
  ring

def innovation (α : State R) (X : Op (R × W)) :=
  (X.trace.re:ℂ) • α.mat - matPtrace2 X

theorem innovation_scale (α : State R) (t : ℝ) (ρ : State (R × W)) :
    innovation α ((t:ℂ) • ρ.mat) = (t:ℂ) • (α.mat - (left ρ).mat) := by
  rw [innovation,trace_smul,State.trace_mat,smul_eq_mul,mul_one,Complex.ofReal_re,
    matPtrace2_smul,left_mat,smul_sub]

theorem Cap.innovation_bound {C : ℝ} {f : Panel R W} (hf : Cap C f) (hc : 0 ≤ C)
    (α : State R) {X : Op (R × W)} (hp : X.PosSemidef) (ht : X.trace.re ≤ 1) :
    f X + C * matHsNorm (innovation α X)^2 ≤ C * anchor α X := by
  by_cases h0 : X = 0
  · subst X
    have hz : matPtrace2 (0 : Op (R × W)) = 0 := by ext; simp [matPtrace2]
    simp [innovation,anchor,hz,matHsNorm,matHsNormSq,matInner]
  obtain ⟨ρ,he,hpos⟩ := density_scale hp h0
  let p := X.trace.re
  have e : X = (p:ℂ) • ρ.mat := he.trans (Complex.coe_smul _ _).symm
  have h1 : p^2 ≤ p := by unfold p; nlinarith
  have h2 : p * f ρ.mat + C * p * matHsNorm (α.mat - (left ρ).mat)^2 ≤
      C * (p * anchor α ρ.mat) := by
    rw [hs_diff, α.psd.1,anchor,State.trace_mat,Complex.one_re,←left_mat]
    linarith only [mul_le_mul_of_nonneg_left (hf ρ) hpos.le]
  conv_lhs => rw [e,innovation_scale,hs_scale,Complex.coe_smul,map_smul,smul_eq_mul]
  conv_rhs => rw [e,anchor_scale]
  apply le_trans _ h2
  apply add_le_add le_rfl
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc) (sq_nonneg _)

theorem Cap.binary {C : ℝ} {f : Panel R W} (hf : Cap C f) (hc : 0 ≤ C)
    (ρ : State (R × W)) {X : Op (R × W)} (hp : X.PosSemidef) (hl : X ≤ ρ.mat) :
    f ρ.mat + C * matHsNorm (innovation (left ρ) X)^2 ≤
      C * (1 - matHsNorm (left ρ).mat ^ 2) := by
  have ht := trace_mono_re hl
  rw [State.trace_mat,Complex.one_re] at ht
  have h₁ := hf.innovation_bound hc (left ρ) hp ht
  have ht' : (ρ.mat-X).trace.re ≤ 1 := by
    rw [trace_sub,Complex.sub_re,State.trace_mat,Complex.one_re]
    exact sub_le_self _ (Complex.nonneg_iff.mp hp.trace_nonneg).1
  have h₂ := hf.innovation_bound hc (left ρ) (Matrix.le_iff.mp hl) ht'
  have hs := anchor_add (left ρ) X (ρ.mat-X)
  rw [add_sub_cancel,anchor_eq] at hs
  rw [map_sub] at h₂
  linarith only [h₁,h₂,mul_nonneg hc (sq_nonneg (matHsNorm (innovation (left ρ) (ρ.mat-X)))),
    congrArg (fun z => C*z) hs]

end Receivers
end ThermalSeparability
