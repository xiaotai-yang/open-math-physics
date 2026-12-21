import ThermalSeparability.Quantum.Path

/-! A common three-lines argument for rectangular Hilbert--Schmidt
amplitudes. Auxiliary output indices are part of the row type. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Complex.HadamardThreeLines
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

theorem lines {f : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k) (d : Differentiable ℂ f) (b : Uniform f)
    (hl : ∀ t : ℝ, ‖f (axis t)‖ ≤ k) (hr : ∀ t : ℝ, ‖f (edge t)‖ ≤ k)
    {z : ℂ} (h : 0 ≤ z.re) (h' : z.re ≤ 1/2) : ‖f z‖ ≤ k := by
  have a (w : ℂ) (hw : w.re = 0) : ‖f w‖ ≤ k := by
    rw [show w = axis w.im by simpa [axis,hw] using (Complex.re_add_im w).symm]
    exact hl _
  have c (w : ℂ) (hw : w.re = 1/2) : ‖f w‖ ≤ k := by
    rw [show w = edge w.im by simpa [edge,line,hw] using (Complex.re_add_im w).symm]
    exact hr _
  obtain ⟨K,_,he⟩ := b
  have u : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (1/2)) := by
    refine ⟨K,?_⟩;rintro _ ⟨w,hw,rfl⟩;exact he w hw.1 hw.2
  have g := norm_le_interp_of_mem_verticalClosedStrip' (f:=f) (z:=z)
    (by norm_num : (0:ℝ)<1/2) ⟨h,h'⟩ d.diffContOnCl u a c
  rw [sub_zero,sub_zero,←Real.rpow_add_of_nonneg hk (sub_nonneg.mpr ((div_le_one (by norm_num)).mpr h'))
    (by positivity),sub_add_cancel,rpow_one] at g
  exact g

variable {A B : Type} [Fintype A] [Fintype B]

theorem inner_bound (X Y : Matrix A B ℂ) :
    ‖matInner X Y‖ ≤ matHsNorm X * matHsNorm Y :=
  (norm_trace_mul_le_hsNorm Xᴴ Y).trans_eq (by rw [matHsNorm_conjTranspose])

theorem hs_dual {Y : Matrix A B ℂ} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ X, ‖matInner X Y‖ ≤ matHsNorm X * k) : matHsNorm Y ≤ k := by
  have h' : matHsNorm Y ^ 2 ≤ matHsNorm Y * k := by
    rw [matHsNorm_sq]
    exact (Complex.re_le_norm _).trans (h Y)
  nlinarith [matHsNorm_nonneg Y]

def pairCLM (X : Matrix A B ℂ) : Matrix A B ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := matInner X
    map_add' := fun U V => by rw [matInner,Matrix.mul_add,trace_add];rfl
    map_smul' := fun c U => by rw [matInner,Matrix.mul_smul,trace_smul];rfl }

theorem hs_lines {M : ℂ → Matrix A B ℂ} {k : ℝ} (hk : 0 ≤ k) (d : Entire M)
    (b : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → matHsNorm (M z) ≤ K)
    (hl : ∀ t : ℝ, matHsNorm (M (axis t)) ≤ k) (hr : ∀ t : ℝ, matHsNorm (M (edge t)) ≤ k)
    {z : ℂ} (h : 0 ≤ z.re) (h' : z.re ≤ 1/2) : matHsNorm (M z) ≤ k := by
  apply hs_dual hk
  intro X
  obtain ⟨K,hK,he⟩ := b
  have help {w : ℂ} {r : ℝ} (g : matHsNorm (M w) ≤ r) :
      ‖matInner X (M w)‖ ≤ matHsNorm X*r :=
    (inner_bound _ _).trans (mul_le_mul_of_nonneg_left g (matHsNorm_nonneg _))
  exact lines (f:=fun w => matInner X (M w)) (mul_nonneg (matHsNorm_nonneg _) hk)
    (((Entire.const Xᴴ).mul d).trace) ⟨_,mul_nonneg (matHsNorm_nonneg _) hK, fun w a b => help (he w a b)⟩
    (fun t => help (hl t)) (fun t => help (hr t)) h h'

variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] in
theorem entry_diff {M : ℂ → Matrix A B ℂ} (h : Differentiable ℂ M) : Entire M := by
  intro i j
  let l : Matrix A B ℂ →ₗ[ℂ] ℂ := {
    toFun := fun X => X i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact l.toContinuousLinearMap.differentiable.comp h

theorem weighted_lines {M : ℂ → Op A} {s : ℝ} {ρ : State A} (h : PowerPath ρ M s)
    (hr : ∀ t : ℝ, matHsNorm (M (edge t) * ρ.eval sqrt) ≤ 1)
    {z : ℂ} (hl : 0 ≤ z.re) (hu : z.re ≤ 1/2) :
    matHsNorm (M z * ρ.eval sqrt) ≤ 1 := by
  obtain ⟨K,hK,k⟩ := h.bound
  refine hs_lines zero_le_one ((entry_diff h.diff).mul (Entire.const _))
    ⟨K,hK,fun w a b => ?_⟩ (fun t => ?_) hr hl hu
  · exact (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans (by rw [root_hs,mul_one];exact k _ a b)
  · rw [matHsNorm_mul_unitary_left (h.unit _),root_hs]

end ThermalSeparability.Analysis
