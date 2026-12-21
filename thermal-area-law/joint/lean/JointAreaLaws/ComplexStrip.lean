import JointAreaLaws.CoupledNetwork

/-!
Complex thermal exponents. The exterior temperature does not move on
the interpolation strip, so the dual test exponent also stays fixed.
Only the coefficient of the positive perturbation is varied.
-/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Real Complex.HadamardThreeLines
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def denom (z : ℂ) (u : ℕ) (w : ℂ) : ℂ :=
  z.re*(1+u*w) - (2*z.im)*Complex.I
def tilt (z : ℂ) (u : ℕ) (w : ℂ) : ℂ := ((2*‖z‖^2:ℝ):ℂ) / denom z u w

variable {z w : ℂ} {u : ℕ}

theorem denom_re (z : ℂ) (u : ℕ) (w : ℂ) :
    (denom z u w).re = z.re*(1+u*w.re) := by simp [denom]

theorem denom_pos (hz : 0 < z.re) (hw : 0 ≤ w.re) : 0 < ‖denom z u w‖ := by
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  rw [denom_re]; positivity

theorem tilt_pos (hz : 0 < z.re) (hw : 0 ≤ w.re) : 0 ≤ (tilt z u w).re := by
  rw [tilt,Complex.div_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,zero_div,add_zero,
    Complex.normSq_eq_norm_sq,denom_re]
  positivity

theorem tilt_edge (hu : 0 < u) (hz : 0 < z.re) (hw : w.re = 1) :
    ‖tilt z u w‖ ≤ 2*‖z‖^2 / (z.re*u) := by
  rw [tilt,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply le_trans _ (Complex.re_le_norm _)
  rw [denom_re, hw]
  nlinarith

theorem tilt_at (hu : 0 < u) (hz : 0 < z.re) :
    tilt z u (↑((u:ℝ)⁻¹)) = z := by
  have hp := denom_pos (u := u) hz (w := ↑((u:ℝ)⁻¹))
    (by rw [Complex.ofReal_re]; positivity)
  rw [tilt, div_eq_iff (norm_pos_iff.mp hp),denom,Complex.ofReal_inv,Complex.ofReal_natCast,
    mul_inv_cancel₀ (by exact_mod_cast hu.ne' : (u:ℂ) ≠ 0),
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem tilt_diff (hz : 0 < z.re) (u : ℕ) :
    DifferentiableOn ℂ (tilt z u) (closure (verticalStrip 0 1)) := by
  have hs : closure (verticalStrip 0 1) ⊆ {w : ℂ | 0 ≤ w.re} :=
    closure_minimal (fun _ h => le_of_lt h.1) (isClosed_le continuous_const Complex.continuous_re)
  have hd : Differentiable ℂ (denom z u) := by unfold denom; fun_prop
  exact (differentiableOn_const _).div hd.differentiableOn
    (fun w hw => norm_pos_iff.mp (denom_pos hz (hs hw)))

namespace Net

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ] {k : ℕ} {W : Fin k → Type}
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]
  {E : Energy (Space ι κ W)} {b : ℝ}

theorem coupled_minor_at (hc : LayerCost E b) (D : Energy ι) (G : Energy κ)
    (hle : (exterior W D G).mat ≤ E.mat)
    (hu : 0 < u) {v : ℕ} (hk : k = 8*v) (hz : 0 < z.re) (hz' : z.re < 1)
    (a d : Layer W) (P : Pivot (sample (1/(1-z.re))
      (block (coupled E (exterior W D G) z z) a d))) (hn : 0 < P.size) {J : ℝ}
    (hscale : exp (4*b*‖z‖^2/(z.re*u)) / (P.size:ℝ)^(4*v) ≤ exp J / (P.size:ℝ)^(4*u)) :
    P.mass ≤ (exp (J/u) / (P.size:ℝ)^3)^P.size := by
  letI : Nonempty P.I := Fintype.card_pos_iff.mp hn
  let n := Fintype.card P.I
  let K := exterior W D G
  let L := fun i => (P.row i).val
  let R := fun i => (P.col i).val
  have hl (i) : unitBall (1-z.re) (L i) := by
    rw [unitBall,if_neg (sub_pos.mpr hz').ne']
    exact (P.row i).property
  have hr (i) : unitBall (1-z.re) (R i) := by
    rw [unitBall,if_neg (sub_pos.mpr hz').ne']
    exact (P.col i).property
  let M := fun t => sectionMatrix (block (coupled E K z t) a d) L R
  have hm : Entire M := fun i j => ((Entire.const (matKron (L i) (R j))).mul
    (G := fun t => block (coupled E K z t) a d) (fun r s => coupled_diff E K z (r,a) (s,d))).trace
  let f := fun w => (M (tilt z u w)).det
  have hf : DiffContOnCl ℂ f (verticalStrip 0 1) :=
    (hm.det.comp_differentiableOn (tilt_diff hz u)).diffContOnCl
  have ht (w : ℂ) (hw : 0 ≤ w.re) : ‖f w‖ ≤ (n:ℝ)^n := by
    let Q : Pivot (fun i j => M (tilt z u w) i j) := ⟨P.I,id,id⟩
    have hb : Q.mass ≤ (√(n:ℝ)*1)^n :=
      Q.entry_bound zero_le_one fun i j => coupled_entry K hle z _ hz.le hz'.le
        (tilt_pos hz hw) a d _ _ (hl i) (hr j)
    rw [mul_one] at hb
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
    exact hb.trans (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) _)
  have hright (w : ℂ) (hw : w.re = 1) : ‖f w‖ ≤ (exp J / (n:ℝ)^(4*u))^n := by
    have hw' : 0 ≤ w.re := by linarith
    have he := coupled_minor hc D G hle z (tilt z u w) hz.le hz'.le (tilt_pos hz hw')
      a d L R hl hr
    have hes : √(Fintype.card P.I:ℝ)^k = (n:ℝ)^(4*v) := by
      conv_lhs => arg 2; rw [show k = 2*(4*v) by omega]
      rw [pow_mul,sq_sqrt (by positivity)]
    rw [hes] at he
    apply he.trans
    apply pow_le_pow_left₀ (by positivity)
    refine le_trans ?_ hscale
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr
    have := hc.nonneg
    exact (mul_le_mul_of_nonneg_left (tilt_edge hu hz hw) (by positivity : 0 ≤ 2*b)).trans_eq
      (by ring)
  have hθ : (↑((u:ℝ)⁻¹) : ℂ) ∈ verticalClosedStrip 0 1 := by
    exact ⟨by rw [Complex.ofReal_re]; positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hu)⟩
  have hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨(n:ℝ)^n,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact ht w hw.1
  have he := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hθ hf hb
    (fun w hw => ht w (le_of_eq (Eq.symm (show w.re = 0 from hw)))) hright
  rw [Complex.ofReal_re, show f ↑((u:ℝ)⁻¹) = P.mat.det by unfold f; rw [tilt_at hu hz];rfl] at he
  exact he.trans (interpolate_numbers hu n hn J)

theorem coupled_decay (hc : LayerCost E b) (D : Energy ι) (G : Energy κ)
    (hle : (exterior W D G).mat ≤ E.mat)
    (hu : 0 < u) (hk : k = 8*u) (hz : 0 < z.re) (hz' : z.re < 1)
    (a d : Layer W) :
    MinorDecay (1/(1-z.re)) (block (coupled E (exterior W D G) z z) a d)
      (exp (4*b*‖z‖^2/(z.re*u)/u)) := by
  intro P hn
  exact coupled_minor_at hc D G hle hu hk hz hz' a d P hn le_rfl

theorem LayerCost.complex_block (hc : LayerCost E b) (hu : 0 < u) (hk : k = 8*u)
    (hz : 0 < z.re) (hz' : z.re < 1) (a d : Layer W) :
    Cheap (1/z.re) (block (cp E.gibbs z) a d)
      (16 * exp (z.re*(5 * log (Fintype.card (Layer W)) + 2*log 16 + 4*b/u/u)
        + 4*b*‖z‖^2/(z.re*u)/u)) := by
  obtain ⟨D,G,hle,hzK⟩ := hc.reference hu hk
  let K := exterior W D G
  have h := (coupled_decay hc D G hle hu hk hz hz' a d).cheap
    (exp_pos _) ((one_lt_div hz).mpr hz') (by simp)
  rw [coupled_same E K z]
  apply (h.smul (by positivity : 0 < 1/z.re)
    (Complex.exp ((log K.Z-log E.Z:ℝ)*z))).mono
  rw [Complex.norm_exp, Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,
    mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  exact add_le_add (by unfold K; nlinarith) le_rfl

end Net
end JointAreaLaws
