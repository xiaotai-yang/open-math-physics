import ThermalSeparability.Columns.Restriction
import ThermalSeparability.Powers.Budget

/-! A rotation of the marginal powers moves the square root only to
second order in squared norm. The linear term vanishes by positivity
of relative entropy on the whole imaginary axis. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]
  {ρ σ : State X} {U M : Op X} {L : Plan X} {t w K : ℝ}

theorem root_distance (ρ : State X) (h : σ.Faithful) :
    matHsNorm (ρ.eval sqrt - σ.eval sqrt)^2 ≤ ρ.entropy σ := by
  rw [←matHsNorm_mul_unitary_right (show σ.U ∈ unitaryGroup _ ℂ from σ.unit),
    ← matHsNorm_mul_unitary_left (unitaryGroup_conjTranspose (show ρ.U ∈ unitaryGroup _ ℂ from ρ.unit)),
    Matrix.sub_mul, Matrix.mul_sub,ρ.eval_overlap,ρ.overlap_eval,matHsNorm_sq,matHsNormSq_eq_sum]
  apply le_trans _ (ρ.deficit_control σ h)
  rw [Fintype.sum_prod_type]
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_comm _ (↑(√(σ.p j)):ℂ),←sub_mul,
    ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rfl

def tilted (ρ : State X) (hu : U ∈ unitaryGroup X ℂ) : State X :=
  ⟨U * ρ.U,(unitary (Op X)).mul_mem hu ρ.unit,ρ.p,ρ.pos,ρ.sum⟩

theorem tilted_eval (ρ : State X) (hu : U ∈ unitaryGroup X ℂ) (f : ℝ → ℝ) :
    (tilted ρ hu).eval f = U * ρ.eval f * Uᴴ := by
  simp only [tilted,State.eval,conjTranspose_mul,Matrix.mul_assoc]

theorem tilted_entropy (ρ : State X) (hu : U ∈ unitaryGroup X ℂ) :
    (tilted ρ hu).entropy ρ = (ρ.mean (ρ.eval log)).re - (ρ.mean (Uᴴ * ρ.eval log * U)).re := by
  rw [State.entropy,State.mean_diff,Complex.sub_re,State.log_self,State.log_self]
  have e : (tilted ρ hu).mean (ρ.eval log) = ρ.mean (Uᴴ * ρ.eval log * U) := by
    rw [State.mean,State.mean,State.mat,tilted_eval]
    change trace (U * ρ.mat * Uᴴ * ρ.eval log) = _
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [e]
  rfl

theorem rotation_hellinger (h : ρ.Faithful) (hu : U ∈ unitaryGroup X ℂ) :
    matHsNorm (U * ρ.eval sqrt - ρ.eval sqrt * U)^2 ≤
      (ρ.mean (ρ.eval log)).re - (ρ.mean (Uᴴ * ρ.eval log * U)).re := by
  have e := root_distance (tilted ρ hu) h
  rwa [tilted_entropy,tilted_eval,←matHsNorm_mul_unitary_right hu,Matrix.sub_mul,
    Matrix.mul_assoc _ Uᴴ U,unitaryGroup_conjTranspose_mul hu,mul_one] at e

theorem path_imaginary (h : ρ.Faithful) (L : Plan X) (t w y : ℝ) :
    path ρ t w (axis y) L ∈ unitaryGroup X ℂ := by
  induction L with
  | nil => exact one_mem _
  | cons s L ih =>
    rw [path,List.map_cons,List.prod_cons]
    apply (unitaryGroup X ℂ).mul_mem _ ih
    rw [show (↑(s.u t/w):ℂ) * axis y = axis (s.u t/w*y) by simp [axis,mul_assoc]]
    exact lp_isometry h _ _

theorem unit_inv (hu : U ∈ unitaryGroup X ℂ) : U⁻¹ = Uᴴ := by
  have hv := unitaryGroup_conjTranspose_mul hu
  have h := IsUnit.of_mul_eq_one _ (unitaryGroup_mul_conjTranspose hu)
  apply h.mul_right_cancel
  rw [inv_mul h,hv]

theorem imaginary_loss (h : ρ.Faithful) (L : Plan X) (t w y : ℝ) :
    let M := path ρ t w (axis y) L
    matHsNorm (M * ρ.eval sqrt - ρ.eval sqrt * M)^2 ≤
      -(Powers.gap L t w ρ (ρ.eval log) (axis y)).re := by
  intro M
  rw [Powers.gap,path_spin h,unit_inv (path_imaginary h _ _ _ _),Complex.sub_re,neg_sub]
  exact rotation_hellinger h (path_imaginary h _ _ _ _)

theorem axis_flat {f : ℂ → ℂ} (d : Differentiable ℂ f)
    (m : ∀ y, (f (axis y)).re ≤ (f 0).re) : (deriv f 0).im = 0 := by
  have a : HasDerivAt (fun z : ℂ => f (z*Complex.I)) (deriv f 0*Complex.I) 0 := by
    have k := (show HasDerivAt f (deriv f 0) (0*Complex.I) by rw [zero_mul]; exact (d _).hasDerivAt).comp
      0 ((hasDerivAt_id' (0:ℂ)).mul_const Complex.I)
    rw [one_mul] at k
    exact k
  have b : HasDerivAt (fun y => (f (axis y)).re) (-(deriv f 0).im) 0 := by
    rw [←Complex.mul_I_re]
    have a' : HasDerivAt (fun z : ℂ => f (z*Complex.I)) (deriv f 0*Complex.I) (↑(0:ℝ):ℂ) :=
      by rwa [Complex.ofReal_zero]
    exact a'.real_of_complex
  have e : IsLocalMax (fun y => (f (axis y)).re) 0 :=
    Filter.Eventually.of_forall fun y => by simpa only [axis,Complex.ofReal_zero,zero_mul] using m y
  exact neg_eq_zero.mp (e.hasDerivAt_eq_zero b)

theorem path_cost (h : ρ.Faithful) (k : charge L t w (ρ.eval log) K) (y : ℝ) :
    -(Powers.gap L t w ρ (ρ.eval log) (axis y)).re ≤ 16*K*y^2 := by
  let f := Powers.gap L t w ρ (ρ.eval log)
  have f0 : f 0 = 0 := by unfold f;rw [Powers.gap,spin_zero h,sub_self]
  have d : Differentiable ℂ f := gap_diff h _ _ _ _
  have m (u : ℝ) : (f (axis u)).re ≤ (f 0).re := by
    rw [f0,Complex.zero_re]
    exact neg_nonneg.mp ((sq_nonneg _).trans (imaginary_loss h L t w u))
  have e := axis_flat d m
  have g := k.disk (show (ρ.eval log).IsHermitian by rw [spectral_eval];exact hermFn_isHermitian _ _) h
  have b : ‖f (axis y)‖ ≤ K := k ρ h _ (by simp) (by simp)
  have he := (Complex.abs_re_le_norm _).trans (g.quadratic d b)
  change |(f (axis y) - f 0 - axis y * deriv f 0).re| ≤ _ at he
  rw [f0,sub_zero,Complex.sub_re,Complex.mul_re,axis_re,e,zero_mul,mul_zero,sub_zero,
    sub_zero,axis_norm,sq_abs] at he
  exact (neg_le_abs _).trans he

theorem path_entropy (h : ρ.Faithful) (k : charge L t w (ρ.eval log) K) (y : ℝ) :
    (tilted ρ (path_imaginary h L t w y)).entropy ρ ≤ 16*K*y^2 := by
  have a := path_cost h k y
  rw [Powers.gap,path_spin h,unit_inv (path_imaginary h _ _ _ _),Complex.sub_re,neg_sub] at a
  rwa [tilted_entropy]

theorem price (h : ρ.Faithful) (k : charge L t w (ρ.eval log) K) (y : ℝ) :
    let M := path ρ t w (axis y) L
    matHsNorm (M * ρ.eval sqrt - ρ.eval sqrt * M)^2 ≤ 16*K*y^2 :=
  (imaginary_loss h L t w y).trans (path_cost h k y)

end ThermalSeparability.Rotation
