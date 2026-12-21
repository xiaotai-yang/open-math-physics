import ThermalSeparability.Powers.Continuous

/-! A trace tangent inequality in two different eigenbases. It applies
to the soft maximizing density at the *perturbed* matrix. The two
directions of the inequality squeeze the first variation. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

def overlap (h : X.IsHermitian) (g : Y.IsHermitian) :=
  (h.eigenvectorUnitary.val)ᴴ * g.eigenvectorUnitary.val

theorem cross_trace (h : X.IsHermitian) (k : Y.IsHermitian) (f g : ℝ → ℝ) :
    (trace (hermFn h f * hermFn k g)).re =
      ∑ i, ∑ j, f (h.eigenvalues i) * g (k.eigenvalues j) * ‖overlap h k i j‖^2 := by
  let U : Op A := h.eigenvectorUnitary
  let V : Op A := k.eigenvectorUnitary
  let a := diagonal (fun i => (f (h.eigenvalues i):ℂ))
  let b := diagonal (fun j => (g (k.eigenvalues j):ℂ))
  have he : trace (hermFn h f * hermFn k g) =
      trace (a * overlap h k * b * (overlap h k)ᴴ) := by
    change trace (U*a*Uᴴ*(V*b*Vᴴ)) = trace (a*(Uᴴ*V)*b*(Uᴴ*V)ᴴ)
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [he,trace_pair,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro j _
  unfold a b
  rw [mul_diagonal,diagonal_mul,conjTranspose_apply,Complex.star_def,
    show ∀ a b z : ℂ, a*z*b*(starRingEnd ℂ) z = a*b*(z*(starRingEnd ℂ) z)
      from fun a b z => by ring,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re]

theorem inverse_spec (h : X.PosDef) : X⁻¹ = hermFn h.1 (fun x => x⁻¹) := by
  have e := Matrix.nonsing_inv_mul X ((isUnit_iff_isUnit_det X).mp h.isUnit)
  calc
    X⁻¹ = X⁻¹ * (X * hermFn h.1 (fun x => x⁻¹)) := by rw [hermFn_inv_mul h,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,e,one_mul]

theorem log_tangent (hx : X.PosDef) (hy : Y.PosDef) (f : ℝ → ℝ)
    (hf : ∀ y, 0 < y → 0 ≤ f y) :
    (trace (hermFn hy.1 f * (lg Y - lg X))).re ≤
      (trace (hermFn hy.1 f * (Y-X) * X⁻¹)).re := by
  let F := hermFn hy.1 f
  have he₁ : F * lg Y =
      hermFn hy.1 (fun x => f x * log x) * hermFn hx.1 (fun _ => 1) := by
    unfold F
    rw [lg_spec hy.1,hermFn_mul,hermFn_one,mul_one]
  have he₂ : F * Y =
      hermFn hy.1 (fun x => f x * id x) := by
    rw [← hermFn_mul,hermFn_eq_spectral]
  have he₃ : F * X * X⁻¹ = hermFn hy.1 f * hermFn hx.1 (fun _ => 1) := by
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv X ((isUnit_iff_isUnit_det X).mp hx.isUnit),hermFn_one]
  change (trace (F * _)).re ≤ (trace (F * _ * _)).re
  rw [Matrix.mul_sub,Matrix.mul_sub F Y X,Matrix.sub_mul,he₁,he₂,he₃,lg_spec hx.1,inverse_spec hx]
  unfold F
  simp only [trace_sub,Complex.sub_re,cross_trace,←sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let x := hx.1.eigenvalues j
  let y := hy.1.eigenvalues i
  have hp : 0 < x := hx.eigenvalues_pos _
  have hq : 0 < y := hy.eigenvalues_pos _
  have h := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne',div_eq_mul_inv] at h
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hf y hq))
    (sq_nonneg ‖overlap hy.1 hx.1 i j‖)
  simp only [id]
  unfold x y at hm
  linarith only [hm]

theorem density_tangent (hx : X.PosDef) (hy : Y.PosDef) (t : ℝ) [Nonempty A] :
    (trace (density t Y * (lg Y - lg X))).re ≤
      (trace (density t Y * (Y-X) * X⁻¹)).re := by
  rw [density,pw_spec hy,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left
    (log_tangent hx hy _ (fun a ha => (Real.rpow_pos_of_pos ha _).le))
    (inv_nonneg.mpr (mass_pos hy t).le)

theorem increment [Nonempty A] (hx : X.PosDef) (hy : Y.PosDef)
    {u t : ℝ} (ht : 0 < t) (hu : 0 < u) :
    fee u Y - fee t X ≤
    (trace (density u Y * (Y-X) * X⁻¹)).re + (u-t)*entropyRate u Y := by
  have h := density_tangent hx hy u
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re] at h
  rw [soft_objective hy hu,entropyRate_eq hy hu]
  have he := objective_le hx ht (soft hy u)
  rw [State.mean,soft_mat] at he ⊢
  linarith only [h,he]

end ThermalSeparability.Powers
