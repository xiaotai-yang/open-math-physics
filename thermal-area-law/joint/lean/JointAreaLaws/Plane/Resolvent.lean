import JointAreaLaws.Plane.Metric

/-! Spectral coordinates for the quadratic variational problem.
The states may have unrelated spectral frames. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs Real Finset
open scoped ComplexOrder

def denom (p q s : ℝ) := (1-s)*q + s*p

theorem denom_pos {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < denom p q s := by
  unfold denom
  rcases hs.1.eq_or_lt with h|h
  · rw [← h];simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hq.le) (mul_pos h hp)

variable {I : Type} [Fintype I] [DecidableEq I] (ρ σ : State I) (s : ℝ)

def entries : Op I := Matrix.of fun i j =>
  (((ρ.p i - σ.p j) / denom (ρ.p i) (σ.p j) s : ℝ) : ℂ) * ρ.overlap σ i j

def optimizer := ρ.U * entries ρ σ s * σ.Uᴴ

def divergenceAt := ∑ i, ∑ j, ((ρ.p i - σ.p j)^2 / denom (ρ.p i) (σ.p j) s) *
  ‖ρ.overlap σ i j‖^2

theorem basis_injective : Function.Injective (fun X : Op I => ρ.Uᴴ * (X * σ.U)) := by
  intro X Y h
  have hh := congrArg (fun W => ρ.U * W * σ.Uᴴ) h
  simpa only [ρ.U_cancel,Matrix.mul_assoc,σ.U_mul_star,mul_one] using hh

theorem optimizer_frame :
    ρ.Uᴴ * (optimizer ρ σ s * σ.U) = entries ρ σ s := by
  rw [optimizer,Matrix.mul_assoc _ σ.Uᴴ,σ.star_mul_U,mul_one,← Matrix.mul_assoc,ρ.star_mul_U,one_mul]

theorem equation (hp : ρ.Faithful) (hq : σ.Faithful) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    mixOp ρ.mat σ.mat s (optimizer ρ σ s) = ρ.mat - σ.mat := by
  apply basis_injective ρ σ
  let X := optimizer ρ σ s
  have he : ρ.Uᴴ * (X * σ.mat * σ.U) =
      entries ρ σ s * diagonal (fun j => (σ.p j : ℂ)) := by
    rw [← optimizer_frame]
    simp only [X,State.mat,State.eval,id_eq,Matrix.mul_assoc,σ.star_mul_U,mul_one]
  have he' : ρ.Uᴴ * (ρ.mat * X * σ.U) =
      diagonal (fun i => (ρ.p i : ℂ)) * entries ρ σ s := by
    rw [← optimizer_frame]
    simp only [X,State.mat,State.eval,id_eq,← Matrix.mul_assoc,ρ.star_mul_U,one_mul]
  unfold X at he he'
  simp only [mixOp,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sub_mul,Matrix.mul_sub,he,he']
  rw [State.mat,State.mat,State.eval_overlap,State.overlap_eval]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    diagonal_mul,mul_diagonal,id_eq,entries,of_apply]
  have h : (denom (ρ.p i) (σ.p j) s : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (denom_pos (hp _) (hq _) hs).ne'
  rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_one]
  field_simp
  unfold denom
  push_cast
  ring

theorem optimizer_value :
    dotR (optimizer ρ σ s) (ρ.mat-σ.mat) = divergenceAt ρ σ s := by
  let X := optimizer ρ σ s
  have h : ρ.mixed σ Xᴴ = (entries ρ σ s)ᴴ := by
    rw [← optimizer_frame]
    simp only [State.mixed,conjTranspose_mul,conjTranspose_conjTranspose,X,Matrix.mul_assoc]
  change (Xᴴ * (ρ.mat-σ.mat)).trace.re = _
  rw [trace_mul_comm, Matrix.sub_mul,trace_sub,
    show (ρ.mat*Xᴴ).trace = ρ.mean Xᴴ from rfl,show (σ.mat*Xᴴ).trace = σ.mean Xᴴ from rfl,
    ρ.mean_sub σ,h,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  let p := ρ.p i - σ.p j
  let d := denom (ρ.p i) (σ.p j) s
  let z := ρ.overlap σ i j
  rw [conjTranspose_apply]
  change ((p:ℂ)*z * star (((p/d:ℝ):ℂ)*z)).re = p^2/d*‖z‖^2
  rw [Complex.star_def,map_mul,Complex.conj_ofReal,show (p:ℂ)*z *
    (((p/d:ℝ):ℂ) * starRingEnd ℂ z) = (p:ℂ)*((p/d:ℝ):ℂ)*(z*starRingEnd ℂ z) by ring,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

theorem gain_le (hp : ρ.Faithful) (hq : σ.Faithful) (hs : s ∈ Set.Icc (0:ℝ) 1) (X : Op I) :
    gain ρ.mat σ.mat s X ≤ divergenceAt ρ σ s :=
  (gain_optimum ρ.psd σ.psd hs (equation ρ σ s hp hq hs) X).trans_eq (optimizer_value ρ σ s)

theorem gain_opt (hp : ρ.Faithful) (hq : σ.Faithful) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    gain ρ.mat σ.mat s (optimizer ρ σ s) = divergenceAt ρ σ s :=
  (gain_eq (equation ρ σ s hp hq hs)).trans (optimizer_value ρ σ s)

end JointAreaLaws.Plane
