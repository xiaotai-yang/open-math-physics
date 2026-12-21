import JointAreaLaws.Schatten
import JointAreaLaws.ProductFormula

/-! Normalized and unnormalized complex thermal powers in a spectral frame. -/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Finset Real
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def cp (ρ : State ι) (z : ℂ) := curve ρ.U ρ.U ρ.p z

theorem cp_real (ρ : State ι) (x : ℝ) (hx : 0 < x) :
    cp ρ x = ρ.eval (fun p => p^x) := by
  unfold cp curve State.eval
  congr 2
  apply congrArg diagonal
  funext i
  rcases (ρ.pos i).eq_or_lt with e|e
  · simp [powerEntry,← e,Real.zero_rpow hx.ne']
  · dsimp only
    rw [powerEntry,if_neg e.ne',Real.rpow_def_of_pos e,Complex.ofReal_exp,Complex.ofReal_mul]

@[simp] theorem cp_one (ρ : State ι) : cp ρ 1 = ρ.mat := by
  unfold cp curve
  simp only [powerEntry_one _ (ρ.pos _)]
  rfl

theorem cp_ball (ρ : State ι) {z : ℂ} (h : 0 ≤ z.re) : unitBall z.re (cp ρ z) :=
  curve_ball ρ.unit ρ.unit ρ.p ρ.pos zero_lt_one h (by simp [ρ.sum]) z (by simp)

theorem cp_full (ρ : State ι) (hρ : ρ.Faithful) : cp ρ 0 = 1 := by
  have he : (fun i => powerEntry (ρ.p i) 0) = fun _ => (1:ℂ) := by
    funext i; simp [powerEntry,(hρ i).ne']
  rw [cp,curve,he,diagonal_one,mul_one,ρ.U_mul_star]

theorem cp_mul (ρ : State ι) (z w : ℂ) : cp ρ z * cp ρ w = cp ρ (z+w) := by
  have he (i : ι) : powerEntry (ρ.p i) z * powerEntry (ρ.p i) w =
      powerEntry (ρ.p i) (z+w) := by
    unfold powerEntry
    split
    · simp
    · rw [mul_add,Complex.exp_add]
  unfold cp curve
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ ρ.Uᴴ ρ.U,
    ρ.star_mul_U,mul_one, Matrix.mul_assoc ρ.U,diagonal_mul_diagonal]
  simp only [he]

theorem cp_star (ρ : State ι) (z : ℂ) : (cp ρ z)ᴴ = cp ρ (star z) := by
  unfold cp curve
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    diagonal_conjTranspose,← Matrix.mul_assoc]
  have he : star (fun i => powerEntry (ρ.p i) z) = fun i => powerEntry (ρ.p i) (star z) := by
    funext i
    by_cases h : ρ.p i = 0 <;> simp [powerEntry,h,← Complex.exp_conj]
  rw [he]

theorem cp_unitary (ρ : State ι) (hρ : ρ.Faithful) (t : ℝ) :
    cp ρ (t * Complex.I) ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose,cp_star,cp_mul]
  simpa [Complex.star_def] using cp_full ρ hρ

def heat (E : Energy ι) (z : ℂ) := NormedSpace.exp ((-z) • E.mat)

theorem heat_spectral (E : Energy ι) (z : ℂ) :
    heat E z = E.U * diagonal (fun i => Complex.exp (-z * E.E i)) * E.Uᴴ := by
  let u : (Op ι)ˣ := ⟨E.U,E.Uᴴ,E.U_mul_star,E.star_mul_U⟩
  rw [heat, Energy.mat, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  change NormedSpace.exp ((↑u : Op ι) * diagonal ((-z) • fun i => (E.E i : ℂ)) * (↑u⁻¹ : Op ι)) = _
  rw [Matrix.exp_units_conj,Matrix.exp_diagonal]
  congr 3
  funext i
  simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

@[simp] theorem heat_zero (E : Energy ι) : heat E 0 = 1 := by simp [heat]

theorem heat_entire (E : Energy ι) : Entire (heat E) := by
  have he : Entire (fun z : ℂ => diagonal (fun i => Complex.exp (-z * E.E i))) := by
    intro i j
    by_cases h : i = j
    · simp only [h,diagonal_apply_eq]; fun_prop
    · simp only [diagonal_apply, if_neg h]; exact differentiable_const _
  have h := ((Entire.const E.U).mul he).mul (Entire.const E.Uᴴ)
  simpa only [show heat E = _ from funext (heat_spectral E)] using h

theorem heat_derivative (E : Energy ι) (z : ℂ) :
    HasDerivAt (fun t : ℝ => heat E (t*z)) ((-z) • E.mat) 0 := by
  have h := hasDerivAt_exp_smul_const ((-z) • E.mat) (0 : ℝ)
  simpa [heat,← Complex.coe_smul,smul_smul] using h

variable [Nonempty ι]

theorem heat_normalize (E : Energy ι) (z : ℂ) :
    heat E z = Complex.exp (log E.Z * z) • cp E.gibbs z := by
  rw [heat_spectral,cp,curve,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
  change E.U * _ * E.Uᴴ = E.U * _ * E.Uᴴ
  congr 2
  apply congrArg diagonal
  funext i
  rw [Pi.smul_apply, smul_eq_mul, powerEntry,if_neg (E.faithful i).ne',
    E.log_gibbs,← Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_neg]
  congr 1
  ring

theorem cp_from_heat (E : Energy ι) (z : ℂ) :
    cp E.gibbs z = Complex.exp (-(log E.Z * z)) • heat E z := by
  rw [heat_normalize, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

theorem heat_bound (E : Energy ι) {z : ℂ} (hz : 0 ≤ z.re) :
    sx z.re (heat E z) ≤ exp (log E.Z * z.re) := by
  rw [heat_normalize,sx_smul hz,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_of_le_one_right (exp_pos _).le ((unitBall_iff _ _).mp (cp_ball _ hz))

theorem heat_product [Nonempty κ] (E : Energy ι) (F : Energy κ) (z : ℂ) :
    heat (E.pair F) z = matKron (heat E z) (heat F z) := by
  rw [heat_spectral,heat_spectral,heat_spectral, ← matKron_mul, ← matKron_mul,
    ← matKron_conjTranspose, matKron_diagonal]
  unfold Energy.pair
  simp only [Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

end JointAreaLaws
