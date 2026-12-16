import Gibbs.Envelope.Maximize

/-! # Scaling positive matrices and estimating a single Kraus operator -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}

omit [DecidableEq μ] in
lemma scale (p : 0 ≤ a) (h : 0 ≤ X) : 0 ≤ (a:ℂ) • X :=
  (posSemidef_smul_nonneg (Matrix.nonneg_iff_posSemidef.mp h) p).nonneg

omit [DecidableEq μ] in
lemma positive (p : 0 ≤ a) (h : X ≤ Z) : (a:ℂ) • X ≤ (a:ℂ) • Z := by
  rw [←sub_nonneg,←smul_sub]
  exact scale p (sub_nonneg.mpr h)

omit [DecidableEq μ] in
lemma increase (p : a ≤ b) (h : 0 ≤ X) : (a:ℂ) • X ≤ (b:ℂ) • X := by
  rw [←sub_nonneg,←sub_smul,← Complex.ofReal_sub]
  exact scale (sub_nonneg.mpr p) h

omit [DecidableEq μ] in
lemma mass_scale (a : ℝ) (X : Op μ) : mass ((a:ℂ) • X) = a * mass X := by
  rw [mass,mass,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

omit [DecidableEq μ] [DecidableEq κ] in
lemma square (Y : Matrix μ κ ℂ) : mass (Y*Yᴴ) = matHsNorm Y ^ 2 := by
  rw [mass,trace_mul_comm,matHsNorm_sq]
  rfl

lemma kraus (p : 0 ≤ X) (A : Op μ) : mass (A*X*Aᴴ) ≤ ‖A‖^2 * mass X := by
  obtain ⟨B,rfl⟩ := CKG.psd_factor (Matrix.nonneg_iff_posSemidef.mp p)
  rw [show Bᴴ*B = Bᴴ*(Bᴴ)ᴴ by rw [conjTranspose_conjTranspose],
    ←Matrix.mul_assoc,Matrix.mul_assoc _ _ Aᴴ,←conjTranspose_mul,square,square,←mul_pow]
  exact pow_le_pow_left₀ (matHsNorm_nonneg _) (matHsNorm_mul_le_opNorm_mul_hsNorm _ _) _

end Gibbs.Envelope
