import Gibbs.Twins.Read

/-! # Contractive normalizations on both sides, including zero modes -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Twins
open CkgGap Ordered Alignment Double Loewner Shift
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

def invroot (L : Energy μ) := Matrix.diagonal fun i => ((√(L.E i))⁻¹:ℂ)

lemma nonneg (p : L.mat.PosSemidef) (i : μ) : 0 ≤ L.E i := by
  have k := diag_re p L i
  rwa [Energy.toBasis_mat,diagonal_apply_eq,Complex.ofReal_re] at k

lemma clipped (p : L.mat.PosSemidef) :
    ‖invroot L * L.toBasis L.mat * (invroot L)ᴴ‖ ≤ 1 := by
  rw [Energy.toBasis_mat,invroot,diagonal_conjTranspose,diagonal_mul_diagonal,
    diagonal_mul_diagonal,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h := nonneg p i
  simp only [Pi.star_apply,star_inv₀,Complex.star_def,Complex.conj_ofReal]
  rcases h.eq_or_lt with e|e
  · simp [←e]
  have k : (√(L.E i):ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr e).ne'
  have r : (L.E i:ℂ) = (√(L.E i):ℂ)^2 := by rw [←Complex.ofReal_pow,sq_sqrt h]
  rw [r]
  convert (norm_one (α := ℂ)).le using 2
  field_simp

lemma normal (e : L.mat = Y*Yᴴ) :
    ‖invroot L * L.Uᴴ * Y‖ ≤ 1 := by
  have p : L.mat.PosSemidef := by rw [e];exact posSemidef_self_mul_conjTranspose _
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,←Shift.squared]
  apply le_trans _ (clipped p)
  apply le_of_eq
  simp only [Energy.toBasis,e,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

lemma other (e : R.mat = Yᴴ*Y) :
    ‖Y * R.U * invroot R‖ ≤ 1 := by
  have w : R.mat = Yᴴ * (Yᴴ)ᴴ := by rw [conjTranspose_conjTranspose];exact e
  have h := normal w
  rw [←l2_opNorm_conjTranspose,conjTranspose_mul,conjTranspose_mul,←Matrix.mul_assoc]
  have g : (invroot R)ᴴ = invroot R := by
    rw [invroot,diagonal_conjTranspose]
    congr 1;funext i;simp
  rw [g];exact h

end Gibbs.Twins
