import Gibbs.Direct.Reference

/-! # The normalized quarter-power representative of an eigenoperator -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}

omit [DecidableEq μ] in
lemma inner_exact (X : Op μ) :
    trace (Xᴴ * X) = ((matHsNorm X ^ 2 : ℝ):ℂ) := by
  rw [matHsNorm_sq]
  exact Complex.ext rfl (Rows.trace_real X)

lemma norm_pos (D : Energy μ) (h : A ≠ 0) : 0 < matHsNorm (D.quarter A) := by
  apply lt_of_le_of_ne (matHsNorm_nonneg _)
  intro p
  have q := inner_exact (D.quarter A)
  rw [←p,zero_pow (by decide : 2 ≠ 0),Complex.ofReal_zero,
    trace_conjTranspose_mul_self_eq_zero_iff] at q
  apply h
  rw [←D.quarter_inverse A,q,mul_zero,zero_mul]

lemma normalize [Nonempty μ] (D : Energy μ) (L : Generator μ) (A : Op μ) (z : ℂ)
    (h : A ≠ 0) (m : D.gibbs.mean A = 0) (e : L A = -z • A) :
    ∃ B : Op μ, D.gibbs.mean B = 0 ∧ L B = -z • B ∧ matHsNorm (D.quarter B) = 1 := by
  have p := norm_pos D h
  let a := (matHsNorm (D.quarter A))⁻¹
  refine ⟨(a:ℂ) • A,by rw [State.mean_smul,m,mul_zero],?_,?_⟩
  · rw [map_smul,e,smul_comm]
  · have t : D.quarter ((a:ℂ) • A) = (a:ℂ) • D.quarter A := by
      rw [Energy.quarter,Energy.quarter,Matrix.mul_smul,Matrix.smul_mul]
    rw [t,Ordered.hs_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      inv_mul_cancel₀ p.ne']

end Direct
end Gibbs
