import Gibbs.Direct.Normalize

/-! # Rescaling a nonzero amplitude into a unit vector -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Expense
open Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}


omit [DecidableEq μ] in
lemma positive (h : A ≠ 0) : 0 < matHsNorm A := by
  apply lt_of_le_of_ne (matHsNorm_nonneg _)
  intro e
  have k := inner_exact A
  rw [←e,zero_pow (by decide : 2 ≠ 0),Complex.ofReal_zero] at k
  exact h (trace_conjTranspose_mul_self_eq_zero_iff.mp k)

omit [DecidableEq μ] in
lemma rescaled (h : A ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ unitVec (Alignment.vec ((a:ℂ) • A)) := by
  have q := positive h
  refine ⟨_,inv_pos.mpr q,?_⟩
  rw [unitVec,vec_inner,inner_exact,Ordered.hs_smul,Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.mpr q).le,inv_mul_cancel₀ q.ne',one_pow,Complex.ofReal_one]

end Gibbs.Expense
