import Gibbs.Direct.Normalize

/-! # Centering the observable removes the exact vacuum component -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}

lemma orthogonal [Nonempty μ] (D : Energy μ) (h : D.gibbs.mean A = 0) :
    trace ((D.gibbs.eval Real.sqrt)ᴴ * D.quarter A) = 0 := by
  have t : D.quarter 1 = D.root := by
    rw [Energy.quarter,mul_one,D.power_mul,show -(1/4:ℝ) + -(1/4) = -(1/2) by norm_num,
      D.power_root]
  rw [canon_root,conjTranspose_smul,Matrix.smul_mul,trace_smul,← t,D.quarter_inner,
    D.kms_one,h,mul_zero,smul_zero]

lemma disjoint_vectors {x y : Ket μ} (p : Renders x ρ) (q : Renders y σ)
    (u : trace (yᴴ*x) = 0) : wt ρ σ.mat = 0 := by
  have t : yᴴ*x = 0 := by
    rw [scalar_entry] at u
    ext i j
    cases i
    cases j
    exact u
  rw [wt,p.mean,←show y*yᴴ = σ.mat from q,Matrix.mul_assoc y,t,Matrix.mul_zero,
    Matrix.mul_zero,trace_zero,Complex.zero_re]

lemma centered [Nonempty μ] (D : Energy μ) (A : Op μ) (h : D.gibbs.mean A = 0)
    (k : matHsNorm (D.quarter A) = 1) :
    ∃ ρ : State (μ × μ), Recovery.VectorState (Parent.idOp μ) (Parent.idOp μ)
      (D.quarter A) ρ ∧ wt ρ (purification D.gibbs).mat = 0 := by
  have n : unitVec (Alignment.vec (D.quarter A)) := by
    rw [unitVec,vec_inner,inner_exact,k,one_pow,Complex.ofReal_one]
  exact ⟨_,render_vector (renders_state n),disjoint_vectors (renders_state n) (vec_density _)
    ((vec_inner _ _).trans (orthogonal D h))⟩

end Direct
end Gibbs
