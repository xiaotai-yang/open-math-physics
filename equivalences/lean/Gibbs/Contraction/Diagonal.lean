import Gibbs.Contraction.Positive

/-! # Spectral calculus for bounded estimators -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable (D : Energy κ) (u v : κ → ℝ)

def diagTest := D.fromBasis (diagonal (fun i => (u i:ℂ)))

@[simp] lemma basis_test :
    D.toBasis (diagTest D u) = diagonal (fun i => (u i:ℂ)) := D.to_from _

lemma diag_herm : (diagTest D u).IsHermitian := by
  apply D.toBasis_injective
  rw [Energy.toBasis_star,basis_test,diagonal_conjTranspose]
  simp

lemma diag_psd (p : ∀ i, 0 ≤ u i) : (diagTest D u).PosSemidef :=
  (PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨p i,rfl⟩ :
    ∀ i, 0 ≤ (u i:ℂ))).mul_mul_conjTranspose_same _

lemma diag_bound (p : ∀ i, |u i| ≤ 1) : ‖diagTest D u‖ ≤ 1 := by
  rw [← D.toBasis_norm,basis_test,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  simpa only [Complex.norm_real,Real.norm_eq_abs] using p

lemma diag_comm : Commute (diagTest D u) D.mat := by
  apply D.toBasis_injective
  simp only [Energy.toBasis_mul,basis_test,Energy.toBasis_mat,diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

lemma projection (i : κ) :
    ∃ A : Op κ, A.PosSemidef ∧ A ≠ 0 ∧
      D.mat*A = (D.E i:ℂ) • A ∧ A*D.mat = (D.E i:ℂ) • A := by
  let w := fun l => if i=l then (1:ℝ) else 0
  have r : diagTest D w * D.mat = (D.E i:ℂ) • diagTest D w := by
    apply D.toBasis_injective
    simp only [Energy.toBasis_mul,basis_test,Energy.toBasis_mat,diagonal_mul_diagonal,
      Energy.toBasis_smul]
    ext x y : 1
    by_cases h : x = y
    · subst y
      by_cases a : i = x <;> simp [w,a]
    · simp [h]
  refine ⟨_,diag_psd D w (by intro l;unfold w; split <;> norm_num),?_,
    (diag_comm D w).symm.eq.trans r,r⟩
  intro a
  have t := congrArg (fun B => D.toBasis B i i) a
  simp [w] at t

variable {ρ : State μ} {Z : Op μ} {e : Op κ →⋆ₐ[ℂ] Op μ}
  {F : Op κ}

lemma Equation.bound (d : Equation ρ Z e F) (p : Signal e Z) (s : ρ.Faithful)
    (b : F.IsHermitian) : ‖F‖ ≤ 1 := by
  let H := Energy.ofHermitian F b
  have a : H.mat = F := Energy.ofHermitian_mat _ _
  rw [← a,← H.toBasis_norm, Energy.toBasis_mat, l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  obtain ⟨A,m,n,l,r⟩ := projection H i
  rw [a] at l r
  exact d.scalar p s m n l r

end Contraction
end Gibbs
