import Gibbs.Parent.Localization

/-! # An upper bound for a Hermitian operator only needs pure-state tests -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}

lemma eigenstate_pure (D : Energy μ) (i : μ) : Alignment.Pure (D.eigenstate i) := by
  refine ⟨Matrix.of (fun j _ => D.U j i),?_⟩
  ext j k : 1
  simp [State.mat,State.eval,Energy.eigenstate,Matrix.mul_apply,diagonal_apply,apply_ite Complex.ofReal,mul_ite,ite_mul]

lemma positive (h : A.IsHermitian) (k : ∀ ρ : State μ, Alignment.Pure ρ → 0 ≤ wt ρ A) :
    A.PosSemidef := by
  let D := Energy.ofHermitian A h
  have e : D.mat = A := Energy.ofHermitian_mat _ _
  have p (i : μ) : 0 ≤ D.E i := by
    have q := k _ (eigenstate_pure D i)
    rw [wt,←e,D.mean_eigenstate] at q
    exact q
  rw [←e,Energy.mat]
  exact PosSemidef.mul_mul_conjTranspose_same
    (PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨p i,rfl⟩)) _

def Cap (A : Op μ) (a : ℝ) := ((a:ℂ) • (1 : Op μ) - A).PosSemidef

lemma cap (h : A.IsHermitian) (k : ∀ ρ : State μ, Alignment.Pure ρ → wt ρ A ≤ a) :
    Cap A a := by
  apply positive
  · rw [Matrix.IsHermitian,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
      h.eq,show star (a:ℂ) = (a:ℂ) from Complex.conj_ofReal _]
  intro ρ p
  rw [wt,State.mean_diff,State.mean_smul,State.mean_one,mul_one,Complex.sub_re,
    Complex.ofReal_re,sub_nonneg]
  exact k ρ p

lemma cap_norm (h : A.IsHermitian) : Cap A ‖A‖ :=
  cap h fun ρ _ => (Complex.re_le_norm _).trans (ρ.mean_bound _)

lemma Cap.mean (h : Cap A a) (ρ : State μ) : wt ρ A ≤ a := by
  have p := Purity.monotone ρ h
  rw [State.mean_smul,State.mean_one,mul_one,Complex.ofReal_re] at p
  exact p

lemma Cap.corner (h : Cap A a) (q : Projection P) (ρ : State μ) :
    wt ρ (P*A*P) ≤ a * wt ρ P := by
  have k := PosSemidef.conjTranspose_mul_mul_same h P
  rw [q.herm.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,q.sq] at k
  have p := Purity.monotone ρ k
  rw [State.mean_smul,Rows.real_part] at p
  exact p

end Direct
end Gibbs
