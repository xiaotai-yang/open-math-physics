import Gibbs.Averaging.Damping

/-! # Existence, contractivity and adjoints of the Hamiltonian resolvent -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Averaging
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {L : Generator μ}
  {a b c x y δ ε T r : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma contract (h : H.IsHermitian) (T t : ℝ) (A : Op μ) :
    ‖flow (ham T H) t A‖ ≤ ‖A‖ := by
  simpa only [Energy.ofHermitian_mat] using (Energy.ofHermitian H h).flow_norm T t A

lemma resolvent_bound (h : H.IsHermitian) (g : B - ham T H B = A) : ‖B‖ ≤ ‖A‖ := by
  have e := estimate (ContinuousLinearMap.id ℝ _) g (norm_nonneg A) 1
    (fun t _ => by simpa only [ContinuousLinearMap.id_apply,sub_self,zero_mul,exp_zero,mul_one]
      using contract h T t A) (fun t _ => contract h T t B)
  exact e

lemma solve (h : H.IsHermitian) (T : ℝ) (A : Op μ) : ∃ B, B - ham T H B = A := by
  let F : Op μ →ₗ[ℂ] Op μ := LinearMap.id - (ham T H).toLinearMap
  have i : Function.Injective F := by
    intro B C e
    have m : B-C-ham T H (B-C) = 0 := by
      rw [map_sub,sub_sub_sub_comm]
      exact sub_eq_zero.mpr e
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((resolvent_bound h m).trans norm_zero.le))
  exact LinearMap.injective_iff_surjective.mp i A

lemma distance (h : H.IsHermitian) (g : B - ham T H B = A) (q : Y - ham T H Y = X) :
    ‖B-Y‖ ≤ ‖A-X‖ := by
  apply resolvent_bound (T := T) h
  rw [map_sub,sub_sub_sub_comm,g,q]

lemma hermitian (h : H.IsHermitian) (g : B - ham T H B = A) (p : A.IsHermitian) :
    B.IsHermitian := by
  have j : (ham T H B)ᴴ = ham T H Bᴴ := by
    rw [ham_apply,ham_apply,conjTranspose_smul,conjTranspose_sub,conjTranspose_mul,
      conjTranspose_mul,h.eq,star_mul',show star (T:ℂ) = (T:ℂ) from Complex.conj_ofReal _,
      show star Complex.I = -Complex.I from Complex.conj_I,mul_neg,neg_smul,←smul_neg,neg_sub]
  have v : Bᴴ - ham T H Bᴴ = A := by rw [←j,←conjTranspose_sub,g,p.eq]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((distance h v g).trans (by simp)))

end Gibbs.Averaging
