import Gibbs.Recovery.Faithful

/-! # States onAlgebra inclusions and Hermitian test duality -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

namespace State

theorem onAlgebra_exists (ρ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) :
    ∃ σ : State κ, ∀ A, σ.mean A = ρ.mean (f A) := by
  apply state_of_positive (ρ.meanMap.comp (embedding f))
  · change ρ.mean (f 1) = 1
    rw [map_one,State.mean_one]
  · intro A p
    obtain ⟨R,rfl⟩ := CKG.psd_factor p
    change 0 ≤ ρ.mean (f (Rᴴ * R))
    rw [map_mul,embed_star]
    exact ρ.mean_nonneg (posSemidef_conjTranspose_mul_self _)

def onAlgebra (ρ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) : State κ := (ρ.onAlgebra_exists f).choose

lemma onAlgebra_mean (ρ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (A) :
    (ρ.onAlgebra f).mean A = ρ.mean (f A) := (ρ.onAlgebra_exists f).choose_spec A

lemma onAlgebra_faithful {ρ : State μ} (d : ρ.Faithful) (f : Op κ →⋆ₐ[ℂ] Op μ) :
    (ρ.onAlgebra f).Faithful :=
  Recovery.reduction_faithful d (fun Y => (ρ.onAlgebra_mean f Y).symm)

end State

namespace Recovery

lemma trace_tests [Nonempty μ] {A : Op μ} (a : A.IsHermitian) {δ : ℝ}
    (h : ∀ V : Op μ, V.IsHermitian → ‖V‖ ≤ 1 → ‖trace (A*V)‖ ≤ δ) :
    CkgGap.trNorm A ≤ δ := by
  apply CkgGap.trNorm_le_of_forall_unitary
  intro U u
  rw [trace_mul_comm]
  obtain ⟨c,k,q⟩ := align (trace (A*U))
  let W := star c • U
  have w : ‖W‖ = 1 := by
    have n : ‖c‖ = 1 := by
      have e := congrArg norm k
      rw [norm_mul,norm_star,norm_one] at e
      nlinarith [norm_nonneg c]
    rw [show W = star c • U from rfl, norm_smul, norm_star,n,one_mul]
    exact CkgGap.opNorm_unitary u
  have r : trace (A * W) = (‖trace (A*U)‖:ℂ) := by
    rw [show W = star c • U from rfl, Matrix.mul_smul,trace_smul, smul_eq_mul,q]
  have t : trace (A * Wᴴ) = (‖trace (A*U)‖:ℂ) := by
    have v := congrArg star r
    rw [← trace_conjTranspose,conjTranspose_mul,a.eq,trace_mul_comm,Complex.star_def,
      Complex.conj_ofReal] at v
    exact v
  have m := h ((2:ℂ)⁻¹ • (W+Wᴴ))
    (by simp [Matrix.IsHermitian, add_comm]) (by
      rw [norm_smul,norm_inv,Complex.norm_ofNat]
      have n : ‖Wᴴ‖ = 1 := (norm_star W).trans w
      linarith [norm_add_le W Wᴴ])
  rw [Matrix.mul_smul,Matrix.mul_add,trace_smul,trace_add,smul_eq_mul,r,t,← two_mul,
    inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0),Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at m
  exact m

lemma distance_tests {ρ σ : State μ} {δ : ℝ}
    (h : ∀ V : Op μ, V.IsHermitian → ‖V‖ ≤ 1 → ‖ρ.mean V - σ.mean V‖ ≤ δ) :
    CkgGap.trNorm (ρ.mat-σ.mat) ≤ δ := by
  letI := ρ.has_index
  apply trace_tests (ρ.psd.isHermitian.sub σ.psd.isHermitian)
  intro V v k
  rw [Matrix.sub_mul,trace_sub]
  exact h V v k

end Recovery
end Gibbs
