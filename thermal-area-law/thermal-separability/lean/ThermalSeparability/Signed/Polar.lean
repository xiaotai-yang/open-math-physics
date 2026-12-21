import ThermalSeparability.Signed.Normalize

/-! A rectangular polar factor, including at zero eigenvalues. This
lets the physical purifying system differ from the Choi reference in
dimension. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {X B C : Type} [Fintype X] [Fintype B] [Fintype C] [DecidableEq X]
  [DecidableEq B] [DecidableEq C]

theorem root_inv_cancel {p : ℝ} (hp : 0 ≤ p) : (√p)⁻¹ * p = √p := by
  rcases hp.eq_or_lt with e|e
  · simp [←e]
  have h := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr e).ne' (√p)
  rwa [mul_self_sqrt hp] at h

theorem spectral_eq {X : Op B} (h : X.IsHermitian) {f g : ℝ → ℝ}
    (e : ∀ i, f (h.eigenvalues i) = g (h.eigenvalues i)) :
    hermFn h f = hermFn h g := by
  unfold hermFn
  simp only [e]

theorem polar_factor (V : Matrix X B ℂ) (σ : State B) (h : Vᴴ * V = σ.mat) :
    ∃ U : Matrix X B ℂ, U * Uᴴ ≤ 1 ∧ Uᴴ * V = σ.eval sqrt := by
  let P := hermFn σ.psd.1 (fun t => (√t)⁻¹)
  have hp : Pᴴ = P := (hermFn_isHermitian _ _).eq
  have eq : (V * P)ᴴ * V = σ.eval sqrt := by
    rw [conjTranspose_mul,hp,Matrix.mul_assoc,h,spectral_eval]
    conv_lhs => rhs; rw [← hermFn_eq_spectral σ.psd.1]
    unfold P
    rw [hermFn_mul]
    exact spectral_eq _ fun i => root_inv_cancel (σ.psd.eigenvalues_nonneg i)
  refine ⟨V*P,unit_diagonal ?_,eq⟩
  rw [←Matrix.mul_assoc,eq,spectral_eval]
  unfold P
  rw [hermFn_mul,Matrix.le_iff,← hermFn_one σ.psd.1,hermFn,hermFn,← Matrix.sub_mul,
    ←Matrix.mul_sub,diagonal_sub]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro i
  have he : √(σ.psd.1.eigenvalues i) * (√(σ.psd.1.eigenvalues i))⁻¹ ≤ 1 := by
    by_cases h : √(σ.psd.1.eigenvalues i) = 0
    · simp [h]
    rw [mul_inv_cancel₀ h]
  exact Complex.nonneg_iff.mpr ⟨by simpa only [Complex.sub_re,Complex.ofReal_re] using sub_nonneg.mpr he, by simp⟩

omit [DecidableEq B] in
theorem tensor_contract {U : Matrix X B ℂ} (h : U * Uᴴ ≤ 1) :
    (U ⊗ₖ (1 : Op C)) * (U ⊗ₖ (1 : Op C))ᴴ ≤ 1 := by
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul, one_mul]
  have ht := (Matrix.le_iff.mp h).kronecker (PosSemidef.one (n := C) (R := ℂ))
  rw [Matrix.le_iff]
  convert ht using 1
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  by_cases h : a = b <;> simp [kroneckerMap_apply,one_apply,h]

theorem compress_comparison {η : Op (X × C)} (hη : η.IsHermitian)
    {ε : ℝ} (h : Comparison η ε) {U : Matrix X B ℂ} (hu : U * Uᴴ ≤ 1) :
    Comparison (onReference U η) ε := by
  obtain ⟨D,hd,he,h₁,h₂⟩ := h
  refine ⟨onReference U D,?_,?_,?_,?_⟩
  · rw [IsHermitian,onReference,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hd.eq,Matrix.mul_assoc]
  · have ht := compress_contraction (tensor_contract (C := C) hu) (hη.sub hd)
    rw [Matrix.mul_sub,Matrix.sub_mul] at ht
    exact ht.trans he
  · exact (compress_contraction (tensor_contract hu) hd).trans h₁
  · rw [ref_pt]
    exact (compress_contraction (tensor_contract hu) (ptRight_herm hd)).trans h₂

theorem pull_purification (V : Matrix X B ℂ) (σ : State B) (hv : Vᴴ*V = σ.mat)
    {J : Op (B × C)} (hj : J.IsHermitian) {ε : ℝ}
    (h : Comparison (onReference Vᴴ J) ε) :
    Comparison (weighted σ J) ε := by
  obtain ⟨U,hu,hU⟩ := polar_factor V σ hv
  have hh : (onReference Vᴴ J).IsHermitian := by
    rw [IsHermitian,onReference,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hj.eq,Matrix.mul_assoc]
  have he := compress_comparison hh h hu
  have e : Vᴴ * U = σ.eval sqrt := by
    have k := congrArg Matrix.conjTranspose hU
    rwa [conjTranspose_mul,conjTranspose_conjTranspose,root_star] at k
  rwa [ref_comp,e] at he

end ThermalSeparability
