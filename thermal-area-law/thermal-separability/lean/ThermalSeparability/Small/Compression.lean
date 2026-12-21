import ThermalSeparability.Small.Test

/-! Factor a purification of a substate through the canonical
purification. This is a finite rectangular form of Douglas' lemma.
All inverses are zero on the kernel. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X]
  [DecidableEq Y] [DecidableEq E] {ε δ : ℝ}

theorem root_projection (σ : State Y) :
    ∃ P : Op Y, P.IsHermitian ∧ σ.eval sqrt * P * σ.eval sqrt = σ.eval sqrt ∧
      Pᴴ * σ.mat * P ≤ 1 := by
  let P := hermFn σ.psd.1 (fun t => (√t)⁻¹)
  have hp : P.IsHermitian := hermFn_isHermitian _ _
  have e : σ.eval sqrt * P * σ.eval sqrt = σ.eval sqrt := by
    rw [spectral_eval]
    unfold P
    rw [hermFn_mul,hermFn_mul]
    refine spectral_eq _ fun i => ?_
    by_cases z : √(σ.psd.1.eigenvalues i) = 0
    · simp [z]
    rw [mul_inv_cancel₀ z,one_mul]
  refine ⟨P,hp,e,?_⟩
  have k : Pᴴ * σ.mat * P = σ.eval sqrt * P := by
    rw [hp.eq,←root_sq,spectral_eval]
    unfold P
    rw [hermFn_mul,hermFn_mul,hermFn_mul,hermFn_mul]
    refine spectral_eq _ fun i => ?_
    by_cases z : √(σ.psd.1.eigenvalues i) = 0
    · simp [z]
    field_simp
  rw [k,spectral_eval]
  unfold P
  rw [hermFn_mul,Matrix.le_iff,←hermFn_one σ.psd.1,spectral_sub]
  apply hermFn_posSemidef
  intro i
  by_cases z : √(σ.psd.1.eigenvalues i) = 0
  · simp [z]
  rw [mul_inv_cancel₀ z,sub_self]

theorem rectangular (σ : State Y) {V : Matrix X Y ℂ} {T : Matrix B Y ℂ}
    (h : Vᴴ * V = σ.mat) (ht : Tᴴ * T ≤ σ.mat) :
    ∃ D : Matrix B X ℂ, ‖D‖ ≤ 1 ∧ D*V = T := by
  obtain ⟨U,hu,hU⟩ := polar_factor V σ h
  obtain ⟨P,_,hp,hk⟩ := root_projection σ
  have hc : (T*P)ᴴ*(T*P) ≤ 1 := by
    rw [conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc Pᴴ Tᴴ T]
    exact (sandwich_mono ht P).trans hk
  let N := P * σ.eval sqrt - 1
  have he : σ.eval sqrt * N = 0 := by
    rw [show N = _ from rfl,Matrix.mul_sub,←Matrix.mul_assoc,hp,mul_one,sub_self]
  have hg : T*N = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero]
    apply le_antisymm _ (posSemidef_conjTranspose_mul_self _).nonneg
    rw [conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc Nᴴ Tᴴ T]
    apply (sandwich_mono ht N).trans_eq
    rw [←root_sq,Matrix.mul_assoc,Matrix.mul_assoc,he,Matrix.mul_zero,Matrix.mul_zero]
  refine ⟨T*P*Uᴴ,(l2_opNorm_mul _ _).trans
    (mul_le_one₀ (rect_norm (unit_diagonal hc)) (norm_nonneg _)
      (by rw [l2_opNorm_conjTranspose];exact rect_norm hu)),?_⟩
  rw [Matrix.mul_assoc,hU]
  unfold N at hg
  rwa [Matrix.mul_sub,←Matrix.mul_assoc,Matrix.mul_one,sub_eq_zero] at hg

def unfurl (T : Matrix (A × E) Y ℂ) : Matrix (A × Y) E ℂ :=
  Matrix.of fun i k => T (i.1,k) i.2

omit [Fintype Y] [DecidableEq A] [DecidableEq E] [DecidableEq Y] in
theorem unfurl_marginal (T : Matrix (A × E) Y ℂ) :
    Tᴴ*T = (matPtrace1 (gram (unfurl T)))ᵀ := by
  ext i j : 1
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,transpose_apply,
    matPtrace1,gram,unfurl,of_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem compress (σ : State Y) {V : Matrix X Y ℂ} (h : Vᴴ*V = σ.matᵀ)
    {Z : Op (A × Y)} (hz : Z.PosSemidef) (hl : matPtrace1 Z ≤ σ.mat) :
    ∃ D : Matrix (A × (A × Y)) X ℂ, ‖D‖ ≤ 1 ∧ gram (unfurl (D*V)) = Z := by
  obtain ⟨L,hL⟩ := psd_gram hz
  let T : Matrix (A × (A × Y)) Y ℂ := Matrix.of fun i j => Lᴴ (i.1,j) i.2
  have t : gram (unfurl T) = Z := by
    change Lᴴ * Lᴴᴴ = Z
    rwa [conjTranspose_conjTranspose]
  let τ := State.ofMatrix _ σ.psd.transpose (by rw [trace_transpose,State.trace_mat])
  have g : τ.mat = σ.matᵀ := State.ofMatrix_mat _ _ _
  have u : Tᴴ*T ≤ τ.mat := by
    rw [g,unfurl_marginal,t,Matrix.le_iff,←transpose_sub]
    exact (Matrix.le_iff.mp hl).transpose
  obtain ⟨D,hD,e⟩ := rectangular τ (h.trans g.symm) u
  exact ⟨D,hD,by rwa [e]⟩

end ThermalSeparability.Small
