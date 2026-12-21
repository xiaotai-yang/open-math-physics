import ThermalSeparability.Separable.Distance

/-! The marginal filter is constructed with a positive definite
dominator. Adding ε/d times the identity costs ε and removes any
support conventions. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

theorem abs_hermitian {X : Op A} (h : X.IsHermitian) :
    matAbs X = hermFn h abs := by
  apply posSemidef_sqrt_unique (hermFn_posSemidef h fun _ => abs_nonneg _) (matAbs_posSemidef _)
  rw [matAbs_sq,h.eq,hermFn_mul]
  have he : (fun x : ℝ => |x| * |x|) = (fun x : ℝ => id x * id x) := by
    funext x
    simp only [id,←sq,sq_abs]
  rw [he,←hermFn_mul,hermFn_eq_spectral]

theorem abs_dominates {X : Op A} (h : X.IsHermitian) :
    X ≤ matAbs X ∧ -X ≤ matAbs X := by
  have hl (f g : ℝ → ℝ) (hfg : ∀ x, f x ≤ g x) :
      hermFn h f ≤ hermFn h g := by
    rw [Matrix.le_iff,hermFn,hermFn,← Matrix.sub_mul,←Matrix.mul_sub,diagonal_sub]
    apply PosSemidef.mul_mul_conjTranspose_same
    exact PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr
      ⟨by simpa using hfg (h.eigenvalues i),by simp⟩
  have hn : hermFn h (fun x => -x) = -X := by
    conv_rhs => rw [← hermFn_eq_spectral h]
    simp only [hermFn,Complex.ofReal_neg,id,←diagonal_neg,Matrix.mul_neg,Matrix.neg_mul]
  rw [abs_hermitian h]
  exact ⟨(hermFn_eq_spectral h).symm.trans_le (hl id abs le_abs_self),
    hn.symm.trans_le (hl (fun x => -x) abs neg_le_abs)⟩

theorem pad (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] {δ : ℝ} (hd : 0 < δ) :
    ∃ P : Op A, P.PosDef ∧ P.trace.re = δ := by
  have hp : (0:ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨_,posDef_smul_real (PosDef.one (n := A) (R := ℂ)) (div_pos hd hp),?_⟩
  rw [trace_smul,trace_one,smul_eq_mul,Complex.re_ofReal_mul,Complex.natCast_re,div_mul_cancel₀ _ hp.ne']

theorem upper_state (ρ σ : State A) {δ : ℝ} (hd : 0 < δ)
    (h : trNorm (ρ.mat-σ.mat) ≤ δ) :
    ∃ W : Op A, W.PosDef ∧ ρ.mat ≤ W ∧ σ.mat ≤ W ∧ (W - σ.mat).trace.re ≤ 2*δ := by
  letI := nonempty_state ρ
  obtain ⟨P,hP,ht⟩ := pad A hd
  let E := matAbs (ρ.mat - σ.mat)
  have he := matAbs_posSemidef (ρ.mat-σ.mat)
  have hp := hP.add_posSemidef he
  refine ⟨P + E + σ.mat, hp.add_posSemidef σ.psd, ?_,?_,?_⟩
  · rw [← sub_le_iff_le_add]
    exact (abs_dominates (ρ.psd.1.sub σ.psd.1)).1.trans (le_add_of_nonneg_left hP.posSemidef.nonneg)
  · exact le_add_of_nonneg_left hp.posSemidef.nonneg
  · rw [add_sub_cancel_right,trace_add,Complex.add_re,ht]
    have h' : E.trace.re = trNorm (ρ.mat-σ.mat) := by
      unfold E
      rw [←trNorm_eq_trace_matAbs,Complex.ofReal_re]
    linarith

omit [DecidableEq A] in
theorem sandwich_left {X Y : Op A} (h : X ≤ Y) (T : Op A) :
    T*X*Tᴴ ≤ T*Y*Tᴴ := by
  simpa only [conjTranspose_conjTranspose] using sandwich_mono h Tᴴ

/-- A contraction implementing σ on the dominator. This version
also applies to the unnormalized Choi matrices below. -/
theorem filter_of_upper {X W : Op A} (hx : X.PosSemidef) (hw : W.PosDef) (h : X ≤ W) :
    ∃ T : Op A, Tᴴ*T ≤ 1 ∧ T*W*Tᴴ = X ∧
      ((T-1)*W*(T-1)ᴴ).trace.re ≤ (W-X).trace.re := by
  let S := hermFn hw.1 sqrt
  let U := hermFn hx.1 sqrt
  let P := hermFn (pd_root hw).1 (fun x => x⁻¹)
  have hs : S*S = W := hermFn_sqrt_sq hw.posSemidef
  have hu : U*U = X := hermFn_sqrt_sq hx
  have hi : P*S = 1 := mul_hermFn_inv (pd_root hw)
  have hS : Sᴴ = S := (hermFn_isHermitian _ _).eq
  have hU : Uᴴ = U := (hermFn_isHermitian _ _).eq
  have hP : Pᴴ = P := (hermFn_isHermitian _ _).eq
  let T := U*P
  have he : T*S = U := by rw [show T = U*P from rfl,Matrix.mul_assoc,hi,mul_one]
  have heq (V : Op A) : V*W*Vᴴ = gram (V*S) := by
    rw [gram,conjTranspose_mul,hS,← hs]
    simp only [Matrix.mul_assoc]
  refine ⟨T,?_,?_,?_⟩
  · unfold T
    rw [conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hU,hu]
    apply (sandwich_mono h P).trans_eq
    rw [hP,← hs,←Matrix.mul_assoc,hi,one_mul]
    have hh := congrArg Matrix.conjTranspose hi
    rwa [conjTranspose_mul,hP,hS,conjTranspose_one] at hh
  · rw [heq,he,gram,hU,hu]
  · rw [heq,Matrix.sub_mul,he,one_mul,gram_trace,matHsNorm_sq]
    have h1 := powers_stormer hw.posSemidef hx
    rw [trNorm_of_posSemidef (Matrix.le_iff.mp h)] at h1
    rw [show U-S = -(S-U) by abel]
    simp only [matHsNormSq_eq_sum,Matrix.neg_apply,norm_neg] at h1 ⊢
    exact h1

theorem gentle_filter (ρ σ : State A) {δ : ℝ} (hd : 0 < δ)
    (h : trNorm (ρ.mat-σ.mat) ≤ δ) :
    ∃ T : Op A, Tᴴ*T ≤ 1 ∧ T*ρ.mat*Tᴴ ≤ σ.mat ∧
      (((T-1)*ρ.mat*(T-1)ᴴ).trace).re ≤ 2*δ := by
  obtain ⟨W,hw,ha,hb,he⟩ := upper_state ρ σ hd h
  obtain ⟨T,ht,heq,hdist⟩ := filter_of_upper σ.psd hw hb
  exact ⟨T,ht,(sandwich_left ha T).trans_eq heq,
    (trace_mono_re (sandwich_left ha _)).trans (hdist.trans he)⟩

end ThermalSeparability
