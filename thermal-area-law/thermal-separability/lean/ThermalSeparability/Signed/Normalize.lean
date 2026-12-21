import ThermalSeparability.Signed.Congruence

/-! The normalized comparison applies simultaneously to every
extension of the given memory marginal. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [DecidableEq B] in
theorem transpose_gram (V : Op B) (X : Op B) :
    (Vᵀ * Xᵀ * Vᵀᴴ) = (Vᴴ * X * V)ᵀ := by
  rw [transpose_mul,transpose_mul,←Matrix.mul_assoc]
  rfl

theorem transpose_contraction {V : Op B} (h : Vᴴ * V ≤ 1) : Vᵀ * Vᵀᴴ ≤ 1 := by
  have hh := (Matrix.le_iff.mp h).transpose
  rw [transpose_sub,transpose_one,transpose_mul,← Matrix.le_iff] at hh
  exact hh

theorem input_marginal (P : Op B) {Z : State (A × B)} {S : Op B} (hZ : (right Z).mat = Sᵀ) :
    matPtrace1 (onInput P Z.mat) = (Pᴴ * S * P)ᵀ := by
  rw [onInput,input_trace,←right_mat,hZ,transpose_gram]

theorem flip_hit (T : Op B) (Z : State (A × B)) :
    (onInput T Z.mat).submatrix (Equiv.prodComm B A) (Equiv.prodComm B A) =
      Repair.hit Tᵀ (flipState Z).mat := by
  let e := Equiv.prodComm B A
  have he : (sndOp A B Tᵀ).submatrix e e = fstOp B A Tᵀ := by
    simp [sndOp,onFactor_apply,e,submatrix_submatrix];rfl
  rw [onInput,Repair.hit,flipState,State.relabel_mat,← submatrix_mul_equiv _ _ _ e,
    ← submatrix_mul_equiv _ _ _ e, ← conjTranspose_submatrix,he]

theorem input_gentle (Z : State (A × B)) {S P : Op B}
    (hZ : (right Z).mat = Sᵀ) (hc : P * Pᴴ ≤ 1)
    {δ : ℝ} (he : ((P-1)ᴴ*S*(P-1)).trace.re ≤ δ) :
    trNorm (Z.mat - onInput P Z.mat) ≤ 2 * √δ := by
  have h : (Pᵀ)ᴴ * Pᵀ ≤ 1 := by
    have h' := (Matrix.le_iff.mp hc).transpose
    rw [transpose_sub,transpose_one,transpose_mul,← Matrix.le_iff] at h'
    exact h'
  have h' := Repair.hit_bound (flipState Z) h (δ := δ) (by
    rw [flip_left,hZ,← show (P-1)ᵀ = Pᵀ - 1 by rw [transpose_sub,transpose_one],
      transpose_gram,trace_transpose]
    exact he)
  rw [tr_reverse, ← sx_one, ← sx_relabel 1 _ (Equiv.prodComm B A)]
  simp only [submatrix_sub,Pi.sub_apply,sx_one,flip_hit]
  rw [flipState,State.relabel_mat] at h' ⊢
  exact h'

theorem weight_factor {S : State B} {W : Op B} (hw : W.PosDef) (hs : S.mat ≤ W) :
    ∃ P : Op B, P.IsHermitian ∧ Pᴴ*W*P = 1 ∧
      let V := P * S.eval sqrt
      V * Vᴴ ≤ 1 ∧ ((V-1)ᴴ*S.mat*(V-1)).trace.re ≤ (W-S.mat).trace.re := by
  let R := hermFn hw.1 Real.sqrt
  let P := hermFn (pd_root hw).1 (fun x => x⁻¹)
  have hi : P * R = 1 := mul_hermFn_inv (pd_root hw)
  have hi' : R * P = 1 := hermFn_inv_mul (pd_root hw)
  have hP : P.IsHermitian := hermFn_isHermitian _ _
  have hR : R.IsHermitian := hermFn_isHermitian _ _
  have he : R * R = W := hermFn_sqrt_sq hw.posSemidef
  have ht : Pᴴ * W * P = 1 := by
    rw [hP.eq, ←he, ←Matrix.mul_assoc, hi,one_mul,hi']
  refine ⟨P,hP,ht,?_⟩
  intro V
  constructor
  · have hg := (sandwich_mono hs P).trans_eq ht
    unfold V
    rw [conjTranspose_mul,root_star,hP.eq,←Matrix.mul_assoc,Matrix.mul_assoc P _ _,root_sq]
    rwa [hP.eq] at hg
  · apply (trace_mono_re (sandwich_mono hs (V-1))).trans
    have h : (V-1)ᴴ * W * (V-1) = gram (S.eval sqrt - R) := by
      have ha : R*(V-1) = S.eval sqrt - R := by
        unfold V
        rw [Matrix.mul_sub,← Matrix.mul_assoc,hi',one_mul,mul_one]
      have hb : (V-1)ᴴ*R = S.eval sqrt - R := by
        have h := congrArg Matrix.conjTranspose ha
        rwa [conjTranspose_mul,conjTranspose_sub (S.eval sqrt) R,root_star,hR.eq] at h
      rw [← he,←Matrix.mul_assoc,hb,Matrix.mul_assoc,ha,gram,
        conjTranspose_sub,root_star,hR.eq]
    rw [h,gram_trace,matHsNorm_sq,spectral_eval]
    have hst := powers_stormer S.psd hw.posSemidef
    rwa [tr_reverse,trNorm_of_posSemidef (Matrix.le_iff.mp hs)] at hst

def weighted (S : State B) (J : Op (B × C)) := onReference (S.eval sqrt) J

theorem weighted_trace (S : State B) {J : Op (B × C)} (hj : matPtrace2 J = 1) :
    matPtrace2 (weighted S J) = S.mat := by
  rw [weighted,ref_reduce,hj,root_star,mul_one,root_sq]

theorem signed_approx [Nonempty A] [Nonempty B] [Nonempty C]
    (S : State B) {J : Op (B × C)} (hp : J.PosSemidef) (hj : matPtrace2 J = 1)
    {ε : ℝ} (he : 0 < ε) (hd : Comparison (weighted S J) ε) :
    ∃ T : Op (B × C), Signed T ∧ ∀ Z : State (A × B), (right Z).mat = S.matᵀ →
      trNorm (link Z.mat J - link Z.mat T) ≤ 2*√(4*ε)+ε := by
  obtain ⟨D,hd,herr,hD,hD'⟩ := hd
  have hη : (weighted S J).PosSemidef := hp.conjTranspose_mul_mul_same _
  have ht : (weighted S J).trace = 1 := by
    rw [← trace_matPtrace2 (weighted S J),weighted_trace S hj,State.trace_mat]
  obtain ⟨W,hw,hs,ha,hb,hc⟩ := common_weight he hη ht hd herr hD hD'
  rw [weighted_trace S hj] at hs hc
  obtain ⟨P,hP,hu,hv⟩ := weight_factor hw hs
  have comp {X : Op B} (hx : X ≤ W) : Pᴴ * X * P ≤ 1 := (sandwich_mono hx P).trans_eq hu
  refine ⟨onReference P D,normalize_signed hd (comp ha) (comp hb),?_⟩
  intro Z hz
  have hq : matPtrace1 (onInput P Z.mat) ≤ 1 := by
    have hg := (Matrix.le_iff.mp (comp hs)).transpose
    rw [transpose_sub,transpose_one,← Matrix.le_iff] at hg
    rwa [input_marginal _ hz]
  have h₁ := link_second_bound (input_psd P Z.psd) hq (hη.1.sub hd)
  rw [link_right_sub,weighted,move_link,root_star,input_comp] at h₁
  have h₂ := link_contract (channels_sub hp hj) Z.psd.1
    (input_psd (P * S.eval sqrt) Z.psd).1
  rw [move_link,hP.eq]
  exact (tr_triangle _ _ _).trans (add_le_add
    (h₂.trans (input_gentle Z hz hv.1 (hv.2.trans hc))) (h₁.trans herr))

end ThermalSeparability
