import ThermalSeparability.Separable.Channel

/-! Exact marginal repair. The two local changes are made in trace
distance and may then be combined with any bound in the PPT norm. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

namespace Repair

theorem hit_gram (ρ : State (A × B)) (T : Op A) :
    hit T ρ.mat = gram (fstOp A B T * ρ.eval sqrt) := by
  rw [hit,gram_rotate,gram,root_star,root_sq]

theorem hit_bound (ρ : State (A × B)) {T : Op A} (ht : Tᴴ*T ≤ 1) {δ : ℝ}
    (he : ((T-1)*(left ρ).mat*(T-1)ᴴ).trace.re ≤ δ) :
    trNorm (hit T ρ.mat-ρ.mat) ≤ 2*√δ := by
  let V := fstOp A B T * ρ.eval sqrt
  have h1 : matHsNorm V ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [← gram_trace,← hit_gram,hit_mass,←left_mat,one_pow]
    exact (Complex.le_def.mp (trace_lower ht (left ρ))).1
  have h2 : matHsNorm (V - ρ.eval sqrt) ≤ √δ := by
    apply le_sqrt_of_sq_le
    have hV : V - ρ.eval sqrt = fstOp A B (T - 1) * ρ.eval sqrt := by
      rw [map_sub,map_one,Matrix.sub_mul,one_mul]
    rw [hV,← gram_trace,←hit_gram,hit_mass,←left_mat]
    exact he
  have ha := gram_error V (ρ.eval sqrt)
  rw [show V = _ from rfl,←hit_gram,gram,root_star,root_sq,root_hs] at ha
  exact ha.trans (mul_le_mul (by linarith : matHsNorm V + 1 ≤ 2) h2 (matHsNorm_nonneg _)
    (by norm_num))

theorem correct_error (ρ : State (A × B)) (σ : State A) {T : Op A} (ht : Tᴴ*T ≤ 1) :
    trNorm (ρ.mat - correct T σ B ρ.mat) ≤ 2*trNorm (hit T ρ.mat-ρ.mat) := by
  letI := nonempty_state ρ
  have h : trNorm (hit T ρ.mat - correct T σ B ρ.mat) ≤ trNorm (hit T ρ.mat-ρ.mat) := by
    rw [tr_reverse (hit T ρ.mat) (correct _ _ _ _)]
    change trNorm (hit T ρ.mat + σ.mat ⊗ₖ loss T ρ.mat - hit T ρ.mat) ≤ _
    rw [add_sub_cancel_left,trNorm_of_posSemidef (σ.psd.kronecker (loss_psd ht ρ.psd)),
      trace_kronecker,State.trace_mat,one_mul,loss,trace_matPtrace1,tr_reverse]
    exact (Complex.re_le_norm _).trans (trace_le_sx _ |>.trans_eq (sx_one _))
  refine (tr_triangle _ (hit T ρ.mat) _).trans ?_
  rw [tr_reverse ρ.mat (hit _ _),two_mul]
  exact add_le_add le_rfl h

theorem residual (σ : State A) {X : Op A} (h : X ≤ σ.mat) :
    ∃ τ : State A, X + (1 - X.trace) • τ.mat = σ.mat := by
  by_cases hz : σ.mat - X = 0
  · have he := sub_eq_zero.mp hz
    exact ⟨σ,by rw [← he,State.trace_mat,sub_self,zero_smul,add_zero]⟩
  have hp := Matrix.le_iff.mp h
  obtain ⟨τ,he,_⟩ := density_scale hp hz
  refine ⟨τ,?_⟩
  rw [← State.trace_mat σ,← trace_sub,← trace_real hp.1,Complex.coe_smul]
  erw [←he]
  abel

theorem left_exact {ρ : State (A × B)} (hs : Separable ρ.mat)
    (α : State A) {δ : ℝ} (hd : 0 < δ)
    (he : trNorm ((left ρ).mat - α.mat) ≤ δ) :
    ∃ τ : State (A × B), Separable τ.mat ∧ (left τ).mat = α.mat ∧
      (right τ).mat = (right ρ).mat ∧ trNorm (ρ.mat - τ.mat) ≤ 4 * √(2*δ) := by
  obtain ⟨T,ht,ha,hb⟩ := gentle_filter _ _ hd he
  obtain ⟨ξ,hξ⟩ := residual _ ha
  have hp := correct_sep ht ξ hs
  obtain ⟨τ,hτ⟩ := hp.state
  refine ⟨τ,hτ.symm ▸ hp,?_,?_,?_⟩
  · rw [left_mat,hτ,correct_left,hξ]
  · rw [right_mat,hτ,correct_right,right_mat]
  · rw [hτ]
    apply (correct_error ρ ξ ht).trans
    linarith [hit_bound ρ ht hb]

theorem right_exact {ρ : State (A × B)} (hs : Separable ρ.mat)
    (β : State B) {δ : ℝ} (hd : 0 < δ)
    (he : trNorm ((right ρ).mat - β.mat) ≤ δ) :
    ∃ τ : State (A × B), Separable τ.mat ∧ (right τ).mat = β.mat ∧
      (left τ).mat = (left ρ).mat ∧ trNorm (ρ.mat - τ.mat) ≤ 4 * √(2*δ) := by
  have h : Separable (flipState ρ).mat := by rw [flipState,State.relabel_mat]; exact swap_sep hs
  obtain ⟨τ,hτ,hl,hr,ht⟩ := left_exact h β hd (by rwa [flip_left])
  refine ⟨flipState τ,?_,(flip_right τ).trans hl,?_,?_⟩
  · rw [flipState,State.relabel_mat]
    exact swap_sep hτ
  · rw [flip_left,hr,flip_right]
  · have hh := sx_relabel 1 ((flipState ρ).mat - τ.mat) (Equiv.prodComm A B)
    rw [sx_one,sx_one] at hh
    refine le_trans (le_of_eq ?_) ht
    rw [←hh,flipState,flipState,State.relabel_mat,State.relabel_mat]
    rfl

end Repair

def FixedPPT (ρ : State (A × B)) (ε : ℝ) : Prop :=
  ∃ τ : State (A × B), Separable τ.mat ∧ (left τ).mat = (left ρ).mat ∧
    (right τ).mat = (right ρ).mat ∧ PPTClose ρ.mat τ.mat ε

theorem repair {ρ : State (A × B)} {ε : ℝ} (h : PPTApprox ρ ε) (he : 0 < ε) :
    FixedPPT ρ (ε+8*√(2*ε)) := by
  obtain ⟨σ,hs,hh⟩ := h
  obtain ⟨ha,hb⟩ := ppt_marginals hh
  obtain ⟨τ,hτ,hl,hr,h1⟩ := Repair.left_exact hs (left ρ) he (by rwa [tr_reverse])
  obtain ⟨ω,hω,hr',hl',h2⟩ := Repair.right_exact hτ (right ρ) he (by rwa [hr,tr_reverse])
  exact ⟨ω,hω,hl'.trans hl,hr',hh.plus_trace (by linarith [tr_triangle σ.mat τ.mat ω.mat])⟩

end ThermalSeparability
