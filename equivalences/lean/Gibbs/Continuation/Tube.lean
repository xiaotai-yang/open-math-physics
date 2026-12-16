import Gibbs.Continuation.Arc

/-! # The logarithmic map stays uniformly close to the real interpolation -/
noncomputable section
open Real Filter Metric Set
open scoped Topology
namespace Gibbs.Continuation
variable {K δ a t R r B C q : ℝ} {w z : ℂ} {f g h : ℂ → ℂ} {m n : ℕ}
lemma rectangle (p : 0 < a) (h : ‖z‖ < node a (K+a)) :
    -a ≤ (arc a z).re ∧ (arc a z).re ≤ K+a ∧ |(arc a z).im| ≤ a * π := by
  have b : ‖z‖ < 1 := h.trans (sub_lt_self _ (exp_pos _))
  have t : exp (-(K+a)/a) < ‖1-z‖ := by
    have j := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at j
    unfold node at h
    linarith
  have l := log_lt_log (exp_pos _) t
  rw [log_exp] at l
  have u : log ‖1-z‖ ≤ 1 := by
    apply (log_le_sub_one_of_pos ((exp_pos _).trans t)).trans
    have v := norm_sub_le (1:ℂ) z
    rw [norm_one] at v
    linarith
  simp only [arc,neg_mul,Complex.neg_re,Complex.neg_im,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,Complex.log_re,Complex.log_im,abs_neg,abs_mul,abs_of_pos p]
  constructor
  · exact neg_le_neg (mul_le_of_le_one_right p.le u)
  constructor
  · linarith [(div_lt_iff₀ p).mp l]
  exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) p.le

lemma near (u : 0 ≤ K) (p : 0 < a) (e : a*(1+π) < δ) (h : ‖z‖ < node a (K+a)) :
    Near K δ (arc a z) := by
  obtain ⟨l,r,m⟩ := rectangle p h
  let x := max 0 (min K (arc a z).re)
  have b : |(arc a z).re - x| ≤ a := by
    unfold x
    rw [abs_le,max_def,min_def]
    split_ifs <;> constructor <;> linarith
  refine ⟨x,le_max_left _ _,max_le u (min_le_left ..),?_⟩
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  linarith

end Gibbs.Continuation
