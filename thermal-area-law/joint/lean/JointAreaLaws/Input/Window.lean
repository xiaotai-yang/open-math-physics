import JointAreaLaws.Input.Job
import JointAreaLaws.Rates.Time

/-! Admissible real and complex evolution times. The same parameter search serves marked queries, real half powers, and the two signs of a quarter power. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Rates
namespace Job
variable {M : Mode} {d R k : ℕ} {j : Job M d R k} {z : ℂ}

def relTime (j : Job M d R k) : ℝ := (j.T:ℝ)/j.B
def radius (j : Job M d R k) := if M.fast then j.plan.disk j.B else j.u/(j.B:ℝ)

structure Span (j : Job M d R k) (z : ℂ) : Prop where
  lower : 1/4 ≤ z.re
  upper : z.re ≤ 1/2
  span : |z.im| *(j.B:ℝ) ≤ |(j.T:ℝ)|

theorem half (j : Job M d R k) : j.Span (1/2) := by
  constructor <;> norm_num

theorem quarter (j : Job M d R k) : j.Span (1/4) := by
  constructor <;> norm_num

theorem clock (j : Job M d R k) : |j.relTime| * (j.B:ℝ) = |(j.T:ℝ)| := by
  rw [relTime,abs_div,abs_of_pos j.bpos,div_mul_cancel₀ _ j.bpos.ne']

theorem complex (j : Job M d R k) : j.Span (1/4-j.relTime*Complex.I) := by
  constructor <;> norm_num
  exact j.clock.le

theorem Span.norm (h : j.Span z) : ‖z‖ ≤ 1+|z.im| := by
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  rw [abs_of_nonneg (show 0 ≤ z.re by linarith [h.lower])]
  linarith [h.upper]

theorem Span.total (h : j.Span z) : ‖z‖*(j.B:ℝ) ≤ j.B + |(j.T:ℝ)| := by
  linarith [h.span,mul_le_mul_of_nonneg_right h.norm j.bpos.le]

theorem Span.fast (h : j.Span z) (hm : M.fast = true) : ‖z‖ ≤ j.plan.L := by
  have he : |z.im| ≤ M.c+1 :=
    le_of_mul_le_mul_right (h.span.trans (j.bounded hm).2) j.bpos
  change ‖z‖ ≤ (M.L:ℝ)
  linarith [h.norm,M.limit]

theorem Span.long (h : j.Span z) (hm : M.fast = false) (hb : (1:ℝ) ≤ j.B) :
    ‖z‖^2*(j.B:ℝ) ≤ 4*(j.u:ℝ)^2 := by
  have ht : z.im^2*(j.B:ℝ) ≤ (j.u:ℝ)^2 := by
    have hi := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) j.bpos.le) h.span 2
    rw [mul_pow,sq_abs,sq_abs] at hi
    apply le_of_mul_le_mul_right _ j.bpos
    linarith [(j.long hm).2,mul_le_mul_of_nonneg_right hb (sq_nonneg (j.u:ℝ))]
  have hv : ‖z‖^2 ≤ 2+2*z.im^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) h.norm 2
    nlinarith [sq_nonneg (1-|z.im|),sq_abs z.im]
  linarith [j.cold,mul_le_mul_of_nonneg_right hv j.bpos.le]

theorem Span.for_weak (h : j.Span z) (hb : (j.B:ℝ) ≤ 1) : ‖z‖*j.B ≤ j.plan.base := by
  have hu := j.width
  have hl := j.plan.largeR
  rw [Plan.base,Nat.cast_mul]
  cases hm : M.fast
  · have ht : |(j.T:ℝ)| ≤ j.u := by
      nlinarith [(j.long hm).2,sq_abs (j.T:ℝ),abs_nonneg (j.T:ℝ),
        mul_le_mul_of_nonneg_right hb (sq_nonneg (j.u:ℝ))]
    change ‖z‖*j.B ≤ (j.plan.L:ℝ)*j.u
    nlinarith [h.total]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ((h.fast hm).trans
    (le_mul_of_one_le_right (by positivity) (by linarith [j.plan.wideR])))

theorem Span.sample (h : j.Span z) (hb : (1:ℝ) ≤ j.B) :
    j.plan.Accept j.radius z ∧ j.radius*(j.B:ℝ) ≤ j.plan.u := by
  cases hm : M.fast
  · rw [radius,hm,if_neg (by decide)]
    exact ⟨j.plan.long_grid hb (j.long hm).1 h.lower (h.long hm hb),(div_mul_cancel₀ _ j.bpos.ne').le⟩
  rw [radius,hm,if_pos rfl]
  exact ⟨j.plan.fast_grid j.bpos j.cold (j.bounded hm).1 h.lower (h.fast hm),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) j.bpos.le).trans_eq
      (div_mul_cancel₀ _ j.bpos.ne')⟩

theorem Span.window (h : j.Span z) : j.plan.Window j.B z := by
  refine ⟨j.bpos.le,j.cold,?_,h.lower,h.upper⟩
  rcases le_total (j.B:ℝ) 1 with hb|hb
  · exact (h.for_weak hb).trans (le_self_pow₀ (by linarith [j.plan.base_min]) (by decide))
  have hl := j.plan.largeR
  rw [Plan.base,Nat.cast_mul,mul_pow]
  cases hm : M.fast
  · have hv := mul_le_mul (h.long hm hb) j.cold j.bpos.le
      (show 0 ≤ 4*(j.u:ℝ)^2 by positivity)
    have ht : ‖z‖*(j.B:ℝ) ≤ 2*(j.u:ℝ)^2 := by
      have hh : 0 ≤ ‖z‖*(j.B:ℝ) := mul_nonneg (norm_nonneg _) j.bpos.le
      nlinarith [sq_nonneg (j.u:ℝ)]
    exact ht.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  exact mul_le_mul ((h.fast hm).trans (le_self_pow₀ (by linarith) (by decide))) j.cold j.bpos.le
    (sq_nonneg _)

end Job


end JointAreaLaws.Input
