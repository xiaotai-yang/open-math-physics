import JointAreaLaws.Plane.Primitive

/-! Uniform estimates at the middle of the relative-entropy integral.
The constants here are independent of the dimension of the buffer. -/
noncomputable section
namespace JointAreaLaws.Plane
open Gibbs Matrix Finset Real
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I]

def neutral (Q X : Op I) := (weightR Q X + weightL Q X)/2

theorem neutral_nn {Q : Op I} (h : Q.PosSemidef) (X : Op I) : 0 ≤ neutral Q X :=
  div_nonneg (add_nonneg (right_nonneg h _) (left_nonneg h _)) (by norm_num)

theorem neutral_orthogonal {Q : Op I} (h : Q.IsHermitian) {S X : Op I}
    (he : dotR X (S*Q+Q*S) = 0) (t : ℝ) :
    neutral Q (X+(t:ℂ) • S) = neutral Q X + t^2*neutral Q S := by
  simp only [neutral,weightR,weightL,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    dotR_add,dotR_add',dotR_scale,dotR_scale',right_flip h S X,left_flip h S X]
  rw [dotR_add'] at he
  linear_combination t*he

variable [DecidableEq I]

theorem shift_weight {P : Op I} (h : P.PosSemidef) (X : Op I) (t : ℝ) :
    2*t*dotR X P ≤ weightR P X + t^2*P.trace.re := by
  have he := right_nonneg h (X - (t:ℂ) • (1 : Op I))
  have ht := right_flip h.1 (1 : Op I) X
  have e : dotR 1 P = P.trace.re := by rw [dotR,conjTranspose_one,one_mul]
  simp only [weightR,Matrix.sub_mul,Matrix.smul_mul,one_mul,dotR_sub,dotR_sub',
    dotR_scale,dotR_scale',e] at he
  rw [one_mul] at ht
  rw [ht] at he
  unfold weightR
  linarith

structure Segment (Q D : Op I) : Prop where
  base : Q.PosSemidef
  trace : Q.trace.re = 1
  plus : (Q+D).PosSemidef
  minus : (Q-D).PosSemidef

namespace Segment
variable {Q D P : Op I} {a s : ℝ} (h : Segment Q D)
include h

theorem dual_control (a : ℝ) (X : Op I) :
    2*a*dotR X D ≤ neutral Q X / 2 + 4*a^2 := by
  have hp := shift_weight h.plus X (4*a)
  have hm := shift_weight h.minus X (-(4*a))
  simp only [weightR,Matrix.mul_add,Matrix.mul_sub,dotR_add',dotR_sub',
    trace_add,trace_sub,Complex.add_re,Complex.sub_re,h.trace] at hp hm
  have hl := left_nonneg h.base X
  unfold neutral weightR
  linarith

omit [DecidableEq I] in
theorem control (he : P = Q + (a:ℂ) • D) (ha : 0 ≤ a) (hs : s ∈ Set.Icc (1/2:ℝ) (1/2+a))
    (hs' : s ≤ 1) (X : Op I) :
    (1-4*a)*neutral Q X ≤ normAt P Q s X ∧ normAt P Q s X ≤ (1+4*a)*neutral Q X := by
  have hL := left_nonneg h.base X
  have hR := right_nonneg h.base X
  have hp := left_nonneg h.plus X
  have hm := left_nonneg h.minus X
  have e : weightL P X = weightL Q X + a*weightL D X := by
    simp only [he,weightL,Matrix.add_mul,Matrix.smul_mul,dotR_add',dotR_scale']
  have he₁ : 0 ≤ weightL Q X + weightL D X := by
    simpa only [weightL,Matrix.add_mul,dotR_add'] using hp
  have he₂ : 0 ≤ weightL Q X - weightL D X := by
    simpa only [weightL,Matrix.sub_mul,dotR_sub'] using hm
  have hs₁ : 0 ≤ s*a := mul_nonneg (by linarith [hs.1]) ha
  have hs₂ := mul_le_mul_of_nonneg_right hs' ha
  have hd₁ := mul_nonneg hs₁ he₁
  have hd₂ := mul_nonneg hs₁ he₂
  have hd₃ := mul_le_mul_of_nonneg_right hs₂ hL
  rw [normAt,neutral,e]
  constructor <;> nlinarith [hs.1,hs.2]

theorem small (he : P = Q + (a:ℂ) • D) (ha : 0 ≤ a) (ha' : a ≤ 1/16)
    (hs : s ∈ Set.Icc (1/2:ℝ) (1/2+a)) (X : Op I) (hx : 0 ≤ gain P Q s X) :
    neutral Q X ≤ 16*a^2 := by
  have h₁ := (h.control he ha hs (by linarith [hs.2]) X).1
  have h₂ := h.dual_control a X
  rw [gain,show P-Q = (a:ℂ) • D from by rw [he,add_sub_cancel_left],dotR_scale'] at hx
  nlinarith [neutral_nn h.base X]

theorem improve (he : P = Q + (a:ℂ) • D) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (ha : a = d^2/1024) (hs : s ∈ Set.Icc (1/2:ℝ) (1/2+a)) (X S : Op I)
    (hx : 0 ≤ gain P Q s X) (hw : d ≤ dotR S D) (hn : neutral Q S ≤ 1)
    (ho : dotR X (S*Q + Q*S) = 0) :
    gain P Q s X + a^2*d^2/2 ≤ gain P Q s (X+((a*d:ℝ):ℂ) • S) := by
  have hp : 0 ≤ a := by rw [ha];positivity
  have hl : a ≤ 1/16 := by nlinarith
  have ht := h.small he hp hl hs X hx
  have hu : s ≤ 1 := by linarith [hs.2]
  have h₁ := (h.control he hp hs hu X).1
  have h₂ := (h.control he hp hs hu (X + ((a*d:ℝ):ℂ) • S)).2
  rw [neutral_orthogonal h.base.1 ho] at h₂
  have h₃ := mul_le_mul_of_nonneg_left ht hp
  have h₄ := mul_le_mul_of_nonneg_left hw (show 0 ≤ a^2*d by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hn (show 0 ≤ (1+4*a)*(a*d)^2 by positivity)
  have h₆ := mul_le_mul_of_nonneg_right hl (show 0 ≤ (a*d)^2 by positivity)
  have h₇ := congrArg (fun x : ℝ => x*a^2) ha
  simp only at h₇
  rw [gain,gain,show P-Q = (a:ℂ) • D from by rw [he,add_sub_cancel_left]]
  simp only [dotR_add,dotR_scale,dotR_scale']
  linarith [sq_nonneg (a*d)]

end Segment
end JointAreaLaws.Plane
