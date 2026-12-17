import Magnets.Wave.Cross

/-! # Weighted square means and an exact triangle inequality -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}


def good (f : ℝ → ℝ) := Integrable (fun t => weight t * f t ^ 2)
def sq (f : ℝ → ℝ) := ∫ t, weight t * f t ^ 2
def rms (f : ℝ → ℝ) := √(sq f)

lemma sq_pos (f : ℝ → ℝ) : 0 ≤ sq f := integral_nonneg fun _ =>
  mul_nonneg (weight_pos _).le (sq_nonneg _)

lemma rms_pos (f : ℝ → ℝ) : 0 ≤ rms f := sqrt_nonneg _
lemma rms_square (f : ℝ → ℝ) : rms f ^ 2 = sq f := sq_sqrt (sq_pos _)

variable {f g h : ℝ → ℝ}

lemma good.constant (x : ℝ) : good (fun _ => x) := weight_int.mul_const _

lemma rms_constant (p : 0 ≤ x) : rms (fun _ => x) = x := by
  unfold rms sq
  rw [integral_mul_const,weight_total,one_mul,sqrt_sq p]

lemma good.scale (u : good f) (a : ℝ) : good (fun t => a*f t) := by
  unfold good at *
  simp_rw [mul_pow,mul_left_comm (weight _) (a^2)]
  exact u.const_mul _

lemma rms_scale (p : 0 ≤ a) (f : ℝ → ℝ) : rms (fun t => a*f t) = a*rms f := by
  unfold rms sq
  simp_rw [mul_pow,mul_left_comm (weight _) (a^2)]
  rw [integral_const_mul,Real.sqrt_mul (sq_nonneg _),sqrt_sq p]

lemma rms_mono (u : good f) (v : good g) (m : ∀ t, 0 ≤ f t) (p : ∀ t, f t ≤ g t) :
    rms f ≤ rms g := sqrt_le_sqrt (integral_mono u v fun t =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (m t) (p t) 2) (weight_pos _).le)

lemma aux_sq {z : ℝ} (p : 0 < a) (q : 0 < b) (u : 0 ≤ z) (h : z ≤ x+y) :
    a*b*z^2 ≤ (a+b)*b*x^2 + (a+b)*a*y^2 := by
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u h 2) (mul_pos p q).le).trans
  linarith only [sq_nonneg (b*x-a*y)]

lemma rms_sum (m : good h) (u : good f) (v : good g) (n : ∀ t, 0 ≤ h t)
    (p : ∀ t, h t ≤ f t+g t) : rms h ≤ rms f + rms g := by
  by_contra! j
  let ε := (rms h - (rms f+rms g))/3
  have c : 0 < ε := by unfold ε; linarith
  let A := rms f + ε
  let B := rms g + ε
  have a : 0 < A := add_pos_of_nonneg_of_pos (rms_pos _) c
  have b : 0 < B := add_pos_of_nonneg_of_pos (rms_pos _) c
  have i : A*B * sq h ≤ (A+B)*B * sq f + (A+B)*A * sq g := by
    unfold good at m u v
    unfold sq
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (u.const_mul _)
        (v.const_mul _)]
    apply integral_mono (m.const_mul _)
      ((u.const_mul _).add (v.const_mul _))
    intro t
    simp only [Pi.add_apply]
    have y := mul_le_mul_of_nonneg_left (aux_sq a b (n t) (p t)) (weight_pos t).le
    linarith only [y]
  have y : A*B*(A+B)^2 < A*B*sq h := by
    rw [← rms_square]
    have z : A+B < rms h := by unfold A B ε; linarith
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ z (by positivity) (by decide)) (mul_pos a b)
  have r : sq f ≤ A^2 := by
    rw [← rms_square]; exact pow_le_pow_left₀ (rms_pos _) (le_add_of_nonneg_right c.le) _
  have s : sq g ≤ B^2 := by
    rw [← rms_square]; exact pow_le_pow_left₀ (rms_pos _) (le_add_of_nonneg_right c.le) _
  exact y.not_ge (i.trans ((add_le_add
    (mul_le_mul_of_nonneg_left r (by positivity))
    (mul_le_mul_of_nonneg_left s (by positivity))).trans_eq (by ring)))

end Magnets.Wave
