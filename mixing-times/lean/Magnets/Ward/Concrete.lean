import Magnets.Ward.Wave

/-! # Verifying the hypotheses on the band -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S U : Region 2} {o x y z a b : Site 2}
  {m n r s t : ℕ} {u v K ε : ℝ}


lemma wave_smooth (p : 0 < n) (q : 0 < t) (j : t ≤ n) (k : 155 ≤ K)
    (o z : Site 2) (s : ℕ) : CloseOn (ball z s) (tolerance K n t s)
      (column (centers o n) (coeff n t) (wave o n t) z + Complex.I • macroSpin o n) := by
  intro x hx y hy r m
  have a := carrier_error p q j o (mem_ball.mp hx) (mem_ball.mp hy) m
  have e : ((t*invs n:ℝ):ℂ)*((angle o n t y-angle o n t x:ℝ):ℂ) =
      -(macroSpin o n y-macroSpin o n x) := by
    simp only [macroSpin,angle,←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_neg,
      Complex.ofReal_inj]
    linear_combination ((ridge o n x:ℝ) - ridge o n y) * invs n * invs_cancel q
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,wave_column o j]
  have d : ((t*invs n:ℝ):ℂ)*carrier o n t z y + Complex.I*macroSpin o n y -
        (((t*invs n:ℝ):ℂ)*carrier o n t z x + Complex.I*macroSpin o n x) =
      ((t*invs n:ℝ):ℂ)*(carrier o n t z y - carrier o n t z x -
        Complex.I*((angle o n t y-angle o n t x:ℝ):ℂ)) := by linear_combination Complex.I*e
  have b := invs_pos p
  have c := invs_pos q
  rw [d,norm_mul,Complex.norm_real,norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left a (by positivity)).trans ?_
  unfold tolerance loss
  have h : 1 ≤ K := by linarith
  linear_combination (invs n*t*invs n*r)*h + (invs n*s*invs t*r)*k +
    (155*invs n*s*invs t*r)*invs_cancel q

lemma macro_profile (o : Site 2) (p : 0 < n) (k : 1000 ≤ K) :
    ProfileAt (macroSpin o n) n K := by
  refine ⟨by linarith,?_,?_,ball o (4*n),?_,?_⟩
  · funext x
    simp [macroSpin]
  · intro x y r m
    rw [macroSpin,macroSpin,←Complex.ofReal_sub,Complex.norm_real,norm_eq_abs]
    exact ridge_lip p o n m
  · intro x h
    have w : ¬rad o x ≤ 4*n := fun u => h (mem_ball.mpr (nearby.mp u))
    simp [macroSpin,ridge,Nat.sub_eq_zero_of_le (le_of_not_ge w)]
  · rw [ball_card,invs,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    push_cast
    have v : (1:ℝ) ≤ n := Nat.one_le_cast.mpr p
    nlinarith [mul_le_mul_of_nonneg_right k (sq_nonneg (n:ℝ))]

lemma coeff_bound (p : 0 < n) (q : 0 < t) :
    coeff n t ≤ 4*invs n*invs t := by
  rw [coeff,div_le_iff₀ (mass_pos q)]
  have i := invs_pos p
  have j := invs_pos q
  linear_combination (invs n*invs t) * mass_lower q - (t*invs n) * invs_cancel q

lemma total_weight (o : Site 2) (p : 0 < n) (q : 0 < t) (v : 1000 ≤ K) :
    (centers o n).card * coeff n t ≤ K*n*invs t := by
  refine (mul_le_mul_of_nonneg_left (coeff_bound p q) (Nat.cast_nonneg _)).trans ?_
  rw [centers,ball_card]
  push_cast
  have i := invs_pos p
  have j := invs_pos q
  have b : (1:ℝ) ≤ n := Nat.one_le_cast.mpr p
  have x : (2*(6*(n:ℝ))+1)^2*4 ≤ 1000*(n:ℝ)^2 := by nlinarith
  linear_combination (invs n*invs t)*x + (1000*n*invs t)*invs_cancel p + (n*invs t)*v

end Magnets.Ward
