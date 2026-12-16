import Gibbs.Nonvanishing.Mismatch

/-! # A common estimate for the complex perturbation and the real propagation tail -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}

def loss (J L : ℝ) :=
  2 * ((J+1)*Rows.base + J*(Parent.multiplier*L))

lemma loss_pos (p : 0 ≤ J) (u : 0 < L) : 0 < loss J L := by
  have := Rows.base_pos
  have := Parent.multiplier_pos
  unfold loss
  positivity

lemma defect_le (p : 0 ≤ J) (u : 0 < L) (i : (Z.card:ℝ) ≤ scale d n)
    (v : exp (-Parent.radiusRate d R J*((n^4:ℕ):ℝ)) ≤ cutoff n^2) :
    Cross.defect d R J L (Insertion.radius J n) (n^4) Z 0 ≤
      scale d n * loss J L * cutoff n^2 := by
  have a := Rows.base_pos
  have b := Parent.multiplier_pos
  have e := cutoff_pos n
  have y := scale_pos d n
  rw [Cross.defect,radius_eq,abs_zero,exp_zero,mul_one,Cross.leak]
  calc
    _ ≤ 2 * scale d n * ((J+1)*cutoff n^2*Rows.base +
      J*(Parent.multiplier*(L*cutoff n^2))) := by gcongr
    _ = _ := by unfold loss; ring

def prefactor (d : ℕ) := 2*exp (2*((1+(4:ℝ))^d * 2))

lemma charge_le (p : 0 ≤ J) (u : 0 < L)
    (v : exp (-Parent.radiusRate d R J*((n^4:ℕ):ℝ)) ≤ cutoff n^2)
    (Λ : Region d) (z : Site d) :
    Cross.charge Λ (hood Λ {z} (4*n^4)) R n (n^4) J L (Insertion.radius J n) ≤
      prefactor d * (scale d n * loss J L * cutoff n^2) := by
  have i := (each_vol Λ (4*n^4) z).trans (vol_scale d n)
  have h := Insertion.size_ball Λ z (n^4) 4
  rw [Nat.cast_ofNat] at h
  have a := scale_pos d n
  have b := loss_pos p u
  rw [Cross.charge]
  refine mul_le_mul_of_nonneg_left (defect_le p u i v) (by positivity) |>.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h zero_le_two))
      zero_le_two) (by positivity)

end Gibbs.Nonvanishing
