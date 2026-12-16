import Gibbs.Crossing.Estimate
import Gibbs.Upgrade.Interpolation

/-! # Choosing the square scale and estimating the clipped volume -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Crossing
open Contraction Recovery Separation
variable {d R r s m n α ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C b u v ε δ W t : ℝ}

open Filter

lemma scale (ℓ R M : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ n ≥ M, 0 < n ∧ r/2+(ℓ+n^2*R) ≤ r ∧
      √(r:ℝ) ≤ √(33*(R+1:ℝ)) * n := by
  filter_upwards [eventually_ge_atTop (8*(M+1+1)^2*(R+1)),
    eventually_ge_atTop (4*ℓ)] with r y z
  have p : 0 < R+1 := by omega
  obtain ⟨n,l,h,k⟩ := Upgrade.between (M+1) ((Nat.le_div_iff_mul_le p).mpr y)
  have q := (Nat.le_div_iff_mul_le p).mp h
  have j := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_of_le k)
  have a : 8*(n^2*R) ≤ r := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ R)).trans q
  refine ⟨n,by omega,by omega,by omega,?_⟩
  have b : (r:ℝ) ≤ 33*((R:ℝ)+1)*n^2 := by
    have t : (32*n^2+1)*(R+1) ≤ 33*(R+1)*n^2 := by
      rw [mul_right_comm 33]
      exact Nat.mul_le_mul_right _ (by have : 0 < n^2 := pow_pos (by omega) _;omega)
    exact_mod_cast j.le.trans t
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (by positivity)]
  exact b

lemma clip (h : Small I (α*r)) (n : I.Nonempty) (i : I ⊆ Λ) (e : 1 ≤ r) :
    ((hood Λ I r).card:ℝ) ≤ (2*(α:ℝ)+5)^d * (r:ℝ)^d := by
  have t := small_card (small_hood h Λ r) (n.mono (sub_hood i))
  rw [← mul_pow]
  norm_cast
  exact t.trans (Nat.pow_le_pow_left (by nlinarith) d)

end Gibbs.Crossing
