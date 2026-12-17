import Magnets.Flow.Physical
import Gibbs.Geometry.Decay

/-! # An exponentially summable majorant at zero field -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {D : Energy (Bits Λ)} {α J β : ℝ} {R : ℕ} {E : Finset (Edge 2)}
  {f : Edge 2 → ℝ} {H₀ : Sample 2}

def seed (a : ℝ) (i j : Λ) := 80*exp (-a*rad i.val j.val)

lemma seed_estimate (a : Aligned D R J E f s)
    (w : Window D s i j (2*exp (-α*rad i.val j.val)))
    (p : Point s i P) (q : Point s j Q) (m : i = j → P = Q) :
    weight (α/16) i j * √(gap D.gibbs.mat P Q) ≤ seed (α/16) i j := by
  by_cases h : i = j
  · have r : rad i.val j.val = 0 :=
      Nat.eq_zero_of_le_zero (nearby.mpr (by rw [h];exact near_self _ _))
    rw [← m h,diagonal p,weight,seed,r,Nat.cast_zero,mul_zero,mul_zero,exp_zero,
      one_mul,mul_one,obs_mat]
    exact (Complex.abs_re_le_norm _).trans
      ((D.gibbs.mean_bound _).trans (p.bound.trans (by norm_num)))
  have y := physical_cov a w p q h
  let r : ℝ := rad i.val j.val
  have k : √(gap D.gibbs.mat P Q) ≤ 80*exp (-(α/8)*r) := by
    refine sqrt_le_iff.mpr ⟨by positivity,y.trans ?_⟩
    rw [mul_pow,← exp_nat_mul,Nat.cast_ofNat,show 2*(-(α/8)*r) = -(α/4)*r by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le
  unfold weight seed
  apply (mul_le_mul_of_nonneg_left k (exp_pos _).le).trans_eq
  rw [mul_left_comm,← exp_add]
  unfold r
  congr 2
  ring

lemma seed_budget (h : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Λ : Region 2, Budget C univ (seed (Λ:=Λ) a) := by
  obtain ⟨b,v,f⟩ := Gibbs.decay_sum 2 h
  refine ⟨1+80*b,by linarith,fun Λ => ⟨fun _ _ => by unfold seed;positivity,?_,?_⟩⟩
  · intro i j
    rw [seed,seed,rad_symm]
  intro i _
  have y := f (singleton_nonempty i.val) Λ
  rw [card_singleton,Nat.cast_one,mul_one] at y
  rw [row]
  simp only [seed,← Finset.mul_sum]
  rw [← Finset.sum_coe_sort Λ (Gibbs.decay a (singleton_nonempty i.val))] at y
  exact (mul_le_mul_of_nonneg_left y (show (0:ℝ) ≤ 80 by norm_num)).trans
    (le_add_of_nonneg_left zero_le_one)

end Magnets.Lee.Flow
