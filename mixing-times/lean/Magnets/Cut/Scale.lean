import Magnets.Cut.Step

/-! # Select one finite radius using the Ward decay estimate -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward
open Interpolate
variable {H W : Op (Bits Λ)} {K δ b m : ℝ}
variable {n N c : ℕ} {a : Aligned D R J E j s}

def tiny (m : ℕ) : ℝ := (1/36^5)^m

lemma tiny_pos (m : ℕ) : 0 < tiny m := by unfold tiny;positivity
lemma tiny_le (m : ℕ) : tiny m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma geometric_small (K : ℝ) : ∀ᶠ m : ℕ in atTop, K*(1/36)^m ≤ 1/2 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/36) (by norm_num)).const_mul K
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds (by norm_num))

lemma energy_small (K : ℝ) :
    ∀ᶠ m : ℕ in atTop, K*(1/36^11)^m ≤ tiny m ^ 2 := by
  have f (m : ℕ) : (1/36:ℝ)^m * tiny m ^ 2 = (1/36^11)^m := by
    unfold tiny
    rw [← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
    norm_num
  filter_upwards [geometric_small K] with m p
  rw [← f,← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith only [p])

lemma cost_small (h : 0 ≤ J) (C R : ℕ) :
    ∀ᶠ m : ℕ in atTop, loss J (tiny m) (C*36^m+R+R) ≤ 1/2 := by
  filter_upwards [geometric_small ((2*(C:ℝ)+4*R+1)^4*(J*22))] with m p
  have q : 1 ≤ (36:ℝ)^m := one_le_pow₀ (by norm_num)
  have a : 2*((C:ℝ)*36^m+R+R)+1 ≤ (2*C+4*R+1:ℝ)*36^m := by
    linarith only [q,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) R)]
  have e : ((36:ℝ)^m)^4 * tiny m = (1/36)^m := by
    unfold tiny
    rw [← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
    norm_num
  unfold loss
  push_cast
  have u := tiny_pos m
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a 4)
    (show 0 ≤ J*(22*tiny m) by positivity)).trans
  rw [mul_pow]
  rw [← e] at p
  convert p using 1
  ring

theorem choose (R : ℕ) (h : 0 ≤ J) :
    ∃ N : ℕ, 0 < N ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      distanceBound R J N (δ^2) ∧ loss J δ (N+R+R) ≤ 1/2 := by
  obtain ⟨C,K,a,_,b⟩ := imaginary_time R h
    (by norm_num : (0:ℝ) < 1/36^11) (by norm_num)
  obtain ⟨m,p,q,r⟩ := (b.and ((energy_small K).and (cost_small h C R))).exists
  refine ⟨C*36^m,by positivity,tiny m,tiny_pos _,tiny_le _,?_,r⟩
  intro Λ D E j s f x y k t v
  exact (f.corr_le x y t).trans ((p f.toIsotropic y x (fun i => k i.symm) 2 2 t v).trans q)

end Magnets.Lee
