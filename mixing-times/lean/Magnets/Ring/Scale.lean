import Magnets.Ring.Space

/-! # Common finite-volume error bounds on the annulus -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}
variable {p : Isotropic D R J E j} {W : Finset E}
variable {o : Site 2} {N : ℕ}

def baseCost (K L : ℝ) := 13^4 * (2*K+4*L+1)
def capacity (K L : ℝ) (n : ℕ) := baseCost K L * n^4

lemma area4 (q : 0 < n) : vol 4 (6*n) ≤ 13^4*(n:ℝ)^4 := by
  have h : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr q
  rw [vol,← mul_pow];push_cast
  gcongr
  linarith

lemma area2 (q : 0 < n) (o : Site 2) :
    ((ball o (6*n)).card:ℝ) ≤ 13^4*(n:ℝ)^4 := by
  rw [ball_card,vol_cast]
  exact (pow_le_pow_right₀ (show (1:ℝ) ≤ 1+2*((6*n:ℕ):ℝ) by simp)
    (by decide : 2 ≤ 4)).trans (area4 q)

lemma cap_allow (v : 1000 ≤ K) (w : 0 < L) (q : 0 < n) :
    Allow (cuff Λ o n) K (capacity K L n) n := by
  have b : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr q
  have a := pow_le_pow_right₀ b (by decide : 1 ≤ 4)
  rw [pow_one] at a
  have c : 0 ≤ K := by linarith
  have g : K ≤ baseCost K L := by unfold baseCost;linarith
  have e : K*n ≤ capacity K L n := mul_le_mul g a (by positivity) (c.trans g)
  have h := le_mul_of_one_le_right c b
  refine ⟨by linarith,h.trans e,e,?_⟩
  apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card cuff_in)).trans (area2 q o))
    (by positivity : 0 ≤ 2*K)).trans
  unfold capacity baseCost
  linarith only [mul_nonneg w.le (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4),
    pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4]

lemma cap_area (v : 1000 ≤ K) (w : 0 < L) {y : ℝ}
    (a : y ≤ 13^4*(n:ℝ)^4) : y*2*(2*L) ≤ capacity K L n := by
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a zero_le_two)
    (by positivity : 0 ≤ 2*L)).trans
  unfold capacity baseCost
  linarith only [mul_le_mul_of_nonneg_right v (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4),
    pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4]

lemma Windowed.spin (v : Windowed o n z f) (g : 1000 ≤ K) (w : 0 < L) (q : 0 < n)
    (Λ : Region 2) (a : Axis) : ‖Ward.spin Λ a f‖ ≤ capacity K L n := by
  have b (i : Λ) (p : i.val ∉ ball o (6*n)) : f i.val = 0 :=
    v.outside _ (fun k => p (mem_ball.mpr (k.mono (by omega))))
  let I := univ.filter (fun i : Λ => i.val ∈ ball o (6*n))
  rw [spin_def,← sum_subset (s₁:=I) (s₂:=univ) (subset_univ _)
    (fun i _ h => by simp only [b i (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)),zero_smul])]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans
  swap
  · intro i _
    rw [norm_smul,onsite_norm,mul_one]
    exact v.size _
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply ((Nat.cast_le.mpr (count_inside Λ _)).trans (area2 q o)).trans
  rw [capacity,baseCost,mul_right_comm]
  exact le_mul_of_one_le_right (by positivity) (by linarith)

end Magnets.Ward
