import Gibbs.LocalAverage.Overlap

/-! # The error from averaging a fixed inner scale a second time -/
noncomputable section
open Finset Real Filter
namespace Gibbs.LocalAverage
variable {d r s t w n : ℕ} {Λ I S Q T : Region d} {x y z : Site d}
  {f g : Site d → ℝ} {a b c ε : ℝ}

lemma fringe (x : Site 2) (k : s ≤ r) (l : 16*(s:ℝ) ≤ ε*(1+2*r)) :
    ((ball x r \ ball x (r-s)).card:ℝ)*4 ≤ ε*vol 2 r := by
  have m : ball x (r-s) ⊆ ball x r := fun _ t =>
    mem_ball.mpr ((mem_ball.mp t).mono (Nat.sub_le _ _))
  rw [card_sdiff_of_subset m,Nat.cast_sub (card_le_card m),volume,volume,vol,vol,Nat.cast_sub k]
  calc
    _ = 16*(s:ℝ)*(1+2*r)-16*(s:ℝ)^2 := by ring
    _ ≤ 16*(s:ℝ)*(1+2*r) := sub_le_self _ (by positivity)
    _ ≤ ε*(1+2*r)*(1+2*r) := mul_le_mul_of_nonneg_right l (by positivity)
    _ = _ := by ring

lemma inner_bound {f : Site 2 → ℝ} (h : ∀ y, 0 ≤ f y) (u : ∀ y, f y ≤ 4)
    (x : Site 2) (k : s ≤ r) (l : 16*(s:ℝ) ≤ ε*(1+2*r)) :
    av r f x ≤ av r (av s f) x + ε := by
  have m : ball x (r-s) ⊆ ball x r := fun _ t =>
    mem_ball.mpr ((mem_ball.mp t).mono (Nat.sub_le _ _))
  rw [av,av,div_le_iff₀ (vol_pos _ _),add_mul,div_mul_cancel₀ _ (vol_pos _ _).ne']
  rw [←sum_sdiff m,add_comm]
  refine add_le_add (retain (widen _ (by omega : r-s+s ≤ r)) h) ?_
  apply (sum_le_sum fun y _ => u y).trans
  rw [sum_const,nsmul_eq_mul]
  exact fringe x k l

lemma stable (s : ℕ) (p : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (f : Site 2 → ℝ), (∀ y, |f y| ≤ 2) →
    ∀ x, av r f x ≤ av r (av s f) x + ε := by
  obtain ⟨N,t⟩ := exists_nat_gt (16*(s:ℝ)/ε)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop s] with r n k f m x
  have l : 16*(s:ℝ) ≤ ε*(1+2*r) := by
    apply (div_le_iff₀' p).mp
    linarith [t.trans_le (Nat.cast_le.mpr n),Nat.cast_nonneg (α:=ℝ) r]
  have e := inner_bound (f:=fun y => f y+2) (fun y => by linarith [(abs_le.mp (m y)).1])
    (fun y => by linarith [(abs_le.mp (m y)).2]) x k l
  have q : av s (fun y => f y+2) = fun y => av s f y + 2 := by
    funext y
    rw [LocalAverage.add,const]
  rw [q,LocalAverage.add,LocalAverage.add,const] at e
  linarith

end Gibbs.LocalAverage
