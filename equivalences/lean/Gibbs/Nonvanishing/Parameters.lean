import Gibbs.Nonvanishing.Penalty

/-! # One choice of the three radii works on all finite cubes -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}

structure Parameters (d R m n : ℕ) (J L α C c : ℝ) : Prop where
  minimum : Rows.minimum d R J 1 ≤ m
  sizes : 7*m+R+R ≤ n^4
  insertions : ∀ (Λ : Region d) (D V : Interaction d),
    HermitianOn Λ D → RangeOn Λ D R → Incident Λ D J → RangeOn Λ V R →
    Incident Λ V (Insertion.radius J n) → Insertion.Insertions (total Λ D+total Λ V) n
  prices : ∀ (Λ : Region d) (z : Site d) (B : Region d), (B.card:ℝ) ≤ scale d n →
    2 * Probe.price Λ (hood Λ {z} (4*n^4)) B R n (n^4) J L (Insertion.radius J n) ≤
      cutoff n * (toll d n / 64)
  errors : ∀ B : Region d, (B.card:ℝ) ≤ scale d n →
    Triple.approx d C c (n^4) + (budget d m α C c +
      Direct.weight d R J (countAt d m) *
        (cutoff n + Probe.mismatch d R J L (n^4) B)) ≤ (toll d n/64)^2

lemma available_all (d R : ℕ) (j : 0 ≤ J) (h : 0 < L)
    (p : 0 < A) (r : 0 < a) (u : 0 < C) (w : 0 < c) :
    ∀ᶠ m : ℕ in atTop, Parameters d R m (m^degree d) J L (profile d A a m) C c := by
  obtain ⟨N,t⟩ := exists_nat_gt (Rows.minimum d R J 1)
  filter_upwards [eventually_ge_atTop N,geometry d R,
    (deeper d).eventually (Insertion.single_insertion d R j),
    (deeper d).eventually (price_small d R j h),
    (deeper d).eventually (approx_small d u w),budget_quarter d (degree d) u w p r,
    penalty_small d R j h] with m i l y a₀ a₁ a₂ a₃
  refine ⟨t.le.trans (Nat.cast_le.mpr i),l,y,a₀,?_⟩
  intro B b₀
  rw [toll_factor,div_pow,one_pow,le_div_iff₀ (pow_pos (scale_pos _ _) _),add_mul,add_mul]
  exact (add_le_add a₁ (add_le_add a₂ (a₃ B b₀))).trans (by norm_num)

end Gibbs.Nonvanishing
