import Magnets.Block.Pattern

/-! # A single deterministic construction suffices for the random-exchange theorem -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

namespace Chiral
open AxisOrder Contour Filter
variable {n k m N M L : ℕ} {ε B p β c : ℝ} {a : Site 2}


lemma fill (l : 0 < L) (t : L ≤ k) :
    L*(k/L-1+1) ≤ k ∧ k+1 ≤ 2*L*(k/L-1+1) := by
  have a : 1 ≤ k/L := (Nat.le_div_iff_mul_le l).mpr (by simpa)
  rw [Nat.sub_add_cancel a,mul_comm L (k/L)]
  refine ⟨Nat.div_mul_le_self _ _,?_⟩
  have u := Nat.lt_mul_div_succ k l
  rw [Nat.mul_succ] at u
  have b := Nat.mul_le_mul_left L a
  rw [mul_assoc];omega

lemma logical_scale (l : 0 < L) (t : L ≤ k) (s : 0 ≤ c) :
    c/(2*L)*area 2 k ≤ c * area 2 (k/L-1) := by
  have b : 0 < (L:ℝ) := by exact_mod_cast l
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc c]
  refine mul_le_mul_of_nonneg_left ?_ s
  simp only [area,show 2-1=1 by decide,pow_one]
  rw [mul_comm _ (2*(L:ℝ))]
  exact_mod_cast (fill l t).2

lemma pattern_lower (l : 0 < L) (b : 0 ≤ B) (o : 0 < ε)
    (k : ∀ᶠ n : ℕ in atTop, Pattern n M L B ε)
    (v : 0 < β) (r : 4*(B+ε) ≤ β) (p₀ : 0 < p) (p₁ : p ≤ 1/2) :
    SquareLower p β := by
  obtain ⟨c,s,t⟩ := island_slow (le_refl 2) (regular_bounds β) M
  have b' : 4*ε/β ≤ 1 := (div_le_iff₀ v).mpr (by linarith)
  refine Rare.square_lower p₀ p₁ (by positivity) b'
    (show 0 < c/(2*L) by positivity) ?_
  obtain ⟨n,u⟩ := eventually_atTop.1 (k.and t)
  filter_upwards [eventually_ge_atTop ((n+1)*L)] with w h
  have a : n+1 ≤ w/L := (Nat.le_div_iff_mul_le l).mpr h
  have y : L ≤ w := (Nat.le_mul_of_pos_left _ (by omega)).trans h
  obtain ⟨g,j⟩ := u (w/L-1) (by omega)
  exact g.probability b v r (fill l y).1 j (logical_scale l y s.le)

theorem of_patterns (l : 0 < L) (b : 0 ≤ B) (o : 0 < ε)
    (k : ∀ᶠ n : ℕ in atTop, Pattern n M L B ε) : SubcriticalHeisenberg :=
  random_of_lower (show 0 < 4*(B+ε) by positivity)
    (fun _ p₀ p₁ _ t => pattern_lower l b o k (lt_of_lt_of_le (by positivity) t) t p₀ p₁.le)

end Chiral
end Magnets
