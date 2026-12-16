import Gibbs.Recovery.Tails

/-!
# The damped strip estimate

The unrestricted norm bound in the interior can depend on the dimension.
The final estimate depends only on the edge data.
-/
noncomputable section
open Complex Set
namespace Gibbs.Recovery

lemma remove_mask {a : ℝ} (ha : 0 ≤ a) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    {y : ℂ} (hy : ‖y‖ ≤ 1) :
    |(mask a x * y).re - y.re| ≤ a := by
  rw [← Complex.sub_re, ← sub_one_mul]
  apply (abs_re_le_norm _).trans
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) hy).trans
  rw [mask_real, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  exact mask_near ha hx

theorem strip_damped {f : ℂ → ℂ} (hd : Differentiable ℂ f) (he : f 1 = f 0)
    (hf : (f 0).im = 0) (h₀ : ‖f 0‖ ≤ 1) (h₁ : ‖f (1/2)‖ ≤ 1)
    {M b L s : ℝ} (hm : 0 ≤ M) (hl : 1 ≤ L) (hs : 1 ≤ s) (hb : 0 ≤ b)
    (hmf : ∀ z : ℂ, z.re ∈ Icc (0:ℝ) 1 → ‖f z‖ ≤ M)
    (short : ∀ x : ℝ, x = 0 ∨ x = 1 → ∀ t : ℝ, |t| ≤ s →
      ‖f (x + t*I)‖ ≤ 2 ∧ |(f (x + t*I)).im| ≤ b * |t|)
    (long : ∀ x : ℝ, x = 0 ∨ x = 1 → ∀ t : ℝ, s ≤ |t| →
      ‖f (x + t*I)‖ ≤ Real.exp (L * |t|)) :
    |(f (1/2) - f 0).re| ≤ b + 4 * price L s := by
  have ha := price_pos hl hs
  let g := fun z => mask (price L s) z * f z
  have hg : Differentiable ℂ g := (mask_diff _).mul hd
  have e : g 1 = g 0 := by simp [g, he, mask_end]
  have r : (g 0).im = 0 := by simp only [g, mask_zero, mul_im, ofReal_im, hf, zero_mul, mul_zero, zero_add]
  have m (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) 1) : ‖g z‖ ≤ M := by
    dsimp [g]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mask_contract ha.le hz)).trans (hmf z hz)
  have p := strip_real hg e r hm (show 0 < b+2*price L s by positivity) m
  have edges (x : ℝ) (hx : x = 0 ∨ x = 1) (t : ℝ) :
      |(g (x+t*I)).im| ≤ (b + 2*price L s)*|Real.sinh (Real.pi*t)| := by
    let z := (x:ℂ)+t*I
    have k : z.re ∈ Icc (0:ℝ) 1 := by rcases hx with rfl|rfl <;> simp [z]
    have j : z.im = t := by simp [z]
    rcases le_total |t| s with h|h
    · have a := short x hx t h
      simpa only [j] using edge_small hl hs hb z (f z) k a.1 (by rw [j];exact a.2)
    · simpa only [j] using edge_large hl hs hb z (f z) k (by rw [j];exact h)
        (by rw [j];exact long x hx t h)
  have q := p edges
  have u := remove_mask ha.le (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp) h₀
  have v := remove_mask ha.le (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) h₁
  rw [ofReal_zero] at u
  rw [ofReal_div, ofReal_one, ofReal_ofNat] at v
  change |(g 0).re - (f 0).re| ≤ _ at u
  change |(g (1/2)).re - (f (1/2)).re| ≤ _ at v
  rw [Complex.sub_re, abs_le] at q ⊢
  rw [abs_le] at u v
  constructor <;> linarith

end Gibbs.Recovery
