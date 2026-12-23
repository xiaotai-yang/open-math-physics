import LocalExpectations.ProgramBounds

/-!
# Propositions 1 and 2 for the machine, from local rules

`propositionTwo_of_rules` proves `PropositionTwo R k b` from `LocalAnalysis R k b` (Rules.lean). The rules
are used with an accuracy that is better by the factor `256 · 8^k`, and with the exponent `ξ / (2 k + 4)` in
the place of `ξ`. The calculation is `Rules.exists_implementations` (ProgramBounds.lean).
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

/-- The parameters of Proposition 2: the side of the torus, the precision of the input, and the accuracy. -/
structure Params where
  L : ℕ
  neZero : NeZero L
  p : ℕ
  η : ℝ
  pos : 0 < η
  le : η ≤ 1 / 4

instance (t : Params) : NeZero t.L := t.neZero

/-- The size of the problem in Proposition 2. -/
def Params.size (t : Params) : ℝ := 2 ^ t.p * (2 * (t.L : ℝ) ^ 2) / t.η

theorem Params.le_size (t : Params) : (2 : ℝ) ^ t.p * (t.L : ℝ) ^ 2 ≤ t.size := by
  have h1 := t.pos
  have h2 := t.le
  rw [size, le_div_iff₀ h1]
  have h3 : (0 : ℝ) ≤ 2 ^ t.p * (t.L : ℝ) ^ 2 := by positivity
  nlinarith

theorem Params.one_le_side (t : Params) : (1 : ℝ) ≤ (t.L : ℝ) ^ 2 := one_le_sq_side t.L

theorem Params.sq_side_le (t : Params) : (t.L : ℝ) ^ 2 ≤ t.size :=
  (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)).trans t.le_size

theorem Params.two_pow_le (t : Params) : (2 : ℝ) ^ t.p ≤ t.size :=
  (le_mul_of_one_le_right (by positivity) t.one_le_side).trans t.le_size

theorem Params.one_le_size (t : Params) : 1 ≤ t.size := t.one_le_side.trans t.sq_side_le

/-- The size for a better accuracy `η / c`. -/
theorem Params.size_div (t : Params) {c : ℝ} (hc : 0 < c) :
    2 ^ t.p * (2 * (t.L : ℝ) ^ 2) / (t.η / c) = c * t.size := by
  have := t.pos.ne'
  rw [size]
  field_simp

/-- **Propositions 1 and 2 from rules for local computations.** -/
theorem propositionTwo_of_rules {R k : ℕ} {b : ℝ} (hA : LocalAnalysis R k b) : PropositionTwo R k b := by
  obtain ⟨Λ, hΛ⟩ := hA
  refine ⟨Λ, fun ζ hζ => ?_⟩
  -- a smaller exponent
  obtain ⟨ξ, hξ, hξζ⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ((2 * k + 4 : ℕ) : ℝ) * ξ ≤ ζ := by
    refine ⟨ζ / (2 * k + 4 : ℕ), by positivity, le_of_eq ?_⟩
    field_simp
  obtain ⟨C, hC⟩ := hΛ ξ hξ
  -- the rules with a better accuracy
  have hc1 : (1 : ℝ) ≤ 256 * 8 ^ k := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have hc0 : (0 : ℝ) < 256 * 8 ^ k := by linarith
  have hR (t : Params) := hC t.L t.p (t.η / (256 * 8 ^ k)) (div_pos t.pos hc0)
    ((div_le_self t.pos.le hc1).trans t.le)
  choose 𝓡 hd hcost hD using hR
  have hbound {f : Params → ℝ} (hf0 : ∀ t, 0 ≤ f t)
      (h : ∀ t, f t ≤ C * (2 ^ t.p * (2 * (t.L : ℝ) ^ 2) / (t.η / (256 * 8 ^ k))) ^ ξ) :
      PowBound Params.size ξ 1 f := by
    refine ⟨C * (256 * 8 ^ k) ^ ξ, fun t => ⟨hf0 t, (h t).trans (le_of_eq ?_)⟩⟩
    rw [t.size_div hc0, Real.mul_rpow hc0.le (zero_le_one.trans t.one_le_size), Nat.cast_one, one_mul,
      mul_assoc]
  have bb : PowBound Params.size ξ 1 fun _ => (⌈b⌉₊ : ℝ) :=
    (PowBound.const (Nat.cast_nonneg _)).mono_exp Params.one_le_size hξ.le zero_le_one
  have bd : PowBound Params.size ξ 1 fun t => ((𝓡 t).d / (t.L : ℝ) ^ 2 : ℝ) := by
    refine hbound (fun t => by positivity) fun t => ?_
    rw [div_le_iff₀ (zero_lt_one.trans_le t.one_le_side)]
    calc _ ≤ _ := hd t
      _ = _ := by ring
  obtain ⟨K, hK⟩ := Rules.exists_implementations hξ hξζ Params.pos Params.le 𝓡 Params.le_size bb bd
    (hbound (fun t => Nat.cast_nonneg _) hcost) (hbound (fun t => by positivity) hD)
  exact ⟨K, fun L _ p η hη hη4 => hK ⟨L, inferInstance, p, η, hη, hη4⟩⟩

end LocalExpectations
