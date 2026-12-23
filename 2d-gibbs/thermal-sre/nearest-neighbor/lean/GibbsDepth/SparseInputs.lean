import GibbsDepth.SparseExpansion
import GibbsDepth.FastInputs

/-!
# The two inputs of the sparse expansion of the kernel projection

This file contains definitions only.

* `ThermalExpansions q r₀`, a statement that is NOT proved yet. Every list of thermal corrections `corr j Z` of lengths between
  `E ^ γ` and `E` in a box has an `Expansion`, with overhead `E ^ κ`, with `C₂ log E` digits for every record, and with
  the weight `E ^ (-C₃)` for every record. The number of digits does not depend on `C₃`.
* `sparseWeak p c : WeakData q`, the result of the change of scale: the property of one weak gate `g` that is used in
  `FastPhases`. The change `g - 1` is a `SeriesBlock`: up to an error `e ^ (-E ^ 2)` it is a series `∑_{n ≥ 0} y r ^ n`
  of two exact blocks of cost `ℓ ^ p` at the scale `e ^ (-c ℓ log ℓ)`. `SeriesBlock.of_hasBlock` and
  `SeriesBlock.mul_inv` give the two cases that are used.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open LengthSteps Restoration WordPhase

/-! ### Weak gates of the change of scale -/

/-- **Series of two blocks.** Up to the error `δ` the operator `A` is the series `∑_{n ≥ 0} y r ^ n`, where `y` and `r`
have exact blocks at the scale `ζ`, of depth at most `T` and with at most `S` blanks. An exact block of `A` is the case
`r = 0`, and `y (1 + r)⁻¹` the case of `-r`. -/
def SeriesBlock {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (T S : ℕ) (ζ δ : ℝ) (A : Op V q) : Prop :=
  ∃ y r : Op V q, HasBlock T S ζ y ∧ HasBlock T S ζ r ∧ ‖(∑' n : ℕ, y * r ^ n) - A‖ ≤ δ

/-- **The property of the weak gates.** The change `g - 1`, on the spins of `g`, is a series of two blocks of cost
`ℓ ^ p` at the scale `e ^ (-c ℓ log ℓ)`, with the error `e ^ (-E ^ 2)`. -/
def sparseWeak {q : ℕ} [NeZero q] (p : ℕ) (c : ℝ) : WeakData q := fun _ _ E ℓ g =>
  SeriesBlock (ℓ ^ p) (ℓ ^ p) (Real.exp (-(c * (ℓ * Real.log ℓ)))) (Real.exp (-E ^ 2)) (restrict g.supp (g.op - 1))

namespace SeriesBlock
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {T S : ℕ} {ζ δ δ' : ℝ} {A y r : Op V q}

theorem mono (h : SeriesBlock T S ζ δ A) {T' S' : ℕ} (hT : T ≤ T') (hS : S ≤ S') (hδ : δ ≤ δ') :
    SeriesBlock T' S' ζ δ' A := by
  obtain ⟨y, r, hy, hr, h⟩ := h
  exact ⟨y, r, hy.mono hT hS, hr.mono hT hS, h.trans hδ⟩

/-- A block of zero at any positive scale. -/
theorem hasBlock_zero (hq : 2 ≤ q) (hζ : 0 < ζ) : HasBlock (synthDepth q 1) 1 ζ (0 : Op V q) := by
  have h := HasBlock.of_norm_le hq (Z := (∅ : Finset V)) (A := (0 : Op V q)) (supportedOn_zero ∅) hζ (by simpa using hζ.le)
  rwa [card_empty, zero_add] at h

/-- **An exact block** is a series of two blocks. -/
theorem of_hasBlock (hq : 2 ≤ q) (h : HasBlock T S ζ A) : SeriesBlock (T + synthDepth q 1) (S + 1) ζ 0 A := by
  have h1 : 1 ≤ synthDepth q 1 := by
    rw [synthDepth, pow_one]; nlinarith [Nat.pos_of_ne_zero (NeZero.ne q)]
  refine ⟨A, 0, h.mono (by omega) (by omega), (hasBlock_zero hq h.pos).mono (by omega) (by omega), ?_⟩
  rw [tsum_eq_single 0 fun n hn => by rw [zero_pow hn, mul_zero]]
  simp

/-- **Products with an inverse.** `y (1 + r)⁻¹` for blocks of `y` and `r` at the scale `ζ / 2 ≤ 1 / 2`. -/
theorem mul_inv (hq : 2 ≤ q) (hy : HasBlock T S (ζ / 2) y) (hr : HasBlock T S (ζ / 2) r) (hζ : ζ ≤ 1) :
    SeriesBlock (T + 2) (S + 1) ζ 0 (y * (1 + r)⁻¹) := by
  have h1 : HasBlock (T + 1) (S + 1) ζ y := hy.mono_scale hq (by linarith [hy.pos])
  have h2 : HasBlock (T + 1) S (ζ / 2) (-r) := by
    have := hr.smul (c := -1) (by norm_num)
    rwa [norm_neg, norm_one, one_mul, neg_one_smul] at this
  have h3 : HasBlock (T + 2) (S + 1) ζ (-r) := h2.mono_scale hq (by linarith [hr.pos])
  have hnorm : ‖-r‖ < 1 := by
    rw [norm_neg]
    exact lt_of_le_of_lt hr.norm_le (by linarith)
  refine ⟨y, -r, h1.mono (by omega) le_rfl, h3, ?_⟩
  have hs := summable_geometric_of_norm_lt_one hnorm
  have h4 : (1 + r) * ∑' n : ℕ, (-r) ^ n = 1 := by
    have := mul_neg_geom_series (-r) hnorm
    rwa [sub_neg_eq_add] at this
  rw [hs.tsum_mul_left, Matrix.inv_eq_right_inv h4, sub_self, norm_zero]

end SeriesBlock

/-! ### Thermal gates -/

/-- The thermal corrections with the labels `(j, Z)` in a list. -/
def corrGates {L q r₀ : ℕ} [NeZero L] {b : ℝ} (G : Scales L r₀) (H : Interaction L q r₀ b)
    (l : List (ℕ × Finset (Site L))) : List (Gate (Site L) q) := l.map fun p => G.corr H rapid_F p.1 p.2

/-- **Sparse expansions of the thermal corrections, statement.** There are constants `C₂` (digits) and `K₀` (temperature) such that for every power
`γ` of the lengths, every overhead `κ`, every weight `C₃` and every accuracy `a₁` the following holds for large `E` with
`K₀ (1 + β J)³ ≤ log E`, if the base scale of the cells is `s ≤ E ^ (κ / 8)`. Let `l` be any list without repetitions of labels `(j, Z)` of thermal corrections with lengths
`r_j` between `E ^ γ` and `E`, with supports in the box of side `q ^ a ≤ E ^ 2` with the corner `o`. The box may be the
whole torus (`q ^ a ≥ L`, coordinates modulo `L`). Then the gates of `l`, in the order of `l`, have an `Expansion` with
depth `T ≤ E ^ κ` and blanks and radii `S ≤ E ^ κ`, at most `C₂ log E` digits, the weight `ζ ≤ E ^ (-C₃)` for every record,
and the error `e ^ (-a₁ E)`. -/
def ThermalExpansions (q r₀ : ℕ) [NeZero q] : Prop :=
  ∃ C₂ K₀ : ℝ, ∀ γ κ C₃ a₁ : ℝ, 0 < γ → 0 < κ → ∃ A : ℝ,
    ∀ (L : ℕ) [NeZero L] (J β E : ℝ) (H : Interaction L q r₀ J) (hβ : 0 ≤ β) (G : Scales L r₀) (o : Site L) (a : ℕ)
      (l : List (ℕ × Finset (Site L))),
      A ≤ E → K₀ * (1 + β * J) ^ 3 ≤ Real.log E → G.M = 10000 → K₀ * (1 + β * J) ≤ Real.log G.s →
      (G.s : ℝ) ≤ E ^ (κ / 8) → ((q ^ a : ℕ) : ℝ) ≤ E ^ 2 → q ^ a ≤ q * L →
      l.Nodup → (∀ p ∈ l, p.1 < G.p ∧ p.2 ∈ G.late p.1 ∧ E ^ γ ≤ G.len p.1 ∧ (G.len p.1 : ℝ) ≤ E ∧
        (G.corr (scaled H hβ) rapid_F p.1 p.2).supp ⊆ digitBox q a o) →
      ∃ (T S g b : ℕ) (ζ : ℝ), (T : ℝ) ≤ E ^ κ ∧ (S : ℝ) ≤ E ^ κ ∧ (b : ℝ) ≤ C₂ * Real.log E ∧ 0 ≤ ζ ∧
        ζ ≤ E ^ (-C₃) ∧ Nonempty (Expansion (corrGates G (scaled H hβ) l) o a T S g b ζ (Real.exp (-(a₁ * E))))

end GibbsDepth
