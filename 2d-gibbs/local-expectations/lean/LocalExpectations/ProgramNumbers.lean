import LocalExpectations.LocalNumbers

/-!
# The numbers of the programs

The numbers of a local computation (`LocalNumbers`) and the numbers of the programs that evaluate it: the
precisions `p₁`, `p₂` of the input, the sizes of the circuits and the distance `D` beyond which means
factorize.
-/

noncomputable section
open Matrix Finset GibbsDepth

namespace LocalExpectations

/-- **The other numbers of the programs**: the offsets `p₁`, `p₂` of the input (`InputShape`), the number
`q` of digits after the point, the numbers `l`, `order`, `tableBits`, `lowDigits` of the circuits
(`LocalSizes`), and the distance `D` of the queries. -/
structure ProgramNumbers where
  (p₁ p₂ q l order D tableBits lowDigits : ℕ)

/-- **The conditions on the numbers of the programs** for the precision `p` and the accuracy `η`. The
constants: `k` is the locality of the observables, `Rr` the radius around a digit that determines the steps
near it, `p₀` the precision of the rounded Hamiltonian, `cf` the number of digits of the label per site, `κT`
the smallest weight of a digit, and `Λ₀` the decay length of the branches. -/
structure ProgramNumbers.Fits (𝔭 : ProgramNumbers) (𝔫 : LocalNumbers) (R k Rr p₀ cf : ℕ) (b κT Λ₀ : ℝ)
    (p : ℕ) (η : ℝ) : Prop where
  ρ₀_ge : 2 * Rr ≤ 𝔫.ρ₀
  A₀_ge : 1 ≤ 𝔫.A₀
  ε_nonneg : 0 ≤ 𝔫.ε
  small : 8 * (𝔫.Λ ^ (k + 1) * 𝔫.ε + 𝔫.ε') ≤ η * κT
  far : Λ₀ * (k : ℝ) ^ 2 * Real.exp (-(𝔭.D / (k * Λ₀))) ≤ η
  -- the input
  p₀_le : p₀ ≤ 𝔭.p₁
  p₂_le : 𝔭.p₂ ≤ 𝔭.p₁
  -- the circuits
  bits : (8 * 𝔫.w + 1) ^ 2 * (cf + 2 ^ (3 * ballCard R + 1) * (𝔭.p₁ + ⌈b⌉₊ + 2)) ≤ 𝔭.tableBits
  digits : (8 * 𝔫.w + 1) ^ 2 * (2 ^ (3 * ballCard R + 1) * p) ≤ 𝔭.lowDigits
  A_le : 𝔫.A' ^ 𝔫.Nw ≤ 2 ^ 𝔭.l
  P_le : 8 * 𝔫.Λ ^ (k + 1) / κT ≤ 2 ^ 𝔭.l
  m_le : 𝔫.m ≤ 2 ^ 𝔭.l
  N_lt : 𝔫.Nw + 1 ≤ 2 ^ 𝔭.l
  digits_lt : 𝔭.lowDigits + 1 ≤ 2 ^ 𝔭.l
  order_ge : 𝔭.q + 7 + 4 * 𝔭.l + 3 ≤ (𝔭.p₁ + 1 - 𝔭.p₂) * (𝔭.order + 1)
  accuracy : 1 / 2 ^ 𝔭.q ≤ η

end LocalExpectations
