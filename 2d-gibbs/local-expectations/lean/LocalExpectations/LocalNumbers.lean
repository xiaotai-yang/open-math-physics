import LocalExpectations.BranchGatesList
import LocalExpectations.BranchFamilies
import LocalExpectations.InputFamily
import LocalExpectations.MeasurementSetup

/-!
# The numbers of a local computation

`exists_branch_localMeans` (BranchLocalMeans.lean) says that all local means in the branches of the
measurement are local computations. It holds for all numbers that satisfy certain inequalities. This file
contains only the definitions.

* `LongGateWords`: the statement that the gates of the long stages are one plus a small word sum.
* `LocalNumbers`: the numbers that can be chosen.
* `LocalNumbers.Fits`: the inequalities. The conditions `LocalNumbers.FitsLong` for the long gates are needed
  only if there are long stages, and the condition for the omitted stages only if stages are omitted. -/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations
open BranchVector InputShape

/-- **The long gates are one plus a small word sum.** This is the result about the evolution in blocks, with
the constants `κ` for the weight `Λ` and `C` for the sizes. The families may have any type, since only their
values matter. -/
def LongGateWords (r₀ M : ℕ) (b κ C : ℝ) : Prop :=
  ∀ {L : ℕ} [NeZero L] {𝒳 : Bits L} {ε₀ : ℝ} (Hf : InputHam 𝒳 2 r₀ b ε₀) (G : Scales L r₀), G.M = M →
    ∀ {E j₁ j : ℕ} {Λ μ : ℝ}, j₁ ≤ j → j + 1 ≤ G.p → G.side (j + 1) ≤ E →
      C * (1 + Real.log E) ^ 2 ≤ G.side j₁ → ε₀ * (E : ℝ) ^ 10 ≤ 1 → 1 ≤ Λ → Λ ≤ Real.exp (κ * G.side j₁) →
      0 < μ → μ * (E : ℝ) ^ 130 ≤ 1 → ∀ {d : ℕ} {A ε : ℝ} {F : List (List (GateFam 𝒳 Spins.pos 2 d A ε))},
        (∀ x, layersAt F x = liftLayers (G.lengthLayers (Hf.H x) j)) → ∀ l ∈ F, ∀ g ∈ l,
          NearWords 𝒳 Spins.pos (1201 * G.side j₁) (Real.exp (C * (G.side j₁ : ℝ) ^ 2)) Λ μ
            (Real.exp (-G.side j₁)) ((E : ℝ) ^ 130 * μ) (Real.exp (-E)) fun x => (g.gate x).op - 1

/-- **The numbers of a local computation.** The stages `j < j₁` are short, `j₁ ≤ j < j₂` are long. The
observable acts on at most `x₀` spins. The other numbers are those of `exists_branchMean`: `d`, `A` for the
short gates, `ℓ`, `r`, `kc` for the normal form, `ρ₀`, `A₀`, `Λ`, `μ`, `P`, `M`, `δ` for the letters and word
sums before the conjugation, `ρ'`, `A'` for the letters after it, `Rn`, `n` for the near list, `Nw`, `w`, `m`
for the words and the grid. The offset `p₃` gives the influence `(1/2)^(p₂ - p₃)` of the low digits, and `E`
bounds the sides of the long gates. -/
structure LocalNumbers where
  (x₀ j₁ j₂ p₃ d ℓ r kc ρ₀ ρ' Rn n Nw w m E : ℕ)
  (A A₀ A' Λ μ P M δ ε ε' : ℝ)

/-- The number of layers in the list of a branch, if the stages below `j` are kept. The numbers `c₁`, `c₂` of
colours belong to the passes. -/
def layerCount (c₁ c₂ j : ℕ) : ℕ := 256 * j + c₁ + c₂ + 6422

/-- The number of the table gates of one layer whose sets of sites contain a given site. -/
def tableOverlap (ρ : ℕ) : ℕ := 3 * (22 * ρ + 1) ^ 2

/-- The bound for the number of gates in one layer on a torus of side `L`. -/
def layerSize (p L : ℕ) : ℕ := 3 * (p + 1) * L ^ 2

namespace LocalNumbers

/-- **The conditions on the numbers of the long gates.** -/
structure FitsLong (𝔫 : LocalNumbers) {L R : ℕ} (G : Scales L R) (p p₂ : ℕ) (κw Cw : ℝ) : Prop where
  side_le : G.side 𝔫.j₂ ≤ 𝔫.E
  side_ge : Cw * (1 + Real.log 𝔫.E) ^ 2 ≤ G.side 𝔫.j₁
  low : lowBound R p p₂ * (𝔫.E : ℝ) ^ 10 ≤ 1
  Λ_le : 𝔫.Λ ≤ Real.exp (κw * G.side 𝔫.j₁)
  μ_le : 𝔫.μ * (𝔫.E : ℝ) ^ 130 ≤ 1
  ρ₀_ge : 1201 * G.side 𝔫.j₁ ≤ 𝔫.ρ₀
  A₀_ge : Real.exp (Cw * (G.side 𝔫.j₁ : ℝ) ^ 2) ≤ 𝔫.A₀
  P_ge : Real.exp (-G.side 𝔫.j₁) ≤ 𝔫.P
  M_ge : (𝔫.E : ℝ) ^ 130 * 𝔫.μ ≤ 𝔫.M
  δ_ge : Real.exp (-𝔫.E) ≤ 𝔫.δ

/-- **All conditions on the numbers.** Here `b` is the strength of the Hamiltonians, `Q`, `K`, `c` are the
constants of the branches, and `ξ = Q (22 ρ)⁹` is the decay length. The input has the precision `p` and the
offset `p₂`. -/
structure Fits (𝔫 : LocalNumbers) (𝒩 : MeasurementNumbers) {L R : ℕ} (G : Scales L R) (b : ℝ) (Q K : ℕ)
    (c : ℝ) (p p₂ : ℕ) (κw Cw ξ : ℝ) : Prop where
  -- the stages
  j_le : 𝔫.j₁ ≤ 𝔫.j₂
  j_le_p : 𝔫.j₂ ≤ G.p
  -- the short gates
  p₃_le : 𝔫.p₃ ≤ p₂
  low_short : lowBound R p 𝔫.p₃ * (famConst R 10000 𝒩.s b * (10000 ^ 2 * G.len 𝔫.j₁) ^ 2) ≤ 1
  d_stage : famDiam 10000 * G.len (𝔫.j₁ - 1) ≤ 𝔫.d
  d_table : 22 * 𝒩.ρ ≤ 𝔫.d
  two_le_A : 2 ≤ 𝔫.A
  A_ge : Real.exp (famConst R 10000 𝒩.s b * (1 + b) * (10000 ^ 2 * G.len 𝔫.j₁) ^ 3) ≤ 𝔫.A
  -- the normal form
  r_ge : Q * G.len 𝔫.j₁ + (𝒩.c₁ + 𝒩.c₂ + 6) * (22 * 𝒩.ρ) ≤ 𝔫.r
  one_le_ℓ : 1 ≤ 𝔫.ℓ
  ℓ_ge : 4 * 𝔫.d + 2 * 𝔫.r ≤ 𝔫.ℓ
  kc_ge : layerCount 𝒩.c₁ 𝒩.c₂ 𝔫.j₁ * (crowdBound (tableOverlap 𝒩.ρ) 𝔫.ℓ 𝔫.d + 1) ≤ 𝔫.kc
  low : 𝔫.A ^ (108 * 𝔫.kc + 36) * ((1 / 2) ^ (p₂ - 𝔫.p₃) * 𝔫.A) ≤ Real.exp (-(𝔫.ℓ / (3 * ξ))) / 20
  -- the letters
  A₀_nonneg : 0 ≤ 𝔫.A₀
  ρ'_ge : 𝔫.ρ₀ + 2 * (𝔫.kc * patchDiam 𝔫.ℓ 𝔫.d) ≤ 𝔫.ρ'
  ρ'_ge' : patchDiam 𝔫.ℓ 𝔫.d + 2 * (𝔫.kc * patchDiam 𝔫.ℓ 𝔫.d) ≤ 𝔫.ρ'
  A'_ge : 𝔫.A₀ * 𝔫.A ^ conjExp 𝔫.kc 𝔫.ℓ 𝔫.d 𝔫.ρ₀ ≤ 𝔫.A'
  A'_ge' : 𝔫.A ^ (45 * 𝔫.kc + 15 + conjExp 𝔫.kc 𝔫.ℓ 𝔫.d (patchDiam 𝔫.ℓ 𝔫.d)) / corrBound 4 𝔫.d 𝔫.ℓ ξ ≤ 𝔫.A'
  one_le_A' : 1 ≤ 𝔫.A'
  one_lt_Λ : 1 < 𝔫.Λ
  μ_pos : 0 < 𝔫.μ
  μ_le_one : 𝔫.μ ≤ 1
  δ_nonneg : 0 ≤ 𝔫.δ
  P_ge : corrBound 4 𝔫.d 𝔫.ℓ ξ * 𝔫.Λ ≤ 𝔫.P
  M_ge : 𝔫.μ ≤ 𝔫.M
  -- the long gates, if there are any
  long : 𝔫.j₁ < 𝔫.j₂ → 𝔫.FitsLong G p p₂ κw Cw
  -- the near list
  n_ge : layerCount 𝒩.c₁ 𝒩.c₂ 𝔫.j₂ * (tableOverlap 𝒩.ρ * (𝔫.x₀ * (16 * (1 + (𝔫.Rn + (K * G.len 𝔫.j₂ +
    (𝒩.c₁ + 𝒩.c₂ + 6) * (22 * 𝒩.ρ)))) ^ 2))) ≤ 𝔫.n
  n_P : 𝔫.n * (𝔫.P + 𝔫.δ) ≤ 1 / 8
  n_M : 𝔫.n * 𝔫.M ≤ 1 / 2
  -- the words and the grid
  one_le_w : 1 ≤ 𝔫.w
  ρ'_le_w : 𝔫.ρ' ≤ 4 * 𝔫.w
  m_ge : 4 * (1 / 𝔫.μ) ^ 𝔫.Nw *
    (2 ^ (2 * (4 * (2 * 𝔫.ρ' + 1) ^ 2) * (4 * 𝔫.ρ' * 𝔫.Nw / 𝔫.w)) : ℕ) ≤ 𝔫.m
  -- the errors: the words, the distant gates, and the omitted stages, if there are any
  ε_ge : 16 * (𝔫.n * 𝔫.δ + (1 / 𝔫.Λ) ^ (𝔫.Nw + 1)) ≤ 𝔫.ε
  ε'_ge : 48 * (layerCount 𝒩.c₁ 𝒩.c₂ 𝔫.j₂ * layerSize G.p L : ℕ) * (2 + 3 * 𝔫.x₀) *
    Real.exp (-(𝔫.Rn / ξ)) ≤ 𝔫.ε'
  ε'_ge' : 𝔫.j₂ < G.p → 64 * (256 * G.p * layerSize G.p L : ℕ) *
    Real.exp (-(c * (G.len 𝔫.j₂ * Real.log (G.len 𝔫.j₂)))) ≤ 𝔫.ε'
  ε'_nonneg : 0 ≤ 𝔫.ε'
  ε'_le : 𝔫.ε' ≤ 1

end LocalNumbers

end LocalExpectations
