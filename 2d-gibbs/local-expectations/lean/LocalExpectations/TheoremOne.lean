import LocalExpectations.Machine
import LocalExpectations.Statement

/-!
# Theorem 1 at a fixed temperature: the statement

This file states the main result of *Classical estimation of local observables in two-dimensional quantum
Gibbs states* for a fixed value of `β J`. It contains only definitions. InputFormat.lean checks that the
input format can hold all data in question. The proof of the theorem is in other files.

**The problem.** There are `n = L²` qubits on the periodic square lattice `Site L`. The Hamiltonian, with
the inverse temperature included, is an interaction `H` of range `R` with the bound `b = β J` for the norms
at a site, `H.energy = ∑ Z, H.term Z`. The observable `O = observable x A` acts as a matrix `A` with
`‖A‖ ≤ 1` on `k` sites `x 0, …, x (k - 1)`, which may be far apart. We want the thermal mean `Tr (ρ O)` up
to an error `ε`. We are given a number `T` such that `𝒬_T O` is within `ε / 8` of the thermal mean in
operator norm. Here `𝒬_t` is the Gibbs dynamics of Chen, Kastoryano and Gilyén on observables, see
Model.lean.

**The input.** The memory of the machine (Machine.lean) holds in binary
* the real and imaginary parts of all entries of the local terms `H.term Z`, for the nonempty sets `Z` of
  diameter at most `R`, as matrices on the words of `Z`,
* the real and imaginary parts of the `4^k` entries of `A`,
* the two coordinates of each of the sites `x i`. The real numbers have `p` fractional binary digits, and
  each of them is within `2^{-p}` of the exact entry. So they need not be the matrices of an interaction of
  this class themselves. A `Layout` tells at which address each digit is stored. It can be chosen in any
  way. The rest of the memory is arbitrary at the start.

**The result.** For given `L`, `T` and `ε` there is one randomized program for all inputs. It writes a
number that is within `ε` of the thermal mean with probability at least `2 / 3`. The number of bit
operations is at most

  `C (n³ (1 + T) / ε²) (2 n (1 + T) / ε)^ξ`,

and the number `p` of digits is at most `C log (2 n (1 + T) / ε)`. The exponent `ξ > 0` is arbitrary. The
constant `C` depends only on `R`, `k`, `b` and `ξ`. This is `LocalEstimationAt R k b ξ`. Nothing is assumed
about the spectral gap of `H` or about the decay of correlations in `ρ`.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ENNReal

namespace LocalExpectations

/-! ### The data -/

/-- **The observable** that acts as the matrix `A` on the sites `x 0, …, x (k - 1)`, and as the identity on
all other sites. The entry between two words vanishes unless they agree on all other sites. -/
def observable {L k : ℕ} (x : Fin k → Site L) (A : Op (Fin k) 2) : Op (Site L) 2 :=
  open Classical in
  Matrix.of fun u v => if ∀ y, y ∉ Set.range x → u y = v y then A (fun i => u (x i)) (fun i => v (x i)) else 0

/-- The word on the whole lattice with the letters `u` on `Z` and the letter zero elsewhere. -/
def extendWord {L : ℕ} (Z : Finset (Site L)) (u : Z → Fin 2) : Word (Site L) 2 :=
  fun y => if h : y ∈ Z then u ⟨y, h⟩ else 0

/-- The sets on which the local terms act: the nonempty sets of diameter at most `R`. -/
abbrev Patch (L R : ℕ) := {Z : Finset (Site L) // Z.Nonempty ∧ DiamLE Z R}

/-- The names of the real numbers in the input: for every entry of the local terms and of the observable the
real part (`false`) and the imaginary part (`true`). -/
abbrev Entry (L R k : ℕ) :=
  ((Σ Z : Patch L R, (Z.1 → Fin 2) × (Z.1 → Fin 2)) ⊕ (Word (Fin k) 2 × Word (Fin k) 2)) × Bool

/-- The real part or the imaginary part of a complex number. -/
def part (im : Bool) (z : ℂ) : ℝ := if im then z.im else z.re

/-- **The real numbers in the input.** -/
def Entry.value {L R k : ℕ} [NeZero L] {b : ℝ} (H : Interaction L 2 R b) (A : Op (Fin k) 2) : Entry L R k → ℝ
  | (.inl ⟨Z, u, v⟩, im) => part im (H.term Z.1 (extendWord Z.1 u) (extendWord Z.1 v))
  | (.inr (u, v), im) => part im (A u v)

/-! ### The data in the memory -/

/-- **A layout of the input**: an address for every digit, with different addresses for different digits.
The real numbers have `w` digits. The two coordinates of the `k` sites are numbers below `L`, with as many
digits as `L`. -/
structure Layout (L R k w : ℕ) where
  /-- The addresses of the digits of the real numbers. -/
  entry : Entry L R k → Fin w → ℕ
  /-- The addresses of the digits of the first (`false`) and the second coordinate (`true`) of the sites. -/
  coord : Fin k × Bool → Fin L.size → ℕ
  injective : Function.Injective (Sum.elim (Function.uncurry entry) (Function.uncurry coord))

/-- **The memory `m` holds the data** `H`, `x`, `A`: every real number is stored with `p` fractional digits
and an error of at most `δ`, and the coordinates of the sites are exact. -/
structure Holds {L R k w : ℕ} [NeZero L] {b : ℝ} (lay : Layout L R k w) (p : ℕ) (δ : ℝ)
    (H : Interaction L 2 R b) (x : Fin k → Site L) (A : Op (Fin k) 2) (m : Mem) : Prop where
  entry : ∀ e, |m.fixed p (List.ofFn (lay.entry e)) - e.value H A| ≤ δ
  fst : ∀ i, m.nat (List.ofFn (lay.coord (i, false))) = (x i).1.val
  snd : ∀ i, m.nat (List.ofFn (lay.coord (i, true))) = (x i).2.val

/-- The number of digits of the real numbers in the input, with `p` fractional digits. There are enough
digits before the point for numbers of modulus at most `max b 1 + 1`. -/
def width (b : ℝ) (p : ℕ) : ℕ := p + ⌈b⌉₊ + 2

/-! ### The theorem -/

/-- **Theorem 1 at a fixed temperature**, for interactions of range `R` with `β J ≤ b`, observables on `k`
sites, and an exponent `ξ`. In words: for all `L`, `T` and `ε < 1 / 4` and for every layout of the input
there is a program `P` with at most `C (n³ (1 + T) / ε²) (2 n (1 + T) / ε)^ξ` bit operations, `n = L²`, such
that the following holds. If the memory holds `H`, `x` and `A` with `p ≤ C log (2 n (1 + T) / ε)` fractional
digits, and if the observable is within `ε / 8` of its thermal mean after the time `T`, then the number that
`P` writes at the addresses `out` is within `ε` of the thermal mean with probability at least `2 / 3`. -/
def LocalEstimationAt (R k : ℕ) (b ξ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (L : ℕ) [NeZero L] (T : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 4 →
    ∃ p : ℕ, (p : ℝ) ≤ C * Real.log (2 * (L : ℝ) ^ 2 * (1 + T) / ε) ∧
      ∀ lay : Layout L R k (width b p), ∃ (P : Program) (out : List ℕ) (r : ℕ),
        (P.cost : ℝ) ≤ C * (((L : ℝ) ^ 2) ^ 3 * (1 + T) / ε ^ 2) * (2 * (L : ℝ) ^ 2 * (1 + T) / ε) ^ ξ ∧
        ∀ (H : Interaction L 2 R b) (x : Fin k → Site L) (A : Op (Fin k) 2),
          Function.Injective x → A.IsHermitian → ‖A‖ ≤ 1 →
          relaxTime H.energy (energy_isHermitian H) (observable x A) (ε / 8) ≤ T →
          ∀ m : Mem, Holds lay p (1 / 2 ^ p) H x A m →
            2 / 3 ≤ prob (P.law m) {m' | |m'.fixed r out - thermalMean H.energy (observable x A)| ≤ ε}

/-- **Theorem 1 at every fixed temperature.** -/
def LocalEstimation : Prop := ∀ (R k : ℕ) (b ξ : ℝ), 0 < ξ → LocalEstimationAt R k b ξ

end LocalExpectations
