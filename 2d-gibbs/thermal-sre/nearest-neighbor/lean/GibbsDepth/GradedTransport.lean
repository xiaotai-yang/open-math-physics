import GibbsDepth.GradedBlocks
import GibbsDepth.LocalReplacementAux

/-!
# Lemma 26 in graded and constructive form (Sections 17.5 and 18.7)

A formal parameter `t` is put into the gates and the input densities (the grading of the change of
scale with circuits):
* a gate `e` of the patch becomes `g_e(t) = 1 + t^(d_e) (g_e - 1)`, with `d_e = 1` for the short
  gates (length below `X^(1/8)`) and `d_e = len e` for the long ones (`deg`, `gopT`, `gramT`);
* at a site `x` that is not a storage site, with the pure letter `P_x = |v_x⟩⟨v_x|`, the old basis is
  `P_x + t² (c₀ - P_x + σ H_w)` and the new density is `P_x + t² (τ' - P_x) + t³ σ' H_z`
  (`oldOne`, `newOne`); a storage site carries `1/q` and no label (`gsite`, `gdens`).

All objects are polynomials in `t`, written pointwise for complex `t` with their coefficient sequences.

**The construction (left version).** With `Ψ(A) = Tr_I(F A ξ)`, `E'_x A = Tr_x(A ξ_x)` and
`K'_x = 1 - F⁻¹ F_x̄` (the Gram matrix without the gates meeting `x`), the substitution
`A ↦ E'_x A + K'_x (A - E'_x A)` keeps `Ψ`. Starting from `A₀ = F⁻¹ F₋ - 1`, the sites of depth
`< r_j` are cleared modulo `t^n₀` by sweeps (or by the closed form `P(F)⁻¹ P(F A)` with
`P = Tr_{depth < r_j}(· ξ)`). At the level `j` the terms of degree at most `θ_j = κ' j` are kept and
the others continue (stopping by degree). The kept terms of a level are supported in
a thin shell of the rim, and after a partial expectation each history term meets fewer than `κ'`
short gates, so its support has at most `X^(1/2)` sites; a nonempty kept term has degree at least
`c X^(7/8)`, which pays for the dual functionals. The circuits use a counter for the degree, so the
projections by degree have scale one.

* `GradedTransportStatement` (a definition, NOT proved yet): the corrected densities `Ω_t(z)`, the identity modulo `t^n₀`, the
  format of `transport` at `t = 1`, the real coordinates `C_t(z, w)` in the graded old basis (a
  polynomial), and blocks of the diagonal operator `C_t - 1` on the label registers for every
  `|t| ≤ X^λ`. The depth of the gate blocks carries a common factor `F` that does not enter the work.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace GradedTransport
open Transport ProductLaws LocalReplacement

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {E : Type*}

/-! ### Graded gates and densities -/

/-- The degree of a gate: one for a short gate, its length for a long gate. -/
def deg (X : ℕ) (len : E → ℕ) (e : E) : ℕ :=
  if (len e : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ) then 1 else len e

/-- The size bound of Eq. (422) for a gate of length `r`. -/
def gateBound (c : ℝ) (X r : ℕ) : ℝ :=
  if (r : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ) then (X : ℝ) ^ (-100 : ℝ) else Real.exp (-c * r * Real.log X)

/-- The graded product `∏ (1 + t^(d_e) (g_e - 1))` at a complex `t`. -/
def gopT (gate : E → Gate V q) (len : E → ℕ) (X : ℕ) (l : List E) (t : ℂ) : Op V q :=
  (l.map fun e => 1 + (t ^ deg X len e) • ((gate e).op - 1)).prod

/-- The graded Gram matrix `G♯(t) G(t)`, where `G♯(t) = G(t̄)†` has the adjoint coefficients. -/
def gramT (gate : E → Gate V q) (len : E → ℕ) (X : ℕ) (l : List E) (t : ℂ) : Op V q :=
  (gopT gate len X l (star t))ᴴ * gopT gate len X l t

/-- The projection on the pure letter `v x`. -/
def pureP (v : V → Fin q) (x : V) : Matrix (Fin q) (Fin q) ℂ := Matrix.single (v x) (v x) 1

/-- The graded old basis `P + t² (c₀ - P + σ H_w)`. -/
def oldOne (v : V → Fin q) (c₀ : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (x : V) (w : Fin q × Fin q)
    (t : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  pureP v x + t ^ 2 • (c₀ x - pureP v x + (σ : ℂ) • simplex w)

/-- The graded new density `P + t² (τ' - P) + t³ σ' H_z`. -/
def newOne (v : V → Fin q) (τ' : V → Matrix (Fin q) (Fin q) ℂ) (σ' : ℝ) (x : V) (z : Fin q × Fin q)
    (t : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  pureP v x + t ^ 2 • (τ' x - pureP v x) + (t ^ 3 * σ') • simplex z

/-- The one-site matrices of the input on `I`: `1/q` on the storage sites `U`, the labelled family
`one` elsewhere. -/
def gsite (U I : Finset V) (one : V → Fin q × Fin q → ℂ → Matrix (Fin q) (Fin q) ℂ)
    (z : I → Fin q × Fin q) (t : ℂ) (x : V) : Matrix (Fin q) (Fin q) ℂ :=
  if x ∈ U then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) else
    if h : x ∈ I then one x (z ⟨x, h⟩) t else 1

/-- The product input on `I`. -/
def gdens (U I : Finset V) (one : V → Fin q × Fin q → ℂ → Matrix (Fin q) (Fin q) ℂ)
    (z : I → Fin q × Fin q) (t : ℂ) : Op V q :=
  prodDens I (gsite U I one z t)

/-- The value at `t` of a polynomial of degree below `N` with coefficients `A`. -/
def evalP {M : Type*} [AddCommMonoid M] [Module ℂ M] (N : ℕ) (A : ℕ → M) (t : ℂ) : M :=
  ∑ n ∈ range N, t ^ n • A n

/-- The labels stored on a register of two spins per site. -/
def lab {I : Finset V} (r : Word (I × Fin 2) q) : I → Fin q × Fin q := fun x => (r (x, 0), r (x, 1))

/-! ### The main statement -/

/-- **Lemma 26 in graded and constructive form (Lemma 32)**, as a statement. For the patch data of
`transport`, with exact blocks of the gate deviations (depth `F T`, work `T`), storage sites `U` off
the rim, the graded old basis and the graded new densities (`oldOne`, `newOne`) near the pure
letters `v`:
* (a) the corrected densities `Ω_t(z) = ∑_{n<N} tⁿ Ωc z n` are Hermitian polynomials on `I`, and
  `Tr_I(Ω_t(z) F_t) - Tr_I(ξ_t(z) F₋,t)` is a polynomial that vanishes to the order `n₀ = ⌊a X⌋`;
* (b) at `t = 1` they have the format of `transport`: corrections on sets `S α` of the rim, off `U`,
  with `∑ e^(X^(1/8) |S α|) b α ≤ X^(-10)`;
* (c) their coordinates `C_t(z, w) = ∑_{n<N} tⁿ Cc z w n` in the graded old basis are a polynomial
  with real coefficients, and the coefficient of `tⁿ` is a sum of functions of at most
  `n + X^(3/4)` old labels off the storage sites (needed for the `k`-wise independent old labels
  and for the exact average over the old seed); (e) `C_0 = 1`;
* (d) for every `|t| ≤ X^λ` the diagonal operator `C_t - 1` on the registers of the new and the old
  labels has a block at the scale `1/100`, with work polynomial in `X` and the work `T` of the gate
  blocks, and depth `F` times such a polynomial.
The constants depend only on `q`, `C` and `c`. -/
def GradedTransportStatement (q : ℕ) [NeZero q] : Prop :=
  2 ≤ q → ∀ C c : ℝ, 1 ≤ C → 0 < c →
    ∃ (X₀ : ℕ) (a lam : ℝ) (K : ℕ), 0 < a ∧ 0 < lam ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Type} {dist : V → V → ℕ} {X : ℕ}
      {gate : E → Gate V q} {len : E → ℕ} {l : List E} {mark : E → Prop} [DecidablePred mark]
      {D I U : Finset V} {F T : ℕ} {v : V → Fin q} {c₀ τ' : V → Matrix (Fin q) (Fin q) ℂ}
      {σ σ' : ℝ} {m : ℕ} {a₀ : I → Fin q × Fin q},
      X₀ ≤ X → 1 ≤ F →
      (∀ x y z, dist x z ≤ dist x y + dist y z) →
      (∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2) →
      WeakList dist C c X gate len l →
      (∀ e ∈ l, mark e → (gate e).supp ⊆ near dist D (C * len e)) →
      (#D : ℝ) ≤ C * X ^ 2 → near dist D X ⊆ I → (Fintype.card V : ℝ) ≤ C * X ^ 4 →
      (∀ x ∈ U, x ∈ near dist D ((X : ℝ) / 8) ∨ x ∉ near dist D X) →
      (∀ e ∈ l, HasBlock (F * T) T (gateBound c X (len e))
        (restrict (gate e).supp ((gate e).op - 1))) →
      (∀ x ∈ I, x ∉ U → ‖c₀ x - pureP v x‖ ≤ (X : ℝ) ^ (-20 : ℝ) ∧
        ‖τ' x - pureP v x‖ ≤ (X : ℝ) ^ (-20 : ℝ)) →
      (∀ x : I, τ' x = nextCenter m (fun y : I => c₀ y) σ a₀ x) →
      (∀ x, (c₀ x).IsHermitian ∧ trace (c₀ x) = 1) →
      0 < σ → σ ≤ 1 → Real.log (1 / σ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) →
      0 < σ' → σ' ≤ (X : ℝ) ^ (-20 : ℝ) * σ →
      (X : ℝ) ^ 3 ≤ (q : ℝ) ^ m → (q : ℝ) ^ m ≤ (X : ℝ) ^ 5 →
      ∃ (N : ℕ) (Ωc : (I → Fin q × Fin q) → ℕ → Op V q)
        (Cc : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℕ → ℂ)
        (𝒜 : Type) (_ : Fintype 𝒜) (S : 𝒜 → Finset V) (b : 𝒜 → ℝ)
        (W : 𝒜 → (I → Fin q × Fin q) → Op V q),
        -- (a) Hermitian polynomials on `I`, and the trace identity modulo `t ^ n₀`
        (∀ z n, SupportedOn I (Ωc z n) ∧ (Ωc z n).IsHermitian) ∧
        (∀ z, ∃ (N' : ℕ) (R : ℕ → Op V q), (∀ n < ⌊a * X⌋₊, R n = 0) ∧ ∀ t : ℂ,
          ptrace I (evalP N (Ωc z) t * gramT gate len X l t) -
              ptrace I (gdens U I (newOne v τ' σ') z t *
                gramT gate len X (l.filter fun e => ¬ mark e) t) = evalP N' R t) ∧
        -- (b) the value at `t = 1`: the format of `transport`
        (∀ α, S α ⊆ I ∧ Disjoint (S α) U ∧ (#(S α) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) ∧ 0 ≤ b α) ∧
        ∑ α, Real.exp ((X : ℝ) ^ (1 / 8 : ℝ) * #(S α)) * b α ≤ (X : ℝ) ^ (-10 : ℝ) ∧
        (∀ z, (∀ α, (W α z).IsHermitian ∧ SupportedOn (S α) (W α z) ∧ ‖W α z‖ ≤ b α) ∧
          evalP N (Ωc z) 1 = gdens U I (newOne v τ' σ') z 1 +
            ∑ α, W α z * prodDens (I \ S α) (gsite U I (newOne v τ' σ') z 1)) ∧
        -- (c) the coordinates in the graded old basis, with real coefficients
        (∀ z (t : ℂ), ∑ w, ((plaw q m a₀ w : ℂ) * evalP N (Cc z w) t) •
          gdens U I (oldOne v c₀ σ) w t = evalP N (Ωc z) t) ∧
        (∀ z w n, star (Cc z w n) = Cc z w n) ∧
        -- (c'') the coefficient of `tⁿ` is a sum of functions of at most `n + X^(3/4)` old labels
        (∀ z (n : ℕ), ∃ (ι : Type) (_ : Fintype ι) (Tl : ι → Finset I)
          (f : ι → (I → Fin q × Fin q) → ℂ),
          (∀ i, (#(Tl i) : ℝ) ≤ n + (X : ℝ) ^ (3 / 4 : ℝ) ∧ (∀ x ∈ Tl i, (x : V) ∉ U) ∧
            ∀ w w', (∀ x ∈ Tl i, w x = w' x) → f i w = f i w') ∧
          ∀ w, Cc z w n = ∑ i, f i w) ∧
        -- (e) the value at `t = 0`
        (∀ z w, Cc z w 0 = 1) ∧
        -- (d) blocks of the coordinates on the label registers
        ∀ t : ℂ, ‖t‖ ≤ (X : ℝ) ^ lam →
          HasBlock (F * (K * (X + T + 1) ^ K)) (K * (X + T + 1) ^ K) (1 / 100)
            (diagonal fun r : Word ((I × Fin 2) ⊕ (I × Fin 2)) q =>
              evalP N (Cc (lab fun i => r (Sum.inl i)) (lab fun i => r (Sum.inr i))) t - 1)

end GradedTransport
end GibbsDepth
