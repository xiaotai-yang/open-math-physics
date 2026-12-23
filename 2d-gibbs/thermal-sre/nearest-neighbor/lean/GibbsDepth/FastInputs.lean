import GibbsDepth.LocalUpdatesEnsemble

/-!
# The two inputs for the sharp depth on large tori

This file contains definitions only, and the monotonicity of `PhaseCircuits`. Both statements are open, see
`SharpReduction.lean`. `CircuitAmplitudes` and `FastPhases` are the two statements from which `FastUpdates.lean` proves Proposition 2 for all tori of side
`L ≥ C₀ R`, where `R = E / log (2 + E)` and `E = log (2 L / ε)`.

* `CircuitAmplitudes q r₀ W`, input (a). At a length `ℓ` between `E ^ γ` and `E ^ (2 γ)` the operator `V V†`,
  with the thermal corrections of the lengths up to `ℓ` in `V`, is an exact nonnegative combination of
  projections onto the lines of the vectors `gprod (hs ++ ws) * gprod us |w⟩` (`CircuitResolution`). Here
  `ws` are layers of weak gates of diameter `K ℓ` and size `e^{-c ℓ log ℓ}`, `hs` are layers of repair gates,
  and the product of the layers `us` of unitary gates is an exact nearest-neighbor circuit of depth `ℓ ^ p`
  (`CircuitBranch`).
* `FastPhases q r₀ W`, input (b). Take the thermal corrections with lengths between `ℓ` and `N`, where `N` is
  of order `R`, and the weak gates of a branch. Conjugate them by the product `U` of the unitary layers.
  Every sublist of this list has circuits for the phases, `PhaseCircuits` of `LocalUpdates.lean`, with all
  lengths and the depth of order `N`, with `C N ^ 2` borrowed sites, and with the error `e^{-a E}`.

**The physical and the ideal list.** A unitary of the change of scale acts on a patch of diameter `K ℓ`, but
an exact circuit for it needs blank sites at distances up to `ρ = ℓ ^ p'`. So the gates `us` have the range
`ρ`, which would destroy the rate `log ℓ` in Lemma 38. The branch therefore contains a second, ideal list
(`IdealBranch`): unitary layers `vs` of diameter `K ℓ`, and defects `ds` of diameter `ρ` and size
`e^{-c ρ log ρ}`. On vectors with the right letters the product of `us` is the product of `ds` and `vs`, up
to changes of the letters near the boundary (`IdealBranch.range`). The ideal list is used for the proof of
Lemma 38 only. All circuits, all rows and input (b) refer to the physical list.

**The unitary frame comes last.** The product of all gates is `F U = U (U† F U)` with the product `F` of the
thermal and the weak gates. The local updates prepare the direction of `U† F U |w⟩`, starting from the word
`w`, and `U` is applied at the end. So the rows in (b) are those of the list `m.map (Gate.conj us.flatten)`,
whose product is `U† (gprod m) U`. With `f = U† (gprod m) U - 1`, restricted to the cone of the ball, the
projection in (b) is `(1 + f) P (∑ⱼ (-P h P)ʲ) P (1 + f†)`, where `h = f + f† + f† f` and `P` tests the
letters of `w` in the ball.

**The parameter `W`.** The property `W L E ℓ g` contains everything else that is known about a weak gate `g`
of a branch, for example blocks of `g - 1` at the scale `e^{-c ℓ log ℓ}`. It is not used in
`FastUpdates.lean`.

**The range of the parameters** is `LargeRange A b E L`. The condition `exp (exp (A (1 + b)³)) ≤ E` contains
the lower bound for `log E` in terms of the temperature, and it also makes `E` larger than any constant,
since `A` is chosen after all other constants.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open LocalUpdates LengthSteps

/-! ### Branches with exact circuits -/

/-- The vector `v` has the letters of the word `w` at the sites of `J`: this holds for every word in its
expansion. For `w = 0` this is `Blank`. -/
def RightOn {V : Type*} {q : ℕ} (w : Word V q) (J : Finset V) (v : Word V q → ℂ) : Prop :=
  ∀ u, v u ≠ 0 → ∀ y ∈ J, u y = w y

section Branches
variable {L q : ℕ} [NeZero L]

/-- **A branch with an exact circuit.** The list `ws` contains at most `k` layers of weak gates of size at
most `η`, and `us` at most `k` layers of unitary gates. In a layer the supports are disjoint, with diameters
at most `r`. The weak gates have the additional property `W`. The product of all unitary gates is an exact
nearest-neighbor circuit of depth at most `D`. -/
structure CircuitBranch (k r : ℕ) (η : ℝ) (D : ℕ) (W : Gate (Site L) q → Prop)
    (ws us : List (List (Gate (Site L) q))) : Prop where
  weak : Layered k r ws
  size : ∀ g ∈ ws.flatten, g.size ≤ η
  data : ∀ g ∈ ws.flatten, W g
  frame : Layered k r us
  unitary : ∀ g ∈ us.flatten, g.IsUnitary
  depth : HasDepth D (gprod us.flatten)

/-- **The ideal list of a branch.** The physical branch is `gprod (hs ++ ws) * gprod us |w⟩`.
* The weak gates `ws` have diameter at most `K ℓ`. The repair gates `hs` have diameter at most `ρ` and size
  at most `e^{-c ρ log ρ}`.
* The ideal unitaries `vs` form at most `k` layers of diameter at most `K ℓ`. No circuits are known for them.
  The defects `ds` form at most `k` layers of diameter at most `ρ` and size at most `e^{-c ρ log ρ}`.
* `range`: if `v` has the letters of `w` on `J`, then `gprod us v = gprod ds (gprod vs v')` with a vector
  `v'` that has the letters of `w` at all sites whose ball of radius `ρ` lies in `J`. -/
structure IdealBranch (k K ℓ ρ : ℕ) (c : ℝ) (w : Word (Site L) q)
    (hs ws us vs ds : List (List (Gate (Site L) q))) : Prop where
  weak_diam : ∀ g ∈ ws.flatten, DiamLE g.supp (K * ℓ)
  repair_diam : ∀ g ∈ hs.flatten, DiamLE g.supp ρ
  repair_size : ∀ g ∈ hs.flatten, g.size ≤ Real.exp (-(c * (ρ * Real.log ρ)))
  ideal : Layered k (K * ℓ) vs
  ideal_unitary : ∀ g ∈ vs.flatten, g.IsUnitary
  defect : Layered k ρ ds
  defect_size : ∀ g ∈ ds.flatten, g.size ≤ Real.exp (-(c * (ρ * Real.log ρ)))
  range : ∀ (J : Finset (Site L)) (v : Word (Site L) q → ℂ), RightOn w J v →
    ∃ v' : Word (Site L) q → ℂ, RightOn w (univ.filter fun y => nbhd {y} ρ ⊆ J) v' ∧
      gprod us.flatten *ᵥ v = gprod ds.flatten *ᵥ (gprod vs.flatten *ᵥ v')

/-- **An exact resolution with circuits.** The operator `A` is a nonnegative combination of the projections
onto the lines of the vectors `gprod (hs ++ ws) * gprod us |w⟩`. The repair gates `hs` act last, and the
unitary gates `us` act first. The gates `hs` and `ws` together are the weak gates of a `CircuitBranch`, of
diameter at most `ℓ ^ p` and size at most `e^{-c ℓ log ℓ}`, and the unitary gates form an exact circuit of
depth at most `ℓ ^ p`. Every branch has an ideal list, with a length `ρ` between `ℓ` and `ℓ ^ p`. -/
def CircuitResolution (k K ℓ p : ℕ) (c : ℝ) (W : Gate (Site L) q → Prop) (A : Op (Site L) q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (a : Z → ℝ) (hs ws us : Z → List (List (Gate (Site L) q)))
    (w : Z → Word (Site L) q),
    (∀ z, 0 ≤ a z) ∧
    (∀ z, CircuitBranch k (ℓ ^ p) (Real.exp (-(c * (ℓ * Real.log ℓ)))) (ℓ ^ p) W (hs z ++ ws z) (us z)) ∧
    (∀ z, ∃ (ρ : ℕ) (vs ds : List (List (Gate (Site L) q))), ℓ ≤ ρ ∧ ρ ≤ ℓ ^ p ∧
      IdealBranch k K ℓ ρ c (w z) (hs z) (ws z) (us z) vs ds) ∧
    A = ∑ z, (a z : ℂ) • ket (gprod ((hs z ++ ws z).flatten ++ (us z).flatten) *ᵥ Pi.single (w z) 1)

end Branches

/-! ### The range of the parameters -/

/-- The parameters of the two inputs: the budget `E` is large compared with the temperature, `b = β J`, and
the side of the torus is between `E ^ (1/2)` and `e^E`. The last condition always holds for
`E = log (2 L / ε)`. Input (b) has an additional condition, which contains `L ≥ 4 C N + 1`. -/
structure LargeRange (A b E : ℝ) (L : ℕ) : Prop where
  hot : Real.exp (Real.exp (A * (1 + b) ^ 3)) ≤ E
  sqrt_le : E ^ (1 / 2 : ℝ) ≤ L
  le_exp : (L : ℝ) ≤ Real.exp E

/-- Additional properties of the weak gates, for every torus, every budget `E` and every length `ℓ`. -/
abbrev WeakData (q : ℕ) := ∀ (L : ℕ) [NeZero L], ℝ → ℕ → Gate (Site L) q → Prop

/-! ### Input (a) -/

/-- **Input (a), the change of scale with circuits.** There are constants `k`, `K`, `C₁`, `p`, `c`, `c₁` such
that for every small power `γ` and every constant `K₀` the following holds, if the budget `E` is large
compared with the temperature. There are scales `G` of the thermal list with cells of a side `s` that is
large compared with the temperature, `log s ≥ K₀ (1 + β J)`, and small compared with the budget,
`s ≤ E ^ (γ / 16)`. There is a length `ℓ` between `E ^ γ` and `E ^ (2 γ)`. Let `V` be the amplitude with the
thermal corrections of all lengths up to `ℓ`. The operator `V V†` has an exact resolution with circuits of
depth and range at most `ℓ ^ p`, as in `CircuitResolution`. -/
def CircuitAmplitudes (q r₀ : ℕ) [NeZero q] (W : WeakData q) : Prop :=
  ∃ (k K C₁ p : ℕ) (c c₁ γ₁ : ℝ), 0 < c ∧ 0 < c₁ ∧ 0 < γ₁ ∧
    ∀ K₀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∃ A : ℝ,
      ∀ (L : ℕ) [NeZero L] (J β E : ℝ) (H : Interaction L q r₀ J) (hβ : 0 ≤ β),
        LargeRange A (β * J) E L →
        ∃ (G : Scales L r₀) (ℓ : ℕ), G.M = 10000 ∧ K₀ * (1 + β * J) ≤ Real.log G.s ∧
          (G.s : ℝ) ≤ E ^ (γ / 16) ∧
          Facts C₁ c₁ G (scaled H hβ) ∧ E ^ γ ≤ ℓ ∧ (ℓ : ℝ) ≤ E ^ (2 * γ) ∧
          CircuitResolution k K ℓ p c (W L E ℓ)
            (ampProd G (scaled H hβ) (cut G ℓ) * (ampProd G (scaled H hβ) (cut G ℓ))ᴴ)

/-! ### Input (b) -/

/-- The thermal corrections with lengths above `ℓ` and at most `N`, with the largest length first, followed
by the weak gates of a branch at the length `ℓ`. The last gate acts first. For the branches of input (a) the
list `ws` contains the repair gates and the weak gates. -/
def weakList {L q r₀ : ℕ} [NeZero L] {b : ℝ} (G : Scales L r₀) (H : Interaction L q r₀ b) (ℓ N : ℕ)
    (ws : List (List (Gate (Site L) q))) : List (Gate (Site L) q) :=
  ((correctionList G H ℓ N).map Prod.snd).flatten ++ ws.flatten

/-- **Input (b), fast circuits for the phases.** For all constants of input (a) there are a constant `K₀` and
a power `γ₀` such that the following holds for every power `γ ≤ γ₀`, for every rate `a` and every constant
`B`. There are constants `C`, `D`, and a constant `A` for the range of the parameters. Let `N` be a length
between `R` and `B R`, `R = E / log (2 + E)`, and let `ws`, `us` be the layers of a branch at a length `ℓ`
between `E ^ γ` and `E ^ (2 γ)`, of diameter and depth at most `ℓ ^ p`. The cells of the thermal list have a
side `s ≤ E ^ (γ / 16)`, so the base scale of the thermal gates costs only a small power of `E`. Let `m` be
any sublist of the thermal corrections with lengths in `(ℓ, N]` and of the weak gates `ws`, in the inherited
order and without scalar gates. Conjugate the gates of `m` by the product of the unitary gates `us`. For
every word `w` the resulting list has circuits for the phases about the kernel projections of its rows within
`B N` of any site. They have the depth `D Xw` and the error `e^{-a E}`, and they borrow any `C N ^ 2` sites
at distances between `C N` and `Xw`, for every length `Xw ≥ C N`. -/
def FastPhases (q r₀ : ℕ) [NeZero q] (W : WeakData q) : Prop :=
  ∀ (k C₁ p : ℕ) (c c₁ : ℝ), 0 < c → 0 < c₁ → ∃ K₀ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (a : ℝ) (B : ℕ), ∃ (A : ℝ) (C D : ℕ),
      ∀ (L : ℕ) [NeZero L] (J β E : ℝ) (H : Interaction L q r₀ J) (hβ : 0 ≤ β) (G : Scales L r₀) (ℓ N : ℕ)
        (ws us : List (List (Gate (Site L) q))),
        LargeRange A (β * J) E L → G.M = 10000 → K₀ * (1 + β * J) ≤ Real.log G.s →
        (G.s : ℝ) ≤ E ^ (γ / 16) →
        Facts C₁ c₁ G (scaled H hβ) → E ^ γ ≤ ℓ → (ℓ : ℝ) ≤ E ^ (2 * γ) →
        E / Real.log (2 + E) ≤ N → (N : ℝ) ≤ B * (E / Real.log (2 + E)) →
        CircuitBranch k (ℓ ^ p) (Real.exp (-(c * (ℓ * Real.log ℓ)))) (ℓ ^ p) (W L E ℓ) ws us →
        ∀ m : List (Gate (Site L) q), m.Sublist (weakList G (scaled H hβ) ℓ N ws) →
          (∀ g ∈ m, g.supp.Nonempty) → ∀ (w : Word (Site L) q) (Xw : ℕ), C * N ≤ Xw → 4 * Xw + 1 ≤ L →
            PhaseCircuits w (B * N) (C * N) Xw (2 * Xw) (C * N ^ 2) (D * Xw) (Real.exp (-(a * E)))
              (m.map (Gate.conj us.flatten))

/-! ### Monotonicity -/

section Mono
variable {L q : ℕ} [NeZero L] [NeZero q] {w : Word (Site L) q} {X₁ Xd Xd' Xw X₂ X₂' T T' d d' : ℕ} {ε ε' : ℝ}
  {l : List (Gate (Site L) q)}

/-- Blank on more sites is a stronger condition. -/
theorem Blank.anti {V : Type*} {A A' : Finset V} {ψ : Word V q → ℂ} (h : Blank A' ψ)
    (hA : A ⊆ A') : Blank A ψ := fun v hv y hy => h v hv y (hA hy)

/-- Circuits for the phases remain circuits for the phases if the borrowed sites are further away, if there
are more of them, and if larger regions, depths and errors are allowed. -/
theorem PhaseCircuits.mono (h : PhaseCircuits w X₁ Xd Xw X₂ T d ε l) (hXd : Xd ≤ Xd') (hX₂ : X₂ ≤ X₂')
    (hT : T ≤ T') (hd : d ≤ d') (hε : ε ≤ ε') : PhaseCircuits w X₁ Xd' Xw X₂' T' d' ε' l := by
  intro x z hz A hA hAw hAd
  obtain ⟨A₀, hA₀, hAT⟩ := exists_subset_card_eq (s := A) (n := T) (hA ▸ hT)
  obtain ⟨U, hU, h1⟩ := h x z hz A₀ hAT (hA₀.trans hAw)
    (disjoint_of_subset_left (nbhd_mono Subset.rfl hXd) (disjoint_of_subset_right hA₀ hAd))
  refine ⟨U, hU.mono (nbhd_mono Subset.rfl hX₂) hd, fun ψ hψ => (h1 ψ (hψ.anti hA₀)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hε (vnorm_nonneg ψ)

end Mono

end GibbsDepth
