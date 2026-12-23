# TOP: the two inputs, and what is proved from them

Files: GibbsDepth/SharpStatement.lean (done, no sorry), GibbsDepth/FastInputs.lean (definitions of (a) and (b), compiles, no sorry),
GibbsDepth/FastUpdates.lean (proof of ReachAbove, LargeAbove, SharpLargeTheorem from (a) and (b), done).
STATUS 13:28: VERSION 4 = VERSION 3 plus the bound for the cell size (request of LEG and FMT): `(G.s : ℝ) ≤ E ^ (γ / 16)` is a new conjunct of
`CircuitAmplitudes` and a new hypothesis of `FastPhases`, right after `K₀ * (1 + β * J) ≤ Real.log G.s`; `TorusExpansions` has the hypothesis
`(G.s : ℝ) ≤ E ^ (κ / 8)`. Builds, axioms unchanged. The form G.s ≤ (log E)² would be FALSE in T3a. The displayed code below is version 3.
STATUS 12:20: VERSION 3 = VERSION 2 with ONE change: `LargeRange.sq_le : E ^ 2 ≤ L` is now `sqrt_le : E ^ (1/2) ≤ L` (request of the
coordinator). (a) and (b) must therefore be proved for smaller tori too. Everything else in (a), (b) is as in version 2.
The proof from (a) and (b) is COMPLETE (no sorry, axioms propext, Classical.choice, Quot.sound): FastUpdates.lean.

## 1. Final statements (SharpStatement.lean)
`SharpLargeTheorem q r₀`, `SharpLargeEnsemble q r₀`, `LargeAbove q r₀ m a₀ c₀`, and
`sharp_large_of_above : CubicMesh m → 0 ≤ a₀ → 0 < c₀ → LargeAbove q r₀ m a₀ c₀ → SharpLargeTheorem q r₀` (proved).
I use the mesh function m y = exp (y^3), so the threshold is just `exp (exp (A (1+βJ)^3)) ≤ E`. No mesh function occurs in (a), (b).

Main theorems (proved): for every W, with (2 ≤ q → CircuitAmplitudes q r₀ W) and (2 ≤ q → FastPhases q r₀ W),
`sharp_large_of_inputs : SharpLargeEnsemble q r₀` and `sharp_large_depth_of_inputs : SharpLargeTheorem q r₀`.
`FastUpdates.exists_reachAbove : CircuitAmplitudes q r₀ W → FastPhases q r₀ W → ∃ a₀, 0 < a₀ ∧ ReachAbove q r₀ (fun y => exp (y ^ 3)) a₀`
is the version for all tori with L ≥ C₀ · reach.

## 2. Range of the parameters
```lean
structure LargeRange (A b E : ℝ) (L : ℕ) : Prop where
  hot : Real.exp (Real.exp (A * (1 + b) ^ 3)) ≤ E      -- b = β J. A is chosen LAST, so E is larger than any constant
  sqrt_le : E ^ (1 / 2 : ℝ) ≤ L                          -- version 3, was E ^ 2 ≤ L
  le_exp : (L : ℝ) ≤ Real.exp E
```

## 3. Input (a), delivered by CHG  (VERSION 2, 11:55: physical list + ideal list, as proposed by CHG)
```lean
abbrev WeakData (q : ℕ) := ∀ (L : ℕ) [NeZero L], ℝ → ℕ → Gate (Site L) q → Prop     -- W L E ℓ g
def RightOn (w : Word V q) (J : Finset V) (v : Word V q → ℂ) : Prop := ∀ u, v u ≠ 0 → ∀ y ∈ J, u y = w y

structure CircuitBranch (k r : ℕ) (η : ℝ) (D : ℕ) (W : Gate (Site L) q → Prop) (ws us) : Prop where      -- UNCHANGED
  weak : Layered k r ws ;  size : ∀ g ∈ ws.flatten, g.size ≤ η ;  data : ∀ g ∈ ws.flatten, W g
  frame : Layered k r us ;  unitary : ∀ g ∈ us.flatten, g.IsUnitary ;  depth : HasDepth D (gprod us.flatten)

structure IdealBranch (k K ℓ ρ : ℕ) (c : ℝ) (w : Word (Site L) q) (hs ws us vs ds) : Prop where          -- NEW
  weak_diam : ∀ g ∈ ws.flatten, DiamLE g.supp (K * ℓ)
  repair_diam : ∀ g ∈ hs.flatten, DiamLE g.supp ρ
  repair_size : ∀ g ∈ hs.flatten, g.size ≤ Real.exp (-(c * (ρ * Real.log ρ)))
  ideal : Layered k (K * ℓ) vs
  ideal_unitary : ∀ g ∈ vs.flatten, g.IsUnitary
  defect : Layered k ρ ds
  defect_size : ∀ g ∈ ds.flatten, g.size ≤ Real.exp (-(c * (ρ * Real.log ρ)))
  range : ∀ J v, RightOn w J v → ∃ v', RightOn w (univ.filter fun y => nbhd {y} ρ ⊆ J) v' ∧
      gprod us.flatten *ᵥ v = gprod ds.flatten *ᵥ (gprod vs.flatten *ᵥ v')

def CircuitResolution (k K ℓ p : ℕ) (c : ℝ) (W) (A : Op (Site L) q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (a : Z → ℝ) (hs ws us : Z → List (List (Gate (Site L) q))) (w : Z → Word (Site L) q),
    (∀ z, 0 ≤ a z) ∧
    (∀ z, CircuitBranch k (ℓ ^ p) (Real.exp (-(c * (ℓ * Real.log ℓ)))) (ℓ ^ p) W (hs z ++ ws z) (us z)) ∧
    (∀ z, ∃ (ρ : ℕ) (vs ds), ℓ ≤ ρ ∧ ρ ≤ ℓ ^ p ∧ IdealBranch k K ℓ ρ c (w z) (hs z) (ws z) (us z) vs ds) ∧
    A = ∑ z, (a z : ℂ) • ket (gprod ((hs z ++ ws z).flatten ++ (us z).flatten) *ᵥ Pi.single (w z) 1)

def CircuitAmplitudes (q r₀ : ℕ) [NeZero q] (W : WeakData q) : Prop :=
  ∃ (k K C₁ p : ℕ) (c c₁ γ₁ : ℝ), 0 < c ∧ 0 < c₁ ∧ 0 < γ₁ ∧ ∀ K₀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∃ A : ℝ,
    ∀ (L : ℕ) [NeZero L] (J β E : ℝ) (H : Interaction L q r₀ J) (hβ : 0 ≤ β), LargeRange A (β * J) E L →
      ∃ (G : Scales L r₀) (ℓ : ℕ), G.M = 10000 ∧ K₀ * (1 + β * J) ≤ Real.log G.s ∧
        Facts C₁ c₁ G (scaled H hβ) ∧ E ^ γ ≤ ℓ ∧ (ℓ : ℝ) ≤ E ^ (2 * γ) ∧
        CircuitResolution k K ℓ p c (W L E ℓ) (ampProd G (scaled H hβ) (cut G ℓ) * (ampProd G (scaled H hβ) (cut G ℓ))ᴴ)
```
Remarks.
* `hs ++ ws` has at most k layers IN TOTAL (choose k large). Size of hs, ds: only e^(-c ρ log ρ) is needed, your e^(-ρ^2) is stronger (c ≤ 1).
* The property W is needed for the gates of hs AND ws. Nothing is needed about the gates of vs, ds beyond size and diameter: they occur in
  proofs only.
* One length ℓ in the window is enough. All costs are powers of ℓ with an exponent p that does not depend on γ.
* T1 (Lemma 38 for the physical list from the ideal one) and T2 (few wrong letters for lists conjugated by circuits of range ρ) are proved
  by TOP. No additional helper is needed for them.

## 4. Input (b), delivered by FMT  (VERSION 2: `K` is gone, the branch has diameter ℓ ^ p instead of K * ℓ; nothing else changed)
```lean
def weakList (G : Scales L r₀) (H : Interaction L q r₀ b) (ℓ N : ℕ) (ws) : List (Gate (Site L) q) :=
  ((correctionList G H ℓ N).map Prod.snd).flatten ++ ws.flatten    -- thermal gates of lengths in (ℓ, N], then repair and weak gates

def FastPhases (q r₀ : ℕ) [NeZero q] (W : WeakData q) : Prop :=
  ∀ (k C₁ p : ℕ) (c c₁ : ℝ), 0 < c → 0 < c₁ → ∃ K₀ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (a : ℝ) (B : ℕ), ∃ (A : ℝ) (C D : ℕ),
      ∀ (L : ℕ) [NeZero L] (J β E : ℝ) (H : Interaction L q r₀ J) (hβ : 0 ≤ β) (G : Scales L r₀) (ℓ N : ℕ) (ws us),
        LargeRange A (β * J) E L → G.M = 10000 → K₀ * (1 + β * J) ≤ Real.log G.s →
        Facts C₁ c₁ G (scaled H hβ) → E ^ γ ≤ ℓ → (ℓ : ℝ) ≤ E ^ (2 * γ) →
        E / Real.log (2 + E) ≤ N → (N : ℝ) ≤ B * (E / Real.log (2 + E)) →
        CircuitBranch k (ℓ ^ p) (Real.exp (-(c * (ℓ * Real.log ℓ)))) (ℓ ^ p) (W L E ℓ) ws us →
        ∀ m, m.Sublist (weakList G (scaled H hβ) ℓ N ws) → (∀ g ∈ m, g.supp.Nonempty) →
          ∀ (w : Word (Site L) q) (Xw : ℕ), C * N ≤ Xw → 4 * Xw + 1 ≤ L →
            PhaseCircuits w (B * N) (C * N) Xw (2 * Xw) (C * N ^ 2) (D * Xw) (Real.exp (-(a * E))) (m.map (Gate.conj us.flatten))
```
Remarks.
* THE UNITARY FRAME COMES LAST. All gates: F U = U (U† F U), F = thermal, repair and weak gates. I prepare the direction of (U† F U)|w⟩ from |w⟩
  and apply U at the end. The projection is Π = (1 + f) P Σ_j (-1)^j (P h P)^j P (1 + f†), f = U† F_loc U - 1, h = f + f† + f† f, P = letters of w
  within B N of x. No outer U, U†.
* Order of the constants: (k, C₁, p, c, c₁ from (a)) → K₀, γ₀ → γ → a, B → A, C, D. So C, D, A may depend on γ, a, B, q, r₀, but not on the temperature.
  All lengths are measured in N ≍ R = E/log(2+E).
* The output is `PhaseCircuits` (LocalUpdates.lean), the form of `phaseCircuits_of_programs` (GEO). `PhaseCircuits.mono`: Xd, X₂, T, d, ε may be increased.
* C is yours: so large that the projection acts within C N and that C N^2 blanks suffice.
* m is ANY sublist without scalar gates. Gates of m in a layer have disjoint nonempty supports, so at most (number of sites) per layer.

## 5. Proof of LargeAbove from (a), (b) (FastUpdates.lean)
Order: boxes = cells of a net with separation N, O(1) colours. Rounds: all gates (framed, nonempty support) whose anchor lies in the boxes of
one colour, all lengths at once, inherited order. Per box the change is g = gprod l₁ * ginv l₀, a gate within O(N) of the box with
‖g - 1‖ + ‖g⁻¹ - 1‖ ≤ 1/4 (`Gate.ratioLeft`). `exists_two_local_phases` + Lemma 38 (`exists_line_projection_framed`) + blank squares
(`exists_blank_circuit_of_preparation`). Then the unitary frame (depth ℓ^p ≤ E^(1/4)) and one layer for the word.
FrameWorkSpace.lean is not needed.


## 6. SMALL TORI (T2a, T3a): DONE from the inputs (23 Dec, 13:15). No sorry in my files, axioms propext, Classical.choice, Quot.sound.
Files: SlackStatement.lean (statements, case analysis), SmallInputs.lean (`slowWeak`, `TorusExpansions`), FastAmplitudes.lean (from `CircuitScalesStatement`),
SmallTorus.lean (both global updates, final theorem).
```lean
theorem slack_depth_of_inputs {q r₀ : ℕ} [NeZero q] (hS : 2 ≤ q → CircuitScalesStatement q r₀)
    (hP : 2 ≤ q → ∀ (p : ℕ) (c : ℝ), 0 < c → FastPhases q r₀ (sparseWeak p c)) (hX : 2 ≤ q → ExecTheorem q)
    (hU : 2 ≤ q → SerialPreparationStatement q) (hT : 2 ≤ q → TorusExpansions q r₀) : SlackDepthTheorem q r₀
```
WHO DELIVERS WHAT: hS CHG/ITR (CircuitResolution.lean); hP FMT (`fastPhases_of`); hX GEO + CUT (ExecStatement.lean); hU SER (`serial_preparation`, SerialUpdate.lean);
hT FMT (SmallInputs.lean). PAR's `exists_parallel_preparation` is proved and used directly. These five statements must not change without a message to me.
IDEA: the frame comes last. The branch vector is gprod(weak) gprod(us) |w>. With the letters of w as one more layer of us it is gprod(us) M |0>,
M = gprod (weak.map (Gate.conj us)), and the global updates only prepare the direction of M |0> from |0>.
