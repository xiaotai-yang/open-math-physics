import GibbsDepth.FastInputs
import GibbsDepth.SlowBlocks
import GibbsDepth.Visits
import GibbsDepth.DataRepair
import GibbsDepth.TileCodes

/-!
# Vocabulary for the change of scale with circuits

Definitions and statements. Nothing is proved here. `PhysicalFramesStatement` and `RoomStatement` are NOT proved
in this library yet. The visits follow from `GradedTransportStatement`, which is open too (`PatchVisit.lean`,
`CircuitVisitsTorus.lean`). The other parts are proved (`ExactRepair.lean`, `CircuitStages.lean`), and
`CircuitStep.lean` puts all parts together.

**Exact data.** All matrices of a branch are finite objects with exact blocks. The depth and the work of a
block are counted separately, as in `SlowBlocks.lean`: depth `F T` and work `T`. The factor `F` is the depth
of the exact synthesis at the first length, `e^{O(ℓ₀²)}`. It must not enter the work, since the work decides
how far away the blank sites are.
* `ExactData F T a g`: on the spins of `g`, `g - 1 = y (1 + r)⁻¹` with exact blocks of `y` and `r` at the
  scale `a`. For `r = 0` this is an exact block of `g - 1`. Repair gates `V' K V'⁻¹` are of this form, since
  the inverses of the rounded gates are not exact finite blocks.
* `FrameGates k ρ F D us`: at most `k` layers of unitary gates of diameter at most `ρ`, every gate with an
  exact nearest-neighbor circuit inside its own support.
* `ScaleResolution`: the format that is iterated over the lengths `ℓ₀ → ℓ₁ → ℓ₂`. Every branch is `gprod ws *
  gprod us` applied to the input `inputDens w R`, with weak gates `ws` with exact data and frame gates `us`.

**Statements.**
* `PhysicalFramesStatement q` (part H1): ideal unitary layers with approximate free circuits are realized by
  exact circuits that borrow blank sites near them. The defect is a product of weak gates, and the circuit
  acts like the ideal layers on every vector that has the letters of the input word on a set `J`, up to a
  vector with these letters on the sites whose ball of radius `ρ` lies in `J` (the property `range` of
  `IdealBranch`).
* `RoomStatement q r₀` (part H2): Lemma 25 and Section 17.4 for a resolution with circuits, with exact data
  for all weak gates at the new length.
* `VisitWeak`, `VisitUnitary`, `visitPB`, `visitPW`, `VisitsStatement q` (part V): what the
  visits deliver to the assembly `CircuitStep.lean`: tiles, the first codes as an exact average, the nine
  stages and the final stage as `VisitOKBy`, with weak changes and unitaries given for every accuracy `2^(-N)`
  at work `poly(X) log N`.
* `ExactRepairStatement q r₀` (part D, and the repair inside H2): Lemma 35 at any scale `ρ ≥ X` for the common
  amplitude through `X`, with the rounded gates constructed inside and exact data `y (1 + r)⁻¹` for the repair
  gates.
* `CircuitStepStatement q r₀`: one change of scale with circuits, from a `ScaleResolution` at `y` to a
  `ScaleResolutionI` at `X` (with the ideal data for `IdealBranch`). The iteration `x → l₁ → l` uses it twice.
* `StagesStatement q` (part H3): the nine stages and the final stage of the change of scale, once the single
  visits are known, with properties `PB` of the weak changes and `PW` of the unitaries that are carried along
  (`ResolvedBy`, `VisitOKBy`). This is `Resolved.lean`, `Visits.lean` and `ChangeOfScale.branchSum_stages`
  with predicates in place of the size bound, and without the conversion stage.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open LengthSteps WordPhase

/-! ### Exact data -/

section Data
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- **Exact data of a weak gate.** On the spins of `g`, `g - 1 = y (1 + r)⁻¹`, where `y` and `r` have exact
blocks at the scale `a`, with depth `F T` and work `T`. -/
def ExactData (F T : ℕ) (a : ℝ) (g : Gate V q) : Prop :=
  ∃ y r : Op g.supp q, HasBlock (F * T) T a y ∧ HasBlock (F * T) T a r ∧ IsUnit (1 + r) ∧
    restrict g.supp (g.op - 1) = y * (1 + r)⁻¹

end Data

section Frames
variable {L q : ℕ} [NeZero L]

/-- **Frame gates.** At most `k` layers of unitary gates with disjoint supports of diameter at most `ρ`. Every
gate is an exact nearest-neighbor circuit of depth at most `F D` inside its own support. -/
def FrameGates (k ρ F D : ℕ) (us : List (List (Gate (Site L) q))) : Prop :=
  Layered k ρ us ∧ ∀ g ∈ us.flatten, g.IsUnitary ∧ DepthOn g.supp (F * D) g.op

/-- **An exact resolution with circuits and exact data**, the format that is iterated. Every branch is `gprod
ws * gprod us` applied to the input `inputDens w R`. The weak gates `ws` form at most `k` layers of diameter
at most `ρ`, have size at most `η` and exact data at the scale `η`. The frame gates `us` act first. Every ball
of radius `r` contains a maximally mixed input spin. -/
def ScaleResolution [NeZero q] (k ρ r : ℕ) (η : ℝ) (F D T : ℕ) (A : Op (Site L) q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (ws us : Z → List (List (Gate (Site L) q)))
    (w : Z → Word (Site L) q) (R : Z → Finset (Site L)),
    (∀ z, 0 ≤ c z) ∧ (∀ z, Layered k ρ (ws z)) ∧
    (∀ z, ∀ g ∈ (ws z).flatten, g.size ≤ η ∧ ExactData F T η g) ∧
    (∀ z, FrameGates k ρ F D (us z)) ∧ (∀ z x, ∃ y ∈ R z, Site.dist x y ≤ r) ∧
    A = ∑ z, (c z : ℂ) • (gprod ((ws z).flatten ++ (us z).flatten) * inputDens (w z) (R z) *
      (gprod ((ws z).flatten ++ (us z).flatten))ᴴ)

end Frames

/-! ### Part H1: physical frames -/

/-- **Physical frames (part H1).** Let `vs` be at most `k` layers of unitary gates of diameter at most `R`,
and let every gate have an approximate free circuit with `S` work spins, depth `F d` and error `ε`
(`ApproxOn`). Let `w` be a word and `Rm` a sparse set of sites whose letters are unknown (the maximally mixed
input spins): a ball of radius `r` contains at most `(r / m + 2) ^ 2` of them. For a length `ρ ≥ C (R + S + m
+ 1)` there are frame gates `us` (an exact circuit) and weak defect gates `ds`, the same for all words `w'`
that agree with `w` off `Rm`, such that for every such `w'`
* `us |w'⟩ = ds vs |w'⟩` exactly,
* for every vector `v` with the letters of `w'` on `J`, `us v = ds vs v'` with a vector `v'` that has the
  letters of `w'` on all sites whose ball of radius `ρ` lies in `J`. The constant `C` depends only on `k`. The
  construction: group the gates into big blocks with a bounded number of colors; a block borrows blank sites
  (not in `Rm`) from a neighboring block, after undoing the forward cone of these sites in the circuit built
  so far (the letters there are then those of `w`), and redoes it afterwards. -/
def PhysicalFramesStatement (q : ℕ) [NeZero q] : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 1 ≤ C ∧ ∀ {L : ℕ} [NeZero L] {R S F d ρ m : ℕ} {ε : ℝ}
    {vs : List (List (Gate (Site L) q))} (w : Word (Site L) q) (Rm : Finset (Site L)),
    1 ≤ F → 4 ≤ m → Layered k R vs → (∀ g ∈ vs.flatten, g.IsUnitary) →
    (∀ g ∈ vs.flatten, ApproxOn (F * d) S ε (restrict g.supp g.op)) →
    (∀ (x : Site L) (r : ℕ), #(Rm.filter fun y => Site.dist x y ≤ r) ≤ (r / m + 2) ^ 2) →
    C * (R + S + m + 1) ≤ ρ → C * ρ ≤ L → 0 ≤ ε → (C : ℝ) * (ρ : ℝ) ^ C * ε ≤ 1 / 2 →
    ∃ us ds : List (List (Gate (Site L) q)),
      FrameGates C ρ F (C * ρ ^ C * (d + 1)) us ∧
      Layered C ρ ds ∧ (∀ g ∈ ds.flatten, g.size ≤ (C : ℝ) * (ρ : ℝ) ^ C * ε) ∧
      ∀ w' : Word (Site L) q, (∀ x, x ∉ Rm → w' x = w x) →
        gprod us.flatten *ᵥ Pi.single w' 1 = gprod ds.flatten *ᵥ (gprod vs.flatten *ᵥ Pi.single w' 1) ∧
        ∀ (J : Finset (Site L)) (v : Word (Site L) q → ℂ), RightOn w' J v →
          ∃ v' : Word (Site L) q → ℂ, RightOn w' (univ.filter fun y => nbhd {y} ρ ⊆ J) v' ∧
            gprod us.flatten *ᵥ v = gprod ds.flatten *ᵥ (gprod vs.flatten *ᵥ v')

/-! ### Part H2: making room with circuits -/

/-- The size bound of Eq. (422) for a weak gate of length `len` at the new length `X`. -/
def sizeBound (c : ℝ) (X len : ℕ) : ℝ :=
  if (len : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ) then (X : ℝ) ^ (-100 : ℝ) else Real.exp (-c * len * Real.log X)

/-- **Making room with circuits (part H2).** This is `LengthSteps.exists_step` up to the change of scale
itself, for a resolution with circuits. Let `V V†` with the amplitude `V = ampProd G H n` through the length
`y` have a resolution with circuits and exact data (`ScaleResolution`). Then the amplitude through the new
length `X` has an exact resolution in which every branch is the OLD frame `us` times a list of weak gates in
`PreWeakForm`, applied to the noisy input with the noise `δ = e^{-X^{1/20}}` and one maximally mixed spin in
every ball of radius `y`. Every weak gate has exact data at the scale of its size bound (Eq. (422)), with
polynomial cost. The factor `F` must cover the exact synthesis of the initial gates of the thermal list. The
condition on the smallest new length `s` uses the output rate `c`, since exact blocks of the thermal gates
exist only at a rate fixed by the range. The exact data are at one eighth of the size bound, so
that the gates rounded in the assembly stay within the size bound.

The proof is `making_room` together with one rounding of all gates that have only approximate blocks (the
thermal gates and the noise gates of Lemma 25), at an accuracy `e^{-poly(X)}`, and `data_repair` for the
rounding. The repair gates are of the form `V' K V'⁻¹`; their exact data come from exact blocks of the rounded
gates `A ≈ g` and `A' ≈ g⁻¹` (separately), since `V'⁻¹ = E₀ (1 + r)⁻¹` with `E₀` the product of the `A'` and
`r = V' E₀ - 1`. -/
def RoomStatement (q r₀ : ℕ) [NeZero q] : Prop :=
  ∀ (k C₁ : ℕ) (c₁ : ℝ), 1 ≤ C₁ → 0 < c₁ → ∃ (C c C₀ : ℝ) (p₁ Y₀ P : ℕ), 1 ≤ C ∧ 0 < c ∧ 1 ≤ C₀ ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b}, G.M = 10000 →
      Facts C₁ c₁ G H → C₀ * (1 + b) ≤ Real.log G.s →
      ∀ {y X s n n' ρ F D T : ℕ} {η : ℝ}, Y₀ ≤ y → y ≤ ρ → ρ ^ p₁ ≤ X → X ≤ L →
        G.s ≤ y → 1 + b ≤ y → n ≤ n' → n' ≤ G.p → (∀ j < n, G.len j ≤ y) → (∀ j < n', G.len j ≤ X) →
        1 ≤ s → s ≤ X → (n < n' → s = G.len n) →
        Real.exp (-c * (s * Real.log s)) ≤ (X : ℝ) ^ (-110 : ℝ) → η ≤ (X : ℝ) ^ (-110 : ℝ) →
        synthDepth q ((2 * (C₁ * G.s) + 1) ^ 2 + 1) ≤ F → D ≤ X → T ≤ X →
        ScaleResolution k ρ y η F D T (ampProd G H n * (ampProd G H n)ᴴ) →
        ∃ (Z : Type) (_ : Fintype Z) (γ : Z → ℝ) (w : Z → Word (Site L) q) (R : Z → Finset (Site L))
          (us : Z → List (List (Gate (Site L) q))) (l : Z → List (WGate L q)),
          (∀ z, 0 ≤ γ z) ∧ (∀ z x, ∃ r ∈ R z, Site.dist x r ≤ y) ∧ (∀ z, FrameGates k ρ F D (us z)) ∧
          ampProd G H n' * (ampProd G H n')ᴴ = ∑ z, (γ z : ℂ) • (gprod (us z).flatten * wprod (l z) *
            productOp (noisyDens (Real.exp (-(X : ℝ) ^ (1 / 20 : ℝ))) (w z) (R z)) * (wprod (l z))ᴴ *
              (gprod (us z).flatten)ᴴ) ∧
          (∀ z, PreWeakForm C c X (l z)) ∧
          ∀ z, ∀ e ∈ l z, ExactData F (P * (X + 1) ^ P) (sizeBound c X e.len / 8) e.gate

/-! ### Part H3: the stages, with properties of the operations -/

section Stages
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- `Resolved` with properties `PB` of the weak changes and `PW` of the unitaries in place of the size bound.
-/
def ResolvedBy (PB PW : Gate V q → Prop) (𝒜 : Op V q → Prop) : List (Finset V) → Op V q → Prop
  | [], A => 𝒜 A
  | P :: Ps, A => ∃ (E : Type) (_ : Fintype E) (p : E → ℝ) (B W : E → Gate V q) (A' : E → Op V q),
      (∀ e, 0 ≤ p e) ∧
      (∀ e, (B e).supp ⊆ P ∧ PB (B e) ∧ (W e).supp ⊆ P ∧ (W e).IsUnitary ∧ PW (W e)) ∧
      (∀ e, ResolvedBy PB PW 𝒜 Ps (A' e)) ∧
      A = ∑ e, (p e : ℂ) • ((B e).op * (W e).op * A' e * ((B e).op * (W e).op)ᴴ)

end Stages

section StagesTorus
variable {L q : ℕ} [NeZero L] {𝓑 : Type*} [Fintype 𝓑] [DecidableEq 𝓑]
open Visits

/-- `VisitOK` with properties `PB`, `PW` of the operations. -/
def VisitOKBy (PB PW : Gate (Site L) q → Prop) (π : Site L → 𝓑) (l₀ : List (WGate L q))
    (old new : ∀ b, Op {x // π x = b} q → Prop) (w : Visit 𝓑 (Site L)) : Prop :=
  ∀ l : List (WGate L q), l.Sublist l₀ → ∀ ρ : ∀ b, Op {x // π x = b} q, (∀ b ∈ w.blk, old b (ρ b)) →
    ResolvedBy PB PW (After π new ρ (· ∈ w.blk) (· ∈ w.del) l) [w.patch]
      (wprod l * fiberOp π ρ * (wprod l)ᴴ)

end StagesTorus

open Blocks Visits in
/-- **The stages (part H3).** Tiles `Fin n × Fin n` with `6 ∣ n`. If every visit of the nine stages (from
`good (j + 1)` to `good j`, deleting the gates with center in the tile) and of the final stage (from `good 0`
to `final`, no gates) is possible with operations that have the properties `PB` and `PW`, then the operator is
a positive combination of at most `74` layers of such operations (each layer consists of disjoint weak changes
with `PB`, or of disjoint unitaries with `PW`, of diameter at most `r`), applied to an operator in the final
class. Two layers for each of the `4` rounds of the `9` stages and for the final round. -/
def StagesStatement (q : ℕ) : Prop :=
  ∀ {L n : ℕ} [NeZero L] (hn : 1 ≤ n), 6 ∣ n → ∀ (PB PW : Gate (Site L) q → Prop)
    (good : ℕ → ∀ b, Op {x // cell hn x = b} q → Prop) (final : ∀ b, Op {x // cell hn x = b} q → Prop)
    (l₀ : List (WGate L q)) (A : Op (Site L) q) (r : ℕ), 10 * (L / n + 1) ≤ r →
    (∀ b₀ : Fin n × Fin n, ∀ j < 9,
      VisitOKBy PB PW (cell hn) l₀ (good (j + 1)) (good j) ⟨around 1 b₀, {b₀}, patchOf hn 2 b₀⟩) →
    (∀ b : Fin n × Fin n, VisitOKBy PB PW (cell hn) [] (good 0) final ⟨{b}, ∅, patchOf hn 0 b⟩) →
    State (cell hn) (good 9) l₀ A →
    ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (ls : Z → List (List (Gate (Site L) q)))
      (A' : Z → Op (Site L) q),
      (∀ z, 0 ≤ c z) ∧
      (∀ z, Layered 74 r (ls z) ∧ ∀ m ∈ ls z, (∀ g ∈ m, PB g) ∨ (∀ g ∈ m, g.IsUnitary ∧ PW g)) ∧
      (∀ z, State (cell hn) final [] (A' z)) ∧
      A = ∑ z, (c z : ℂ) • (gprod (ls z).flatten * A' z * (gprod (ls z).flatten)ᴴ)

/-! ### Part V: what the visits deliver -/

section VisitProps
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- **A weak change of a visit.** Size at most `ζ`, and for every `N` an exact block at the scale `ζ` within
`2^(-N)` of `g - 1` on its support. The depth is `F` times a polynomial in `X` and `N`, the work a polynomial
in `X` times `log N` (so that the accuracy can be chosen after the range of the physical circuits, D3). -/
def VisitWeak (F P X : ℕ) (ζ : ℝ) (g : Gate V q) : Prop :=
  g.size ≤ ζ ∧ ∀ N : ℕ, ∃ b : Op g.supp q,
    HasBlock (F * (P * (X + N + 1) ^ P)) (P * (X + 1) ^ P * (Nat.log 2 (N + 2) + 1)) ζ b ∧
      ‖b - restrict g.supp (g.op - 1)‖ ≤ (1 / 2) ^ N

/-- **A unitary of a visit.** For every `N` an approximate circuit with the error `2^(-N)`, with the same
costs as in `VisitWeak`. -/
def VisitUnitary (F P X : ℕ) (g : Gate V q) : Prop :=
  ∀ N : ℕ, ApproxOn (F * (P * (X + N + 1) ^ P)) (P * (X + 1) ^ P * (Nat.log 2 (N + 2) + 1)) ((1 / 2) ^ N)
    (restrict g.supp g.op)

end VisitProps

section VisitPreds
variable {L n q : ℕ} [NeZero L] [NeZero q]
open Blocks

/-- The property of the weak changes of the visits: a fat support (a patch of the tiles) and `VisitWeak` at
the scale `e^{-c X log X}`. -/
def visitPB (hn : 1 ≤ n) (F P X : ℕ) (c : ℝ) (g : Gate (Site L) q) : Prop :=
  (∃ b, g.supp = patchOf hn 2 b ∨ g.supp = patchOf hn 0 b) ∧
    VisitWeak F P X (Real.exp (-(c * (X * Real.log X)))) g

/-- The property of the unitaries of the visits: a fat support and `VisitUnitary`. -/
def visitPW (hn : 1 ≤ n) (F P X : ℕ) (g : Gate (Site L) q) : Prop :=
  (∃ b, g.supp = patchOf hn 2 b ∨ g.supp = patchOf hn 0 b) ∧ VisitUnitary F P X g

end VisitPreds

open Blocks Visits in
/-- **The visits (part V), statement.** Let `l` be the weak list of a branch after making room (`PreWeakForm`,
nonempty supports, an EXACT block of `g - 1` at the scale of the size bound for every gate; the rounding of
gates with `r ≠ 0` in `ExactData` is done before, in the assembly), and let the mixed spins `R` of the input
meet every ball of radius `y`. Then there are tiles of side between `K X` and `2 K X` (`6 ∣ n`) such that the
branch is an exact positive combination of operators `A e` in which every tile carries a code with nine visits
left (the first codes: an exact average over the shifts of the labels and the members of the ensemble, D5),
and for each `A e` all visits of the nine stages and of the final stage are possible, with the weak changes
`visitPB` and the unitaries `visitPW`. The final input of a tile is a maximally mixed spin at a site `x₀ b`
and the letter `0` elsewhere. -/
def VisitsStatement (q : ℕ) [NeZero q] : Prop :=
  ∀ (C c : ℝ) (P : ℕ), 1 ≤ C → 0 < c → ∃ (K P' p₁ X₀ : ℕ) (c' : ℝ), 1 ≤ K ∧ 0 < c' ∧
    ∀ {L : ℕ} [NeZero L] {y X F : ℕ} (l : List (WGate L q)) (w : Word (Site L) q) (R : Finset (Site L)),
      X₀ ≤ X → 1 ≤ y → y ^ p₁ ≤ X → X ^ p₁ ≤ L → 1 ≤ F →
      PreWeakForm C c X l → (∀ e ∈ l, e.gate.supp.Nonempty) →
      (∀ e ∈ l, HasBlock (F * (P * (X + 1) ^ P)) (P * (X + 1) ^ P) (sizeBound c X e.len)
        (restrict e.gate.supp (e.gate.op - 1))) →
      (∀ x, ∃ r ∈ R, Site.dist x r ≤ y) →
      ∃ (n : ℕ) (hn : 1 ≤ n), 6 ∣ n ∧ K * X ≤ L / n ∧ L / n ≤ 2 * (K * X) ∧
        ∃ (E : Type) (_ : Fintype E) (p : E → ℝ) (A : E → Op (Site L) q), (∀ e, 0 ≤ p e) ∧
          wprod l * productOp (noisyDens (Real.exp (-(X : ℝ) ^ (1 / 20 : ℝ))) w R) * (wprod l)ᴴ =
            ∑ e, (p e : ℂ) • A e ∧
          ∀ e, ∃ (good : ℕ → ∀ b, Op {x // cell hn x = b} q → Prop) (x₀ : ∀ b, {x // cell hn x = b}),
            State (cell hn) (good 9) l (A e) ∧
            (∀ b₀ : Fin n × Fin n, ∀ j < 9, VisitOKBy (visitPB hn F P' X c') (visitPW hn F P' X) (cell hn) l
              (good (j + 1)) (good j) ⟨around 1 b₀, {b₀}, patchOf hn 2 b₀⟩) ∧
            ∀ b : Fin n × Fin n, VisitOKBy (visitPB hn F P' X c') (visitPW hn F P' X) (cell hn) []
              (good 0) (fun b ρ => ρ = TileCodes.pointDens (x₀ b)) ⟨{b}, ∅, patchOf hn 0 b⟩

/-! ### Part D: the repair with exact data -/

/-- **Lemma 35 with exact data (part D).** The common amplitude `V = ampProd G H n` through the length `X`,
any positive sum `V V† = ∑ c_z ϱ_z`, and perturbations `D z` that are products of weak changes at the scale `ρ
≥ X` (diameter `C ρ`, at most `ρ ^ 4` gates at a site, size `e^{-ρ^14}`). Then `V V†` is a positive sum of the
perturbed summands, each conjugated by repair layers `H y`: at most `442` layers of diameter `6 C ρ`, gates of
size at most `e^{-ρ²}` with exact data at that scale. The rounded gates of `V` are constructed inside (exact
blocks `A ≈ g` and `A' ≈ g⁻¹` from the thermal blocks, exact synthesis for the initial gates), and a repair
gate is `H - 1 = y (1 + r)⁻¹` with `y = V' (K - 1) E₀`, `1 + r = V' E₀`, `E₀` the product of the `A'` in the
cone. -/
def ExactRepairStatement (q r₀ : ℕ) [NeZero q] : Prop :=
  ∀ (C₁ : ℕ) (c₁ : ℝ) (C : ℕ), 1 ≤ C₁ → 0 < c₁ → 768 * C₁ ≤ C → ∃ (C₀ : ℝ) (P X₀ : ℕ), 1 ≤ C₀ ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b}, G.M = 10000 →
      Facts C₁ c₁ G H → C₀ * (1 + b) ≤ Real.log G.s →
      ∀ {n X ρ F : ℕ} {κ : Type} [Fintype κ] {c : κ → ℝ} {ϱ : κ → Op (Site L) q}
        {D : κ → List (Gate (Site L) q)},
        X₀ ≤ X → X ≤ ρ → n ≤ G.p → G.s ≤ X → (∀ j < n, G.len j ≤ X) → 1 + b ≤ X →
        synthDepth q ((2 * (C₁ * G.s) + 1) ^ 2 + 1) ≤ F →
        (∀ z, WeakProduct (C * ρ) (ρ ^ 4) (Real.exp (-(ρ : ℝ) ^ 14)) (D z)) →
        ampProd G H n * (ampProd G H n)ᴴ = ∑ z, (c z : ℂ) • ϱ z →
        ∃ (Y : Type) (_ : Fintype Y) (w : κ → Y → ℝ) (Hs : Y → List (List (Gate (Site L) q))),
          (∀ z y, 0 < w z y) ∧
          ampProd G H n * (ampProd G H n)ᴴ = ∑ z, ∑ y, ((c z * w z y : ℝ) : ℂ) •
            (gprod (Hs y).flatten * (gprod (D z) * ϱ z * (gprod (D z))ᴴ) * (gprod (Hs y).flatten)ᴴ) ∧
          ∀ y, Layered 442 (6 * (C * ρ)) (Hs y) ∧ ∀ g ∈ (Hs y).flatten,
            g.size ≤ Real.exp (-(ρ : ℝ) ^ 2) ∧ ExactData F (P * (ρ + 1) ^ P) (Real.exp (-(ρ : ℝ) ^ 2)) g

/-! ### One change of scale with circuits -/

section StepDefs
variable {L q : ℕ} [NeZero L]

/-- **`ScaleResolution` with the ideal data of `IdealBranch`.** The weak gates of a branch are repair gates
`hs` (of diameter at most `ρ` and size at most `e^{-c ρ log ρ}`) followed by weak gates of diameter at most `K
X`. For every word `w'` that agrees with the input word off the maximally mixed spins, the branch has an ideal
list as in `IdealBranch`. -/
def ScaleResolutionI [NeZero q] (k K ρ r X : ℕ) (η c : ℝ) (F D T : ℕ) (A : Op (Site L) q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (a : Z → ℝ) (hs ws us : Z → List (List (Gate (Site L) q)))
    (w : Z → Word (Site L) q) (R : Z → Finset (Site L)),
    (∀ z, 0 ≤ a z) ∧ (∀ z, Layered k ρ (hs z ++ ws z)) ∧
    (∀ z, ∀ g ∈ (hs z ++ ws z).flatten, g.size ≤ η ∧ ExactData F T η g) ∧
    (∀ z, FrameGates k ρ F D (us z)) ∧ (∀ z x, ∃ y ∈ R z, Site.dist x y ≤ r) ∧
    (∀ z (w' : Word (Site L) q), (∀ x, x ∉ R z → w' x = w z x) →
      ∃ (vs ds : List (List (Gate (Site L) q))), IdealBranch k K X ρ c w' (hs z) (ws z) (us z) vs ds) ∧
    A = ∑ z, (a z : ℂ) • (gprod ((hs z ++ ws z).flatten ++ (us z).flatten) * inputDens (w z) (R z) *
      (gprod ((hs z ++ ws z).flatten ++ (us z).flatten))ᴴ)

end StepDefs

/-- **One change of scale with circuits.** The hypotheses are those of `RoomStatement`, and in addition the
torus is larger than a power of `X`. The amplitude through `X` has a resolution with circuits: at most `k'`
layers of weak gates with exact data at the scale `e^{-c X log X}`, frame gates of depth and diameter
polynomial in `X`, one maximally mixed spin in every ball of radius `P X`, and the ideal data of the last
change of scale. All constants are fixed before the lengths and the temperature. The proof: `RoomStatement`,
the visits (one visit from the graded Gram identities, the small block `HasBlock.of_order`,
`GramBlocksStatement`, the exact averaging), `StagesStatement`, `PhysicalFramesStatement` for the ideal
unitaries and the encoders, and `ExactRepairStatement` at the scale of the physical circuits. -/
def CircuitStepStatement (q r₀ : ℕ) [NeZero q] : Prop :=
  ∀ (k C₁ : ℕ) (c₁ : ℝ), 1 ≤ C₁ → 0 < c₁ → ∃ (k' K P p₁ Y₀ : ℕ) (c C₀ : ℝ), 0 < c ∧ 1 ≤ C₀ ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b}, G.M = 10000 →
      Facts C₁ c₁ G H → C₀ * (1 + b) ≤ Real.log G.s →
      ∀ {y X s n n' ρ F D T : ℕ} {η : ℝ}, Y₀ ≤ y → y ≤ ρ → ρ ^ p₁ ≤ X → X ^ p₁ ≤ L →
        G.s ≤ y → 1 + b ≤ y → n ≤ n' → n' ≤ G.p → (∀ j < n, G.len j ≤ y) → (∀ j < n', G.len j ≤ X) →
        1 ≤ s → s ≤ X → (n < n' → s = G.len n) →
        Real.exp (-c * (s * Real.log s)) ≤ (X : ℝ) ^ (-110 : ℝ) → η ≤ (X : ℝ) ^ (-110 : ℝ) →
        synthDepth q ((2 * (C₁ * G.s) + 1) ^ 2 + 1) ≤ F → D ≤ X → T ≤ X →
        ScaleResolution k ρ y η F D T (ampProd G H n * (ampProd G H n)ᴴ) →
        ∃ ρ' : ℕ, X ≤ ρ' ∧ ρ' ≤ P * (X + 1) ^ P ∧
          ScaleResolutionI k' K ρ' (P * X) X (Real.exp (-(c * (X * Real.log X)))) c F (P * (X + 1) ^ P)
            (P * (X + 1) ^ P) (ampProd G H n' * (ampProd G H n')ᴴ)

end GibbsDepth
