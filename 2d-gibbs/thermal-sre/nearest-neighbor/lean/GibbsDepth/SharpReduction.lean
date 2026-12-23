import GibbsDepth.CircuitStep
import GibbsDepth.CircuitVisitsTorus
import GibbsDepth.ExactRepair
import GibbsDepth.FastUpdates
import GibbsDepth.PatchVisit
import GibbsDepth.ScaleIteration
import GibbsDepth.SmallTorus

/-!
# What is left for the sharp depth

The depth `C E / log (2 + E)` of Theorem 1, with `E = log (2 L / ε)`, is NOT proved in this library. This file
collects the statements that are still open. Each of them is a definition of a proposition, and appears here only
as a hypothesis.

* `circuitScales_of_open`: the change of scale with circuits (Section 18 of the paper) follows from
  `RoomStatement` (room for the codes, with exact circuits), `PhysicalFramesStatement` (circuits for the unitary
  gates without free sites) and `GradedTransportStatement` (the transport of Lemma 26 as a convergent series with
  circuits, in place of Lemma 32).
* `sharp_large_depth_of_open`: with circuits for the phases of the local updates (`FastPhases`) these three
  statements give the sharp depth on large tori, `E ≤ L ^ c₀`.
* `slack_depth_of_open`: with the executor (`ExecTheorem`, in place of Lemma 39), the serial update
  (`SerialPreparationStatement`) and the expansion of all gates on a small torus (`TorusExpansions`) they give the
  sharp depth for `E ≤ L ^ (2 - κ)` and every `κ > 0`.

The range `L ^ (2 - κ) ≤ E ≤ L ^ 2 / [1 + log (2 + L)] ^ p` of Theorem 1 needs more, and is not covered by these
reductions.
-/

namespace GibbsDepth
open GradedTransport

/-- **The change of scale with circuits**, from the three statements about it that are open. -/
theorem circuitScales_of_open {q : ℕ} (r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) (hroom : RoomStatement q r₀)
    (hphys : PhysicalFramesStatement q) (hT : GradedTransportStatement q) : CircuitScalesStatement q r₀ :=
  circuitScales_of_step (circuitStep_of hq hroom
    (VisitsTorus.visits_of_patch q hq (PatchVisit.patchVisit_of_transport q hq hT)) hphys
    (ExactRoom.exact_repair q r₀ hq))

/-- **The sharp depth on large tori**, `E ≤ L ^ c₀`, from the four statements that are open for it. -/
theorem sharp_large_depth_of_open {q r₀ : ℕ} [NeZero q] (hroom : 2 ≤ q → RoomStatement q r₀)
    (hphys : 2 ≤ q → PhysicalFramesStatement q) (hT : 2 ≤ q → GradedTransportStatement q)
    (hP : 2 ≤ q → ∀ (p : ℕ) (c : ℝ), 0 < c → FastPhases q r₀ (sparseWeak p c)) : SharpLargeTheorem q r₀ := by
  by_cases hq : 2 ≤ q
  · obtain ⟨p, c, hc, ha⟩ := circuitAmplitudes_of_scales hq
      (circuitScales_of_open r₀ hq (hroom hq) (hphys hq) (hT hq))
    exact sharp_large_depth_of_inputs (fun _ => ha) fun _ => hP hq p c hc
  · exact sharp_large_depth_of_inputs (W := sparseWeak 0 1) (fun h => absurd h hq) fun h => absurd h hq

/-- **The sharp depth for `E ≤ L ^ (2 - κ)`**, every `κ > 0`, from the seven statements that are open for it. -/
theorem slack_depth_of_open {q r₀ : ℕ} [NeZero q] (hroom : 2 ≤ q → RoomStatement q r₀)
    (hphys : 2 ≤ q → PhysicalFramesStatement q) (hT : 2 ≤ q → GradedTransportStatement q)
    (hP : 2 ≤ q → ∀ (p : ℕ) (c : ℝ), 0 < c → FastPhases q r₀ (sparseWeak p c)) (hX : 2 ≤ q → ExecTheorem q)
    (hU : 2 ≤ q → SerialPreparationStatement q) (hE : 2 ≤ q → TorusExpansions q r₀) : SlackDepthTheorem q r₀ :=
  slack_depth_of_inputs (fun hq => circuitScales_of_open r₀ hq (hroom hq) (hphys hq) (hT hq)) hP hX hU hE

end GibbsDepth
