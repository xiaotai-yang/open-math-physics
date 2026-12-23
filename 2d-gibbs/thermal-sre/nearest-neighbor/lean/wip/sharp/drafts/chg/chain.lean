import GibbsDepth.PatchVisit
import GibbsDepth.CircuitVisitsTorus
import GibbsDepth.CircuitStep
import GibbsDepth.ScaleIteration
import GibbsDepth.ExactRepair
import GibbsDepth.GramBlocks
import GibbsDepth.FastAmplitudes
open GibbsDepth

/-- composition check: what is left for the final statement of C1 -/
theorem chain (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) (hroom : RoomStatement q r₀)
    (hphys : PhysicalFramesStatement q) (hT : GradedTransport.GradedTransportStatement q) :
    CircuitScalesStatement q r₀ :=
  circuitScales_of_step (circuitStep_of hq hroom
    (VisitsTorus.visits_of_patch q hq (PatchVisit.patchVisit_of_transport q hq hT)) hphys
    (ExactRoom.exact_repair q r₀ hq))

/-- and for the input (a) of the top level -/
theorem chainTop (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) (hroom : RoomStatement q r₀)
    (hphys : PhysicalFramesStatement q) (hT : GradedTransport.GradedTransportStatement q) :
    ∃ (p : ℕ) (c : ℝ), 0 < c ∧ CircuitAmplitudes q r₀ (sparseWeak p c) :=
  circuitAmplitudes_of_scales hq (chain q r₀ hq hroom hphys hT)

#print axioms chain
#print axioms chainTop
