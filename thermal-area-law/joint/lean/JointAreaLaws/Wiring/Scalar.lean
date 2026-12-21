import JointAreaLaws.Wiring.Clock

/-! Uniform Gaussian rational answers to both trace questions on the original chain. Combining the computed four-layer trace error and the physical input error uses the same tolerance for disconnected probes. -/
noncomputable section
namespace JointAreaLaws.Wiring
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {X K : I → Type} {B : Type} [Format B] [∀ i,Fintype (K i)]
    [∀ i,DecidableEq (K i)] {U : Device C T f X B} {soft : Bool}
    {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}

open Output

theorem scalar_error (j : Job M d R t) {x y z : ℂ} (h : ‖x-y‖ ≤ j.slack)
    (g : ‖y-z‖ ≤ 16*j.slack) : ‖x-z‖ ≤ j.ε := by
  rw [← sub_add_sub_cancel x y z]
  apply (norm_add_le _ _).trans
  linarith [h,g,j.ask.eps,show j.slack = j.ε/1000000 from rfl]

namespace Device.Ready
variable (h : U.Ready soft V seed) (hp : Probes C f)
include h hp

theorem otoc :
    Computes C T (fun i => (f i).H.otoc (f i).s (f i).left.V (f i).right.V)
      (fun i => (f i).ε) := by
  let A := U.expanded (fun i => (f i).left) hp.left
  let B := U.expanded (fun i => (f i).right) hp.right
  obtain ⟨v,hv,he⟩ := h.line.general (h.dynamic hp) (h.dynamic hp)
    (fun _ => Perturb.step_re _) (fun _ => Perturb.step_re _) A B A B
  refine ⟨v,hv,fun i => scalar_error _ ?_ (four_stable (f i) U.ok.enough)⟩
  have ht := Remove.trace_target (h.base i) (Perturb.step_re (f i).relTime)
    (Perturb.step_re (f i).relTime) (f i).V (f i).W (f i).V (f i).W
  unfold four
  rw [← ht]
  exact (he i).trans (cost_four (f i) U.ok.enough)

theorem twoPoint :
    Computes C T (fun i => (f i).H.twoPoint (f i).s (f i).left.V (f i).right.V)
      (fun i => (f i).ε) := by
  let A := U.expanded (fun i => (f i).left) hp.left
  let B := U.expanded (fun i => (f i).right) hp.right
  let E := Output.identity h.line
  obtain ⟨v,hv,he⟩ := h.line.general h.static (h.dynamic hp)
    (fun _ => Perturb.step_re _) (fun _ => Perturb.step_re _) E A E B
  refine ⟨v,hv,fun i => scalar_error _ ?_ (two_stable (f i) U.ok.enough)⟩
  have ht := Remove.trace_target (h.base i) (Perturb.step_re 0)
    (Perturb.step_re (f i).relTime) 1 (f i).V 1 (f i).W
  unfold two
  rw [← ht,map_one]
  exact (he i).trans (cost_two (f i) U.ok.enough)

end Device.Ready


end JointAreaLaws.Wiring
