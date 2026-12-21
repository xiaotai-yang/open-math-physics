import JointAreaLaws.Input.FullPrecision

/-! Increment the accuracy field on the binary machine. This lets the uniform proof use half the requested error internally while the external convention stays unchanged. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {d R k : ℕ} {M : Mode} {I : Type} {T : Tape I} {f : I → Job M d R k}

def down (S : Source d R) : Source d R :=
  {S with q := S.q-1,accuracy := (Nat.sub_le _ _).trans S.accuracy}

def lower (E : Experiment d R k) : Experiment d R k :=
  {E with toSource := down E.toSource}

theorem q_pos (j : Job M d R k) : 0 < j.q := by
  have h := j.ask
  rw [h.amount,accuracy]
  apply Nat.ceil_pos.mpr
  exact div_pos (log_pos (one_lt_div h.eps |>.mpr h.eps_lt)) (by positivity)

theorem shifted (f : I → Job M d R k) :
    Valid d (fun i => (f i).r) (fun i => (f i).n)
      (fun i => (down (f i).toSource).chain) :=
  Source.valid (S := fun i => down (f i).toSource) (small_p f)

theorem shifted_run (f : I → Job M d R k) :
    TimeValid d (fun i => (f i).r) (fun i => (f i).n)
      (fun i => (lower (f i).toExperiment).run) :=
  Experiment.valid (E := fun i => lower (f i).toExperiment) (small_p f)

theorem restore (ht : T.r = fun i => (f i).r)
    (h : Reads T fun i => (down (f i).toSource).chain) :
    Reads T fun i => (f i).chain := by
  let x i := (down (f i).toSource).chain.2.1
  have hs : Size T.r x := by rw [ht];exact (shifted f).header
  have hp := Calc.input hs
  have ha := h.snd.fst.expand hs (hp.fst.pair (hp.snd.fst.succ.pair hp.snd.snd))
  have he : Reads T (fun i => (f i).chain.2.1) := ha.congr fun i => by
    change ((f i).p,(f i).q-1+1,digit (f i).p (f i).b) = _
    rw [Nat.sub_add_cancel (q_pos (f i))];rfl
  exact h.fst.pair (he.pair h.snd.snd)

variable (f) {Y : I → Word} {N : I → ℕ}

theorem compile_heat_full (h : Pass (heatTape f).r (heatTape f).n (heatTape f).data Y)
    (hs : Small (heatTape f).r N) :
    ∃ (P : Machine) (K : ℝ),0 < K ∧ ∀ i,∃ t,
      P.Runs (Chain.wire (down (f i).toSource).chain) (Y i) t ∧
      BitBudget (f i).n t (K*(f i).scale) ∧ log (N i) ≤ K*(f i).scale := by
  have ht := restore (f := f) rfl (Reads.input (shifted f).room)
  exact compile f (((shifted f).parse (size_n f)).trans (Pass.trans ht h))
    ((shifted f).input (size_n f)) hs

theorem compile_run_full (h : Pass (raw f).r (raw f).n (raw f).data Y)
    (hs : Small (raw f).r N) :
    ∃ (P : Machine) (K : ℝ),0 < K ∧ ∀ i,∃ t,
      P.Runs (Run.wire (lower (f i).toExperiment).run) (Y i) t ∧
      BitBudget (f i).n t (K*(f i).scale) ∧ log (N i) ≤ K*(f i).scale := by
  have hu := Reads.input (shifted_run f).room
  have ht := (restore (f := f) rfl hu.fst).pair hu.snd
  exact compile f (((shifted_run f).parse (size_n f)).trans (Pass.trans ht h))
    ((shifted_run f).input (size_n f)) hs


end JointAreaLaws.Input
