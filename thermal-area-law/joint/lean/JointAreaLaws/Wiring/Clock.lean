import JointAreaLaws.Wiring.Insertion

/-! The two evolution times used in the correlator outputs. The simulation uses a computable ratio of the rounded time and temperature. -/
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

theorem clock_step (h : Setup C T f) (hp : Probes C f) :
    Near (working h.known) (fun j => Perturb.step (f j.1).relTime) := by
  have ht := hp.time.qdiv h.B
  have hv := Acc.exactRat (G := working h.known) ((Engine.zero h.known).ext.lift ht)
    ((moderate_rat ht.size).pull Prod.fst)
  exact ((Near.rat _ (1/4)).sub ((Near.ofReal hv).mul (Near.imaginary _))).congr
    fun _ => by simp [Perturb.step,Perturb.atTime,Job.relTime]

theorem step_eq (s : ℝ) : Perturb.step s = 1/4-s*Complex.I := by
  unfold Perturb.step Perturb.atTime;push_cast;rfl

namespace Device.Ready
variable (h : U.Ready soft V seed)
include h

omit [(i : I) → DecidableEq (K i)] in
theorem dynamic (hp : Probes C f) :
    Can U.pool soft V (fun i => Perturb.step (f i).relTime) :=
  h.times _ (fun i => by rw [step_eq];exact (f i).complex) (clock_step U.setup hp)

omit [(i : I) → DecidableEq (K i)] in
theorem static : Can U.pool soft V (fun _ => Perturb.step 0) :=
  h.times _ (fun i => by simpa [step_eq] using (f i).quarter)
    ((Near.rat _ (1/4)).congr fun _ => by simp [step_eq])

end Device.Ready

def four (j : Job M d R t) :=
  target j.energy (Perturb.step j.relTime) (Perturb.step j.relTime) j.V j.W j.V j.W
def two (j : Job M d R t) :=
  target j.energy (Perturb.step 0) (Perturb.step j.relTime) 1 j.V 1 j.W

theorem four_stable (j : Job M d R t) (ha : Enough M.a d R t) :
    ‖four j-j.H.otoc j.s j.left.V j.right.V‖ ≤ 16*j.slack := by
  rw [four,← Perturb.otoc]
  exact (j.compared ha).pair (j.compared ha) (j.changeV ha) (j.changeW ha) (j.changeV ha)
    (j.changeW ha)

theorem two_stable (j : Job M d R t) (ha : Enough M.a d R t) :
    ‖two j-j.H.twoPoint j.s j.left.V j.right.V‖ ≤ 16*j.slack := by
  rw [two,← Perturb.twoPoint]
  exact (j.compared ha).static.pair (j.compared ha) (Perturb.Change.id j.slack_pos.le)
    (j.changeV ha) (Perturb.Change.id j.slack_pos.le) (j.changeW ha)

theorem cost_four (j : Job M d R t) (ha : Enough M.a d R t) :
    let D : ℝ := Fintype.card (Pairing d t)
    D*(D*(D*(D*j.plan.precisionGoal))) ≤ j.slack := by
  rw [pair_card]
  linarith [j.price_bound ha,j.plan.precisionGoal_pos]

theorem cost_two (j : Job M d R t) (ha : Enough M.a d R t) :
    let D : ℝ := Fintype.card (Pairing d t)
    (Fintype.card Unit:ℝ)*(D*(Fintype.card Unit*(D*j.plan.precisionGoal))) ≤ j.slack := by
  rw [pair_card,Fintype.card_unit,Nat.cast_one]
  have ht : 1 ≤ (components d t:ℝ) := by
    unfold components;push_cast
    exact one_le_pow₀ (one_le_pow₀ (Input.dim j.Λ))
  have hu := pow_le_pow_right₀ ht (show 2 ≤ 4 by decide)
  linarith [mul_le_mul_of_nonneg_right hu j.plan.precisionGoal_pos.le,j.price_bound ha,
    j.plan.precisionGoal_pos]


end JointAreaLaws.Wiring
