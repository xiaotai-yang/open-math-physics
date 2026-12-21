import JointAreaLaws.Rates.Digits

/-! Connecting the integer scale choices to the operator and scalar transfer estimates. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Boundary Channel Kernel Port Loop
namespace Plan
variable {m : ℕ} {I A J X : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    [DecidableEq A] [Fintype X] [DecidableEq X] [Nonempty X] [Fintype J] [DecidableEq J]
    {p : Perm I} {a : Plan} {E : Finset I → Energy (I → X × X × X)} {B : I → Op (X × X)}
    {P : I → Data a.dim J X X X} {z : ℂ} {b : ℝ}

structure Certificate (a : Plan) (p : Perm I) (B : I → Op (X × X))
    (P : I → Data a.dim J X X X) (E : Finset I → Energy (I → X × X × X)) (z : ℂ) : Prop where
  groups : (Fintype.card I:ℝ) ≤ exp a.prec
  labels : a.Fits J
  small : ∀ i,‖1-B i‖ ≤ a.localStep
  safe : ∀ i,Safe a.levels (P i) a.bound
  circuit : ∃ G : I → Energy (X × X × X),
    Process.Circuit (buffer X (pairGates p B)) G E (a.slice z) a.ticks
      (a.wholeStep (Fintype.card I)) (a.residue (Fintype.card I)) ∧
    ∀ i,Realized a.levels (P i) (G i) (a.slice z) a.target

namespace Certificate

variable (h : a.Certificate p B P E z)

include h

omit [DecidableEq J] in
theorem B_norm (i : I) : ‖B i‖ ≤ exp a.localStep := by
  have he := h.small i
  rw [norm_sub_rev] at he
  linarith [norm_sub_norm_le (B i) 1,norm_one (α := Op (X × X)),add_one_le_exp a.localStep]

omit [Nonempty X] [DecidableEq J] in
theorem residue : a.ticks*a.residue (Fintype.card I) ≤ 1 :=
  (a.residue_bound h.groups).trans (a.target_small.trans (by norm_num))

omit [Nonempty X] [DecidableEq J] in
theorem stable : Stable a.levels p B P E (a.slice z) a.target a.bound :=
  let ⟨G,hc,hv⟩ := h.circuit
  ⟨a.target_pos.le,a.bound_one,h.safe,a.wholeStep _,a.residue _,G,hc,h.residue,hv⟩

omit [Nonempty X] [DecidableEq J] in
theorem price : Fintype.card I*(a.target/a.weight) ≤ 1 :=
  (a.relative_small h.groups).trans (by norm_num)

omit [DecidableEq J] in
theorem step (hz : z.re ≤ 1/2)
    (hu : Process.total a.weight E univ ≤ exp 1 * (E ∅).Z) :
    sx z.re (Data.chainOp a.levels p B P - heat (E ∅) z) ≤
      a.margin * (exp (1*z.re)*Process.volume (E ∅) z.re) := by
  obtain ⟨G,hc,hv⟩ := h.circuit
  have hh := chain_error hc ((a.slice_sum z).trans_le hz) a.weight_pos a.weight_le a.target_pos.le
    (a.pressure_budget h.groups) hu hv
  rwa [← show a.ticks = Kernel.ticks a.levels from rfl,a.slice_eq,a.slice_sum] at hh

end Certificate

def transfer (a : Plan) (p : Perm I) (B : I → Op (X × X)) (P : I → Data a.dim J X X X) (j : J) :
    Operator I (Active J) (X × X × X) :=
  ⟨exclude,fun i => Port.raw (tables a.levels p B P j i),(true,j)⟩

theorem Certificate.limit (h : a.Certificate p B P E z) (j : J) (hz : z.re ≤ 1/2)
    (hu : Process.total a.weight E univ ≤ exp 1 * (E ∅).Z) :
    (a.transfer p B P j).Limit p z.re a.fault
      (exp (2+1*z.re)*Process.volume (E ∅) z.re) a.stepCost := by
  refine ⟨?_,?_,?_⟩
  · rintro i ⟨x,y⟩;cases x <;> simp [transfer,Port.exclude]
  · intro i l r
    exact local_norm ((h.safe i).select j l.1) ((h.safe (p i)).select j r.1)
      (h.B_norm i) l.2 r.2
  have ht := Port.physical h.stable ((a.slice_sum z).trans_le hz) a.weight_pos a.weight_le
    h.price hu j
  have he : (Kernel.ticks a.levels:ℝ)*(a.slice z).re = z.re := a.slice_sum z
  rw [he] at ht;exact ht

theorem Certificate.invert (h : a.Certificate p B P E z) (j : J) (i : I) :
    Port.Inverse ((a.transfer p B P j).idleEntry i) a.inverse :=
  idle_inverse a.levels p P j i (h.small i) a.localStep_small

end Plan


end JointAreaLaws.Rates
