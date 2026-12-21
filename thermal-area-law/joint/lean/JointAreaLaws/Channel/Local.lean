import JointAreaLaws.Channel.Leg

/-! Local output data with no explicit time histories. A realization witness is needed only in the correctness proof. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Kernel
variable {d n : ℕ} {I J K X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

structure Data (d : ℕ) (J X Y Z : Type) where
  center : J → Op X
  first : J → Leg d Y
  last : J → Leg d Z

namespace Data

def packet (P : Data d J X Y Z) (n : ℕ) : Packet (ticks n) J X Y Z where
  core := P.center
  first j := (P.first j).forward n
  last j := (P.last j).backward n

def joinGate (n : ℕ) (B : Op (Z × Y)) (P Q : Data d J X Y Z) (j k : J) :=
  Leg.table B (P.last j) (Q.first k) n (P.last j).index (Q.first k).index

def chainOp (n : ℕ) (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z) :=
  assemble p (fun i => (P i).center) (fun i => joinGate n (B i) (P i) (P (p i)))

theorem chain_eq (p : Perm I) (B : I → Op (Z × Y)) {P : I → Data d J X Y Z}
    {F : I → Op (Fin (ticks n) → X × Y × Z)} (h : ∀ i,Shows ((P i).packet n) (F i)) :
    chainOp n p B P = connect (buffer X (pairGates p B)) (ticks n) F := by
  rw [assemble_eq p B h,chainOp]
  congr 1
  funext i a b
  exact (Leg.pair (B i) ((P i).last a) ((P (p i)).first b) n).symm

def combine (c : K → ℂ) (P : K → Data d J X Y Z) : Data d (K × J) X Y Z where
  center j := c j.1 • (P j.1).center j.2
  first j := (P j.1).first j.2
  last j := (P j.1).last j.2

theorem combine_shows (c : K → ℂ) {P : K → Data d J X Y Z}
    {F : K → Op (Fin (ticks n) → X × Y × Z)} (h : ∀ i,Shows ((P i).packet n) (F i)) :
    Shows ((combine c P).packet n) (∑ i,c i • F i) :=
  shows_sum (P := fun i => (P i).packet n) c h

variable [NeZero d] [DecidableEq J]

def absent (d : ℕ) [NeZero d] (j : J) : Data d J X Y Z where
  center k := if j = k then 1 else 0
  first _ := Leg.idle d Y
  last _ := Leg.idle d Z

theorem absent_shows (j : J) : Shows ((absent d j : Data d J X Y Z).packet n) 1 := by
  have he : (absent d j : Data d J X Y Z).packet n = Channel.absent (ticks n) J X Y Z j := by
    simp [absent,packet,Channel.absent,Leg.forward_idle,Leg.backward_idle]
  rw [he];exact shows_absent _

def flagOp (n : ℕ) (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z)
    (j : J) (s : Finset I) :=
  chainOp n p B (s.piecewise (fun _ => absent d j) P)

theorem flag_eq (p : Perm I) (B : I → Op (Z × Y)) {P : I → Data d J X Y Z}
    {F : I → Op (Fin (ticks n) → X × Y × Z)} (h : ∀ i,Shows ((P i).packet n) (F i))
    (j : J) (s : Finset I) :
    flagOp n p B P j s = branch (buffer X (pairGates p B)) F s := by
  apply chain_eq
  intro i
  by_cases he : i ∈ s
  · simp only [piecewise_eq_of_mem _ _ _ he]
    exact absent_shows _
  simp only [piecewise_eq_of_notMem _ _ _ he]
  exact h i

end Data


end JointAreaLaws.Channel
