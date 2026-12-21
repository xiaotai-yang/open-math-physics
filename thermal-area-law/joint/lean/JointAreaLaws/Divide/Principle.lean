import JointAreaLaws.Divide.Frames

/-! A recursion principle for an array of power-of-two length. The leaf and the joining routine receive the same external context, independent of the rest of the tape. -/
noncomputable section
namespace JointAreaLaws.Divide
open Bits Code Code.Script Kernel
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J A B : Type} [Format A] [Format B] {X : I → Type} {N : I → ℕ}
    {C : Context I} {T : Tape I} {f : ∀ i,X i → A} {Y : Result N X B}

def FitsResult (C : Context I) (Y : Result N X B) :=
  Room (fun j : Node N X => C.r j.i) (fun j => ticks j.k) (fun j => bits (Y j.i j.k j.le j.x))

def Left (C : Context I) (Y : Result N X B) (j : Pair N X) :=
  (input C j.i j.k,Y j.i j.k j.lt.le j.left)
def Right (C : Context I) (Y : Result N X B) (j : Pair N X) :=
  (input C j.i j.k,Y j.i j.k j.lt.le j.right)
def new (C : Context I) (Y : Result N X B) (j : Pair N X) :=
  (input C j.i (j.k+1),Y j.i (j.k+1) j.lt (j.left,j.right))

theorem FitsResult.room (hs : FitsResult C Y) (hn : Small C.r N) :
    Room (fun j : Node N X => C.r j.i) (fun j => ticks j.k) (value (code Y C)) :=
  Room.append (Fits.room (input_size C hn (f := Node.i (X := X))
    (k := Node.k) Node.le) _) hs

theorem leaf_exec (hn : Small C.r N) (hi : Fold.Short C.r f)
    (leaf : ∀ (T : Tape (Sigma X)), Supply (C.pull Sigma.fst) T →
      T.n = (fun _ => 1) → Reads T (fun j => f j.1 j.2) →
      Reads T (fun j => Y j.1 0 (Nat.zero_le _) j.2)) :
    Executes (fun j : Sigma X => C.r j.1)
      (leaves (shared C) (fun i x => bits (f i x))) (leafy (code Y C)) := by
  have he := input_size C hn (f := @Sigma.fst I X) (k := fun _ => 0) (fun _ => Nat.zero_le _)
  have hs := he.prod hi
  let T := Tape.encoded _ (fun _ => 1) _ (Fits.room hs (fun _ => 1))
  have hi' : Reads T (fun j => (input C j.1 0,f j.1 j.2)) := Reads.input _
  have ht : Supply (C.pull Sigma.fst) T := ⟨rfl,hi'.fst.snd.snd⟩
  have hh := hi'.fst.pair (leaf T ht rfl hi'.snd)
  have hp := Pass.short hh (Small.const _ 1)
  refine hp.congr ?_ ?_
  · intro j;change bits (input C j.1 0,f j.1 j.2) = _
    rw [bit_pair,input_bits];rfl
  intro j;rfl

theorem merge_pass (hn : Small C.r N) (hs : FitsResult C Y)
    (merge : ∀ (T : Tape (Pair N X)),Supply (C.pull Pair.i) T →
      T.n = (fun j => ticks (j.k+1)) → Reads T Pair.k →
      Reads T (fun j => Y j.i j.k j.lt.le j.left) →
      Reads T (fun j => Y j.i j.k j.lt.le j.right) →
      Reads T (fun j => Y j.i (j.k+1) j.lt (j.left,j.right))) :
    Pass (fun j : Pair N X => C.r j.i) (fun j => ticks (j.k+1))
      (stepInput (code Y C)) (stepOutput (code Y C)) := by
  have h := hs.room hn
  let l (j : Pair N X) : Node N X := ⟨j.i,j.k,j.lt.le,j.left⟩
  let r (j : Pair N X) : Node N X := ⟨j.i,j.k,j.lt.le,j.right⟩
  let n (j : Pair N X) := ticks (j.k+1)
  have hl : Room (fun j => C.r j.i) n (fun j => bits (Left C Y j)) :=
    size_change (h.reindex l) fun j => by change ticks j.k ≤ ticks (j.k+1);rw [ticks];omega
  have hr : Room (fun j => C.r j.i) n (fun j => bits (Right C Y j)) :=
    size_change (h.reindex r) fun j => by change ticks j.k ≤ ticks (j.k+1);rw [ticks];omega
  let T := Tape.encoded _ n (fun j => (Left C Y j,Right C Y j)) (hl.append hr)
  have hv : Reads T (fun j => (Left C Y j,Right C Y j)) := Reads.input _
  have hc : Supply (C.pull Pair.i) T := ⟨rfl,hv.fst.fst.snd.snd⟩
  have hu := merge T hc rfl hv.fst.fst.snd.fst hv.fst.snd hv.snd.snd
  have hk : Small T.r (Pair.k (N := N) (X := X)) := (hn.reindex Pair.i).mono fun j => j.lt.le
  exact (next_header (C := C) (f := Pair.i) hk hv.fst.fst).pair hu


end JointAreaLaws.Divide
