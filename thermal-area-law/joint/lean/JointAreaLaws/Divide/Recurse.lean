import JointAreaLaws.Divide.Principle

/-! One finite recursive program for every tree depth and every leaf array in the family. -/
noncomputable section
namespace JointAreaLaws.Divide
open Bits Code Code.Script Kernel
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J A B : Type} [Format A] [Format B] {X : I → Type} {N : I → ℕ}
    {C : Context I} {T : Tape I} {f : ∀ i,X i → A} {Y : Result N X B}

structure Rules (C : Context I) (f : ∀ i,X i → A) (Y : Result N X B) : Prop where
  height : Small C.r N
  input : Fold.Short C.r f
  output : FitsResult C Y
  single : ∀ (T : Tape (Sigma X)),Supply (C.pull Sigma.fst) T →
    T.n = (fun _ => 1) → Reads T (fun j => f j.1 j.2) →
    Reads T (fun j => Y j.1 0 (Nat.zero_le _) j.2)
  merge : ∀ (T : Tape (Pair N X)),Supply (C.pull Pair.i) T →
    T.n = (fun j => ticks (j.k+1)) → Reads T Pair.k →
    Reads T (fun j => Y j.i j.k j.lt.le j.left) →
    Reads T (fun j => Y j.i j.k j.lt.le j.right) →
    Reads T (fun j => Y j.i (j.k+1) j.lt (j.left,j.right))

theorem Rules.system (h : Rules C f Y) :
    ∃ (P : Program) (b : I → ℕ),Small C.r b ∧
      System P (shared C) (fun i x => bits (f i x)) (code Y C) b := by
  apply of_programs (leaf_exec h.height h.input h.single) (make_child C h.height)
    (merge_pass h.height h.output h.merge) _ _ _ (h.output.room h.height)
  · exact scanner (fun j : Depth N => Divide.input C (owner j) (turn j))
  · exact input_size C h.height (f := owner) (k := turn) (fun j => j.property)
  exact scanner fun j : Node N X => (Divide.input C j.i j.k,Y j.i j.k j.le j.x)

theorem Rules.run (h : Rules C f Y) (ht : Supply C T) (hn : Calc C N)
    (hl : Linear T.r T.n (fun i => ticks (N i))) (x : ∀ i,Path (X i) (N i))
    (hx : Reads T (fun i => List.ofFn fun j => f i (flat _ (N i) (x i) j))) :
    Reads T fun i => Y i (N i) le_rfl (x i) := by
  obtain ⟨P,b,hb,hP⟩ := h.system
  have hi := h.input.inputs (fun i => flat _ (N i) (x i))
  rw [ht.size] at hi hb
  have he := rawEmit hx hi
  have hh := ht.read (input_calc C hn)
  have hv := Pass.pair hh he T.scan T.room (scanner _)
  have hr : Linear T.r T.n (fun i => time (b i) (N i)+12) := by
    have hu := h.height
    rw [ht.size] at hu
    exact (hl.times ((hu.add_right 1).mul ((hb.scale 10).add_right 50))).add_right 12
  have hp : Pass T.r T.n (fun i => bits (Divide.input C i (N i)) ++
      (List.ofFn fun j => f i (flat _ (N i) (x i) j)).flatMap bits)
      (fun i => bits (Divide.input C i (N i),Y i (N i) le_rfl (x i))) := by
    apply Pass.congr (X := fun i => head (shared C) i (N i) ++ raw
      (fun t => bits (f i t)) (N i) (x i))
      (Y := fun i => code Y C i (N i) le_rfl (x i))
      ⟨P.main,_,hr,fun i => (hP.visit _ _ le_rfl _).prefix⟩
    · intro i;rw [input_bits,raw,List.flatMap_def,List.map_ofFn,List.flatMap_def,List.map_ofFn];rfl
    intro i;rfl
  have hu : Reads T (fun i => (Divide.input C i (N i),Y i (N i) le_rfl (x i))) := hv.trans hp
  exact hu.snd


end JointAreaLaws.Divide
