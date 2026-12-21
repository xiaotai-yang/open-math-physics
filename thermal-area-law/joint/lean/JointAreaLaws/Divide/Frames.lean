import JointAreaLaws.Divide.Budget

/-! A depth counter and small shared input accompany each block. The program obtains the child depth by binary subtraction and passes identical contexts to the children. -/
noncomputable section
namespace JointAreaLaws.Divide
open Bits Code Code.Script Kernel
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I J A B : Type} [Format A] [Format B] {X : I → Type} {N : I → ℕ}
    {C : Context I} {T : Tape I} {f : J → I}

abbrev Header := Bool × ℕ × Word
abbrev Return (B : Type) := Header × B
abbrev Result (N : I → ℕ) (X : I → Type) (B : Type) :=
  ∀ i,∀ k,k ≤ N i → Path (X i) k → B

def input (C : Context I) (i : I) (k : ℕ) : Header := (decide (k ≠ 0),k,C.data i)
def shared (C : Context I) (i : I) := bits (C.data i)
def code (Y : Result N X B) (C : Context I) : Out N X :=
  fun i k h t => bits (input C i k,Y i k h t)

theorem input_bits (C : Context I) (i : I) (k : ℕ) :
    bits (input C i k) = head (shared C) i k := rfl

theorem input_calc (C : Context I) {k : I → ℕ} (h : Calc C k) :
    Calc C fun i => input C i (k i) := h.nonzero.pair (h.pair C.raw)

theorem input_size (C : Context I) (hn : Small C.r N)
    {k : J → ℕ} (hk : ∀ j,k j ≤ N (f j)) :
    Size (fun j => C.r (f j)) (fun j => input C (f j) (k j)) :=
  (Size.bool _ _).prod (((hn.reindex f).mono hk).encoded.prod (C.raw.size.reindex f))

def reduce (x : Header) : Header := (decide (x.2.1-1 ≠ 0),x.2.1-1,x.2.2)

theorem calc_child {r : I → ℕ} {x : I → Header} (hs : Size r x) :
    Executes r (fun i => bits (x i)) (fun i => bits (reduce (x i),reduce (x i))) := by
  have hv := Calc.input hs
  have hc := hv.snd.fst.pred
  have he := hc.nonzero.pair (hc.pair hv.snd.snd)
  exact he.pair he

theorem child_eq (C : Context I) (i : I) (k : ℕ) :
    reduce (input C i (k+1)) = input C i k := by simp [reduce,input]

theorem make_child (C : Context I) (hn : Small C.r N) :
    Executes (fun j : Floor N => C.r j.1) (callIn N (shared C)) (callOut N (shared C)) := by
  have hs := input_size C hn (f := fun j : Floor N => j.1)
    (k := fun j => j.2.val+1) (fun j => j.2.isLt)
  apply (calc_child hs).congr
  · intro j;exact input_bits _ _ _
  intro j
  rw [child_eq,bit_pair,input_bits];rfl

theorem rawEmit {L : I → List A} (hl : Reads T L) (hi : Items T.r L) :
    Pass T.r T.n T.data (fun i => (L i).flatMap bits) := by
  have ht := hl.emit hi (fun _ _ => ()) (fun i => byIndex (L i) fun _ => bits)
    (Reads.const _ ()) (Sized.const _ (Size.const _ ())) fun J D f k hr _ hy =>
      (hy.raw.congr (g' := fun j => byIndex (L (f j)) (fun _ => bits) (k j)) (fun j => by
        simp [byIndex,(k j).isLt])).pair (Calc.const _ ())
  simpa only [range_flat,bit_unit,List.append_nil] using ht

theorem combine_size {r n : I → ℕ} {x : I → A} {y : I → B}
    (h : Room r n (fun i => bits (x i))) (g : Room r n (fun i => bits (y i))) :
    Room r n (fun i => bits (x i,y i)) := h.append g

theorem size_change {r n m : I → ℕ} {Z : I → Word}
    (h : Room r n Z) (hm : ∀ i,n i ≤ m i) : Room r m Z :=
  let ⟨k,hk⟩ := h
  ⟨k,fun i => (hk i).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hm i)))⟩

theorem read_succ {k : I → ℕ} (h : Reads T k) (hs : Size T.r k) :
    Reads T fun i => k i+1 := h.expand hs (Calc.input hs).succ

theorem next_header {D : Tape J} {k : J → ℕ} (hs : Small D.r k)
    (hh : Reads D (fun j => input C (f j) (k j))) :
    Reads D fun j => input C (f j) (k j+1) :=
  ((Reads.const D true).pair ((read_succ hh.snd.fst hs.encoded).pair hh.snd.snd)).congr
    fun _ => by simp [input]


end JointAreaLaws.Divide
