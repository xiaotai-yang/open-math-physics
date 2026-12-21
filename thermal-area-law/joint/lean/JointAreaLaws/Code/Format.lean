import JointAreaLaws.Code.Routine
import JointAreaLaws.BitModel

/-! Typed self-delimiting formats. The integer and rational formats coincide with the simulation input and output conventions. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

class Format (A : Type) where
  bits : A → Word
  reads : Scannable bits

export Format (bits)
variable {A B I : Type} [Format A] [Format B]

instance : Format Bool := ⟨fun b => [b],scannable_bit _⟩
instance : Format Unit := ⟨fun _ => [],scannable_empty _⟩

instance : Format (A × B) where
  bits a := bits a.1 ++ bits a.2
  reads := (Format.reads.reindex Prod.fst).append (Format.reads.reindex Prod.snd)

instance : Format (List A) := ⟨sequence bits,Format.reads.list⟩

@[simp] theorem bit_bool (b : Bool) : bits b = [b] := rfl
@[simp] theorem bit_unit (a : Unit) : bits a = [] := rfl
@[simp] theorem bit_pair (x : A) (y : B) : bits (x,y) = bits x ++ bits y := rfl
@[simp] theorem bit_nil : bits ([] : List A) = [false] := rfl
@[simp] theorem bit_cons (x : A) (L : List A) :
    bits (x::L) = true :: bits x ++ bits L := rfl

theorem scanner (x : I → A) : Scannable (fun i => bits (x i)) := Format.reads.reindex x

theorem bool_bits (w : List Bool) : bits w = tag w ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [bit_cons,ih,bit_bool];simp [tag]

instance : Format ℕ where
  bits := Bits.nat
  reads := by
    have h := scanner Nat.bits
    simp only [bool_bits,tag] at h;exact h

instance : Format ℤ where
  bits := Bits.int
  reads := scanner (fun z : ℤ => (decide (z < 0),z.natAbs))

instance : Format ℚ where
  bits := Bits.rat
  reads := scanner (fun x : ℚ => (x.num,x.den))

theorem nat_bits (n : ℕ) : bits n = bits n.bits := (bool_bits _).symm
theorem int_bits (z : ℤ) : bits z = bits (decide (z < 0),z.natAbs) := rfl
theorem rat_bits (x : ℚ) : bits x = bits (x.num,x.den) := rfl
theorem complex_bits (z : Bits.Gaussian) : bits z = gaussian z := rfl

theorem tag_length (w : Word) : (tag w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [tag,List.flatMap_cons,List.length_append,List.length_cons] at *;simp;omega

theorem nat_length (n : ℕ) : (bits n).length = 2*n.bits.length + 1 := by
  rw [nat_bits,bool_bits,List.length_append,tag_length];rfl

theorem pair_length (x : A × B) : (bits x).length = (bits x.1).length + (bits x.2).length :=
  List.length_append

theorem list_length (l : List A) :
    (bits l).length = l.length+1 + (l.map fun x => (bits x).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [bit_cons,List.length_append,List.length_cons,List.length_cons,ih,List.map_cons,List.sum_cons]
    omega

def Size (r : I → ℕ) (x : I → A) := Fits r fun i => bits (x i)

namespace Size
variable {r : I → ℕ} {x : I → A} {y : I → B}

theorem const (r : I → ℕ) (a : A) : Size r (fun _ => a) := fits_const _ _
theorem bool (r : I → ℕ) (p : I → Bool) : Size r p := Small.const r 1

theorem reindex (h : Size r x) {J : Type} (f : J → I) :
    Size (fun j => r (f j)) (fun j => x (f j)) := Fits.reindex h f

theorem prod (h : Size r x) (g : Size r y) : Size r fun i => (x i,y i) := Fits.append h g

theorem fst {z : I → A × B} (h : Size r z) : Size r fun i => (z i).1 :=
  Small.mono h fun i => by simp [pair_length]

theorem snd {z : I → A × B} (h : Size r z) : Size r fun i => (z i).2 :=
  Small.mono h fun i => by simp [pair_length]

theorem magnitudes {l : I → List A} (h : Size r l) : Small r fun i => (l i).length :=
  Small.mono h fun i => by rw [list_length];omega

end Size


end JointAreaLaws.Code
