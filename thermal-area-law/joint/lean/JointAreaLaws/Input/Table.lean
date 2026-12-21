import JointAreaLaws.Code.Input
import JointAreaLaws.Code.Radix

/-! Parsing the external format. A local table has a support count, that many site addresses and a dense square of signed pairs in row-major order. -/
namespace JointAreaLaws.Input
open Bits Code
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev Entry := ℤ × ℤ
abbrev Table := List ℕ × List Entry
abbrev Header := ℕ × ℕ × ℤ
abbrev Chain := List ℕ × Header × List Table
abbrev Run := Chain × ℤ × Table × Table

def Table.complete (d : ℕ) (T : Table) := T.2.length = (d^T.1.length)^2
def Table.wire (T : Table) : Word := counted bits T.1 ++ T.2.flatMap bits
def Chain.wire (C : Chain) : Word :=
  counted bits C.1 ++ (bits C.2.1 ++ counted Table.wire C.2.2)
def Run.wire (C : Run) : Word :=
  Chain.wire C.1 ++ (bits C.2.1 ++ (Table.wire C.2.2.1 ++ Table.wire C.2.2.2))

variable {I : Type} {r n : I → ℕ} {T : I → Table} {D : I → Chain}
    {X : I → Run} {d : ℕ}

theorem Table.parse (d : ℕ) (h : Size r T) (hd : ∀ i,Table.complete d (T i)) :
    Executes r (fun i => Table.wire (T i)) (fun i => bits (T i)) := by
  have h₁ := Executes.fields h.fst.magnitudes h.fst.items
  have h₂ := Executes.fields h.snd.magnitudes h.snd.items
  have hx := Calc.input h.fst
  have hp := (((Calc.const _ d).pow hx.length h.fst.magnitudes).pow_const 2).congr
    (g' := fun i => (T i).2.length) fun i => (hd i).symm
  have ht : Executes r (fun i => bits (T i).1) (fun i => bits (T i).1 ++ bits (T i).2.length) :=
    hx.pair hp
  have hv := (ht.suffix (fun i => (T i).2.flatMap bits))
  simp only [List.append_assoc] at hv
  exact (h₁.suffix _).trans (hv.trans (h₂.under (scanner _) h.fst))

structure Valid (d : ℕ) (r n : I → ℕ) (D : I → Chain) : Prop where
  count : Linear r n fun i => (D i).1.length
  addresses : Items r fun i => (D i).1
  header : Size r fun i => (D i).2.1
  total : Linear r n fun i => (D i).2.2.length
  terms : Items r fun i => (D i).2.2
  tables : ∀ i,∀ t ∈ (D i).2.2,Table.complete d t

theorem Valid.room (h : Valid d r n D) : Room r n fun i => bits (D i) :=
  (h.addresses.room h.count).append ((Fits.room h.header n).append (h.terms.room h.total))

theorem Valid.parse (h : Valid d r n D) (hn : Size r n) :
    Pass r n (fun i => Chain.wire (D i)) (fun i => bits (D i)) := by
  have ha := Pass.fields h.count (h.count.sized hn) h.addresses
  have ht := Pass.counted h.total (h.total.sized hn) h.terms Table.wire
    (fun J f x hx => Table.parse d ((h.terms.reindex f).size hx) fun j => h.tables _ _ (hx j))
  exact ha.concat (ht.under (scanner _) (Fits.room h.header _)) (h.addresses.room h.count)

theorem Valid.input (h : Valid d r n D) (hn : Size r n) :
    Room r n fun i => Chain.wire (D i) := (h.parse hn).consumed h.room

structure TimeValid (d : ℕ) (r n : I → ℕ) (X : I → Run) : Prop where
  basic : Valid d r n fun i => (X i).1
  probes : Size r fun i => (X i).2
  left : ∀ i,Table.complete d (X i).2.2.1
  right : ∀ i,Table.complete d (X i).2.2.2

theorem TimeValid.room (h : TimeValid d r n X) : Room r n fun i => bits (X i) :=
  h.basic.room.append (Fits.room h.probes n)

theorem TimeValid.parse (h : TimeValid d r n X) (hn : Size r n) :
    Pass r n (fun i => Run.wire (X i)) (fun i => bits (X i)) := by
  have hv := Table.parse d h.probes.snd.fst h.left
  have hw := Table.parse d h.probes.snd.snd h.right
  exact (h.basic.parse hn).concat (((hv.concat hw h.probes.snd.fst).under (scanner _)
    h.probes.fst).weaken n) h.basic.room

theorem TimeValid.input (h : TimeValid d r n X) (hn : Size r n) :
    Room r n fun i => Run.wire (X i) := (h.parse hn).consumed h.room


end JointAreaLaws.Input
