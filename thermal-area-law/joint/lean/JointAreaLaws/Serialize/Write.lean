import JointAreaLaws.Serialize.Enumerate

/-! Writing self-contained blocks without adding any extra tags to the external format. Only a single group and the common local data have to fit in the workspace. -/
noncomputable section
namespace JointAreaLaws.Serialize
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap Ribbon Unroll
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {X K : I → Type} {B : Type} [Format B] [∀ i,Fintype (K i)]
    [∀ i,DecidableEq (K i)] {U : Device C T f X B} {soft : Bool}
    {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}
variable {Y : I → Type} [∀ i,Fintype (Y i)] {S : Shadow.Shape (Engine.zero U.setup.known) Y}
    {a : ∀ j,Place (f (g j))} {F : ∀ i,Chain (f i) (Y i)}
variable [∀ i,DecidableEq (Y i)] {q : J → ℚ} {s : ∀ j, Fin (f (g j)).n}
    {b c : J → ℕ} {r v : ∀ j,Bond (f (g j)) (Y (g j))}

def Emits (T : Tape I) (W : I → Word) :=
  ∃ L : I → List Word, Feed T L ∧ ∀ i,(L i).flatten = W i

namespace Emits
variable {W Z : I → Word}
theorem congr (h : Emits T W) (he : ∀ i,W i = Z i) : Emits T Z := funext he ▸ h

theorem append (h : Emits T W) (g : Emits T Z) : Emits T fun i => W i ++ Z i := by
  obtain ⟨L,hL,e⟩ := h
  obtain ⟨R,hR,v⟩ := g
  exact ⟨_,hL.append hR,fun _ => by rw [List.flatten_append,e,v]⟩

theorem single {A : Type} [Format A] {y : I → A}
    (h : Supply C T) (hy : Output.Local C T y) : Emits T fun i => bits (y i) := by
  have ht : Output.Local C T (fun i => [bits (y i)]) :=
    hy.apply h fun _ _ _ _ hx => hx.raw.cons (Calc.const _ [])
  exact ⟨_,⟨ht.read,by rw [← h.size];exact ht.size.items⟩,fun _ => List.flatten_singleton⟩

theorem write (h : Emits T W) : Pass T.r T.n T.data W := by
  obtain ⟨L,hL,e⟩ := h
  have ht := hL.read.emit hL.size (fun _ _ => ()) (fun i => byIndex (L i) fun _ => id)
    (Reads.const T ()) (Sized.const _ (Size.const _ ())) fun J D g k _ _ hy =>
      (hy.congr (g' := fun j => byIndex (L (g j)) (fun _ => id) (k j))
        (fun j => by simp [byIndex,(k j).isLt])).pair (Calc.const _ ())
  refine ht.congr (fun _ => rfl) ?_
  intro i
  rw [range_flat,List.flatMap_def,List.map_id,bit_unit,List.append_nil,e]

end Emits

theorem supply {A : Type} [Format A] {y : I → A}
    (h : Supply C T) (hy : Output.Local C T y) : Supply (C.add y hy.size) T := by
  have hs : Fits T.r C.data := h.size ▸ C.small
  have ht := Pass.trans h.raw ((Executes.decode hs).weaken T.n)
  exact Supply.of_pass h.size (Pass.pair hy.read ht T.scan T.room (scanner _))

variable [∀ i,Nonempty (Y i)] {z : I → ℚ}

omit [(i : I) → DecidableEq (K i)] in
theorem bulk (H : U.Ready soft V seed) (hh : Ribbon.Readable U S F) (hz : Output.Local C T z) :
    Feed T fun i => List.ofFn (groupWord (f i) (make U S F z i)) := by
  let E := C.add z hz.size
  have hE : Supply E T := supply U.setup.context hz
  have hn : Size E.r (fun i => rows (f i)) := U.setup.number.size
  have ht := feed H
  apply ht.listed hE hn
  intro J D g a he _ hx
  have hv : Extension C D g := (C.extendsBy _ hz.size).trans he
  have hu : Ribbon.Edge U D g a := ⟨hv,hx.fst,hx.snd⟩
  exact group_code hh hu (he.lift (C.read _ hz.size))

omit [(i : I) → DecidableEq (K i)] in
theorem emits (H : U.Ready soft V seed) (hh : Ribbon.Readable U S F) (hz : Output.Local C T z) :
    Emits T fun i => (make U S F z i).bits := by
  have hc := count (U := U) (S := S) (F := F) (z := z)
  have hy := Emits.single U.setup.context ⟨U.setup.context.read hc,hc.size⟩
  have ht : Emits T (fun i => (List.ofFn (groupWord (f i) (make U S F z i))).flatten) :=
    ⟨_,bulk H hh hz,fun _ => rfl⟩
  exact (hy.append ht).congr fun _ => (bits_eq _ U.ok.radius _).symm

theorem represented (i : I) : (make U S F z i).amplitude =
    Normalize.output (f i) U.ok.radius (z i) (result (f i) (F i)) :=
  amplitude _ _ _ _ _


end JointAreaLaws.Serialize
