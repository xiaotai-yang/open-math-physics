import JointAreaLaws.Wiring.Row

/-! A common interface for the direct and optimized programs. Both recover the physical coordinates from the local arguments, even for intermediate field choices. -/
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

open Output
structure Device (C : Context I) (T : Tape I) (f : I → Job M d R t)
    (X : I → Type) (B : Type) [Format B] where
  setup : Setup C T f
  ok : Packing.Suitable M d R t
  site : ∀ i,X i → Site (f i)
  call : Arguments C X B
  unwrap : ∀ (J : Type) (D : Context J) (g : J → I) (x : ∀ j,X (g j)),
    Calc D (fun j => call.data (g j) (x j)) →
    Calc D (fun j => data (f (g j)) (site (g j) (x j)).1)
  field : ∀ i,X i → (f i).plan.Pair (Letter d R)
  legal : ∀ i x,Admissible (f i).plan (f i).B
    (localRow (f i) (site i x).1 (site i x).2) (field i x)
  input : ∀ i,Place (f i) → X i
  valid : ∀ i a,site i (input i a) = (a,Merge.ending a)

variable {X K : I → Type} {B : Type} [Format B]
    [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
namespace Device
variable (U : Device C T f X B)

def pool : Pool C M.L (Letter d R) X B where
  e := Engine.alphabet _
  hc := U.setup.known
  a i := (f i).plan
  sc := U.setup.scale U.setup.known
  ha i := Packing.alphabet (f i) U.ok
  b i := (f i).B
  call := U.call
  row i x := localRow (f i) (U.site i x).1 (U.site i x).2
  fields := U.field
  legal := U.legal

def packing (i : I) := Packing.layout (f i).Λ (geometry (f i) U.ok.radius)

theorem current (i : I) (a : Place (f i)) :
    U.pool.row i (U.input i a) = circuit (f i).toSource (width (f i)) a := by
  change localRow (f i) (U.site _ _).1 (U.site _ _).2 = _
  rw [U.valid];exact final_row _ U.ok.radius _

theorem extract (he : Extension C D g) {x : ∀ j,X (g j)}
    (hx : Calc D fun j => U.call.data (g j) (x j)) :
    File D (fun j => f (g j)) (fun j => (U.site (g j) (x j)).1) :=
  ⟨U.setup.toBasics.lift he,U.ok.radius,U.unwrap _ _ _ x hx⟩

theorem read (he : Extension C D g) {a : ∀ j,Place (f (g j))}
    (hx : Calc D fun j => U.call.data (g j) (U.input (g j) (a j))) :
    File D (fun j => f (g j)) a := by
  have ht := U.extract he (x := fun j => U.input (g j) (a j)) hx
  simpa only [U.valid] using ht

structure Ready (U : Device C T f X B) (soft : Bool)
    (V : Shadow.Shape (Engine.zero U.setup.known) K) (seed : ∀ i,K i) : Prop where
  line : Output.Line T U.pool soft V seed U.input
  times : ∀ z : I → ℂ,(∀ i,(f i).Span (z i)) →
    Near (working U.setup.known) (fun j => z j.1) → Can U.pool soft V z

variable {U} {soft : Bool} {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}

omit [(i : I) → DecidableEq (K i)] in
theorem Ready.base (h : U.Ready soft V seed) (i : I) :
    (h.line.E i).mat = onFactor (U.packing i) (f i).energy.mat := by
  rw [h.line.base]
  apply realization (f i).toSource (geometry (f i) U.ok.radius)
    (Segment.Grouped.line (h.line.path i)) rfl
  · intro j;exact congrArg (fun r => r.group.value) (U.current i j)
  intro j;exact congrArg Segment.Row.inter (U.current i j)

end Device
namespace Setup
variable (h : Setup C T f) (hm : Packing.Suitable M d R t)

def direct (h : Setup C T f) (hm : Packing.Suitable M d R t) :
    Device C T f (fun i => Site (f i)) Raw where
  setup := h
  ok := hm
  site _ x := x
  call := (h.board hm).bare.call
  unwrap _ _ _ _ hx := hx.fst
  field := (h.board hm).bare.fields
  legal := (h.board hm).bare.legal
  input _ a := (a,Merge.ending a)
  valid _ _ := rfl

def optimized (v : ∀ i,(h.board hm).State i (rows (f i))) :
    Device C T f (h.board hm).Letter (Raw × List ℤ) where
  setup := h
  ok := hm
  site _ x := x.1
  call := (h.board hm).pool.call
  unwrap _ _ _ _ hx := hx.fst.fst
  field := (h.board hm).pool.fields
  legal := (h.board hm).pool.legal
  input i a := ((a,Merge.ending a),v i a)
  valid _ _ := rfl
end Setup


end JointAreaLaws.Wiring
