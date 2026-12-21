import JointAreaLaws.Serialize.Spare

/-! Computing a virtual transfer entry at one actual site. In the interior of a group only the digit selector and virtual equality remain. -/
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

def bond (U : Device C T f X B) (S : Shadow.Shape (Engine.zero U.setup.known) Y) :=
  ((cells U).prod (cells U)).prod S
def order (U : Device C T f X B) (S : Shadow.Shape (Engine.zero U.setup.known) Y) :=
  (bond U S).prod (bond U S)

structure Position (U : Device C T f X B) (D : Context J) (g : J → I)
    (a : ∀ j,Place (f (g j))) (s : ∀ j,Fin (f (g j)).n) : Prop extends Ribbon.Edge U D g a where
  known : Calc D fun j => (s j).val
  inside : ∀ j,group (f (g j)) U.ok.radius (s j) = a j

namespace Position
variable (h : Position U D g a s)
include h

theorem lift {H : Type} {E : Context H} {z : H → J} (he : Extension D E z) :
    Position U E (fun k => g (z k)) (fun k => a (z k)) (fun k => s (z k)) :=
  ⟨h.toEdge.lift he,he.lift h.known,fun _ => h.inside _⟩

theorem dim : Calc D fun i => (f (g i)).Λ.spin ((f (g i)).Λ.site (s i))+1 :=
  site_dimension U.ok.radius h.record.here h.known h.inside

theorem selector {x y : ∀ j,Face (f (g j))} (hb : Calc D b) (hc : Calc D c)
    (hx : ((cells U).lift h.ext).index x) (hy : ((cells U).lift h.ext).index y) :
    Check D fun i => matchesAt (f (g i)) U.ok.radius (s i) (b i) (c i) (x i,y i) := by
  have ht := coordinates U.ok.radius h.record.toBasics (s := s) h.known
  have hu := glyph_code h.toEdge hx ht
  have hv := glyph_code h.toEdge hy ht
  exact (Check.eq (hu.mod h.dim) hb).both (Check.eq (hv.mod h.dim) hc)

end Position

omit [(i : I) → DecidableEq (Y i)] in
theorem block_code (H : Ribbon.Readable U S F) (h : Ribbon.Edge U D g a) (hq : Calc D q)
    (hr : ((bond U S).lift h.ext).index r)
    (hv : ((bond U S).lift h.ext).index v) :
    Calc D fun j => Unroll.block (f (g j)) (q j) (F (g j)) (a j) (r j) (v j) := by
  let Z := (cells U).lift h.ext
  change ((Z.prod Z).prod (S.lift h.ext)).index r at hr
  change ((Z.prod Z).prod (S.lift h.ext)).index v at hv
  have hl := weave_code h hr.fst.fst hv.fst.fst
  have hh := weave_code h hr.fst.snd hv.fst.snd
  have ht := H J D g a _ _ _ _ h hr.snd hv.snd hl hh
  have hγ := hq.qdiv (denominator h).toRat
  have hd := indicator_code (aux_check h hr.fst.fst hr.fst.snd)
  exact (hγ.greal.gtimes hd).gtimes ht

omit [(i : I) → DecidableEq (Y i)] in
theorem raw_code (H : Ribbon.Readable U S F) (h : Position U D g a s)
    (hq : Calc D q) (hb : Calc D b) (hc : Calc D c)
    (hr : ((bond U S).lift h.ext).index r)
    (hv : ((bond U S).lift h.ext).index v) :
    Calc D fun j => Unroll.raw (f (g j)) U.ok.radius (q j) (F (g j)) (s j) (b j) (c j) (r j) (v j) := by
  have hm := block_code H h.toEdge hq hr hv
  have ht := Check.eq h.known.succ (stop_code h.record.here)
  have he : Check D fun i => r i = v i :=
    (Check.eq hr.calc hv.calc).congr fun j => Fin.ext_iff.symm.trans (((bond U S).e (g j)).injective.eq_iff)
  have hu := ht.select hm (indicator_code he)
  let Z := (cells U).lift h.ext
  change ((Z.prod Z).prod (S.lift h.ext)).index r at hr
  have hh := indicator_code (h.selector hb hc hr.fst.fst hr.fst.snd)
  apply (hh.gtimes hu).congr
  intro i;unfold Unroll.raw;rw [h.inside]


end JointAreaLaws.Serialize
