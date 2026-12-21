import JointAreaLaws.Serialize.Glyph

/-! Enumerating all slots of a group for the spectator equality check and the normalization denominator. Neither enumeration runs over all configurations of the chain. -/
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
variable {l : ∀ j,Packing.Local R (width (f (g j)))}
    {x y : ∀ j,Face (f (g j))}

theorem every {G : Shadow.Gauge I} {A : I → Type} [∀ i,Fintype (A i)]
    (P : Shadow.Shape G A) (R : ∀ i,A i → Prop)
    (h : ∀ (J : Type) (D : Context J) (f : J → I) (x : ∀ j,A (f j)),
      ∀ he : Extension G.C D f,(P.lift he).index x → Check D fun j => R (f j) (x j)) :
    Check G.C fun i => ∀ x,R i x := by
  apply (Check.all P.known P.width.size (fun i z => R i ((P.e i).symm z)) ?_).congr
  · intro i; exact ⟨fun ht x => by simpa using ht (P.e i x),fun ht _ => ht _⟩
  intro J D f k he hk
  apply h J D f (fun j => (P.e (f j)).symm (k j)) he
  exact hk.congr fun j => (congrArg Fin.val ((P.e (f j)).apply_symm_apply _)).symm

def coords (U : Device C T f X B) :
    Shadow.Shape (Engine.zero U.setup.known) (fun i => Packing.Local R (width (f i))) :=
  let fixed := fun n => Shadow.Shape.fixed (Engine.zero U.setup.known) (Shadow.fin n)
  (fixed 3).prod ((U.pool.sc.k.add (Known.const _ 2)).indices.prod ((fixed R).prod (fixed 2)))

theorem coordinate (he : Extension C D g) (hl : ((coords U).lift he).index l) :
    Coordinate D (f := fun j => f (g j)) l := by
  let G := (Engine.zero U.setup.known).lift he
  let fixed := fun n => Shadow.Shape.fixed G (Shadow.fin n)
  let L := ((U.pool.sc.lift he).k.add (Known.const G 2)).indices
  change ((fixed 3).prod (L.prod ((fixed R).prod (fixed 2)))).index l at hl
  exact ⟨hl.fst,hl.snd.fst,hl.snd.snd.fst,hl.snd.snd.snd⟩

theorem denominator (h : Ribbon.Edge U D g a) :
    Calc D fun j => multiplicity (f (g j)) (a j) := by
  let F j (l : Packing.Local R (width (f (g j)))) :=
    d.factorial / sizeAt (f (g j)).Λ (a j,l)
  let P := (coords U).lift h.ext
  apply (P.width.prod P.e F ?_).congr
  · intro j;unfold Unroll.multiplicity Spare;rw [Fintype.card_pi];simp only [Fintype.card_fin];rfl
  intro J' E z l' he hl
  have hu := (h.lift he).record.here
  exact (Calc.const E d.factorial).div
    (hu.dim (coordinate (U := U) (l := l') (h.ext.trans he) hl))

theorem aux_check (h : Ribbon.Edge U D g a)
    (hx : ((cells U).lift h.ext).index x) (hy : ((cells U).lift h.ext).index y) :
    Check D fun j => sameAux (f (g j)) (a j) (x j,y j) := by
  unfold sameAux
  apply every ((coords U).lift h.ext)
  intro K E z p he hp
  have hl := coordinate (U := U) (l := p) (h.ext.trans he) hp
  have hg := h.lift he
  have hh := hg.record.here.dim hl
  have hu := glyph_code hg (x := fun i => x (z i)) (hx.lift he) hl
  have hv := glyph_code hg (x := fun i => y (z i)) (hy.lift he) hl
  exact Check.eq (hu.div hh) (hv.div hh)


end JointAreaLaws.Serialize
