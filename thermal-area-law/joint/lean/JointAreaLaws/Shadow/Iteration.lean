import JointAreaLaws.Shadow.Orbit
import JointAreaLaws.Shadow.Matrix

/-! Polynomial local iteration with approximate complex registers. All decisions and output entries come from one fixed finite program at sufficiently high input precision. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J A : Type} [Format A] {G : Gauge I} {X Y : I → Type}
    [∀ i,Fintype (X i)] {S : Shape G X}
namespace Iteration
variable {T : Iteration S A Y}

namespace Orbit
variable (R : Orbit T)

theorem start (i : I) : R.data i 0 = T.payload i (R.x i) := by
  rw [data,cell,dif_pos (Nat.zero_le _),states]

theorem compute : Soft G fun i => R.data i (T.n i) := by
  obtain ⟨k,hk⟩ := R.beginRead.use
  obtain ⟨l,hl⟩ := R.stepRead.use
  obtain ⟨t,ht⟩ := R.enough k l
  let B := Subtype (G.high t)
  let f : B → I := Subtype.val
  have he : Extension G.C (G.above t).C f := Extension.pull _ _
  have hb := (hk B _ f he (fun j => (ht j.val j.property).1)).congr
    (g' := fun j => R.data (f j) 0) fun _ => (R.start _).symm
  refine ⟨t,?_⟩
  have hs : Sized (G.above t).C.r (fun j => T.n (f j)) (fun j => R.data (f j)) :=
    Size.reindex R.sized (fun j : Time (fun j => T.n (f j)) => (⟨(f j.val.1,j.val.2),j.property⟩ : Time T.n))
  apply (he.lift T.count).counted (he.small (G.base T.length)) (fun j => R.data (f j)) hb hs
  intro J D g m hg hm hc hd
  let u j := R.next (f (g j)) (m j) (hm j)
  have hw := he.trans hg
  have hp : Calc D fun j => R.remaining (f (g j)) (m j) :=
    ((hw.lift G.precision).sub (hw.lift (G.value R.a))).sub
      (hc.mul (hw.lift (G.value R.b)))
  have hu : Extension (Trial.ctx T) D u := Trial.extend hw (hc.pair (hp.pair hd))
  have hv (j : J) : (Trial.gauge T).high l (u j) :=
    (ht _ (g j).property).2 _ (hm j).le
  exact (hl J D u hu hv).congr fun j => (R.data_step _ _ (hm j)).symm

include R in
theorem finish :
    ∃ y : ∀ i,Y i, (∀ i,T.ok i (T.n i) (y i)) ∧ Soft G (fun i => T.tag i (y i)) ∧
      Values S (fun i => T.val i (y i)) := by
  let y i := (R.cell i (T.n i)).1
  let v i := (R.cell i (T.n i)).2
  have hy (i) : T.ok i (T.n i) (y i) := (R.good i _ le_rfl).1
  have hv (i) : Close (G.p i) (R.remaining i (T.n i)) (v i) (T.val i (y i)) :=
    (R.good i _ le_rfl).2
  obtain ⟨k,hk⟩ := R.compute
  refine ⟨y,hy,⟨k,hk.fst⟩,?_⟩
  have hb : Light G (fun i => T.val i (y i)) :=
    (T.bound _ id T.n y (fun _ => le_rfl) hy).2
  exact hb.recover (v := v) ⟨k,hk.snd⟩ G.precision G.digits hv R.small R.total

end Orbit

theorem run (T : Iteration S A Y) (x : ∀ i,Y i)
    (h₀ : ∀ i,T.ok i 0 (x i)) (ht : Soft G (fun i => T.tag i (x i)))
    (hv : Values S (fun i => T.val i (x i))) (h : T.Action) :
    ∃ y : ∀ i,Y i, (∀ i,T.ok i (T.n i) (y i)) ∧ Soft G (fun i => T.tag i (y i)) ∧
      Values S (fun i => T.val i (y i)) :=
  let ⟨R⟩ := h.orbit h₀ ht hv;R.finish

end Iteration


end JointAreaLaws.Shadow
