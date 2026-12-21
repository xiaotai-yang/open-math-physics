import JointAreaLaws.Wiring.Stream

/-! The physical rows and their external words form a board for the uniform simulator. Closing a prefix zeros its outgoing coupling without changing any terms inside the prefix. -/
noncomputable section
namespace JointAreaLaws.Wiring
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 250000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}

open Walk
abbrev Site (j : Job M d R t) := Place j × Bool
abbrev Raw := Record × Bool

def symbol (j : Job M d R t) (x : Site j) : Raw := (data j x.1,x.2)

namespace Setup
variable (h : Setup C T f) (hm : Packing.Suitable M d R t)

def arguments (h : Setup C T f) (hr : 0 < R) : Arguments C (fun i => Site (f i)) Raw where
  data i := symbol (f i)
  size := by
    have hh := h.space hr (@Sigma.fst I (fun i => Site (f i))) (fun j => j.2.1)
    exact hh.prod (Size.bool _ (fun j => j.2.2))

def board (h : Setup C T f) (hm : Packing.Suitable M d R t) :
    Board C M.L (Letter d R) (fun i => Site (f i)) Raw where
  e := Engine.alphabet _
  hc := h.known
  a i := (f i).plan
  sc := h.scale h.known
  ha i := Packing.alphabet (f i) hm
  b i := (f i).B
  pos i := (f i).bpos.le
  cold i := (f i).cold
  call := h.arguments hm.radius
  row i x := localRow (f i) x.1 x.2
  valid i x := respects (f i) hm x.1 x.2

def direction (h : Setup C T f) (hm : Packing.Suitable M d R t) :
    Merge.Route (h.board hm) (fun i => Place (f i)) where
  read _ x b := (x,b)
  unchanged _ _ _ := rfl
  zero _ _ := rfl
  setEnd _ E u x b _ _ hd hb := by
    change Calc E (fun j => (data (f (u j)) (x j),b j)) at hd
    exact hd.fst.pair hb

include h
theorem raw (hr : 0 < R) :
    Reads T fun i => List.ofFn (fun a : Place (f i) => symbol (f i) (a,false)) := by
  have hr' : Feed T (fun i => List.ofFn (data (f i))) :=
    ⟨h.read hr,by
      rw [← h.context.size]
      exact Items.ofFn (X := fun i => data (f i)) (h.space hr (@Sigma.fst I (fun i => Place (f i))) (fun j => j.2))⟩
  have ht := hr'.map h.context (fun _ x => (x,false))
    (fun _ _ _ _ _ hx _ => hx.pair (Calc.const _ false))
  exact ht.read.congr fun _ => by rw [List.map_ofFn];rfl

theorem fits (i : I) : Merge.Route.fits (h.board hm) i (height (f i)) :=
  (Nat.cast_le.mpr (geometry (f i) hm.radius).bound).trans
    ((f i).n_le.trans (Real.exp_le_exp.mpr (f i).plan.p_prec))

theorem uniform (hr : (h.board hm).Readable) :
    Output.Layout T (h.board hm) (h.direction hm) (fun i => height (f i)) (fun _ => id) := by
  refine ⟨h.context,hr,h.low,h.levels,h.fits hm,?_,h.raw hm.radius⟩
  apply (Linear.bound T.r T.n).mono
  intro i;rw [h.count];exact (geometry (f i) hm.radius).bound

theorem realize (i : I) :
    ((h.direction hm).system i id).base =
      onFactor (layout (f i).Λ (geometry (f i) hm.radius)) (f i).energy.mat := by
  apply realization (f i).toSource (geometry (f i) hm.radius) ((h.direction hm).system i id) rfl
  · intro j;rfl
  intro j
  change (localRow (f i) j (Merge.ending j)).inter = _
  rw [final_row _ hm.radius];rfl

end Setup


end JointAreaLaws.Wiring
