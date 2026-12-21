import JointAreaLaws.Wiring.Locate

/-! Uniform Boolean computation of a matrix-unit entry on any slab. The proof includes the lookup and both the quotient and remainder tests. -/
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
variable {a : ∀ i,Place (f i)} {l : ∀ i,Packing.Local R (width (f i))}
variable {p : ℕ} {L : I → List ℕ} {u : I → Pairing d p}
    {G : Shadow.Gauge I} {e : Code.Order (Letter d R)}
    {b : ∀ i,Fin (width (f i)+2)} {w : Fin 3}

structure UnitCode (C : Context I) (L : I → List ℕ) (u : I → Pairing d p) : Prop where
  list : Calc C L
  row : Calc C fun i => (u i).1.val
  col : Calc C fun i => (u i).2.val

theorem UnitCode.lift (h : UnitCode C L u) (he : Extension C D g) :
    UnitCode D (fun j => L (g j)) (fun j => u (g j)) :=
  ⟨he.lift h.list,he.lift h.row,he.lift h.col⟩

theorem decision {P : I → Prop} (hc : Check G.C P) : Near G fun i => truth (P i) := by
  classical
  exact (Near.ite hc.result (Near.one G) (Near.zero G)).congr fun _ => by simp [truth]

theorem gate_check (ha : Directory C f a) (hl : Coordinate C (f := f) l)
    (hu : UnitCode C L u) {x y : I → Glyph d}
    (hx : Calc C fun i => (x i).val) (hy : Calc C fun i => (y i).val) :
    Check C fun i => agree (f i).Λ (L i) (u i) (a i,l i) (x i) (y i) := by
  have hv := ha.dim hl
  have hs := ha.assigned hl
  have ht := before hu.list hs
  have hn' : Small C.r fun i => prior (L i) (source (f i).n (a i) (l i)) :=
    hu.list.size.magnitudes.mono fun _ => List.length_filter_le _ _
  have h₁ := Check.eq (axis_code d hu.row ht hn') (hx.mod hv)
  have h₂ := Check.eq (axis_code d hu.col ht hn') (hy.mod hv)
  have h₃ := Check.eq (hx.mod hv) (hy.mod hv)
  have hh := ha.marked hl hu.list
  apply ((Check.eq (hx.div hv) (hy.div hv)).both (hh.branch (h₁.both h₂) h₃)).congr
  intro i
  unfold agree Packing.test
  change (_ ∧ if Packing.marked (f i).Λ.length _ _ then _ else _) ↔ _
  by_cases he : Packing.marked (f i).Λ.length (L i) (a i,l i)
  · rw [if_pos he,dif_pos he];rfl
  rw [if_neg he,dif_neg he]

theorem letter_digit {x : I → Letter d R} {r : I → Fin R} {t : I → Fin 2}
    (hx : Calc C fun i => (e (x i)).val)
    (hr : Calc C fun i => (r i).val) (ht : Calc C fun i => (t i).val) :
    Calc C fun i => ((x i) (r i) (t i)).val := by
  let F (a : Letter d R) := List.ofFn fun j => List.ofFn fun k => (a j k).val
  have h := Calc.readFixed e hx F
  have hv := Calc.atIndex (F := fun i j => List.ofFn fun k => (x i j k).val) h (k := r) hr
  exact Calc.atIndex (F := fun i k => (x i (r i) k).val) hv (k := t) ht

theorem plate_check (ha : Directory C f a) (hu : UnitCode C L u) (w : Fin 3)
    (hb : Calc C fun i => (b i).val) {x y : I → Letter d R}
    (hx : Calc C fun i => (e (x i)).val) (hy : Calc C fun i => (e (y i)).val) :
    Check C fun i => activeCell (f i).Λ (L i) (u i) (a i) w (b i) (x i) (y i) := by
  refine Check.all (Calc.const C R) (Small.const _ _) (fun i r => ∀ k,
    agree (f i).Λ (L i) (u i) (a i,w,b i,r,k) (x i r k) (y i r k)) ?_
  intro J D g r he hr
  refine Check.all (Calc.const D 2) (Small.const _ _) (fun j k =>
    agree (f (g j)).Λ (L (g j)) (u (g j)) (a (g j),w,b (g j),r j,k)
      (x (g j) (r j) k) (y (g j) (r j) k)) ?_
  intro K E z t hz ht
  have hi := he.trans hz
  let v (s : K) : Packing.Local R (width (f (g (z s)))) := (w,b (g (z s)),r (z s),t s)
  have hv : Coordinate E (f := fun s => f (g (z s))) v :=
    ⟨Calc.const _ w.val,hi.lift hb,hz.lift hr,ht⟩
  have hx' := letter_digit (e := e) (x := fun s => x (g (z s))) (r := fun s => r (z s))
    (t := t) (hi.lift hx) (hz.lift hr) ht
  have hy' := letter_digit (e := e) (x := fun s => y (g (z s))) (r := fun s => r (z s))
    (t := t) (hi.lift hy) (hz.lift hr) ht
  exact gate_check (ha.lift hi) hv (hu.lift hi)
    (x := fun s => x (g (z s)) (r (z s)) (t s))
    (y := fun s => y (g (z s)) (r (z s)) (t s)) hx' hy'

theorem plate_grid (ha : Directory G.C f a) (hu : UnitCode G.C L u)
    (e : Code.Order (Letter d R)) (w : Fin 3)
    (hb : Calc G.C fun i => (b i).val) :
    Grid (Shadow.Shape.fixed G e) (Shadow.Shape.fixed G e) fun i =>
      plate (f i).Λ (L i) (u i) (a i) w (b i) := by
  apply Grid.intro
  intro J D g x y he hx hy
  simp only [plate_entry]
  exact decision (plate_check (e := e) (ha.lift he) (hu.lift he) w
    (b := fun j => b (g j)) (he.lift hb) hx.calc hy.calc)


end JointAreaLaws.Wiring
