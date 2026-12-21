import JointAreaLaws.Ribbon.Read

/-! Exact computation of an observable insertion and the three components of a physical label. The fixed probe address is decoded by ordinary table access. -/
noncomputable section
namespace JointAreaLaws.Ribbon
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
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

variable {x y : ∀ j,Face (f (g j))} {u : J → Pairing d t}
    {O : ∀ i,Observable (f i).Λ t}

abbrev pairOrder (d t : ℕ) := Engine.alphabet (Pairing d t)

theorem pair_digits (h : Calc D fun j => (pairOrder d t (u j)).val) :
    Calc D fun j => ((u j).1.val,(u j).2.val) :=
  Calc.readFixed (pairOrder d t) h (fun v => (v.1.val,v.2.val))

theorem unit_code (h : Edge U D g a) (ho : Calc C fun i => (O i).table (f i).p)
    (hu : Calc D fun j => (pairOrder d t (u j)).val) :
    UnitCode D (fun j => sites (O (g j)).support) u :=
  ⟨h.ext.lift ho.fst,(pair_digits hu).fst,(pair_digits hu).snd⟩

theorem coeff_code (h : Edge U D g a) (ho : Calc C fun i => (O i).table (f i).p)
    (hu : Calc D fun j => (pairOrder d t (u j)).val) :
    Calc D fun j => ((O (g j)).table (f (g j)).p).probe d (f (g j)).p (u j) :=
  probe_code (u := u) (h.ext.lift ho) h.record.p h.record.p_small
    (pair_digits hu).fst (pair_digits hu).snd

theorem registers (h : Edge U D g a) (hx : ((cells U).lift h.ext).index x) :
    Register D U.pool.e (fun j => f (g j)) (fun j => (x j).1) ∧
    Register D U.pool.e (fun j => f (g j)) (fun j => (x j).2.1) ∧
    Register D U.pool.e (fun j => f (g j)) (fun j => (x j).2.2) := by
  let G := (Engine.zero U.setup.known).lift h.ext
  let A := Shadow.Shape.fixed G U.pool.e
  let P := (A.prod A).prod (h.low.layer U.pool.e)
  change (P.prod (P.prod P)).index x at hx
  have hl := hx.fst
  have hm := hx.snd.fst
  have hr := hx.snd.snd
  exact ⟨⟨hl.fst.fst.calc,hl.fst.snd.calc,hl.snd.calc⟩,
    ⟨hm.fst.fst.calc,hm.fst.snd.calc,hm.snd.calc⟩,
    ⟨hr.fst.fst.calc,hr.fst.snd.calc,hr.snd.calc⟩⟩

theorem element_code (h : Edge U D g a) (ho : Calc C fun i => (O i).table (f i).p)
    (hu : Calc D fun j => (pairOrder d t (u j)).val)
    (hx : ((cells U).lift h.ext).index x) (hy : ((cells U).lift h.ext).index y) :
    Calc D fun j => element (f (g j)) (a j) (O (g j)) (u j) (x j) (y j) := by
  obtain ⟨x₁,x₂,x₃⟩ := registers h hx
  obtain ⟨y₁,y₂,y₃⟩ := registers h hy
  have ha := unit_code h ho hu
  have h₁ := section_check h.record.here ha 1 x₁ y₁
  have h₂ := section_check h.record.here ha 2 x₂ y₂
  have h₃ := section_check h.record.next ha 0 x₃ y₃
  exact indicator_code (h₁.both (h₂.both h₃))

theorem weave_code (h : Edge U D g a)
    (hx : ((cells U).lift h.ext).index x) (hy : ((cells U).lift h.ext).index y) :
    ((cells U).lift h.ext).index (fun j => weave (x j) (y j)) := by
  let P := h.low.cell U.pool.e
  change (P.prod (P.prod P)).index x at hx
  change (P.prod (P.prod P)).index y at hy
  have hh := hx.fst.pair (hx.snd.snd.pair hy.snd.fst)
  exact hh


end JointAreaLaws.Ribbon
