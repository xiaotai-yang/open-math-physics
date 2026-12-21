import JointAreaLaws.Serialize.Entries

/-! All four boundary cases use a uniform algorithm, including the single-site case in which the output entry is a complete trace. -/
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

variable {x y : ∀ j,OpenBond (f (g j)) (Y (g j))}
theorem open_code (H : Ribbon.Readable U S F) (h : Position U D g a s)
    (hq : Calc D q) (hb : Calc D b) (hc : Calc D c)
    (hx : ((order U S).lift h.ext).index x)
    (hy : ((order U S).lift h.ext).index y) :
    Calc D fun j => openEntry (s j)
      (Unroll.raw (f (g j)) U.ok.radius (q j) (F (g j)) (s j) (b j) (c j)) (x j) (y j) := by
  let P := (bond U S).lift h.ext
  change (P.prod P).index x at hx
  change (P.prod P).index y at hy
  have hl := raw_code H h hq hb hc hy.fst hy.snd
  have hr := raw_code H h hq hb hc hx.snd hx.fst
  have hm := raw_code H h hq hb hc hx.snd hy.snd
  let Z j := Unroll.raw (f (g j)) U.ok.radius (q j) (F (g j)) (s j) (b j) (c j)
  have ht : Calc D (fun j => ∑ i,Z j i i) := by
    apply sum_code P (fun j i => Z j i i)
    intro K E z p he hp
    exact raw_code H (h.lift he) (he.lift hq) (he.lift hb) (he.lift hc) (r := p) (v := p) hp hp
  have h₁ := Check.eq h.known (Calc.const D 0)
  have h₂ := Check.eq h.known.succ h.record.n
  have hn := (Check.eq hx.fst.calc hy.fst.calc).select hm (Calc.const D 0)
  have he (i : J) : (P.e i (x i).1).val = (P.e i (y i).1).val ↔ (x i).1 = (y i).1 :=
    Fin.ext_iff.symm.trans (P.e i).injective.eq_iff
  apply (h₁.select (h₂.select ht hl) (h₂.select hr hn)).congr
  intro j
  unfold openEntry
  simp only [he,Z]

variable [∀ i,Nonempty (Y i)]
def make (U : Device C T f X B) (S : Shadow.Shape (Engine.zero U.setup.known) Y)
    (F : ∀ i,Chain (f i) (Y i)) (z : I → ℚ) (i : I) :=
  train (f i) U.ok.radius (z i) (F i) ((order U S).e i)

variable {z : I → ℚ}
theorem cap (i : I) :
    (make U S F z i).bond = Fintype.card (OpenBond (f i) (Y i)) :=
  bond_eq _ _ _ _ _

theorem size :
    Code.Small C.r fun i => (make U S F z i).bond :=
  (order U S).small.mono fun i => (cap i).le

theorem count :
    Calc C fun i => (make U S F z i).bond :=
  (order U S).known.congr fun i => (cap i).symm

theorem digit (h : Position U D g a s)
    {i : ∀ j,Fin (make U S F z (g j)).bond} (hi : Calc D (fun j => (i j).val)) :
    ((order U S).lift h.ext).index (fun j => decode (f (g j)) ((order U S).e (g j)) (i j)) :=
  hi.congr (fun j => (decode_index _ _ (i j)).symm)

theorem read (H : Ribbon.Readable U S F) (h : Position U D g a s)
    (hz : Calc D fun j => z (g j)) {x y : ∀ j,Fin ((f (g j)).Λ.spin ((f (g j)).Λ.site (s j))+1)}
    {u v : ∀ j,Fin (make U S F z (g j)).bond}
    (hx : Calc D fun j => (x j).val) (hy : Calc D fun j => (y j).val)
    (hu : Calc D fun j => (u j).val) (hv : Calc D fun j => (v j).val) :
    Calc D fun j => (make U S F z (g j)).tensor (s j) (x j) (y j) (u j) (v j) := by
  have ht := digit (S := S) (F := F) (z := z) h (i := u) hu
  have hw := digit (S := S) (F := F) (z := z) h (i := v) hv
  exact open_code H h hz hx hy ht hw


end JointAreaLaws.Serialize
