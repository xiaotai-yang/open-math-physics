import JointAreaLaws.Walk.Setup

/-! A uniform collection of bounded input rows. A query appends only the candidate coordinates to the unchanged row code. -/
noncomputable section
namespace JointAreaLaws.Walk
open Bits Code Finset Gibbs Matrix Real Search
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates Engine Shadow Conditioning Segment
variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X : I → Type} {C : Context I} {L : ℕ} {D : Context J} {f : J → I}

structure Board (C : Context I) (L : ℕ) (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (X : I → Type) (B : Type) [Format B] where
  e : Code.Order A
  hc : Calc C C.r
  a : I → Plan
  sc : Scale (Engine.zero hc) L a
  ha : ∀ i,Plan.Alphabet A (a i)
  b : I → ℝ
  pos : ∀ i,0 ≤ b i
  cold : ∀ i,b i ≤ ((a i).u:ℝ)^2
  call : Arguments C X B
  row : ∀ i,X i → Row A ((a i).Inner A)
  valid : ∀ i x,(row i x).Valid ((a i).link (b i))

namespace Board
variable (S : Board C L A X B)

def config (i : I) := Walk.config S.e (S.a i) (S.b i)
theorem settings (i : I) : (S.config i).Valid :=
  config_valid S.e (S.ha i) (S.pos i) (S.cold i)

def bare : Pool C L A X B where
  e := S.e
  hc := S.hc
  a := S.a
  sc := S.sc
  ha := S.ha
  b := S.b
  call := S.call
  row := S.row
  fields _ _ := Field.Pair.zero _ _
  legal i x :=
    ⟨S.valid i x,S.cold i,S.pos i,Field.legal_zero (I := Unit) (),
      by simpa only [← origin S.e (S.a i) (S.b i)] using
        (Stable.zero S.e (S.a i) (S.pos i)).allowed.small⟩

def Readable := Presented S.bare.each S.e S.bare.single

abbrev Choice (i : I) := {v : (S.a i).Index A // Allowed S.e (S.a i) (S.b i) v}
abbrev Letter (i : I) := X i × S.Choice i
def coordinates (i : I) (x : S.Choice i) := indices S.e (S.a i) x.val
def coordinatesInput : Arguments C S.Choice (List ℤ) where
  data := S.coordinates
  size := sized (S.sc.lift (Extension.pull C (@Sigma.fst I S.Choice))) S.e
    (v := fun j : Sigma S.Choice => j.2.val) (fun j => j.2.property.count)

def pool : Pool C L A S.Letter (B × List ℤ) where
  e := S.e
  hc := S.hc
  a := S.a
  sc := S.sc
  ha := S.ha
  b := S.b
  call := S.call.prod S.coordinatesInput
  row i x := S.row i x.1
  fields i x := (S.config i).fields x.2.val
  legal i x := ⟨S.valid i x.1,S.cold i,S.pos i,(S.config i).fields_h _,x.2.property.small⟩

def code (i : I) (x : S.Letter i) := (S.call.data i x.1,S.coordinates i x.2)

theorem bare_ok (h : S.Readable) : S.bare.Readable :=
  ⟨h,Fields.zero _ _⟩

theorem pool_ok (h : S.Readable) : S.pool.Readable := by
  let f (x : Sigma S.Letter) : Sigma X := ⟨x.1,x.2.1⟩
  have he : Extension S.call.ctx S.pool.call.ctx f :=
    S.call.extend S.pool.call.outer (x := fun j => j.2.1) S.pool.call.arg.fst
  have ht : Extension S.bare.station.C S.pool.station.C (addPrecision f) :=
    precision_ext he
  have hg : Presented S.bare.each S.e S.bare.single := h
  refine ⟨hg.lift ht,?_⟩
  let V := Sigma S.Letter × ℕ
  let v (x : V) := x.1.2.2.val
  have hu : Calc S.pool.station.C (fun x => indices S.e (S.a x.1.1) (v x)) :=
    (Engine.zero (S.pool.call.budget S.hc)).ext.lift S.pool.call.arg.snd
  exact materialize S.pool.each (fun x => S.b x.1.1) (v := v) (fun x => x.1.2.2.property.count) hu

def initial (i : I) (x : X i) : S.Letter i :=
  (x,⟨0,(Stable.zero S.e (S.a i) (S.pos i)).allowed⟩)

def settled (i : I) (x : S.Letter i) : Prop :=
  Stable S.e (S.a i) (S.b i) x.2.val

theorem initial_ok (i : I) (x : X i) : S.settled i (S.initial i x) :=
  Stable.zero S.e (S.a i) (S.pos i)

theorem open_row (i : I) (x : S.Letter i) :
    S.pool.row i x = S.row i x.1 := rfl

end Board


end JointAreaLaws.Walk
