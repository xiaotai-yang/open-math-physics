import JointAreaLaws.Shadow.Complex

/-! Finite index sets with a known enumeration and polynomial cardinality. Product coordinates use mixed radix, including empty factors. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

structure Shape {I : Type} (G : Gauge I) (X : I → Type) [∀ i,Fintype (X i)] where
  e : ∀ i,Code.Order (X i)
  small : Small G.w fun i => Fintype.card (X i)
  known : Calc G.C fun i => Fintype.card (X i)

variable {I J K : Type} {G : Gauge I} {D : Context J} {E : Context K}
    {f : J → I} {g : K → J} {n : I → ℕ}
    {X Y : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]

def lex {X Y : Type} [Fintype X] [Fintype Y] (e : Code.Order X) (f : Code.Order Y) :
    Code.Order (X × Y) :=
  ((Equiv.prodCongr e f).trans finProdFinEquiv).trans (finCongr (Fintype.card_prod _ _).symm)

def fin (n : ℕ) : Code.Order (Fin n) := finCongr (Fintype.card_fin _).symm

namespace Shape
variable (S : Shape G X) (T : Shape G Y)

def index (x : ∀ i,X i) := Calc G.C fun i => (S.e i (x i)).val
def width : Width G.C X := ⟨G.base S.small,S.known⟩
def lift (he : Extension G.C D f) : Shape (G.lift he) (fun j => X (f j)) :=
  ⟨fun j => S.e (f j),S.small.reindex f,he.lift S.known⟩

def pull (f : J → I) := S.lift (Extension.pull G.C f)
def above (k : ℕ) := S.pull (@Subtype.val I (G.high k))
def atBits (hc : Calc G.C n) (hs : Small G.C.r n) : Shape (G.atBits hc hs) X :=
  ⟨S.e,S.small,S.known⟩

def prod : Shape G (fun i => X i × Y i) :=
  ⟨fun i => lex (S.e i) (T.e i),
    (S.small.mul T.small).mono fun _ => (Fintype.card_prod _ _).le,
    (S.width.pair T.width).known⟩

def interval (h : Calc G.C n) (hs : Small G.w n) : Shape G (fun i => Fin (n i)) :=
  ⟨fun i => fin (n i),hs.mono fun _ => (Fintype.card_fin _).le,(width_fin h (G.base hs)).known⟩

def fixed (G : Gauge I) {A : Type} [Fintype A] (e : Code.Order A) : Shape G (fun _ => A) :=
  ⟨fun _ => e,Small.const _ _,Calc.const _ _⟩

def pos (j : Sigma X) := (S.e j.1 j.2).val

theorem size_pos : Size (G.C.pull (@Sigma.fst I X)).r S.pos :=
  (S.width.size.encoded.reindex Sigma.fst).below fun j => (S.e j.1 j.2).isLt.le

def localCtx := (G.C.pull Sigma.fst).add S.pos S.size_pos
theorem keep : Extension G.C S.localCtx Sigma.fst :=
  (Extension.pull G.C _).trans ((G.C.pull Sigma.fst).extendsBy S.pos S.size_pos)
def focus : Gauge (Sigma X) := G.lift S.keep
theorem key : Calc S.focus.C S.pos := (G.C.pull Sigma.fst).read _ S.size_pos

theorem focus_lift {v : ∀ j,X (f j)} (he : Extension G.C D f)
    (hv : Calc D (fun j => (S.e (f j) (v j)).val)) :
    Extension S.focus.C D (fun j => ⟨f j,v j⟩) :=
  ⟨he.1,Executes.pair hv he.2 D.scan D.small (scanner _)⟩

theorem access {A : Type} [Format A] {F : ∀ i,X i → A}
    (h : Calc S.focus.C (fun j => F j.1 j.2)) : Access G.C S.e F :=
  fun _ _ _ _ he hv => (S.focus_lift he hv).lift h

theorem write {A : Type} [Format A] {F : ∀ i,X i → A}
    (h : Calc S.focus.C (fun j => F j.1 j.2)) :
    Calc G.C (fun i => table (S.e i) (F i)) := S.width.array _ _ (S.access h)

theorem read {A : Type} [Format A] {F : ∀ i,X i → A}
    (h : Calc G.C (fun i => table (S.e i) (F i))) :
    Calc S.focus.C (fun j => F j.1 j.2) :=
  h.access _ _ _ Sigma.snd S.keep S.key

variable {S T} {x y : ∀ i,X i} {z : ∀ i,Y i} {v : ∀ i,X i × Y i}

theorem index.calc (h : S.index x) : Calc G.C fun i => (S.e i (x i)).val := h

theorem index.lift (h : S.index x) (he : Extension G.C D f) :
    (S.lift he).index (fun j => x (f j)) := he.lift h

theorem index.pull (h : S.index x) (f : J → I) :
    (S.pull f).index (fun j => x (f j)) := h.lift (Extension.pull _ f)

theorem index.eq [∀ i,DecidableEq (X i)] (h : S.index x) (g : S.index y) :
    Calc G.C fun i => decide (x i = y i) := by
  apply (h.calc.eq g.calc).congr
  intro i;simp [Fin.val_inj]

theorem index.pair (h : S.index x) (g : T.index z) :
    (S.prod T).index (fun i => (x i,z i)) :=
  (g.calc.add (T.known.mul h.calc)).congr fun i => (finProdFinEquiv_apply_val (S.e i (x i),T.e i (z i))).symm

theorem index.fst (h : (S.prod T).index v) : S.index fun i => (v i).1 := by
  apply (h.calc.div T.known).congr
  intro i
  let q := (S.e i (v i).1,T.e i (v i).2)
  exact congrArg (fun z => (z.1 : Fin (Fintype.card (X i))).val)
    (finProdFinEquiv.symm_apply_apply q)

theorem index.snd (h : (S.prod T).index v) : T.index fun i => (v i).2 := by
  apply (h.calc.mod T.known).congr
  intro i
  let q := (S.e i (v i).1,T.e i (v i).2)
  exact congrArg (fun z => (z.2 : Fin (Fintype.card (Y i))).val)
    (finProdFinEquiv.symm_apply_apply q)

end Shape


end JointAreaLaws.Shadow
