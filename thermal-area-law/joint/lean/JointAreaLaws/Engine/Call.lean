import JointAreaLaws.Engine.Round

/-! Local requests on a shared context. Each occurrence of a given site uses the same accuracy and the same basis decisions, including in a request involving two neighboring sites. -/
noncomputable section
namespace JointAreaLaws.Engine
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J K A B : Type} [Format A] [Format B] {X Y : I → Type} {C : Context I}
    {D : Context J} {E : Context K} {f : J → I} {g : K → J}

structure Arguments (C : Context I) (X : I → Type) (A : Type) [Format A] where
  data : ∀ i, X i → A
  size : Size (fun j : Sigma X => C.r j.1) (fun j => data j.1 j.2)

namespace Arguments
variable (V : Arguments C X A) (W : Arguments C Y B)

def ctx := (C.pull Sigma.fst).add (fun j => V.data j.1 j.2) V.size

theorem outer : Extension C V.ctx Sigma.fst :=
  (Extension.pull C Sigma.fst).trans ((C.pull _).extendsBy _ V.size)
theorem arg : Calc V.ctx (fun j => V.data j.1 j.2) :=
  (C.pull _).read _ V.size

theorem extend (h : Extension C D f) {x : ∀ j,X (f j)}
    (hx : Calc D fun j => V.data (f j) (x j)) :
    Extension V.ctx D (fun j => ⟨f j,x j⟩) :=
  ⟨h.1,Executes.pair hx h.2 D.scan D.small (scanner _)⟩

theorem fetch {G : Type} [Format G] (h : Extension C D f) {x : ∀ j,X (f j)}
    (hx : Calc D fun j => V.data (f j) (x j)) {q : Sigma X → G} (hq : Calc V.ctx q) :
    Calc D fun j => q ⟨f j,x j⟩ := (V.extend h hx).lift hq

def prod : Arguments C (fun i => X i × Y i) (A × B) where
  data i p := (V.data i p.1,W.data i p.2)
  size := (V.size.reindex (fun j : Σ i,X i × Y i => ⟨j.1,j.2.1⟩)).prod
    (W.size.reindex (fun j : Σ i,X i × Y i => ⟨j.1,j.2.2⟩))

def bool (C : Context I) : Arguments C (fun _ => Bool) Bool :=
  ⟨fun _ x => x,Size.bool _ _⟩

def line := (V.prod V).prod (bool C)

theorem left : Extension V.ctx V.line.ctx
    (fun j => ⟨j.1,j.2.1.1⟩) := V.extend V.line.outer V.line.arg.fst.fst
theorem right : Extension V.ctx V.line.ctx
    (fun j => ⟨j.1,j.2.1.2⟩) := V.extend V.line.outer V.line.arg.fst.snd

end Arguments

def zero (hc : Calc C C.r) : Shadow.Gauge I :=
  ⟨C,C.r,fun _ => 0,Small.bound _,Small.const _ _,hc,Calc.const _ _⟩

def working (hc : Calc C C.r) := (zero hc).fresh

def addPrecision (f : J → I) (j : J × ℕ) := (f j.1,j.2)

theorem precision_ext {hc : Calc C C.r} {hd : Calc D D.r}
    (h : Extension C D f) :
    Extension (working hc).C (working hd).C (addPrecision f) := by
  have he := (zero hd).ext
  have hs := he.small h.1
  exact ⟨hs.add (zero hd).freshSize,
    Executes.pair (zero hd).ask (h.trans he).2 (working hd).C.scan (working hd).C.small (scanner _)⟩

theorem working_high (hc : Calc C C.r) (k : ℕ) (i : I) :
    (working hc).high k (i,(C.r i+2)^k) := le_rfl

theorem onDemand (hc : Calc C C.r) (k : ℕ) : Extension (working hc).C C
    (fun i => (i,(C.r i+2)^k)) := (zero hc).restore k

theorem Arguments.budget (V : Arguments C X A) (hc : Calc C C.r) :
    Calc V.ctx V.ctx.r := V.outer.lift hc

theorem Arguments.fromLeft (V : Arguments C X A) (hc : Calc C C.r) :
    Extension (working (V.budget hc)).C (working (V.line.budget hc)).C
      (addPrecision (fun j => ⟨j.1,j.2.1.1⟩)) := precision_ext V.left

theorem Arguments.fromRight (V : Arguments C X A) (hc : Calc C C.r) :
    Extension (working (V.budget hc)).C (working (V.line.budget hc)).C
      (addPrecision (fun j => ⟨j.1,j.2.1.2⟩)) := precision_ext V.right

theorem Arguments.enter (V : Arguments C X A) (hc : Calc C C.r) :
    Extension (working hc).C (working (V.budget hc)).C (addPrecision Sigma.fst) :=
  precision_ext V.outer


end JointAreaLaws.Engine
