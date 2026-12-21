import JointAreaLaws.Ribbon.Operators

/-! Exact access to a rational tile using the two neighboring input records. Local loops can extend the workspace without changing their addresses. -/
noncomputable section
namespace JointAreaLaws.Ribbon
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 235000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {X K : I → Type} {B : Type} [Format B] [∀ i,Fintype (K i)]
    [∀ i,DecidableEq (K i)] {U : Device C T f X B} {soft : Bool}
    {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}
variable {Y : I → Type} [∀ i,Fintype (Y i)] {S : Shadow.Shape (Engine.zero U.setup.known) Y}
    {a : ∀ j,Place (f (g j))} {F : ∀ i,Chain (f i) (Y i)}

abbrev cells (U : Device C T f X B) := U.pool.sc.physical U.pool.e
abbrev alphabet (U : Device C T f X B) := U.pool.e

structure Edge (U : Device C T f X B) (D : Context J) (g : J → I)
    (a : ∀ j,Place (f (g j))) : Prop where
  ext : Extension C D g
  left : Calc D fun j => U.call.data (g j) (U.input (g j) (a j))
  right : Calc D fun j => U.call.data (g j) (U.input (g j) (finRotate _ (a j)))

namespace Edge
variable (h : Edge U D g a)
include h

theorem lift {H : Type} {E : Context H} {b : H → J} (he : Extension D E b) :
    Edge U E (fun k => g (b k)) (fun k => a (b k)) :=
  ⟨h.ext.trans he,he.lift h.left,he.lift h.right⟩

theorem record : File D (fun j => f (g j)) a := U.read h.ext h.left

theorem low : Scale ((Engine.zero U.setup.known).lift h.ext) M.L (fun j => (f (g j)).plan) :=
  U.pool.sc.lift h.ext
end Edge

def Readable (U : Device C T f X B) (S : Shadow.Shape (Engine.zero U.setup.known) Y)
    (F : ∀ i,Chain (f i) (Y i)) :=
  ∀ (J : Type) (D : Context J) (g : J → I) (a : ∀ j,Place (f (g j)))
    (s t : ∀ j,Y (g j)) (x y : ∀ j,Face (f (g j))),
    ∀ h : Edge U D g a,(S.lift h.ext).index s → (S.lift h.ext).index t →
    ((cells U).lift h.ext).index x → ((cells U).lift h.ext).index y →
    Calc D fun j => F (g j) (a j) (s j) (t j) (x j) (y j)

omit [(i : I) → DecidableEq (K i)] in
theorem from_give {W : U.pool.Arrays K} (h : Output.Line.Give U.pool V W) :
    Readable U (active V) (Source.cycle U W) := by
  intro J D g a s t x y he hs ht hx hy
  have hv := h J D g (fun j => U.input (g j) (a j))
    (fun j => U.input (g j) (finRotate _ (a j))) he.ext he.left he.right
  let b j : Pool.Entries (f (g j)).plan (Letter d R) (K (g j)) := ((s j,t j),x j,y j)
  have he₁ := (hs.pair ht).pair (hx.pair hy)
  have hk : ((U.pool.ordering V).lift he.ext).index b := he₁
  unfold Output.Line.name at hv
  have hh := Calc.access (I := J) (C := D) (X := fun j => Pool.Entries (U.pool.a (g j)) (Letter d R) (K (g j))) (e := fun j => (U.pool.ordering V).e (g j))
    (F := fun j => W (g j) (U.input (g j) (a j)) (U.input (g j) (finRotate _ (a j))))
    hv J D id b (Extension.pull D id) hk.calc
  exact hh

theorem sum_code {P : I → Type} [∀ i,Fintype (P i)] {G : Shadow.Gauge I}
    (S : Shadow.Shape G P) (y : ∀ i,P i → Gaussian)
    (h : ∀ (J : Type) (D : Context J) (g : J → I) (p : ∀ j,P (g j)),
      ∀ he : Extension G.C D g, (S.lift he).index p → Calc D fun j => y (g j) (p j)) :
    Calc G.C fun i => ∑ p,y i p :=
  S.width.sum S.e y h


end JointAreaLaws.Ribbon
