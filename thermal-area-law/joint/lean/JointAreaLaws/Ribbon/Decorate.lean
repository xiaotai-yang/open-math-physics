import JointAreaLaws.Ribbon.Local

/-! A uniform program for the rational three-factor product. Each of the two summed physical indices ranges over a single grouped site. -/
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
    {b c : ∀ j,Y (g j) × Y (g j)}

theorem conjugate_code (hr : Readable U S F)
    (ho : Calc C fun i => (O i).table (f i).p)
    (h : Edge U D g a) (hu : Calc D fun j => (pairOrder d t (u j)).val)
    (hb : ((S.lift h.ext).prod (S.lift h.ext)).index b)
    (hc : ((S.lift h.ext).prod (S.lift h.ext)).index c)
    (hx : ((cells U).lift h.ext).index x) (hy : ((cells U).lift h.ext).index y) :
    Calc D fun j => conjugate (F (g j) (a j))
      (element (f (g j)) (a j) (O (g j)) (u j)) (b j) (c j) (x j) (y j) := by
  unfold conjugate
  apply sum_code ((cells U).lift h.ext)
  intro J₁ D₁ f₁ z he hz
  apply sum_code (((cells U).lift h.ext).lift he)
  intro J₂ D₂ f₂ w hg hw
  have ht := he.trans hg
  have h' := h.lift ht
  have h₁ := hr J₂ D₂ (fun i => g (f₁ (f₂ i))) (fun i => a (f₁ (f₂ i)))
    (fun i => (b (f₁ (f₂ i))).1) (fun i => (c (f₁ (f₂ i))).1)
    (fun i => x (f₁ (f₂ i))) (fun i => z (f₂ i)) h'
    (hb.fst.lift ht) (hc.fst.lift ht) (hx.lift ht) (hz.lift hg)
  have h₂ := element_code (O := O) (u := fun i => u (f₁ (f₂ i))) h' ho
    (ht.lift hu) (x := fun i => z (f₂ i)) (y := w) (hz.lift hg) hw
  have h₃ := hr J₂ D₂ (fun i => g (f₁ (f₂ i))) (fun i => a (f₁ (f₂ i)))
    (fun i => (b (f₁ (f₂ i))).2) (fun i => (c (f₁ (f₂ i))).2)
    (fun i => y (f₁ (f₂ i))) w h' (hb.snd.lift ht) (hc.snd.lift ht) (hy.lift ht) hw
  exact (h₁.gtimes h₂).gtimes h₃.gconj

def enlarged {G : Shadow.Gauge I} (S : Shadow.Shape G Y) (d t : ℕ) :=
  (Shadow.Shape.fixed G (pairOrder d t)).prod (S.prod S)

theorem decorate_read (hr : Readable U S F)
    (ho : Calc C fun i => (O i).table (f i).p) :
    Readable U (enlarged S d t) fun i => decorate (f i) (O i) (F i) := by
  intro J D g a b c x y h hb hc hx hy
  let E := (Engine.zero U.setup.known).lift h.ext
  let M := Shadow.Shape.fixed E (pairOrder d t)
  let N := (S.lift h.ext).prod (S.lift h.ext)
  change (M.prod N).index b at hb
  change (M.prod N).index c at hc
  have ht := conjugate_code (O := O) (u := fun j => (b j).1) hr ho h hb.fst.calc hb.snd hc.snd hx hy
  have hv := coeff_code (O := O) (u := fun j => (b j).1) h ho hb.fst.calc
  have hq := (Check.eq h.record.here.address (Calc.const D 0)).select hv
    (Calc.const _ (Gaussian.real 1))
  exact ((hb.fst.eq hc.fst).ite (hq.gtimes ht) (Calc.const _ 0)).congr
    fun j => by simp only [decorate,label,decide_eq_true_eq]


end JointAreaLaws.Ribbon
