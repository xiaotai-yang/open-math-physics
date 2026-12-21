import JointAreaLaws.Shadow.Pack

/-! A local iteration has a discrete register and a complex array. A trial is one valid step presented with an approximation of its current exact state. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Numeric
variable {I J K A : Type} [Format A] {G : Gauge I} {D : Context J} {f : J → I}
    {X Y : I → Type} [∀ i,Fintype (X i)] {S : Shape G X}

structure Iteration (S : Shape G X) (A : Type) [Format A] (Y : I → Type) where
  n : I → ℕ
  count : Calc G.C n
  length : Small G.w n
  ok : ∀ i,ℕ → Y i → Prop
  tag : ∀ i,Y i → A
  val : ∀ i,Y i → X i → ℂ
  bound : ∀ (J : Type) (f : J → I) (k : J → ℕ) (y : ∀ j,Y (f j)),
    (∀ j,k j ≤ n (f j)) → (∀ j,ok (f j) (k j) (y j)) →
    Size (fun j => G.w (f j)) (fun j => tag (f j) (y j)) ∧
      Light (G.pull f) (fun j => val (f j) (y j))

namespace Iteration
variable (T : Iteration S A Y)

abbrev Slot (i : I) := Y i × (X i → Digit)
def Good (T : Iteration S A Y) (i : I) (k s : ℕ) (x : Slot (Y := Y) (X := X) i) :=
  T.ok i k x.1 ∧ Close (G.p i) s x.2 (T.val i x.1)

abbrev Payload (A : Type) := A × List Digit

def payload (i : I) (x : Slot (Y := Y) (X := X) i) : Payload A :=
  (T.tag i x.1,table (S.e i) x.2)

theorem size (k s : J → ℕ) (x : ∀ j,Slot (Y := Y) (X := X) (f j))
    (hk : ∀ j,k j ≤ T.n (f j)) (h : ∀ j,T.Good (f j) (k j) (s j) (x j)) :
    Size (fun j => G.C.r (f j)) (fun j => T.payload (f j) (x j)) := by
  obtain ⟨hb,hv⟩ := T.bound J f k (fun j => (x j).1) hk (fun j => (h j).1)
  have ha : Size (G.pull f).C.r (fun j => T.tag (f j) (x j).1) := (G.pull f).base hb
  exact ha.prod (hv.size (S.pull f) (G.digits.reindex f) (s := s) (v := fun j => (x j).2)
    (fun j => (h j).2))

structure Trial (T : Iteration S A Y) where
  i : I
  k : ℕ
  s : ℕ
  x : Slot (Y := Y) (X := X) i
  lt : k < T.n i
  bits : s ≤ G.p i
  good : T.Good i k s x

variable {T}

namespace Trial

def data (t : Trial T) := (t.k,t.s,T.payload t.i t.x)
def base (T : Iteration S A Y) := G.C.pull (Trial.i (T := T))
theorem small_k (T : Iteration S A Y) : Small (base T).r (Trial.k (T := T)) :=
  ((G.base T.length).reindex Trial.i).mono fun t => t.lt.le
theorem small_s (T : Iteration S A Y) : Small (base T).r (Trial.s (T := T)) :=
  (G.digits.reindex Trial.i).mono fun t => t.bits
theorem small (T : Iteration S A Y) : Size (base T).r (Trial.data (T := T)) :=
  (small_k T).encoded.prod ((small_s T).encoded.prod (T.size (f := Trial.i)
    Trial.k Trial.s Trial.x (fun t => t.lt.le) (fun t => t.good)))

def ctx (T : Iteration S A Y) := (base T).add data (small T)
theorem keep (T : Iteration S A Y) : Extension G.C (ctx T) Trial.i :=
  (Extension.pull G.C Trial.i).trans ((base T).extendsBy data (small T))
theorem input (T : Iteration S A Y) : Calc (ctx T) Trial.data := (base T).read data (small T)

def gauge (T : Iteration S A Y) := (G.lift (keep T)).atBits (input T).snd.fst (small_s T)
def shape (T : Iteration S A Y) := (S.lift (keep T)).atBits (input T).snd.fst (small_s T)

theorem array (T : Iteration S A Y) :
    Values (shape T) (fun t => T.val t.i t.x.1) := by
  have h := (T.bound (Trial T) Trial.i Trial.k (fun t => t.x.1)
    (fun t => t.lt.le) (fun t => t.good.1)).2
  have hp := (keep T).lift G.precision
  have hs := (keep T).small G.digits
  exact Light.values (G := gauge T) (S := shape T) (v := fun t => t.x.2) h
    ⟨(input T).snd.snd.snd,hp,hs⟩ (fun t => t.good.2)

theorem extend {t : J → Trial T} (he : Extension G.C D (fun j => (t j).i))
    (hc : Calc D (fun j => (t j).data)) : Extension (ctx T) D t :=
  ⟨he.1,Executes.pair hc he.2 D.scan D.small (scanner _)⟩

end Trial

def Action (T : Iteration S A Y) : Prop :=
  ∀ (J : Type) (D : Context J) (f : J → I) (k s : J → ℕ) (x : ∀ j,Y (f j)),
    ∀ (he : Extension G.C D f) (hp : Calc D s) (hs : ∀ j,s j ≤ G.p (f j)),
      let H := (G.lift he).atBits hp ((he.small G.digits).mono hs)
      let U := (S.lift he).atBits hp ((he.small G.digits).mono hs)
      (∀ j,k j < T.n (f j)) → (∀ j,T.ok (f j) (k j) (x j)) →
      Calc D k → Calc D (fun j => T.tag (f j) (x j)) →
      Values U (fun j => T.val (f j) (x j)) →
      ∃ y : ∀ j,Y (f j), (∀ j,T.ok (f j) (k j+1) (y j)) ∧
        Soft H (fun j => T.tag (f j) (y j)) ∧ Values U (fun j => T.val (f j) (y j))

theorem Action.step (h : T.Action) :
    ∃ (l : ℕ) (y : ∀ t : Trial T, Slot (Y := Y) (X := X) t.i),
      (∀ t,T.Good t.i (t.k+1) (t.s-G.limit l t.i) (y t)) ∧
      Soft (Trial.gauge T) (fun t => T.payload t.i (y t)) := by
  have he := Trial.keep T
  have hc := Trial.input T
  obtain ⟨x,ha,hb,hv⟩ := h _ _ Trial.i Trial.k Trial.s (fun t => t.x.1) he hc.snd.fst
    Trial.bits Trial.lt (fun t => t.good.1) hc.fst hc.snd.snd.fst (Trial.array T)
  obtain ⟨l,v,hl,hw⟩ := hv.pack (he.lift G.precision) (he.small G.digits) Trial.bits
  exact ⟨l,fun t => (x t,v t),fun t => ⟨ha t,hl t⟩,hb.pair hw⟩

end Iteration


end JointAreaLaws.Shadow
