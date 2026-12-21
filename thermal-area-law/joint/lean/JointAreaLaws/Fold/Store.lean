import JointAreaLaws.Fold.Cycle
import JointAreaLaws.Code.Optional

/-! Typed encodings of the interval endpoints and the common-exponent block. Composition is a finite local program using one evaluation at the newly adjacent endpoints. -/
noncomputable section
namespace JointAreaLaws.Fold
open Bits Code Finset Gibbs Matrix Real Numeric
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I H A B : Type} [Format A] [Format B] {X J : I → Type} [∀ i,Fintype (J i)]
    {C : Context I} {D : Context H} {f : H → I}
    {a : ∀ i,X i → A} {u : ∀ i,Option (X i)}
    {e : ∀ i, Code.Order (J i)} {p : I → ℕ}
    {P Q : ∀ i,Option (Block (J i))}

def Saved (C : Context I) (a : ∀ i,X i → A) (u : ∀ i,Option (X i)) :=
  Calc C fun i => (u i).map (a i)

theorem Saved.cases (h : Saved C a u) (F : I → B)
    (hn : ∀ (H : Type) (D : Context H) (f : H → I), Extension C D f →
      (∀ j,u (f j) = none) → Calc D (fun j => F (f j)))
    (hs : ∀ (H : Type) (D : Context H) (f : H → I) (x : ∀ j,X (f j)), Extension C D f →
      (∀ j,u (f j) = some (x j)) → Calc D (fun j => a (f j) (x j)) →
      Calc D (fun j => F (f j))) : Calc C F := by
  apply Calc.option h
  · intro H D f he hu
    exact hn H D f he (fun i => by simpa using hu i)
  intro H D f y he hu hy
  have hh (i : H) : ∃ x,u (f i) = some x ∧ a (f i) x = y i := Option.map_eq_some_iff.mp (hu i)
  choose x hx ha using hh
  exact hs H D f x he hx (hy.congr fun i => (ha i).symm)

theorem Saved.lift (h : Saved C a u) (he : Extension C D f) :
    Saved D (fun j => a (f j)) (fun j => u (f j)) := he.lift h

def keeps (e : ∀ i,Code.Order (J i)) (i : I) := Code.pack (e i)

theorem calc_compose (hw : Width C J) (hp : Calc C p)
    (h : Saved C (keeps e) P) (g : Saved C (keeps e) Q) :
    Saved C (keeps e) fun i => compose (p i) (P i) (Q i) := by
  apply h.cases
  · intro H D f he hx
    exact (he.lift g).congr fun j => by dsimp only;rw [hx];rfl
  intro H D f x he hx hu
  apply (g.lift he).cases
  · intro Z E l hl hy
    exact (hl.lift hu).some.congr fun j => by dsimp only;rw [hx,hy];rfl
  intro Z E l y hl hy hv
  have ha : Packed E (fun i => e (f (l i))) (fun i => x (l i)) := hl.lift hu
  have hb : Packed E (fun i => e (f (l i))) y := hv
  have ht := ha.mul hb (hw.pull (he.trans hl)) ((he.trans hl).lift hp)
  exact (Calc.some ht).congr fun j => by dsimp only;rw [hx,hy];rfl

abbrev Record (X J : Type) := X × X × Option (Block J)
abbrev Field (A : Type) := A × A × Option BlockBits
abbrev Packet (A : Type) := Option (Field A)

def data (a : ∀ i,X i → A) (e : ∀ i, Code.Order (J i)) (i : I) (v : Record (X i) (J i)) :
    Field A := (a i v.1,a i v.2.1,v.2.2.map (Code.pack (e i)))

def store (a : ∀ i,X i → A) (e : ∀ i, Code.Order (J i)) (i : I) (v : Summary (X i) (J i)) :
    Packet A := v.map (data a e i)

variable {s t : ∀ i, Summary (X i) (J i)} {W : ∀ i,X i → X i → Block (J i)}

structure Routine (C : Context I) (a : ∀ i,X i → A) (e : ∀ i, Code.Order (J i)) (p : I → ℕ)
    (W : ∀ i,X i → X i → Block (J i)) : Prop where
  hw : Width C J
  hp : Calc C p
  link : ∀ (H : Type) (D : Context H) (f : H → I) (x y : ∀ j,X (f j)),Extension C D f →
    Calc D (fun j => a (f j) (x j)) → Calc D (fun j => a (f j) (y j)) →
    Packed D (fun j => e (f j)) (fun j => W (f j) (x j) (y j))

theorem Routine.lift (h : Routine C a e p W) (he : Extension C D f) :
    Routine D (fun j => a (f j)) (fun j => e (f j)) (fun j => p (f j)) (fun j => W (f j)) :=
  ⟨h.hw.pull he,he.lift h.hp,fun _ _ _ _ _ hg => h.link _ _ _ _ _ (he.trans hg)⟩

theorem Routine.join (h : Routine C a e p W)
    (hs : Calc C (fun i => store a e i (s i))) (ht : Calc C (fun i => store a e i (t i))) :
    Calc C (fun i => store a e i (Fold.join (W i) (p i) (s i) (t i))) := by
  apply Saved.cases (a := data a e) (u := s) hs
  · intro H D f he hx
    exact (he.lift ht).congr fun j => by rw [hx];rfl
  intro H D f x he hx hu
  apply Saved.cases (a := fun j => data a e (f j)) (u := fun j => t (f j)) (he.lift ht)
  · intro Z E l hl hy
    exact (hl.lift hu).some.congr fun j => by rw [hx,hy];rfl
  intro Z E l y hl hy hv
  have hg := he.trans hl
  let w j := W (f (l j)) (x (l j)).2.1 (y j).1
  have hb := h.link Z E (f ∘ l) (fun j => (x (l j)).2.1) (fun j => (y j).1) hg
    (hl.lift hu.snd.fst) hv.fst
  let e' j := e (f (l j))
  have hx' : Saved E (keeps e') (fun j => (x (l j)).2.2) := hl.lift hu.snd.snd
  have hy' : Saved E (keeps e') (fun j => (y j).2.2) := hv.snd.snd
  have hz : Saved E (keeps e') (fun j => some (w j)) := Calc.some hb
  have hr := calc_compose (h.hw.pull hg) (hg.lift h.hp)
    (calc_compose (h.hw.pull hg) (hg.lift h.hp) hx' hz) hy'
  exact ((hl.lift hu.fst).pair (hv.snd.fst.pair hr)).some.congr fun j => by rw [hx,hy];rfl


end JointAreaLaws.Fold
