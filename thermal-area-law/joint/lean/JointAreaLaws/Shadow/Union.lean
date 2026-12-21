import JointAreaLaws.Shadow.Iteration

/-! Combining arrays of different shapes in a single workspace, preserving the same accuracy for every component. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {X Y : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    {S : Shape G X} {T : Shape G Y} {a : ∀ i,X i → ℂ} {b : ∀ i,Y i → ℂ}

def union {X Y : Type} [Fintype X] [Fintype Y] (e : Code.Order X) (f : Code.Order Y) :
    Code.Order (X ⊕ Y) :=
  ((Equiv.sumCongr e f).trans finSumFinEquiv).trans (finCongr (Fintype.card_sum).symm)

namespace Shape

def sum (S : Shape G X) (T : Shape G Y) : Shape G (fun i => X i ⊕ Y i) :=
  ⟨fun i => union (S.e i) (T.e i),
    (S.small.add T.small).mono fun _ => (Fintype.card_sum).le,
    (S.known.add T.known).congr fun _ => (Fintype.card_sum).symm⟩

theorem index.inl {x : ∀ i,X i} (h : S.index x) (T : Shape G Y) :
    (S.sum T).index (fun i => Sum.inl (x i)) := h.calc

theorem index.inr {y : ∀ i,Y i} (h : T.index y) (S : Shape G X) :
    (S.sum T).index (fun i => Sum.inr (y i)) := S.known.add h.calc

theorem index.left {x : ∀ i,X i} (h : (S.sum T).index (fun i => Sum.inl (x i))) :
    S.index x := h.calc

theorem index.right {y : ∀ i,Y i} (h : (S.sum T).index (fun i => Sum.inr (y i))) :
    T.index y :=
  (h.calc.sub S.known).congr fun _ => Nat.add_sub_cancel_left _ _

theorem index.branch {z : ∀ i,X i ⊕ Y i} (h : (S.sum T).index z) :
    Calc G.C fun i => (z i).isLeft := by
  apply (h.calc.lt S.known).congr
  intro i
  cases z i with
  | inl x => exact decide_eq_true (S.e i x).isLt
  | inr y => exact decide_eq_false (Nat.not_lt_of_ge (Nat.le_add_right _ _))

end Shape

def both {X Y : Type} (a : X → ℂ) (b : Y → ℂ) := Sum.elim a b

theorem Values.both (ha : Values S a) (hb : Values T b) :
    Values (S.sum T) fun i => Shadow.both (a i) (b i) := by
  apply Values.intro
  intro J D f z he hz
  have hh : ((S.lift he).sum (T.lift he)).index z := hz
  apply Near.cases hh.branch
  · let p j := (z j).isLeft = true
    have hx (j : Subtype p) : ∃ x, z j.val = Sum.inl x := by
      have h := j.property
      unfold p at h
      cases e : z j.val <;> simp [e] at h ⊢
    choose x hx using hx
    have ht : (((S.lift he).pull (@Subtype.val J p)).sum ((T.lift he).pull (@Subtype.val J p))).index
        (fun j => Sum.inl (x j)) := by rw [← funext hx];exact hh.pull _
    exact (ha.visit (he.restrict p) ht.left).congr fun j => by rw [hx];rfl
  let p j := (z j).isLeft ≠ true
  have hy (j : Subtype p) : ∃ y, z j.val = Sum.inr y := by
    have h := j.property
    unfold p at h
    cases e : z j.val <;> simp [e] at h ⊢
  choose y hy using hy
  have ht : (((S.lift he).pull (@Subtype.val J p)).sum ((T.lift he).pull (@Subtype.val J p))).index
      (fun j => Sum.inr (y j)) := by rw [← funext hy];exact hh.pull _
  exact (hb.visit (he.restrict p) ht.right).congr fun j => by rw [hy];rfl

theorem Values.left (h : Values (S.sum T) fun i => Shadow.both (a i) (b i)) : Values S a := by
  apply Values.intro
  exact fun _ _ _ x he hx => h.visit he (x := fun j => Sum.inl (x j)) (hx.inl (T.lift he))

theorem Values.right (h : Values (S.sum T) fun i => Shadow.both (a i) (b i)) : Values T b := by
  apply Values.intro
  exact fun _ _ _ y he hx => h.visit he (x := fun j => Sum.inr (y j)) (hx.inr (S.lift he))


end JointAreaLaws.Shadow
