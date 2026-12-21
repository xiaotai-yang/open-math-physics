import JointAreaLaws.Code.Sums

/-! Enumerating finite spaces with sizes which may depend on the input. Data are stored in the same fixed order for writing and reading. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev Order (X : Type) [Fintype X] := X ≃ Fin (Fintype.card X)

def table {A X : Type} [Fintype X] (e : Order X) (g : X → A) : List A :=
  List.ofFn fun j => g (e.symm j)

variable {I J : Type} {C : Context I} {D : Context J}
   {X : I → Type} [∀ i,Fintype (X i)] {A : Type} [Format A]
   {e : ∀ i,Order (X i)} {F : ∀ i,X i → A}

structure Width (C : Context I) (X : I → Type) [∀ i,Fintype (X i)] : Prop where
  size : Small C.r (fun i => Fintype.card (X i))
  known : Calc C (fun i => Fintype.card (X i))

theorem Width.pull (h : Width C X) {f : J → I} (he : Extension C D f) :
    Width D (fun j => X (f j)) := ⟨he.small h.size,he.lift h.known⟩

def Access (C : Context I) (e : ∀ i,Order (X i)) (g : ∀ i,X i → A) :=
  ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,X (f j)),
    Extension C D f → Calc D (fun j => (e (f j) (k j)).val) → Calc D (fun j => g (f j) (k j))

theorem Width.array (h : Width C X) (e : ∀ i,Order (X i)) (F : ∀ i,X i → A)
    (g : Access C e F) : Calc C fun i => table (e i) (F i) := by
  apply h.known.tabulate h.size
  intro J D f k he hk
  apply g J D f (fun j => (e (f j)).symm (k j)) he
  simpa only [Equiv.apply_symm_apply]

theorem Calc.access (h : Calc C (fun i => table (e i) (F i))) : Access C e F := by
  intro J D f k he hk
  have hu := he.lift h
  let x j := e (f j) (k j)
  have hh := Calc.atIndex (F := fun j v => F (f j) ((e (f j)).symm v)) hu (k := x) hk
  simpa only [x,Equiv.symm_apply_apply] using hh

theorem Width.sum [AddCommMonoid A] [SupportsSum A] (h : Width C X)
    (e : ∀ i,Order (X i)) (F : ∀ i,X i → A) (g : Access C e F) :
    Calc C fun i => ∑ x,F i x := by
  apply (h.array e F g).total.congr
  intro i;rw [table,List.sum_ofFn]
  exact (e i).symm.sum_comp _

theorem Width.prod [CommMonoid A] [SupportsProd A] (h : Width C X)
    (e : ∀ i,Order (X i)) (F : ∀ i,X i → A) (g : Access C e F) :
    Calc C fun i => ∏ x,F i x := by
  apply (h.array e F g).product.congr
  intro i;rw [table,List.prod_ofFn]
  exact (e i).symm.prod_comp _

theorem Width.pair {Y : I → Type} [∀ i,Fintype (Y i)] (h : Width C X) (g : Width C Y) :
    Width C (fun i => X i × Y i) :=
  ⟨(h.size.mul g.size).mono fun i => (show Fintype.card (X i × Y i) = _ from Fintype.card_prod _ _).le,
    (h.known.mul g.known).congr fun _ => (Fintype.card_prod _ _).symm⟩

theorem width_const (C : Context I) (T : Type) [Fintype T] : Width C (fun _ => T) :=
  ⟨Small.const _ _,Calc.const _ _⟩

theorem width_fin {n : I → ℕ} (h : Calc C n) (hs : Small C.r n) :
    Width C fun i => Fin (n i) :=
  ⟨hs.mono fun _ => (Fintype.card_fin _).le,h.congr fun _ => (Fintype.card_fin _).symm⟩


end JointAreaLaws.Code
