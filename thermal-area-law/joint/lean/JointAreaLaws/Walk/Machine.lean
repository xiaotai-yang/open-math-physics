import JointAreaLaws.Walk.Path

/-! Evaluating the finite descent by bit operations. Only the scores of actually reachable neighbors are needed. -/
noncomputable section
namespace JointAreaLaws.Walk
open Bits Code Finset Gibbs Matrix Real Search
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I H : Type} {C : Context I} {D : Context H} {f : H → I}
    {J : I → Type} [∀ i,Fintype (J i)] [∀ i,DecidableEq (J i)]
    {e : ∀ i,Code.Order (J i)} {x y : ∀ i,Counts (J i)}
    {s : ∀ i,Counts (J i) → ℤ} {n r : I → ℕ}

def menu {J : Type} [Fintype J] (e : Code.Order J) := Code.table e id
theorem exhaustive {J : Type} [Fintype J] (e : Code.Order J) (j : J) : j ∈ menu e :=
  Fold.in_table e id j

def Coordinates (C : Context I) (e : ∀ i,Code.Order (J i)) (x : ∀ i,Counts (J i)) :=
  Calc C fun i => Code.table (e i) (x i)

omit [∀ i,DecidableEq (J i)] in
theorem Coordinates.lift (h : Coordinates C e x) (he : Extension C D f) :
    Coordinates D (fun j => e (f j)) (fun j => x (f j)) := he.lift h

omit [∀ i,DecidableEq (J i)] in
theorem Coordinates.zero (hw : Width C J) (e : ∀ i,Code.Order (J i)) :
    Coordinates C e (fun _ => 0) :=
  hw.array _ _ (fun _ _ _ _ _ _ => Calc.const _ (0:ℤ))

omit [∀ i,DecidableEq (J i)] in
theorem Coordinates.size (he : Small r (fun i => Fintype.card (J i)))
    (e : ∀ i,Code.Order (J i)) (hn : Size r n) (h : ∀ i,Bound (n i) (x i)) :
    Size r fun i => Code.table (e i) (x i) := by
  apply (he.mul (((hn.nat.scale 2).add_right 2).add_right 1)).add_right 1 |>.mono
  intro i
  apply Fold.data_length
  intro j
  rw [Fold.signed_length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size (h i j))) _

theorem Coordinates.change (hw : Width C J) (h : Coordinates C e x)
    {j : ∀ i,J i} (hj : Calc C fun i => (e i (j i)).val) (b : ℤ) :
    Coordinates C e (fun i => changeAt (x i) (j i) b) := by
  apply hw.array
  intro H D f k he hk
  have ht := Calc.access h H D f k he hk
  exact ((hk.eq (he.lift hj)).ite (ht.iadd (Calc.const _ b)) ht).congr fun i => by
    by_cases hi : k i = j (f i)
    · simp [changeAt,hi]
      rw [hi,Function.update_self]
    simp [changeAt,Fin.val_inj,hi,Function.update_of_ne]

def Evaluation (C : Context I) (e : ∀ i,Code.Order (J i))
    (s : ∀ i,Counts (J i) → ℤ) (x : ∀ i,Counts (J i)) :=
  ∀ (H : Type) (D : Context H) (f : H → I) (y : ∀ j,Counts (J (f j))),Extension C D f →
    (∀ j,y j = x (f j) ∨ y j ∈ neighbors (menu (e (f j))) (x (f j))) →
    Coordinates D (fun j => e (f j)) y → Calc D (fun j => s (f j) (y j))

theorem entries (hw : Width C J) (hx : Coordinates C e x)
    (he : Evaluation C e s x) (b : ℤ) (hb : b = 1 ∨ b = -1) :
    Calc C fun i => (((menu (e i)).map fun j => changeAt (x i) j b).map
      (candidate (Code.table (e i)) (s i) (s i (x i)))) := by
  have hs := he I C id x (Extension.pull _ _) (fun _ => Or.inl rfl) hx
  let F i j := changeAt (x i) j b
  let Y i j := candidate (Code.table (e i)) (s i) (s i (x i)) (F i j)
  apply (hw.array e Y ?_).congr
  · intro i;simp [menu,Y,F,Code.table,List.map_ofFn,Function.comp_def]
  intro H D f k ht hk
  have hv := Coordinates.change (hw.pull ht) (hx.lift ht) (j := k) hk b
  have hm (j : H) : F (f j) (k j) = x (f j) ∨
      F (f j) (k j) ∈ neighbors (menu (e (f j))) (x (f j)) := by
    right
    rw [neighbors,List.mem_append]
    rcases hb with rfl|rfl
    · exact Or.inl (List.mem_map.mpr ⟨_,exhaustive _ (k j),rfl⟩)
    exact Or.inr (List.mem_map.mpr ⟨_,exhaustive _ (k j),rfl⟩)
  have hc := he H D f _ ht hm hv
  exact ((hc.iadd (Calc.const D 4)).ile (ht.lift hs)).pair hv

theorem local_step (hw : Width C J) (hx : Coordinates C e x) (he : Evaluation C e s x) :
    Coordinates C e (fun i => move (neighbors (menu (e i))) (s i) (x i)) := by
  have hp := entries hw hx he 1 (Or.inl rfl)
  have hm := entries hw hx he (-1) (Or.inr rfl)
  have h := (hp.append hm).filter (p := fun _ => Prod.fst) (fun _ _ _ _ _ hy _ => hy.fst)
  have hd := ((Calc.const C true).pair (show Calc C _ from hx)).cons (Calc.const _ [])
  apply (h.append hd).headD (false,[]) |>.snd.congr
  intro i
  have ht := first_choice (Code.table (e i)) (s i) (s i (x i))
    (neighbors (menu (e i)) (x i)) (x i) (false,[])
  rw [neighbors,List.map_append] at ht
  exact ht


end JointAreaLaws.Walk
