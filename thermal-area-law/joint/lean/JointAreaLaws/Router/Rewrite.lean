import JointAreaLaws.Router.Bridge

/-! The digit gate and the comparison carry preserve agreement on their two cells and leave every other coordinate unchanged. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {R : Type} {m n : ℕ} {A : Cell R m n → Prop} {e : Joint R m n} {g : Cmd m}

structure PairAt (A : Cell R m n → Prop) (e : Joint R m n) (x y : Pair m) : Prop where
  first : ∀ i,A (up e,i) → x.1 i = y.1 i
  second : ∀ i,A (down e,i) → x.2.1 i = y.2.1 i
  privateBit : ∀ i,A (upper e i) → x.2.2 i = y.2.2 i

variable {x y : Pair m}

theorem PairAt.refl (A : Cell R m n → Prop) (e : Joint R m n) (x : Pair m) :
    PairAt A e x x := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem PairAt.gate_here (h : PairAt A e x y) (b : Clock.Branch) (i : Pos m)
    (hp : A (upper e i)) (hq : A (lower e i)) :
    PairAt A e (gate e.2 b i x) (gate e.2 b i y) := by
  have hu := h.first _ hp
  have hv := h.second _ hq
  cases b with
  | rest => exact h
  | carry =>
    refine ⟨fun j hj => ?_,fun j hj => ?_,h.privateBit⟩
    · by_cases he : j = order e.2 i
      · subst j;simp [gate,exchangeOne,hv]
      simp only [gate,exchangeOne,Function.update_of_ne he,h.first _ hj]
    by_cases he : j = order e.2 i
    · subst j;simp [gate,exchangeOne,hu]
    simp only [gate,exchangeOne,Function.update_of_ne he,h.second _ hj]
  | compare =>
    refine ⟨h.first,h.second,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j;simp [gate,check,mismatch,h.privateBit i hp,hu,hv]
    simp only [gate,check,Function.update_of_ne he,h.privateBit j hj]

theorem PairAt.next_here (h : PairAt A e x y) (b : Clock.Branch) (j : Fin m)
    (hp : A (upper e j.castSucc)) (hq : A (upper e j.succ)) :
    PairAt A e (advance b j x) (advance b j y) := by
  rw [advance,advance]
  split
  · refine ⟨h.first,h.second,fun i hi => ?_⟩
    by_cases he : i = j.succ
    · subst i;simp [Clock.copy,h.privateBit _ hp,h.privateBit _ hq]
    simp only [Clock.copy,Function.update_of_ne he,h.privateBit _ hi]
  exact h

theorem PairAt.gate_local (h : PairAt A e x y) (hb : Both A e (span g)) :
    PairAt A e (g.use e.2 x) (g.use e.2 y) := by
  cases g with
  | begin | finish => exact h
  | fire b i => exact h.gate_here b i hb.1 hb.2
  | next b j => exact h.next_here b j hb.1 hb.2

def Neither (A : Cell R m n → Prop) (e : Joint R m n) (b : Bridge m) :=
  ¬A (front e b) ∧ ¬A (back e b)

theorem gate_away (b : Clock.Branch) (i : Pos m) (x : Pair m)
    (hp : ¬A (upper e i)) (hq : ¬A (lower e i)) :
    PairAt A e (gate e.2 b i x) x := by
  cases b with
  | rest => exact PairAt.refl _ _ _
  | carry =>
    refine ⟨fun j hj => ?_,fun j hj => ?_,fun _ _ => rfl⟩
    · exact Function.update_of_ne (show j ≠ order e.2 i by rintro rfl;exact hp hj) _ _
    exact Function.update_of_ne (show j ≠ order e.2 i by rintro rfl;exact hq hj) _ _
  | compare =>
    refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun j hj => ?_⟩
    exact Function.update_of_ne (show j ≠ i by rintro rfl;exact hp hj) _ _

theorem advance_away (b : Clock.Branch) (j : Fin m) (x : Pair m) (hq : ¬A (upper e j.succ)) :
    PairAt A e (advance b j x) x := by
  rw [advance];split
  · refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun i hi => ?_⟩
    exact Function.update_of_ne (show i ≠ j.succ by rintro rfl;exact hq hi) _ _
  exact PairAt.refl _ _ _

theorem gate_outside (x : Pair m) (hb : Neither A e (span g)) :
    PairAt A e (g.use e.2 x) x := by
  cases g with
  | begin | finish => exact PairAt.refl _ _ _
  | fire b i => exact gate_away b i x hb.1 hb.2
  | next b j => exact advance_away b j x hb.2

theorem Neither.track (h : Neither A e (span g)) (j : Pos m) (hj : A (upper e j)) :
    j ∉ g.sites := fun ht => (Both.track (A := fun c => ¬A c) h ht) hj

theorem Neither.arm (h : Neither A e (span g)) (hj : A (down e,0)) : g.arm = false := by
  cases hg : g.arm with
  | false => rfl
  | true => exact False.elim (((Both.arm (A := fun c => ¬A c) h hg).target) hj)


end JointAreaLaws.Router
