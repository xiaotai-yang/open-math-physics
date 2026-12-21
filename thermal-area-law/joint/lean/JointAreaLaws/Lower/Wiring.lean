import JointAreaLaws.Lower.Frame
import JointAreaLaws.Lower.World
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Finset.NoncommProd

/-!
Disjoint data frames for a legal family of tapes. The physical positions
are pairs of register and bit indices. A tape uses two consecutive registers.
-/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Equiv Finset
variable {m n : ℕ}
abbrev Site (m n : ℕ) := Fin (n+1) × Fin m
abbrev Data (m n : ℕ) := Fin (n+1) → Bits m

def serial (z : Site m n) := z.1.val * m + z.2.val

def place (e : Fin n) (i : Fin (2*m)) : Site m n :=
  if h : i.val < m then (e.castSucc,⟨i.val,h⟩)
  else (e.succ,⟨i.val-m,by omega⟩)

theorem place_serial (e : Fin n) (i : Fin (2*m)) :
    serial (place e i) = e.val * m + i.val := by
  unfold serial place
  split
  · rfl
  · simp only [Fin.val_succ,add_mul,one_mul];omega

theorem place_inj (e : Fin n) : Function.Injective (place (m := m) e) := by
  intro i j h
  have he := congrArg serial h
  rw [place_serial,place_serial] at he
  exact Fin.ext (Nat.add_left_cancel he)

def wire (e : Fin n) : Fin (2*m) ↪ Site m n := ⟨place e,place_inj e⟩

open Classical in
def atBond (e : Fin n) (p : Perm (Fin (2*m))) : Perm (Site m n) :=
  p.extendDomain (wire e).toEquivRange

theorem atBond_place (e : Fin n) (p : Perm (Fin (2*m))) (i : Fin (2*m)) :
    atBond e p (place e i) = place e (p i) :=
  Perm.extendDomain_apply_image p (wire e).toEquivRange i

theorem atBond_away (e : Fin n) (p : Perm (Fin (2*m))) {a : Site m n}
    (h : ∀ i, place e i ≠ a) : atBond e p a = a :=
  Perm.extendDomain_apply_not_subtype _ _ (fun ⟨i,hi⟩ => h i hi)

theorem atBond_mul (e : Fin n) (p q : Perm (Fin (2*m))) :
    atBond e (p*q) = atBond e p * atBond e q := by
  apply Equiv.ext
  intro a
  by_cases h : ∃ i, place e i = a
  · obtain ⟨i,rfl⟩ := h
    rw [Perm.mul_apply,atBond_place,atBond_place,atBond_place,Perm.mul_apply]
  push Not at h
  rw [Perm.mul_apply,atBond_away _ _ h,atBond_away _ _ h,atBond_away _ _ h]

@[simp] theorem atBond_one (e : Fin n) : atBond (m := m) e 1 = 1 := by
  exact Perm.extendDomain_refl _

theorem atBond_swap (e : Fin n) (i j : Fin (2*m)) :
    atBond e (Equiv.swap i j) = Equiv.swap (place e i) (place e j) := by
  apply Equiv.ext
  intro a
  by_cases h : ∃ t, place e t = a
  · obtain ⟨t,rfl⟩ := h
    rw [atBond_place]
    simp [swap_apply_def,(place_inj e).eq_iff,apply_ite (place e)]
  push Not at h
  rw [atBond_away e _ h,swap_apply_of_ne_of_ne (Ne.symm (h i)) (Ne.symm (h j))]

theorem half_exchange [NeZero m] (e : Fin n) (a : Site m n) :
    atBond e (halfTurn m) a = (Equiv.swap e.castSucc e.succ a.1,a.2) := by
  rcases a with ⟨r,i⟩
  by_cases h : r = e.castSucc
  · subst r
    let j : Fin (2*m) := ⟨i.val,by omega⟩
    have he : place e j = (e.castSucc,i) := dif_pos i.isLt
    rw [← he, atBond_place]
    have hf : place e (halfTurn m j) = (e.succ,i) := by
      have hx := halfTurn_formula j
      rw [if_pos (show j.val < m from i.isLt)] at hx
      unfold place
      rw [dif_neg (by omega)]
      exact Prod.ext rfl (Fin.ext (by simp only [hx,Nat.add_sub_cancel];rfl))
    rw [hf,he];simp
  by_cases g : r = e.succ
  · subst r
    let j : Fin (2*m) := ⟨m+i.val,by omega⟩
    have hj : j.val = m+i.val := rfl
    have he : place e j = (e.succ,i) := by
      rw [place,dif_neg (by omega)]
      exact Prod.ext rfl (Fin.ext (by simp only;omega))
    rw [← he,atBond_place]
    have hf : place e (halfTurn m j) = (e.castSucc,i) := by
      have hx := halfTurn_formula j
      rw [if_neg (by omega)] at hx
      rw [place,dif_pos (by omega)]
      exact Prod.ext rfl (Fin.ext (by simp only;omega))
    rw [hf,he];simp
  rw [atBond_away, swap_apply_of_ne_of_ne h g]
  intro j he
  unfold place at he
  split at he <;> simp_all

def onTape (x : World m n) (e : Fin n) := atBond e (frame (x e).1 (x e).2)

theorem moved {x : World m n} {e : Fin n} {a : Site m n} (h : onTape x e a ≠ a) :
    ∃ i : Fin (2*m), place e i = a ∧ i.val < reach (x e).1 := by
  by_cases he : ∃ i, place e i = a
  · obtain ⟨i,rfl⟩ := he
    refine ⟨i,rfl,?_⟩
    by_contra! h'
    exact h (by rw [onTape,atBond_place,frame_out _ _ i h'])
  exact False.elim (h (atBond_away e _ (not_exists.mp he)))

theorem ordered_separation {x : World m n} (hx : Legal x) {i j : Fin n} (h : i < j)
    {a : Site m n} (hi : onTape x i a ≠ a) (hj : onTape x j a ≠ a) : False := by
  obtain ⟨u,hu,h₁⟩ := moved hi
  obtain ⟨v,hv,h₂⟩ := moved hj
  have he := congrArg serial (hu.trans hv.symm)
  rw [place_serial,place_serial] at he
  have hm := Nat.mul_le_mul_right m (show i.val+1 ≤ j.val from h)
  rcases (show j.val = i.val+1 ∨ i.val+2 ≤ j.val by omega) with e|e
  · rcases hx i j e with hl|hl <;> nlinarith
  · have := Nat.mul_le_mul_right m e
    nlinarith [u.isLt]

theorem tapes_commute {x : World m n} (hx : Legal x) (i j : Fin n) (hne : i ≠ j) :
    Commute (onTape x i) (onTape x j) := by
  apply Perm.Disjoint.commute
  intro a
  by_contra! he
  rcases lt_or_gt_of_ne hne with e|e
  · exact ordered_separation hx e he.1 he.2
  · exact ordered_separation hx e he.2 he.1

def wiring (x : World m n) : Perm (Site m n) :=
  if h : Legal x then univ.noncommProd (onTape x) (fun i _ j _ => tapes_commute h i j) else 1

theorem wiring_split {x y : World m n} (hx : Legal x) (hy : Legal y) (i : Fin n)
    (he : ∀ j, j ≠ i → x j = y j) :
    ∃ P : Perm (Site m n), wiring x = onTape x i * P ∧ wiring y = onTape y i * P ∧
      wiring x = P * onTape x i ∧ wiring y = P * onTape y i := by
  let f := onTape x
  let g := onTape y
  have cx (s : Finset (Fin n)) : (s : Set (Fin n)).Pairwise (Function.onFun Commute f) :=
    fun i _ j _ => tapes_commute hx i j
  have cy (s : Finset (Fin n)) : (s : Set (Fin n)).Pairwise (Function.onFun Commute g) :=
    fun i _ j _ => tapes_commute hy i j
  let s := univ.erase i
  have e : s.noncommProd f (cx s) = s.noncommProd g (cy s) :=
    noncommProd_congr rfl (fun j hj => by unfold f g onTape;rw [he j (mem_erase.mp hj).1]) _
  refine ⟨s.noncommProd f (cx s),?_,?_,?_,?_⟩
  · rw [wiring,dif_pos hx]; exact (univ.mul_noncommProd_erase (mem_univ i) f (cx _)).symm
  · rw [wiring,dif_pos hy,e]; exact (univ.mul_noncommProd_erase (mem_univ i) g (cy _)).symm
  · rw [wiring,dif_pos hx]; exact (univ.noncommProd_erase_mul (mem_univ i) f (cx _)).symm
  · rw [wiring,dif_pos hy,e]; exact (univ.noncommProd_erase_mul (mem_univ i) g (cy _)).symm

end JointAreaLaws.Lower.Tape
