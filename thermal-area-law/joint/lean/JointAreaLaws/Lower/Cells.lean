import JointAreaLaws.Lower.Read
import JointAreaLaws.Model

/-! Each physical spin has one data bit and at most two slots. A slot
holds a phase letter and an occupation bit. Endpoints need no padding. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Equiv Finset
variable {m n : ℕ}

abbrev Slot (z : Site m n) := {p : Fin n × Fin (2*m) // place p.1 p.2 = z}
abbrev Cell (z : Site m n) := Bool × (Slot z → Letter × Bool)

theorem slot_card (z : Site m n) : Fintype.card (Slot z) ≤ 2 := by
  change Fintype.card (Slot z) ≤ Fintype.card Bool
  apply Fintype.card_le_of_injective (fun p : Slot z => decide (p.val.2.val < m))
  rintro ⟨⟨a,i⟩,h⟩ ⟨⟨b,j⟩,k⟩ he
  have hp : place a i = place b j := h.trans k.symm
  have ha : a = b := by
    have hz := congrArg (fun u => u.1.val) hp
    simp only at he
    unfold place at hz
    split_ifs at hz with h₁ h₂ h₂ <;> simp [h₁,h₂] at he hz <;> omega
  subst b
  exact Subtype.ext (Prod.ext rfl (place_inj _ hp))

theorem cell_card (z : Site m n) : Fintype.card (Cell z) ≤ 128 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
    show Fintype.card Letter = 4 by decide]
  have h := slot_card z
  interval_cases Fintype.card (Slot z) <;> decide

theorem cell_pos (z : Site m n) : 0 < Fintype.card (Cell z) :=
  Fintype.card_pos_iff.mpr ⟨false, fun _ => (.passive,false)⟩

def atCell (s : Raw m n) (z : Site m n) : Cell z :=
  (s.1 z.1 z.2, fun p => ((s.2 p.val.1).1 p.val.2,(s.2 p.val.1).2 p.val.2))

def pack (m n : ℕ) : Raw m n ≃ ((z : Site m n) → Cell z) where
  toFun := atCell
  invFun w :=
    (fun a i => (w (a,i)).1,fun e =>
      (fun i => ((w (place e i)).2 ⟨(e,i),rfl⟩).1,
       fun i => ((w (place e i)).2 ⟨(e,i),rfl⟩).2))
  left_inv _ := rfl
  right_inv w := by
    funext z
    refine Prod.ext rfl ?_
    funext p
    obtain ⟨⟨e,i⟩,hp⟩ := p
    subst z
    rfl

theorem atCell_iff (s t : Raw m n) (z : Site m n) :
    atCell s z = atCell t z ↔ s.1 z.1 z.2 = t.1 z.1 z.2 ∧
      ∀ e i, place e i = z → ((s.2 e).1 i,(s.2 e).2 i) = ((t.2 e).1 i,(t.2 e).2 i) := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, fun e i he => congrFun (congrArg Prod.snd h) ⟨(e,i),he⟩⟩
  · rintro ⟨h,h'⟩
    exact Prod.ext h (funext fun p => h' _ _ p.property)

def strip (m n : ℕ) (_ : Fin 1) := (n+1)*m - 1

variable [NeZero m]

def coord (m n : ℕ) [NeZero m] : Site m n ≃ JointAreaLaws.Site (strip m n) :=
  finProdFinEquiv.trans <| (finCongr (show (n+1)*m = strip m n 0 + 1 from
    (Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.succ_pos n) (NeZero.pos m) : 1 ≤ (n+1)*m)).symm)).trans
    (Equiv.piUnique (fun i => Fin (strip m n i+1))).symm

theorem coord_val (z : Site m n) : (coord m n z 0).val = serial z := by
  change z.2.val + m*z.1.val = z.1.val*m+z.2.val
  ac_rfl

theorem serial_inj : Function.Injective (@serial m n) := by
  intro x y h
  apply (coord m n).injective
  funext i
  rw [Subsingleton.elim i 0]
  exact Fin.ext (by rw [coord_val,coord_val,h])

def chain (m n : ℕ) [NeZero m] : Box 1 128 where
  side := strip m n
  spin i := Fintype.card (Cell ((coord m n).symm i)) - 1
  bound i := by
    have := cell_pos ((coord m n).symm i)
    have := cell_card ((coord m n).symm i)
    omega

def label (i : (chain m n).Point) :
    Cell ((coord m n).symm i) ≃ Fin ((chain m n).spin i + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel (cell_pos _)).symm

def physical (m n : ℕ) [NeZero m] : Raw m n ≃ (chain m n).Config :=
  (pack m n).trans ((Equiv.piCongrLeft Cell (coord m n).symm).symm.trans
    (Equiv.piCongrRight label))

theorem physical_iff (s t : Raw m n) (z : Site m n) :
    physical m n s (coord m n z) = physical m n t (coord m n z) ↔ atCell s z = atCell t z := by
  let i := coord m n z
  change label i (atCell s ((coord m n).symm i)) = label i (atCell t ((coord m n).symm i)) ↔ _
  rw [(label i).injective.eq_iff]
  unfold i; rw [Equiv.symm_apply_apply]

def window (z : Site m n) : (chain m n).Region :=
  univ.filter fun i => Nat.dist (i 0).val (serial z) ≤ 1

theorem window_mem (z : Site m n) (p : (chain m n).Point) :
    p ∈ window z ↔ Nat.dist (p 0).val (serial z) ≤ 1 := by simp [window]

theorem window_iff (z w : Site m n) :
    coord m n w ∈ window z ↔ serial w ≤ serial z+1 ∧ serial z ≤ serial w+1 := by
  have h := window_mem z (coord m n w)
  have t : ((coord m n w) 0).val = serial w := coord_val w
  exact h.trans (by rw [t,Nat.dist];omega)

theorem window_here (z : Site m n) : coord m n z ∈ window z := (window_iff _ _).2 (by omega)

theorem window_place (e : Fin n) (i j : Fin (2*m)) :
    coord m n (place e j) ∈ window (place e i) ↔ near i j := by
  rw [window_iff,place_serial,place_serial,near];omega

theorem window_range (z : Site m n) : (chain m n).InRange (window z) 2 := by
  intro x hx y hy
  simp only [window,mem_filter,mem_univ,true_and,Nat.dist] at hx hy
  simp only [Box.distance,Fin.sum_univ_one,Nat.dist]
  omega

end JointAreaLaws.Lower.Tape
