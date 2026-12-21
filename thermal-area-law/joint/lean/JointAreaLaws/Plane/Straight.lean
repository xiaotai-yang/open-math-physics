import JointAreaLaws.Plane.Corner
import JointAreaLaws.Plane.ChainLayout

/-! A single lead with a square source in the bottom-left corner.
A one-dimensional site in the second column can mark the requested
distance without changing any of the three tensor factors. -/
noncomputable section
namespace JointAreaLaws.Plane
open Gibbs Matrix Finset
variable {d m s r : ℕ}

theorem path_matches (L : Layout (Fin (m+2)) d) (P Q : L.box.Region)
    (hd : Disjoint P Q)
    (hp : ∀ i,L.loc i ∈ P ↔ i = 0)
    (hq : ∀ i,L.loc i ∈ Q ↔ i = Fin.last (m+1)) : Matches (pathCode L) P Q := by
  have ha (x y) (A : L.box.Region) :
      L.box.Agree A (pathCode L x) (pathCode L y) ↔
        ∀ i, L.loc i ∈ A → slots m x i = slots m y i := L.agree _ _ _
  refine ⟨hd,fun x y => ?_,fun x y => ?_,fun x y => ?_⟩
  · simp only [ha,hp,forall_eq,slots_head]
  · simp only [ha,hq,forall_eq,slots_last]
  · rw [ha]
    have hh (i) : L.loc i ∈ (P ∪ Q)ᶜ ↔ ¬(i = 0 ∨ i = Fin.last (m+1)) :=
      mem_compl.trans (not_congr (mem_union.trans (or_congr (hp i) (hq i))))
    constructor
    · intro h
      funext i
      have he := h i.castSucc.succ ((hh _).mpr (by
        simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc,Fin.val_last,Fin.val_zero];omega))
      rwa [slots_mid,slots_mid] at he
    intro h i hi
    have he := (hh _).mp hi
    cases i using Fin.cases with
    | zero => exact (he (Or.inl rfl)).elim
    | succ j =>
      cases j using Fin.lastCases with
      | last => exact (he (Or.inr rfl)).elim
      | cast k => rw [slots_mid,slots_mid,h]

def tower (s m : ℕ) : Box 2 2 where
  side i := if i = 0 then s+1 else s+m+1
  spin _ := 0
  bound _ := by decide

def track (s m : ℕ) (i : Fin (m+2)) : (tower s m).Point :=
  (tower s m).point 0 (s+i.val) (Nat.zero_le _) (by change s+i.val ≤ s+m+1;omega)

theorem track_inj (s m : ℕ) : Function.Injective (track s m) := by
  intro i j h
  have he : s+i.val = s+j.val := congrArg (fun p => (p 1).val) h
  exact Fin.ext (Nat.add_left_cancel he)

def straight (s m : ℕ) : Layout (Fin (m+2)) 2 where
  side := (tower s m).side
  loc := track s m
  space z := by
    have h : Subsingleton {i // track s m i = z} := ⟨fun i j =>
      Subtype.ext (track_inj s m (i.property.trans j.property.symm))⟩
    have hk : Fintype.card {i // track s m i = z} ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr h
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans_eq (by simp)

abbrev grid (s m : ℕ) := (straight s m).box
abbrev base (s m : ℕ) := (grid s m).corner s

theorem track_x (i : Fin (m+2)) : ((straight s m).loc i 0).val = 0 := rfl
theorem track_y (i : Fin (m+2)) : ((straight s m).loc i 1).val = s+i.val := rfl

theorem track_step (s m : ℕ) (e : Fin (m+1)) :
    (grid s m).InRange (bondRegion (straight s m) e) 1 := by
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
  all_goals try rw [mem_singleton.mp hx]
  all_goals try rw [mem_singleton.mp hy]
  all_goals rw [Box.distance_two];simp only [track_x,track_y,Fin.val_succ,Fin.val_castSucc,Nat.dist];omega

theorem base_track (s m : ℕ) (i : Fin (m+2)) : (straight s m).loc i ∈ base s m ↔ i = 0 := by
  apply Iff.trans ((grid s m).corner_mem _ _)
  change 0 ≤ s ∧ s+i.val ≤ s ↔ i = 0
  rw [Fin.ext_iff,Fin.val_zero];omega

def target (s m r : ℕ) (h : r ≤ m+1) : (grid s m).Region :=
  {(straight s m).loc (Fin.last (m+1)),(grid s m).point 1 (s+r) (by change 1 ≤ s+1;omega)
    (by change s+r ≤ s+m+1;omega)}

theorem target_track (s m r : ℕ) (h : r ≤ m+1) (i : Fin (m+2)) :
    (straight s m).loc i ∈ target s m r h ↔ i = Fin.last (m+1) := by
  change track s m i ∈ target s m r h ↔ _
  constructor
  · intro ht
    rcases mem_insert.mp ht with he|he
    · exact track_inj s m he
    have : 0 = 1 := congrArg (fun p : (grid s m).Point => (p 0).val) (mem_singleton.mp he)
    omega
  rintro rfl
  exact mem_insert_self _ _

theorem tower_gap (hs : 1 ≤ s) (h : r ≤ m+1) :
    (grid s m).Gap (base s m) (target s m r h) r := by
  let Λ := grid s m
  let x := Λ.point 1 s (by change 1 ≤ s+1;omega) (by change s ≤ s+m+1;omega)
  let y := Λ.point 1 (s+r) (by change 1 ≤ s+1;omega) (by change s+r ≤ s+m+1;omega)
  refine ⟨⟨x,?_,y,mem_insert_of_mem (mem_singleton_self _),?_⟩,?_⟩
  · rw [base,Box.corner_mem]
    simp only [x,Box.point_x,Box.point_y];omega
  · rw [Box.distance_two];simp only [x,y,Box.point_x,Box.point_y,Nat.dist];omega
  intro a ha b hb
  have ht := ((grid s m).corner_mem _ _).mp ha
  have hy : s+r ≤ (b 1).val := by
    rcases mem_insert.mp hb with e|e
    · rw [e];change s+r ≤ s+(Fin.last (m+1)).val;rw [Fin.val_last];omega
    rw [mem_singleton.mp e];exact le_rfl
  rw [Box.distance_two];unfold Nat.dist;omega

end JointAreaLaws.Plane
