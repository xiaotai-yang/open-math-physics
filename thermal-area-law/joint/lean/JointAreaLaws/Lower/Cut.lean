import JointAreaLaws.Lower.Readout
import JointAreaLaws.Lower.ThermalLabels

/-! Cut between two registers. Only the two registers meeting this
cut are omitted from the decoded address sets. -/
noncomputable section
namespace JointAreaLaws.Box
open Finset

theorem initial_boundary {d : ℕ} (Λ : Box 1 d) {k : ℕ} (hk : 0 < k) (hl : k < Λ.length) :
    Λ.boundary (Λ.initial k) = 1 := by
  unfold length at hl
  let x (i : Fin 1) : Fin (Λ.side i + 1) := ⟨k-1,by rw [Subsingleton.elim i 0];omega⟩
  let y (i : Fin 1) : Fin (Λ.side i + 1) := ⟨k,by rw [Subsingleton.elim i 0];omega⟩
  refine card_eq_one.mpr ⟨(x,y),?_⟩
  ext ⟨u,v⟩
  simp only [mem_filter,mem_univ,true_and,initial,distance,Fin.sum_univ_one,Nat.dist,
    mem_singleton,Prod.mk.injEq]
  constructor
  · intro h
    constructor
    · funext i;apply Fin.ext;rw [Subsingleton.elim i 0];change _ = k-1;omega
    · funext i;apply Fin.ext;rw [Subsingleton.elim i 0];change _ = k;omega
  · rintro ⟨rfl,rfl⟩
    simp only [x,y];omega

end JointAreaLaws.Box

namespace JointAreaLaws.Lower.Tape
open Finset Equiv

variable {m n k : ℕ} [NeZero m]

def cut (m n k : ℕ) [NeZero m] := (chain m n).initial (k*m)

def west (n k : ℕ) : Finset (Fin (n+1)) := segment 0 (k-1)
def east (n k : ℕ) : Finset (Fin (n+1)) := segment (k+1) (k-1)

theorem cut_coord (k : ℕ) (z : Site m n) :
    coord m n z ∈ cut m n k ↔ z.1.val < k := by
  have he : ∀ p : (chain m n).Point, p ∈ cut m n k ↔ (p 0).val < k*m :=
    fun p => by simp [cut,Box.initial]
  apply (he _).trans
  rw [coord_val,serial]
  constructor
  · intro h
    by_contra! ht
    have := Nat.mul_le_mul_right m ht
    omega
  intro h
  have ht := Nat.mul_le_mul_right m (show z.1.val+1 ≤ k from h)
  rw [add_mul,one_mul] at ht
  omega

theorem cut_size (m : ℕ) [NeZero m] (h : n+1 = 2*k) :
    (chain m n).boundary (cut m n k) = 1 := by
  have hm := NeZero.pos m
  have hk : 0 < k := by omega
  apply Box.initial_boundary _ (by positivity)
  change k*m < (n+1)*m-1+1
  rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) hm)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hm

omit [NeZero m] in
theorem place_val (e : Fin n) (i : Fin (2*m)) :
    (place e i).1.val = e.val ∨ (place e i).1.val = e.val+1 := by
  unfold place;split
  · exact Or.inl rfl
  exact Or.inr rfl

def reads (A : (chain m n).Region) (B : Finset (Fin (n+1))) :=
  ∀ r ∈ B, ∀ i, safe A (r,i)

theorem reads_west (m n k : ℕ) [NeZero m] : reads (cut m n k) (west n k) := by
  intro r hr i
  have h := (mem_segment.mp hr).2
  refine ⟨(cut_coord _ _).mpr (show r.val < k by omega),?_⟩
  intro e j he t
  have hj := place_val e j
  rw [he] at hj
  simp only at hj
  rw [cut_coord]
  have := place_val e t
  omega

theorem reads_east (m n k : ℕ) [NeZero m] : reads (cut m n k)ᶜ (east n k) := by
  intro r hr i
  have h := (mem_segment.mp hr).1
  refine ⟨mem_compl.mpr (fun he => ?_),?_⟩
  · have : r.val < k := (cut_coord _ _).mp he
    omega
  intro e j he t
  have hj := place_val e j
  rw [he] at hj
  simp only at hj
  apply mem_compl.mpr
  intro ht
  have hu := (cut_coord k (place e t)).mp ht
  have := place_val e t
  omega

omit [NeZero m] in
theorem west_card (h : n+1 = 2*k) : (west n k).card = k-1 := segment_card (by omega)
omit [NeZero m] in
theorem east_card (h : n+1 = 2*k) : (east n k).card = k-1 := segment_card (by omega)

omit [NeZero m] in
theorem omitted (h : n+1 = 2*k) : (west n k ∪ east n k)ᶜ.card = 2 := by
  have hd : Disjoint (west n k) (east n k) := disjoint_left.mpr fun i hi hj => by
    have := (mem_segment.mp hi).2
    have := (mem_segment.mp hj).1
    omega
  rw [card_compl,card_union_of_disjoint hd,west_card h,east_card h,Fintype.card_fin]
  omega

omit [NeZero m] in
theorem omissions (hn : n+1 = 2^m) (h : n+1 = 2*k) (d : Data m n) :
    missing ((west n k).image d) ((east n k).image d) ≤ n+1 - (labels d).card + 2 := by
  let W := west n k ∪ east n k
  have h₁ : labels d = W.image d ∪ Wᶜ.image d := by rw [← image_union,union_compl];rfl
  have h₂ : (labels d).card ≤ (W.image d).card + 2 := by
    rw [h₁]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans_eq (omitted h)) _)
  rw [missing,← image_union,card_compl]
  change Fintype.card (Bits m) - (W.image d).card ≤ _
  rw [show Fintype.card (Bits m) = n+1 by simp [Bits,hn]]
  omega

end JointAreaLaws.Lower.Tape
