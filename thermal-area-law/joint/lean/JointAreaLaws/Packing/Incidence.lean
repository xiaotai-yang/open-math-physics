import JointAreaLaws.Packing.Expand

/-! Locality of the physical expansion. A crossing hits exactly the indicated ends, and the factors of an interior interaction always fit one link, including in the reversed cell. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input Lower
variable {d R n k m p q : ℕ} {l : List ℕ}

def meets (q : ℕ) (j : Fin m) (w : Fin 3) (t : Fin (k+2)) :=
  q = 2*(j.val*3+w.val) ∨
  (q = 2*(j.val*3+w.val)+1 ∧ t.val = k+1) ∨
  (q+1 = 2*(j.val*3+w.val) ∧ t.val = 0)

theorem hit (h : Shape R k n m) (hl : Short R n l) (hb : bucket R k n m l = q)
    {j : Fin m} {w : Fin 3} {t : Fin (k+2)} {r : Fin R} {b : Fin 2}
    (hs : marked n l (j,w,t,r,b)) : meets q j w t := by
  have he := h.level_used hs.1
  dsimp only at he
  generalize hk : source n j (w,t,r,b) = i at he
  have hi : i ∈ l := hk ▸ (show source n j (w,t,r,b) ∈ l from hs.2)
  rcases Nat.mod_two_eq_zero_or_one q with hz|hz
  · have ht := hl.single h (z := q/2) (by omega) hi
    rw [he,side_of] at ht
    left;omega
  have ht := hl.cross h (z := q/2) (by omega) hi
  rw [he,side_of] at ht
  right
  rcases ht with ⟨ht,he'⟩|⟨ht,he'⟩
  · left
    rw [slab,ht,Nat.succ_mul] at he'
    constructor <;> omega
  right
  rw [slab,ht] at he'
  constructor <;> omega

theorem link_window (P : Fin (k+2) → Prop)
    (hd : ∀ i, P i → ∀ j,P j → i.val ≤ j.val+1) :
    ∃ a : Fin (k+1), ∀ i,P i → i.val = a.val ∨ i.val = a.val+1 := by
  classical
  let U := univ.filter P
  by_cases he : U.Nonempty
  · let t := U.min' he
    have ht : P t := (mem_filter.mp (U.min'_mem he)).2
    refine ⟨⟨min t.val k,by omega⟩,fun i hi => ?_⟩
    have hv : t ≤ i := U.min'_le i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have hw := hd i hi t ht
    dsimp only;omega
  exact ⟨0,fun i hi => False.elim (he ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)⟩

variable (Λ : Box 1 d) (u : Pairing d p)

theorem section_link (h : Shape R k Λ.length m) (hl : Short R Λ.length l)
    (j : Fin m) (w : Fin 3) : Net.Link (sectionOp Λ l u j w R k) := by
  let V (i : Fin (k+2)) := (plate Λ l u j w (flipAt w i) : Op (Letter d R))
  have hb (i : Fin (k+2)) (hi : V i ≠ 1) :
      beginAt R k Λ.length m l ≤ slab j w (flipAt w i) ∧
        slab j w (flipAt w i) ≤ endAt R k Λ.length m l := by
    obtain ⟨r,b,hs⟩ := plate_hit Λ l u j w _ hi
    have ht := hl.bounds (m := m) (k := k) hs.2
    rw [h.level_used hs.1] at ht;exact ht
  have hd (i) (hi : V i ≠ 1) (t) (ht : V t ≠ 1) : i.val ≤ t.val+1 := by
    have h₁ := hb _ hi
    have h₂ := hb _ ht
    have h₃ := hl.next h
    by_cases he : w = 2 <;>
      simp only [slab,flipAt,he,if_true,if_false,Fin.val_rev] at h₁ h₂ <;> omega
  obtain ⟨a,ha⟩ := link_window (fun i => V i ≠ 1) hd
  exact series_link V (fun _ => plate_small ..) a ha

abbrev Family (A : Type) (k m : ℕ) := Fin m → Fin 3 → Fin (k+2) → Op A

def confined {A : Type} [DecidableEq A] (q : ℕ) (V : Family A k m) :=
  ∀ j w t,V j w t ≠ 1 → meets q j w t

def family (l : List ℕ) (R k m : ℕ) : Family (Letter d R) k m := plate Λ l u

theorem confined_family (h : Shape R k Λ.length m) (hl : Short R Λ.length l)
    (hb : bucket R k Λ.length m l = q) : confined q (family Λ u l R k m) := by
  intro j w t ht
  obtain ⟨r,b,hs⟩ := plate_hit Λ l u j w t ht
  exact hit h hl hb hs


end JointAreaLaws.Packing
