import JointAreaLaws.Packing.Cuts

/-! Locating an interaction by the first and last cells met by its support. Even numbers denote a single cell. Odd numbers denote the shared edge of consecutive cells. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input
variable {R k n m d a b : ℕ} {l : List ℕ}

def level (R k n m s : ℕ) := rank (extra R k n m) s / R
def side (k a : ℕ) := a / (k+2)
def beginAt (R k n m : ℕ) (l : List ℕ) := level R k n m (l.headD 0)
def endAt (R k n m : ℕ) (l : List ℕ) := level R k n m (l.reverse.headD 0)
def bucket (R k n m : ℕ) (l : List ℕ) := side k (beginAt R k n m l) + side k (endAt R k n m l)

structure Short (R n : ℕ) (l : List ℕ) : Prop where
  head : l.headD 0 ∈ l
  tail : l.reverse.headD 0 ∈ l
  lt : l.reverse.headD 0 < n
  near : l.reverse.headD 0 ≤ l.headD 0 + R
  mid : ∀ i ∈ l,l.headD 0 ≤ i ∧ i ≤ l.reverse.headD 0

theorem short (S : Source d R) {Z : S.Λ.Region} (hz : Z ∈ S.zs) :
    Short R S.Λ.length (sites Z) := by
  have hv := (S.present Z).mp hz
  have hn : sites Z ≠ [] := by
    intro e
    have hc : Z.card = 0 := by rw [← sites_length,e];rfl
    exact hv ((congrArg S.H.term (card_eq_zero.mp hc)).trans S.empty)
  have first (l : List ℕ) (r : ℕ → ℕ → Prop) (hr : ∀ i,r i i) (hl : l ≠ [])
      (hp : l.Pairwise r) : l.headD 0 ∈ l ∧ ∀ i ∈ l, r (l.headD 0) i := by
    cases l with
    | nil => contradiction
    | cons x l =>
      refine ⟨by simp,fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl|he
      · exact hr _
      exact (List.pairwise_cons.mp hp).1 _ he
  have hp : (sites Z).Pairwise (· ≤ ·) := pairwise_sort ..
  have h₁ := first _ (· ≤ ·) le_refl hn hp
  have h₂ := first (sites Z).reverse (fun x y => y ≤ x) le_refl (by simpa) (by
    rw [List.pairwise_reverse];exact hp)
  have h₃ := List.mem_reverse.mp h₂.1
  obtain ⟨x,hx,ex⟩ := mem_sites.mp h₁.1
  obtain ⟨y,hy,ey⟩ := mem_sites.mp h₃
  refine ⟨h₁.1,h₃,ey ▸ (show pos y < S.Λ.length from (y 0).isLt),?_,
    fun i hi => ⟨h₁.2 _ hi,h₂.2 _ (List.mem_reverse.mpr hi)⟩⟩
  rw [← ey,← ex]
  have hl := (S.Λ.coord_le y x 0).trans (S.H.range _ hv _ hy _ hx)
  unfold Nat.dist at hl;unfold pos;omega

theorem level_mono (R k n m : ℕ) : Monotone (level R k n m) :=
  fun _ _ h => Nat.div_le_div_right (rank_mono _ h)

theorem side_mono (k : ℕ) : Monotone (side k) := fun _ _ h => Nat.div_le_div_right h

theorem side_of (j : Fin m) (w : Fin 3) (t : Fin (k+2)) :
    side k (slab j w t) = j.val*3+w.val := by
  rw [side,slab,mul_comm _ (k+2),Nat.mul_add_div (by omega),Nat.div_eq_of_lt t.isLt,Nat.add_zero]

theorem side_jump (k : ℕ) (h : b ≤ a + 1) : side k b ≤ side k a + 1 :=
  (side_mono k (show b ≤ a+(k+2) by omega)).trans_eq (Nat.add_div_right _ (by omega))

theorem side_low (k a : ℕ) : side k a * (k+2) ≤ a := Nat.div_mul_le_self ..
theorem side_high (k a : ℕ) : a < (side k a+1) * (k+2) :=
  (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)

namespace Short
variable (hl : Short R n l) (h : Shape R k n m)
include hl

theorem bounds {i : ℕ} (hi : i ∈ l) :
    beginAt R k n m l ≤ level R k n m i ∧ level R k n m i ≤ endAt R k n m l :=
  ⟨level_mono _ _ _ _ (hl.mid i hi).1,level_mono _ _ _ _ (hl.mid i hi).2⟩

theorem ordered (k m : ℕ) : beginAt R k n m l ≤ endAt R k n m l :=
  (hl.bounds hl.head).2

include h
theorem next : endAt R k n m l ≤ beginAt R k n m l + 1 :=
  (Nat.div_le_div_right (c := R) (rank_distance (extra R k n m) hl.near)).trans_eq
    (Nat.add_div_right _ h.range)

theorem first : bucket R k n m l / 2 = side k (beginAt R k n m l) := by
  have ht := side_mono k (hl.ordered k m)
  have hu := side_jump k (hl.next h)
  unfold bucket;omega

theorem single {z : ℕ} (hb : bucket R k n m l = 2*z) {i : ℕ} (hi : i ∈ l) :
    side k (level R k n m i) = z := by
  have ht := hl.first h
  have hu := side_mono k (hl.bounds (k := k) (m := m) hi).1
  have hv := side_mono k (hl.bounds (k := k) (m := m) hi).2
  unfold bucket at *;omega

theorem cross {z : ℕ} (hb : bucket R k n m l = 2*z+1) {i : ℕ} (hi : i ∈ l) :
    (side k (level R k n m i) = z ∧ level R k n m i + 1 = (z+1)*(k+2)) ∨
    (side k (level R k n m i) = z+1 ∧ level R k n m i = (z+1)*(k+2)) := by
  have ht := hl.first h
  have hu := side_mono k (hl.bounds (k := k) (m := m) hi).1
  have hv := side_mono k (hl.bounds (k := k) (m := m) hi).2
  have ha : side k (beginAt R k n m l) = z := by omega
  have he : side k (endAt R k n m l) = z+1 := by unfold bucket at hb;omega
  have hu₁ := side_high k (beginAt R k n m l)
  have hu₂ := side_low k (endAt R k n m l)
  rw [ha] at hu₁;rw [he] at hu₂
  have hq := hl.next h
  have hr := hl.bounds (k := k) (m := m) hi
  by_cases hh : side k (level R k n m i) = z
  · have he₁ := side_high k (level R k n m i)
    rw [hh] at he₁;omega
  have hh' : side k (level R k n m i) = z+1 := by omega
  have he₂ := side_low k (level R k n m i)
  rw [hh'] at he₂;omega
end Short


end JointAreaLaws.Packing
