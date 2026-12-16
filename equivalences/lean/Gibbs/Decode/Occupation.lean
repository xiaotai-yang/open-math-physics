import Gibbs.Decode.Clamp

/-! # A coset comparison by conditioning one check at a time -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Decode
local infixl:64 " ⊻ " => combine
variable {d R L n a : ℕ} {Λ A B C S T X Y : Region d}
  {x y z : Site d} {Z : Code Λ} {p : ℝ} {s t u : Bits Λ}

lemma compare (o : 0 ≤ p) (u : p ≤ 1) (Z : Code Λ)
    (q : B ⊆ S) (d : Disjoint S T) : amt Z p B S T ≤ amt Z p ∅ S T := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    simpa [amt] using (Nat.cast_le (α := ℝ) |>.mpr (fiber_bound (clamp Z S) B))
  | @insert x T a ih =>
    obtain ⟨i,h⟩ := disjoint_insert_right.mp d
    rw [pay_one (fun v => i (q v)) a,pay_one (notMem_empty _) a]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih q h) o)
      (mul_le_mul_of_nonneg_left (ih (q.trans (subset_insert _ _))
        (disjoint_insert_left.mpr ⟨a,h⟩)) (sub_nonneg.mpr u))

def price (Z : Code Λ) (p : ℝ) (s : Bits Λ) := p ^ (Z.read s).card
def total (Z : Code Λ) (p : ℝ) := ∑ s, price Z p s

lemma price_pos (Z : Code Λ) (o : 0 < p) (s : Bits Λ) : 0 < price Z p s := pow_pos o _
lemma total_pos (Z : Code Λ) (o : 0 < p) : 0 < total Z p :=
  sum_pos (fun _ _ => price_pos Z o _) univ_nonempty

lemma cost_split (i : s ∈ fiber (clamp Z C) B) :
    price Z p s = p^B.card * p^(Z.read s ∩ (Λ \ C)).card := by
  have q : Z.read s ∩ (Λ \ C) = Z.read s \ C := by
    ext x
    simp only [mem_inter,mem_sdiff]
    have h : x ∈ Z.read s → x ∈ Λ := fun a => Z.inside (Z.sub s a)
    tauto
  rw [q,← clamped.mp i,← pow_add,card_inter_add_card_sdiff,price]

lemma sum_cost (Z : Code Λ) (p : ℝ) (B C : Region d) :
    ∑ s ∈ fiber (clamp Z C) B, price Z p s = p^B.card * amt Z p B C (Λ \ C) := by
  rw [amt,mul_sum]
  exact sum_congr rfl fun _ h => cost_split h

theorem occupation (Z : Code Λ) (o : 0 ≤ p) (u : p ≤ 1) (C : Region d) :
    ∑ s with C ⊆ Z.read s, price Z p s ≤ p^C.card * total Z p := by
  have e : (univ.filter fun s => C ⊆ Z.read s) = fiber (clamp Z C) C := by
    ext s
    rw [clamped,inter_eq_right]
    simp
  rw [e,sum_cost]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg o C.card)
  apply (compare o u Z (Subset.refl _) disjoint_sdiff_self_right).trans
  have q : ∑ s ∈ fiber (clamp Z C) ∅, price Z p s ≤ total Z p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pow_nonneg o _)
  rwa [sum_cost,card_empty,pow_zero,one_mul] at q


end Gibbs.Decode
