import Gibbs.Sweep.Geometry

/-! # Bounding all three sources of exceptional sites -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {f : Site 2 → ℝ} {τ : ℝ}
def faults (S W : Region 2) (f : Site 2 → ℝ) (δ : ℝ) :=
  (W \ S).filter fun x => δ < f x

def candidates (S W U : Region 2) (f : Site 2 → ℝ) (δ : ℝ) :=
  ((W \ S) ∩ U).filter fun x => f x ≤ δ

lemma candidate_subset : candidates S W U f δ ⊆ W \ S :=
  (filter_subset _ _).trans inter_subset_left

lemma candidate_inside : candidates S W U f δ ⊆ U :=
  (filter_subset _ _).trans inter_subset_right

lemma Selected.faults (k : Selected ρ ν f S W U R r w B θ η) (u : ∀ x, 0 ≤ f x)
    (p : 0 < δ) (s : 4*θ ≤ τ*δ) : ((faults S W f δ).card:ℝ) ≤ τ*r := by
  apply le_of_mul_le_mul_right _ p
  calc
    _ = ∑ _x ∈ Sweep.faults S W f δ, δ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ Sweep.faults S W f δ, f x := sum_le_sum fun _ i => (mem_filter.mp i).2.le
    _ ≤ ∑ x ∈ W \ S, f x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => u x)
    _ ≤ _ := k.error.trans (by linarith only [mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α := ℝ) r)])

lemma Selected.fringe (k : Selected ρ ν f S W U R r w B θ η) (j : 0 < η)
    (s : 4*θ*(2*R+1:ℝ)^2 ≤ τ*cost 2 R η) :
    ((fringe Λ W U R).card:ℝ) ≤ τ*r := by
  have q : ((Sweep.fringe Λ W U R).card:ℝ) ≤ (W \ U).card * (2*R+1:ℝ)^2 := by
    exact_mod_cast hood_card Λ (W \ U) R
  refine q.trans (le_of_mul_le_mul_left ?_ (cost_pos 2 R j))
  linarith only [mul_le_mul_of_nonneg_right k.missing (sq_nonneg (2*R+1:ℝ)),
    mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α := ℝ) r)]

lemma Selected.remainder (k : Selected ρ ν f S W U R r w B θ η)
    (e : (D.card:ℝ) ≤ p * (candidates S W U f δ).card)
    (g : 0 ≤ p) (s : p*(4*B) ≤ τ) :
    (D.card:ℝ) ≤ τ*r := by
  have j := ((Nat.cast_le (α := ℝ)).mpr (card_le_card
    (candidate_subset (S := S) (W := W) (U := U) (f := f) (δ := δ)))).trans k.size
  exact e.trans ((mul_le_mul_of_nonneg_left j g).trans
    (by linarith only [mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α := ℝ) r)]))

end Gibbs.Sweep
