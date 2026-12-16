import Gibbs.Polymer.Degree
import Gibbs.Dilute.Rooted

/-! # Charging a polymer that reaches a region to a site in its footprint -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Polymer
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d} {x y : α}
  {S T A B C : Finset α} {P Q U : Finset (Finset α)} {X Y : Region d}

variable {s q : ℝ}

def weight (s : ℝ) (C : Finset α) := s ^ C.card

lemma Sparse.root (h : Sparse loc S) (i : x ∈ S) (a : 0 ≤ s) (b : s * exp 1 ≤ density d R) :
    ∑ C ∈ roots (grid loc R) S x, weight s C ≤ s * exp 1 := by
  have g := h.budget R (mul_nonneg a (exp_pos _).le) b
  have k := g.rooted (z := fun _ => s) (fun _ _ => a) (fun _ _ => le_rfl) i
  simpa only [prod_const,weight] using k

omit [DecidableEq α] in
lemma price (a : 0 ≤ s) (u : X.Nonempty) {y : Site d} (v : y ∈ X)
    (k : Near (L * A.card) y (loc x)) :
    weight (s * exp (-(L : ℝ))) A ≤ decay 1 u (loc x) * weight s A := by
  have l : (radius u (loc x) : ℝ) ≤ (L : ℝ) * A.card := by
    exact_mod_cast radius_le u v k
  rw [weight,weight,mul_pow,mul_comm (s ^ A.card),← exp_nat_mul,decay]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (pow_nonneg a _)

lemma transfer (p : 0 ≤ s) (u : X.Nonempty) :
    ∑ C ∈ chunks (grid loc R) S with hits loc L X C, weight (s * exp (-(L : ℝ))) C ≤
    ∑ x ∈ S, decay 1 u (loc x) * ∑ C ∈ roots (grid loc R) S x, weight s C := by
  let W (x : α) (C : Finset α) := if x ∈ C then decay 1 u (loc x) * weight s C else 0
  have e (x : α) : decay 1 u (loc x) * ∑ C ∈ roots (grid loc R) S x, weight s C =
      ∑ C ∈ chunks (grid loc R) S, W x C := by
    have a : roots (grid loc R) S x = (chunks (grid loc R) S).filter fun C => x ∈ C := by
      ext C
      simp only [mem_filter,mem_roots,mem_chunks,and_assoc]
    rw [a,mul_sum,sum_filter]
  simp_rw [e]
  rw [sum_comm,sum_filter]
  refine sum_le_sum fun A i => ?_
  have n (x : α) (_ : x ∈ S) : 0 ≤ W x A := by
    unfold W decay weight; split <;> positivity
  by_cases z : hits loc L X A
  · rw [if_pos z]
    obtain ⟨y,v,x,j,k⟩ := z
    apply le_trans _ (single_le_sum n ((mem_chunks.mp i).1 j))
    unfold W
    rw [if_pos j]
    exact price p u v k
  · rw [if_neg z];exact sum_nonneg n


end Gibbs.Polymer
