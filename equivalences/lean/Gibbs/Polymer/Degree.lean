import Gibbs.Polymer.Geometry
import Gibbs.Dilute.Reserve

/-! # Uniform counts for a site with at most two marks -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Polymer
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d} {x y : α}
  {S T A B C : Finset α} {P Q U : Finset (Finset α)} {X Y : Region d}

def Sparse (loc : α → Site d) (S : Finset α) :=
  ∀ x, (S.filter fun y => loc y = x).card ≤ 2

omit [DecidableEq α] in
lemma Sparse.shrink (h : Sparse loc S) (s : T ⊆ S) : Sparse loc T :=
  fun x => (card_le_card (filter_subset_filter _ s)).trans (h x)

omit [DecidableEq α] in
lemma Sparse.sum (h : Sparse loc S) (v : S.image loc ⊆ X) (f : Site d → ℝ)
    (p : ∀ x, 0 ≤ f x) : ∑ x ∈ S, f (loc x) ≤ 2 * ∑ x ∈ X, f x := by
  rw [← sum_fiberwise_of_maps_to (g := loc) (fun x i => v (mem_image_of_mem loc i)),mul_sum]
  apply sum_le_sum
  intro x _
  have n : ((S.filter fun y => loc y = x).card : ℝ) ≤ 2 := by exact_mod_cast h x
  apply le_trans _ (mul_le_mul_of_nonneg_right n (p x))
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_congr rfl fun _ i => congrArg f (mem_filter.mp i).2).le

def density (d R : ℕ) : ℝ := (2 * (((2*R+1)^d : ℕ) : ℝ))⁻¹

lemma density_pos (d R : ℕ) : 0 < density d R := by unfold density; positivity

lemma density_le (d R : ℕ) : density d R ≤ 1 := by
  have s : (1:ℝ) ≤ (((2*R+1)^d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ (2*R+1)^d)
  exact inv_le_one_of_one_le₀ (by linarith : (1:ℝ) ≤ 2 * (((2*R+1)^d : ℕ) : ℝ))

omit [DecidableEq α] in
lemma Sparse.budget (h : Sparse loc S) (R : ℕ) {q : ℝ} (a : 0 ≤ q) (b : q ≤ density d R) :
    Budget (grid loc R) S (fun _ => q) (fun _ => 1) := by
  intro x _
  have u : touch (grid loc R) S x ⊆ S := filter_subset _ _
  have k : (touch (grid loc R) S x).image loc ⊆ ball (loc x) R := by
    intro y i
    obtain ⟨z,j,rfl⟩ := mem_image.mp i
    exact mem_ball.mpr (mem_touch.mp j).2
  apply le_trans ((h.shrink u).sum k (fun _ => q) (fun _ => a))
  rw [sum_const,nsmul_eq_mul,ball_card,← mul_assoc,mul_comm]
  unfold density at b
  rw [← one_div] at b
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (((2*R+1)^d : ℕ) : ℝ))).mp b

omit [DecidableEq α] in
theorem Sparse.reserve (h : Sparse loc S) (R : ℕ)
    {q : ℝ} (a : 0 ≤ q) (b : q * exp 2 ≤ density d R / 2) :
    Reserve (grid loc R) S (fun _ => q) (fun _ => density d R) (fun _ => 1) :=
  ⟨fun _ _ => a,fun _ _ => (density_pos d R).le,fun _ _ => density_le d R,
    fun _ _ => by simpa using b,h.budget R (density_pos d R).le le_rfl⟩


end Gibbs.Polymer
