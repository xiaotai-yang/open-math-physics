import Gibbs.Open3.LogRegular

/-! # Varying one label in a gas with a product majorant -/
noncomputable section
open Finset Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B : Finset α}
  {z p m θ : α → ℝ} {w : Finset α → ℂ} {x : α} {u : ℂ}

def dial (w : Finset α → ℂ) (x : α) (u : ℂ) (A : Finset α) :=
  if x ∈ A then u * w A else w A

@[simp] lemma dial_one (w : Finset α → ℂ) (x : α) : dial w x 1 = w := by
  funext U
  simp [dial]

lemma dial_diff (w : Finset α → ℂ) (x : α) (A : Finset α) (u : ℂ) :
    DifferentiableAt ℂ (fun t => dial w x t A) u := by
  unfold dial
  split <;> fun_prop

lemma dial_factors (h : Factors G S w) (x : α) (u : ℂ) : Factors G S (dial w x u) := by
  intro A i B j l
  unfold dial
  rw [h A i B j l]
  by_cases a : x ∈ A
  · have b : x ∉ B := disjoint_left.mp l.disjoint a
    simp [a,b,mul_assoc]
  by_cases b : x ∈ B
  · simp [a,b,mul_left_comm]
  simp [a,b]

/-- Labels in T still have their small factors available. -/
def Reduced (S T : Finset α) (z θ : α → ℝ) (w : Finset α → ℂ) :=
  ∀ U ⊆ S, ‖w U‖ ≤ (∏ i ∈ U, z i) * ∏ i ∈ U ∩ T, θ i

lemma Reduced.major (h : Reduced S T z θ w) (q : ∀ i ∈ S, 0 ≤ z i)
    (l : ∀ i ∈ S, 0 < θ i) (r : ∀ i ∈ S, θ i < 1) : Major S w z := by
  intro U i
  refine (h _ i).trans (mul_le_of_le_one_right (prod_nonneg fun _ j => q _ (i j)) ?_)
  exact prod_le_one (fun _ j => (l _ (i (mem_inter.mp j).1)).le)
    (fun _ j => (r _ (i (mem_inter.mp j).1)).le)

lemma Reduced.scale (h : Reduced S (insert x T) z θ w) (n : x ∉ T)
    (l : ∀ i ∈ S, 0 < θ i) (q : ∀ i ∈ S, 0 ≤ z i) (b : ‖u‖ < (θ x)⁻¹) :
    Reduced S T z θ (dial w x u) := by
  intro U i
  have v := h _ i
  rw [dial]
  by_cases e : x ∈ U
  · have a := l _ (i e)
    have k : ‖u‖ * θ x ≤ 1 := by
      rw [← one_div] at b
      exact ((lt_div_iff₀ a).mp b).le
    have j : x ∉ U ∩ T := fun y => n (mem_inter.mp y).2
    rw [inter_insert_of_mem e,prod_insert j] at v
    rw [if_pos e,norm_mul]
    apply (mul_le_mul_of_nonneg_left v (norm_nonneg _)).trans
    rw [mul_left_comm (∏ i ∈ U, z i),← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (prod_nonneg fun _ y => q _ (i y)) k)
      (prod_nonneg fun _ y => (l _ (i (mem_inter.mp y).1)).le)
  rw [if_neg e]
  rwa [inter_insert_of_notMem e] at v

structure Disk (G : Graph α) (S : Finset α) (z p m θ : α → ℝ) : Prop where
  reserve : Reserve G S z p m
  pos : ∀ x ∈ S, 0 < θ x
  small : ∀ x ∈ S, θ x < 1

lemma Disk.safe (d : Disk G S z p m θ) (h : Reduced S T z θ w) (f : Factors G S w)
    (e : w ∅ = 1) : Safe G S z p m w :=
  ⟨d.reserve,f,h.major d.reserve.nonneg d.pos d.small,e⟩

lemma Disk.scale (d : Disk G S z p m θ) (h : Reduced S (insert x T) z θ w) (n : x ∉ T)
    (f : Factors G S w) (e : w ∅ = 1) (b : ‖u‖ < (θ x)⁻¹) :
    Safe G S z p m (dial w x u) :=
  d.safe (h.scale n d.pos d.reserve.nonneg b) (dial_factors f _ _) (by simp [dial,e])

end Gibbs.Open3.Gas
