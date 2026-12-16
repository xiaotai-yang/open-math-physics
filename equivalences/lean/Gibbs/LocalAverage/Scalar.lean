import Gibbs.Geometry.Distance

/-! # Ball averages normalized by the full lattice volume -/
noncomputable section
open Finset Real Filter
namespace Gibbs.LocalAverage
variable {d r s t w n : ℕ} {Λ I S Q T : Region d} {x y z : Site d}
  {f g : Site d → ℝ} {a b c ε : ℝ}

def av (r : ℕ) (f : Site d → ℝ) (x : Site d) := (∑ y ∈ ball x r, f y)/vol d r

lemma volume (x : Site d) (r : ℕ) : ((ball x r).card:ℝ) = vol d r := by
  rw [ball_card,vol]
  push_cast
  rw [add_comm]

lemma one_le (d r : ℕ) : 1 ≤ vol d r :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

lemma side (h : r ≤ s) : vol d r ≤ vol d s := by unfold vol;gcongr

lemma mono (h : ∀ y ∈ ball x r, f y ≤ g y) :
    av r f x ≤ av r g x :=
  div_le_div_of_nonneg_right (sum_le_sum h) (vol_pos _ _).le

lemma positive (h : ∀ y, 0 ≤ f y) (x : Site d) (r : ℕ) : 0 ≤ av r f x :=
  div_nonneg (sum_nonneg fun _ _ => h _) (vol_pos _ _).le

@[simp] lemma const (r : ℕ) (x : Site d) (b : ℝ) : av r (fun _ => b) x = b := by
  rw [av,sum_const,nsmul_eq_mul,volume,mul_comm,mul_div_cancel_right₀ _ (vol_pos _ _).ne']

lemma bound (h : ∀ y ∈ ball x r, f y ≤ a) : av r f x ≤ a :=
  (mono (g:=fun _ => a) h).trans_eq (const _ _ _)

lemma lower (h : ∀ y ∈ ball x r, a ≤ f y) : a ≤ av r f x :=
  (const r x a).symm.le.trans (mono h)

lemma add (r : ℕ) (f g : Site d → ℝ) (x : Site d) :
    av r (fun y => f y+g y) x = av r f x+av r g x := by
  rw [av,av,av,sum_add_distrib,add_div]

lemma sub (r : ℕ) (f g : Site d → ℝ) (x : Site d) :
    av r (fun y => f y-g y) x = av r f x-av r g x := by
  rw [av,av,av,sum_sub_distrib,sub_div]

lemma mul (r : ℕ) (a : ℝ) (f : Site d → ℝ) (x : Site d) :
    av r (fun y => a*f y) x = a*av r f x := by
  rw [av,av,←Finset.mul_sum,mul_div_assoc]

end Gibbs.LocalAverage
