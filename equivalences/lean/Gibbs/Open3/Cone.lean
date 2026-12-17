import Gibbs.Parity.Exchange
import Gibbs.Polymer.Observations

/-! # Nonnegative scalar entries and pointwise domination -/
noncomputable section
open Finset Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
variable {α : Type} {A : Finset α} {f g : α → ℂ} {x y : ℂ}
  {d : ℕ} {Λ F : Region d} {Z : Code Λ} {w v : Bits Λ → ℂ}

def Bright (x : ℂ) := (‖x‖ : ℂ) = x

namespace Bright

lemma real {a : ℝ} (h : 0 ≤ a) : Bright a := by
  unfold Bright
  rw [Complex.norm_of_nonneg h]

lemma zero : Bright 0 := by simp [Bright]
lemma one : Bright 1 := by simp [Bright]

lemma mul (a : Bright x) (b : Bright y) : Bright (x*y) := by
  unfold Bright at *
  rw [norm_mul,Complex.ofReal_mul,a,b]

lemma prod (h : ∀ a ∈ A, Bright (f a)) : Bright (∏ a ∈ A, f a) := by
  unfold Bright
  rw [Complex.norm_prod,Complex.ofReal_prod]
  exact prod_congr rfl h

lemma sum_eq (h : ∀ a ∈ A, Bright (f a)) :
    ∑ a ∈ A, f a = ((∑ a ∈ A, ‖f a‖ : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  exact sum_congr rfl fun a i => (h a i).symm

lemma sum (h : ∀ a ∈ A, Bright (f a)) : Bright (∑ a ∈ A, f a) := by
  rw [sum_eq h]
  exact real (sum_nonneg fun _ _ => norm_nonneg _)

lemma div (a : Bright x) (b : Bright y) : Bright (x/y) := by
  unfold Bright at *
  rw [norm_div,Complex.ofReal_div,a,b]

lemma norm_sum (h : ∀ a ∈ A, Bright (f a)) :
    ‖∑ a ∈ A, f a‖ = ∑ a ∈ A, ‖f a‖ := by
  rw [sum_eq h,Complex.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]

lemma dom (h : ∀ a ∈ A, Bright (f a)) (k : ∀ a ∈ A, ‖g a‖ ≤ ‖f a‖) :
    ‖∑ a ∈ A, g a‖ ≤ ‖∑ a ∈ A, f a‖ := by
  rw [norm_sum h]
  exact (norm_sum_le ..).trans (sum_le_sum k)

lemma average (h : ∀ s, Bright (w s)) : Bright (avg Z F w) :=
  (sum (A := fiber Z F) (f := w) (fun _ _ => h _)).div (real (multiplicity_pos _).le)

lemma avg_dom (h : ∀ s, Bright (w s)) (k : ∀ s, ‖v s‖ ≤ ‖w s‖) :
    ‖avg Z F v‖ ≤ ‖avg Z F w‖ := by
  rw [avg,avg,norm_div,norm_div]
  exact div_le_div_of_nonneg_right
    (dom (A := fiber Z F) (f := w) (g := v) (fun _ _ => h _) (fun _ _ => k _)) (norm_nonneg _)

lemma im (h : Bright x) : x.im = 0 := by
  rw [← h,Complex.ofReal_im]

end Bright
end Gibbs.Open3
