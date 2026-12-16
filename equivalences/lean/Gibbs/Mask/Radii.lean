import Gibbs.Mask.Improvement
import Gibbs.Polymer.Degree

/-! # Choosing the marked-site weight before the new interaction range -/
noncomputable section
open Finset Gibbs.Dilute Real
namespace Gibbs.Mask
variable {α : Type} [DecidableEq α] {x : α} {S T U A B C : Finset α}
  {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {f : Finset α → E} {G : Graph α} {r q : ℝ}
variable {ι : Type} {I : Finset ι} {D : ι → Finset α} {V : ℝ → ι → E}
  {Y : ℝ → Finset α → E} {t : ℝ} {b : ℕ}
variable {M : ℝ}

def within (d R : ℕ) (p : ℝ) (r : ℝ) :=
  0 < r ∧ r ≤ 1 ∧ correction p * (4*r*exp 1) * exp 2 ≤ Polymer.density d R / 2

lemma within_exists (d R : ℕ) {p : ℝ} (a : 0 < p) :
    ∃ r, within d R p r := by
  have t : 0 < correction p := by unfold correction; positivity
  let c := correction p * (4 * exp 1) * exp 2
  have k : 0 < c := by unfold c; positivity
  have n := Polymer.density_pos d R
  let r := min 1 (Polymer.density d R / 2 / c)
  have j : r * c ≤ Polymer.density d R / 2 := (le_div_iff₀ k).mp (min_le_right _ _)
  exact ⟨r,lt_min zero_lt_one (by positivity),min_le_left _ _,by
    apply le_trans _ j
    exact le_of_eq (by unfold c;ring)⟩

lemma within.small {d R : ℕ} {p : ℝ} (a : 0 < p) (k : within d R p r) :
    correction p * (4*r*exp 1) ≤ 1 := by
  have t : 0 < correction p := by unfold correction; positivity
  have i := k.1
  have z := one_le_exp (by norm_num : (0:ℝ) ≤ 2)
  exact (le_mul_of_one_le_right (by positivity) z).trans
    (k.2.2.trans (by linarith [Polymer.density_le d R]))

variable [NormOneClass E]

theorem Dynamics.major (h : Dynamics S I D V Y) (a : 0 < r) (k : r ≤ 1)
    (d : ∀ i ∈ I, (D i).card ≤ b) (f : SumLimit S I D V b r) (z : Y 0 = fun _ => 1)
    (e : Y 1 ∅ = 1) : Major S (part (Y 1)) (fun _ => 4 * r * exp 1) := by
  intro U i
  rw [prod_const]
  rcases U.eq_empty_or_nonempty with l|n
  · rw [l,empty_part,e,norm_one,card_empty,pow_zero]
  apply le_trans (h.final_bound a k d f z i)
  rw [exp_nat_mul,mul_pow,mul_pow]
  gcongr
  exact le_self_pow₀ (by norm_num) (card_pos.mpr n).ne'


end Gibbs.Mask
