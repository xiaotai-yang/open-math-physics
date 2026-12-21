import ThermalSeparability.Analysis.Optimization
import ThermalSeparability.Quantum.TimeTriangle

/-!
# A state-independent comparison at time zero

Equation (9) of the draft. We integrate the squared triangle inequality
before optimizing the width. This also treats zero information, with no
faithfulness assumption on a product comparison state beyond what follows
from the given input.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Analysis
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem square_three (x a b c : ℝ) (hx : 0 ≤ x) (he : x ≤ 2*a + 2*b + 2*c) :
    x^2 ≤ 12 * (a^2 + b^2 + c^2) := by
  have h := pow_le_pow_left₀ hx he 2
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]

abbrev turnCost (ρ : State (A × B)) := cost (test ρ (separate ρ))
abbrev edgeCost (ρ : State ((A × B) × G)) := cost (test ρ (recovered ρ))

theorem turn_bound {ρ : State (A × B)} (hp : ρ.Faithful)
    {u h : ℝ} (hu : |u| ≤ h) (hh : h ≤ 1) :
    turn ρ u ^ 2 ≤ loss * h^2 * turnCost ρ u := by
  rw [turn, edge_split, (separate_path hp).axis_deficit hp]
  exact (mutual_profile hp).left_small hu hh

variable {ρ : State ((A × B) × G)}

theorem kms_left (hp : ρ.Faithful) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    h * kms ρ ^ 2 ≤ (12 * loss) *
      (conditional ρ + h^2*mutualInfo (ungroup ρ)) := by
  let Z := conditional ρ
  let H := mutualInfo (ungroup ρ)
  let J := mutualInfo (left ρ)
  have hu := faithful_ungroup hp
  have hl := faithful_left hp
  have a := conditional_profile hp
  have g := mutual_profile hu
  have j := mutual_profile hl
  have hi := (a.budget.add ((g.budget.add j.budget).scale (sq_nonneg h))).scale
    (show 0 ≤ 12*loss by have := loss_pos; positivity)
  have e := hi.bound (y := kms ρ ^ 2) hh (by
    intro t ht
    have hr := (time_left hp t).trans (add_le_add_left
      (add_le_add_left (rotated_bound hp t) _) _)
    refine (square_three _ _ _ _ (trNorm_nonneg _) hr).trans ?_
    rw [edge_error hp]
    have h₁ := a.right_small (ht.trans hh')
    have h₂ := turn_bound hu ht hh'
    have h₃ := turn_bound hl ht hh'
    unfold edgeCost turnCost at *
    linarith)
  have ht := mul_le_mul_of_nonneg_left
    (show mutualInfo (left ρ) ≤ mutualInfo (ungroup ρ) by
      rw [(mi_chain ρ).1]; exact le_add_of_nonneg_right a.total_nonneg)
    (show 0 ≤ 12 * loss * h^2 by have := loss_pos; positivity)
  have hn := mul_nonneg loss_pos.le a.total_nonneg
  linarith

theorem kms_right (hp : ρ.Faithful) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    h * kms ρ ^ 2 ≤ (12 * loss) * (conditional ρ + h^2*mutualInfo ρ) := by
  have a := conditional_profile hp
  have g := mutual_profile hp
  have hi := (a.budget.add (g.budget.scale (sq_nonneg h))).scale
    (show 0 ≤ 12*loss by have := loss_pos; positivity)
  have e := hi.bound (y := kms ρ ^ 2) hh (by
    intro t ht
    have hr := (time_right hp t).trans (add_le_add_left (rotated_bound hp t) _)
    refine (square_three _ _ _ 0 (trNorm_nonneg _) (by simpa using hr)).trans ?_
    rw [edge_error hp]
    have h₁ := a.right_small (ht.trans hh')
    have h₂ := turn_bound hp ht hh'
    unfold turnCost at *
    linarith)
  nlinarith [mul_nonneg hh.le (sq_nonneg (kms ρ))]

def zeroConstant : ℝ := √(2 * (12 * loss))

theorem zeroConstant_pos : 0 < zeroConstant := by
  have := loss_pos
  unfold zeroConstant
  positivity

theorem kms_time_zero (hp : ρ.Faithful) :
    kms ρ ≤ zeroConstant * (conditional ρ * smallerInfo ρ) ^ (1/4 : ℝ) := by
  apply fourth_root (conditional_nonneg hp) (conditional_le_smaller hp)
    (show 0 < 12 * loss by have := loss_pos; positivity)
  intro h hh hh'
  unfold smallerInfo
  rcases le_total (mutualInfo (ungroup ρ)) (mutualInfo ρ) with hle|hle
  · rw [min_eq_left hle]
    exact kms_left hp hh hh'
  · rw [min_eq_right hle]
    exact kms_right hp hh hh'

/-- Equation (9) for all faithful finite-dimensional tripartite states. -/
theorem time_zero : TimeZeroLaw := by
  refine ⟨zeroConstant,zeroConstant_pos,?_⟩
  intro A B G _ _ _ _ _ _ ρ hp
  exact kms_time_zero hp

end ThermalSeparability
