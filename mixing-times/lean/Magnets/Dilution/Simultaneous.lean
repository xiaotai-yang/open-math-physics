import Magnets.Dilution.Easy

/-!
# A common high-probability event for the easy-axis models

Fix the dimensionless couplings and draw one bond configuration. Outside
an event of probability at most N^(-A), both Hamiltonians have the claimed
two-sided mixing bounds on this same configuration. The lower constant
can be chosen before A. The perturbation is allowed to vanish.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter
variable {K g p : ℝ} {l : Law}

theorem simultaneous (u : 2 ≤ d) (z : 0 < p) (t : p < pc (directions l d))
    (k : AxisOrder.cold d ≤ K) (g₀ : 0 ≤ g) (j : g ≤ AxisOrder.ratio d*K) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      chance p (keys (box d n) l) (fun F =>
        ¬∀ r : Anisotropy, between (sample d n l r K g F)
          (threshold l d n c) (threshold l d n C)) ≤ (volume d n)^(-A) := by
  have w := t.le.trans (pc_le_one _)
  have b : p ∈ Set.Icc (0:ℝ) 1 := ⟨z.le,w⟩
  obtain ⟨c,q,h⟩ := Rare.rare_lower u z w k g₀ j l
  refine ⟨c,q,?_⟩
  intro A a
  obtain ⟨C,v,m⟩ := easy_upper u z.le t (show 0 < A+1+1 by positivity) K g
  refine ⟨C,v,?_⟩
  have hd : 0 < d := by omega
  filter_upwards [h (A+1+1),(volume_tendsto hd).eventually_ge_atTop 2,
    (log_volume_tendsto hd).eventually_ge_atTop 1] with n x y f
  have one (r : Anisotropy) : axisBad d n l p r K g c C ≤ (volume d n)^(-(A+1)) := by
    refine le_trans (union_bound b ?_) ((add_le_add (x r) (m n f r)).trans (power_pair y _))
    intro F _ H
    exact or_iff_not_imp_left.mpr fun e v => H (between_of_bounds (not_not.mp e) v)
  refine le_trans (union_bound b ?_) ((add_le_add (one .xxz) (one .ising)).trans (power_pair y _))
  intro F _ H
  exact or_iff_not_imp_left.mpr fun e f => H (fun r => by
    cases r
    · exact not_not.mp e
    · exact f)

end Magnets
