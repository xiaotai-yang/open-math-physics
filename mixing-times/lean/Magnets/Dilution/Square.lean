import Magnets.Dilution.Scale

/-! # Uniformity in bounded random Heisenberg exchange -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter Percolation
variable {n : ℕ} {K g β p A m C c : ℝ} {l : Law} {r : Anisotropy}

lemma isotropic_weights (β : ℝ) (E : Finset (Edge d)) {j : Edge d → ℝ}
    (r : ∀ e, |j e| ≤ 1) : LocalWeights E (isotropic β j) 0 (|β|/4) := by
  constructor
  · intro e _ i
    rw [isotropic,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (r e) (abs_nonneg β)).trans (mul_one _).le) (by norm_num)
  rw [abs_zero];positivity

/-- Uniform over every choice of retained exchange values in [-1,1]. -/
theorem square_uniform (b : p ∈ Set.Icc (0:ℝ) 1) (t : Witness 2 p)
    (a : 0 < A) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ log (volume 2 n) →
      chance p (axial (box 2 n)) (fun F => ∃ j, (∀ e, |j e| ≤ 1) ∧
        ¬Upper (squareSample n β F j) (stretch n C)) ≤ (volume 2 n)^(-A) := by
  obtain ⟨m,v,w⟩ := t.logarithmic b a
  obtain ⟨C,c,g⟩ := sparse_upper (le_refl 2) (by positivity : 0 ≤ |β|/4) v.le
  refine ⟨C,c,fun n l => le_trans (chance_mono b ?_) (w (Subset.refl _) (box_volume 2 n).le l)⟩
  rintro F f ⟨j,r,e⟩ s
  apply e
  rw [←box_volume] at l s
  rw [stretch,←box_volume,←two_surface]
  exact g _ f (isotropic_weights β F r) l s

theorem square_upper (h : 0 ≤ p) (t : p < pc 2) (a : 0 < A) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ log (volume 2 n) →
      joint p (axial (box 2 n))
        (fun F j => ¬Upper (squareSample n β F j) (stretch n C)) ≤
        (volume 2 n)^(-A) := by
  have b : p ∈ Set.Icc (0:ℝ) 1 := ⟨h,t.le.trans (pc_le_one _)⟩
  obtain ⟨C,c,k⟩ := square_uniform b (finite_criterion h t) a β
  refine ⟨C,c,fun n l => ?_⟩
  have j := k n l
  rw [←joint_discrete] at j
  exact le_trans (joint_mono b (fun _ _ j r e => ⟨j,r,e⟩)) j

end Magnets
