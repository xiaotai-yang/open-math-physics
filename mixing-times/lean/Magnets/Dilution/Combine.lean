import Magnets.Dilution.Upper
import Magnets.Dilution.Square

/-! # Combining two one-sided probability bounds -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter Percolation
variable {n : ℕ} {K g β p A m C c : ℝ} {l : Law} {r : Anisotropy}

def EasyLower (l : Law) (d : ℕ) (p : ℝ) (r : Anisotropy) (K g : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun n =>
    chance p (keys (box d n) l)
      (fun F => ¬Lower (sample d n l r K g F) (threshold l d n c))) atTop (nhds 0)

theorem EasyLower.regime (u : 2 ≤ d) (h : 0 ≤ p) (t : p < pc (directions l d))
    (s : EasyLower l d p r K g) : EasyRegime l d p r K g := by
  have b : p ∈ Set.Icc (0:ℝ) 1 := ⟨h,t.le.trans (pc_le_one _)⟩
  obtain ⟨c,f,y⟩ := s
  obtain ⟨C,v,w⟩ := easy_upper u h t zero_lt_one K g
  have q := y.add (volume_vanish (by omega : 0 < d) zero_lt_one)
  rw [add_zero] at q
  refine ⟨c,C,f,v,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
    (Eventually.of_forall fun _ => chance_nn b _ _) ?_⟩
  filter_upwards [(log_volume_tendsto (by omega : 0 < d)).eventually_ge_atTop 1] with n j
  refine le_trans (union_bound b ?_) (add_le_add le_rfl (w n j r))
  intro F _ e
  exact or_iff_not_imp_left.mpr fun a l => e (between_of_bounds (not_not.mp a) l)

def SquareLower (p β : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    joint p (axial (box 2 n))
      (fun F j => ¬Lower (squareSample n β F j) (stretch n c)) ≤
      (volume 2 n)^(-A)

lemma power_pair {N : ℝ} (s : 2 ≤ N) (A : ℝ) :
    N^(-(A+1)) + N^(-(A+1)) ≤ N^(-A) := by
  have u : 0 < N := by linarith
  rw [neg_add,←sub_eq_add_neg,rpow_sub_one u.ne',←add_div,div_le_iff₀ u]
  linarith only [mul_le_mul_of_nonneg_left s (rpow_nonneg u.le (-A))]

theorem SquareLower.regime (h : 0 ≤ p) (t : p < pc 2)
    (s : SquareLower p β) : SquareRegime p β := by
  have b : p ∈ Set.Icc (0:ℝ) 1 := ⟨h,t.le.trans (pc_le_one _)⟩
  intro A a
  have a' : 0 < A+1 := by positivity
  obtain ⟨c,f,y⟩ := s _ a'
  obtain ⟨C,v,w⟩ := square_upper h t a' β
  refine ⟨c,C,f,v,?_⟩
  filter_upwards [y,(volume_tendsto (by decide : 0 < 2)).eventually_ge_atTop 2,
    (log_volume_tendsto (by decide : 0 < 2)).eventually_ge_atTop 1] with n k j l
  refine le_trans (joint_union b ?_) ((add_le_add k (w n l)).trans (power_pair j A))
  intro F _ z e
  exact or_iff_not_imp_left.mpr fun a p => e (between_of_bounds (not_not.mp a) p)

end Magnets
