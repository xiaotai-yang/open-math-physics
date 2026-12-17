import Magnets.Rare.Draw
import Magnets.AxisOrder.Area

/-! # Applying the exponential area obstruction to both laws -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter Percolation
variable {n : ℕ} {K g β p A m C c : ℝ} {l : Law} {r : Anisotropy}

namespace Rare
variable {i j k M D L : ℕ} {a : Site d} {b v α : ℝ}

lemma threshold_eq (u : 2 ≤ d) (l : Law) (n : ℕ) (c : ℝ) :
    threshold l d n c = exp (c * log (volume d n) ^ (((d-1:ℕ):ℝ)/(directions l d))) := by
  cases l with
  | iid => rfl
  | column =>
    have w : ((d-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show d-1 ≠ 0 by omega)
    rw [threshold,directions,div_self w,rpow_one,rpow_def_of_pos (volume_pos _ _),mul_comm]

lemma threshold_le (u : 2 ≤ d) (p₁ : 0 < p) (p₂ : p ≤ 1) (q : 0 < c)
    (l : Law) (n : ℕ) :
    threshold l d n (c * gain d (directions l d) (cost d p)) ≤
    exp (c * Contour.area d (side l d p n)) := by
  rw [threshold_eq u,mul_assoc]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (gained u (dim_pos u l)
    (zero_lt_one.trans_le (cost_one _ p₁ p₂)) n) q.le)

theorem rare_lower (u : 2 ≤ d) (z : 0 < p) (w : p ≤ 1)
    (k : AxisOrder.cold d ≤ K) (g₀ : 0 ≤ g) (j : g ≤ AxisOrder.ratio d*K)
    (l : Law) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r : Anisotropy,
      chance p (keys (box d n) l) (fun F =>
        ¬Lower (sample d n l r K g F) (threshold l d n c)) ≤ (volume d n)^(-A) := by
  obtain ⟨c,q,m⟩ := AxisOrder.cube_slow u k g₀ j
  have b := zero_lt_one.trans_le (cost_one d z w)
  have e : Tendsto (side l d p) atTop atTop := width_grows (dim_pos u l) b
  refine ⟨_,mul_pos q (gain_pos u (directions l d) b),?_⟩
  intro A
  filter_upwards [found l u z w A,e.eventually m] with n h t
  intro r
  apply le_trans (chance_mono ⟨z.le,w⟩ ?_) h
  rintro F _ v ⟨a,o,i⟩
  exact v ((t _ (retained_subset _ _ _) r o i).mono (threshold_le u z w q l n))

end Rare
end Magnets
