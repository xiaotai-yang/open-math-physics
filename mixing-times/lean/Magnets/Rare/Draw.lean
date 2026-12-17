import Magnets.Rare.Pack
import Magnets.Rare.Exponent

/-! # A prescribed retained cube, at the correct scale -/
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

def cost (d : ℕ) (p : ℝ) := 1 + -log p * d

lemma cost_one (d : ℕ) (z : 0 < p) (w : p ≤ 1) : 1 ≤ cost d p :=
  le_add_of_nonneg_right (mul_nonneg (neg_nonneg.mpr (log_nonpos z.le w)) (by positivity))

lemma trial_draw (h : 0 < D) (z : 0 < p) (w : p ≤ 1)
    (e : 1 ≤ width D (cost d p) n) :
    exp (-depth n) ≤ p ^ ((width D (cost d p) n + 1)^D * d) := by
  let k := width D (cost d p) n
  have y := paid h (zero_lt_one.trans_le (cost_one _ z w)) e
  change cost d p * ((k:ℝ)+1)^D ≤ depth n at y
  change _ ≤ p ^ ((k+1)^D*d)
  rw [←le_log_iff_exp_le (by positivity),log_pow]
  push_cast
  unfold cost at y
  linarith only [y,show 0 ≤ ((k:ℝ)+1)^D by positivity]

lemma dim_pos (u : 2 ≤ d) (l : Law) : 0 < directions l d := by
  cases l <;> simp only [directions] <;> omega

def side (l : Law) (d : ℕ) (p : ℝ) := width (directions l d) (cost d p)

/-- The chance of missing every full cube is smaller than any inverse power. -/
theorem found (l : Law) (u : 2 ≤ d) (z : 0 < p) (w : p ≤ 1) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
    chance p (keys (box d n) l) (fun F =>
      ¬ ∃ a, cube a (side l d p n) ⊆ box d n ∧
       axial (cube a (side l d p n)) ⊆ retained (box d n) l F) ≤ (volume d n)^(-A) := by
  have h := dim_pos u l
  have y := cost_one d z w
  filter_upwards [failure d A,(width_grows h (zero_lt_one.trans_le y)).eventually_ge_atTop 1]
    with n f k
  exact le_trans (pack_misses u ⟨z.le,w⟩ l (room h y k) (trial_draw h z w k)
    (fun _ _ a x v r => r ⟨a,x,v⟩)) f

end Rare
end Magnets
