import Gibbs.LevelExclusion.Alternative
import Gibbs.Expense.Homogeneity

/-! # A homogeneous quadratic bound with no normalized-state side condition -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LevelExclusion
open CkgGap Double Rotation Detector Threshold Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B Y Z P : Op μ} {ρ σ τ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L η : ℝ} {x y z : Site d} {U V : Op H.Space}
variable {W : Op H.Space} {i : I ⊆ H.sites}

def Excludes (H : Sample d) (S : Region d) (U V : Op H.Space) (a M : ℝ) :=
  ∀ W : Op H.Space,
  (a/4)^2 * matHsNorm W^2 ≤ matHsNorm (center a U * W)^2 + matHsNorm (center a V * W)^2 +
    M * Rows.patch H.energy S W

lemma patch_smul (H : Sample d) (S : Region d) (W : Op H.Space) (a : ℝ) :
    Rows.patch H.energy S ((a:ℂ) • W) = a^2 * Rows.patch H.energy S W := by
  rw [Rows.patch,Rows.patch,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact Expense.energy_smul _ _ _ _
  rw [mul_zero]

lemma UnitBound.all (l : UnitBound H S U V a M) (p : 0 < M) :
    Excludes H S U V a M := by
  intro W
  rcases (matHsNorm_nonneg W).eq_or_lt with k|k
  · rw [←k,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg p.le (Rows.patch_nonneg _ _ _))
  let b := (matHsNorm W)⁻¹
  have o : 0 < b := inv_pos.mpr k
  have e : b * matHsNorm W = 1 := inv_mul_cancel₀ k.ne'
  have q : trace (((b:ℂ) • W)ᴴ * ((b:ℂ) • W)) = 1 := by
    rw [Direct.inner_exact,Ordered.hs_smul,Complex.norm_of_nonneg o.le,e,one_pow,Complex.ofReal_one]
  have j := l _ q
  rw [Matrix.mul_smul,Matrix.mul_smul,Ordered.hs_smul,Ordered.hs_smul,Complex.norm_of_nonneg o.le,
    patch_smul] at j
  apply le_of_mul_le_mul_left _ (pow_pos o 2)
  calc
    _ = (a/4)^2 * (b * matHsNorm W)^2 := by ring
    _ = (a/4)^2 := by rw [e,one_pow,mul_one]
    _ ≤ _ := j.trans_eq (by ring)

end Gibbs.LevelExclusion
