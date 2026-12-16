import Gibbs.Marginals.Local

/-! # One accuracy choice for both directions, independent of all register sizes -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Marginals
open Pieces Remote
variable {d : ℕ} {Λ I U V F X Y Z J R : Region d} {i : I ⊆ Λ} {u : U ⊆ Λ} {w : F ⊆ Λ}
  {ρ σ τ η : State (Bits Λ)} {ε δ c : ℝ}
lemma budget_small {k : ℝ} (h : 0 ≤ k) (v : 0 < ε) (u : δ ≤ ε^2) (e : c ≤ 38*ε) :
    budget k δ c ≤ 2+(44*k+48*k^4)*ε := by
  have s := Real.sqrt_le_iff.mpr ⟨v.le,u⟩
  unfold budget Feedback.risk Feedback.price
  linarith [mul_le_mul_of_nonneg_left s (show 0 ≤ 4*k+8*k^4 by positivity),
    mul_le_mul_of_nonneg_left (add_le_add e (mul_le_mul_of_nonneg_left s
      (show (0:ℝ) ≤ 2 by norm_num))) (show 0 ≤ k+k^4 by positivity)]

lemma accuracy (z : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < k ∧ 0 < ε ∧ ε ≤ 1/2 ∧
      ∀ u v x y : ℝ, u ≤ ε^2 → v ≤ ε^2 → x ≤ 38*ε → y ≤ 38*ε →
        Pieces.error k u v x y ≤ (k:ℝ)*δ^2 := by
  obtain ⟨k,h⟩ := exists_nat_gt (9/δ^2)
  have j := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp h
  have t : 0 < (k:ℝ) := lt_trans (by positivity) h
  let a : ℝ := 176*k + 192*(k:ℝ)^4
  have p : 0 < a := by unfold a; positivity
  let ε := min (1/2:ℝ) (1/a)
  have e : 0 < ε := by unfold ε; positivity
  refine ⟨k,ε,by exact_mod_cast t,e,min_le_left _ _,?_⟩
  intro u v x y r s g q
  have b : a*ε ≤ 1 := (le_div_iff₀' p).mp (min_le_right _ _)
  unfold Pieces.error
  unfold a at b
  linarith [budget_small t.le e r g,budget_small t.le e s q]


end Gibbs.Marginals
