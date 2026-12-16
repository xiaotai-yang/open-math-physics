import Gibbs.Ensemble.Mean

/-! # Entropy bound for a finite ensemble of rectangular amplitudes -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Ensemble
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

variable {a₀ : ι → ℝ}
omit [DecidableEq ι] [DecidableEq μ] in
lemma faithful {P : ι → Op μ} (u : ∀ i, (P i).PosDef) (k : ∀ i, 0 ≤ a₀ i)
    (l : ∑ i, a₀ i = 1) : (average a₀ P).PosDef := by
  obtain ⟨j,h,e⟩ := exists_ne_zero_of_sum_ne_zero (l.trans_ne one_ne_zero)
  have v : 0 < (a₀ j:ℂ) := by exact_mod_cast lt_of_le_of_ne (k j) (Ne.symm e)
  exact Trial.enlarge ((u j).smul v)
    (single_le_sum (f:=fun i => (a₀ i:ℂ) • P i)
      (fun i _ => Envelope.scale (k i) (u i).posSemidef.nonneg) h)

omit [DecidableEq ι] in
theorem information (q : (Y*Yᴴ).PosDef) (e : Y*Yᴴ ≤ D) (h : Yᴴ*Y ≤ N)
    (Z : ι → Matrix μ κ ℂ) (u : ∀ i, ((Y+Z i)*(Y+Z i)ᴴ).PosDef)
    (k : ∀ i, 0 ≤ a₀ i) (l : ∑ i, a₀ i = 1) :
    (∑ i, a₀ i * negEntropy ((Y+Z i)*(Y+Z i)ᴴ)) -
      negEntropy (average a₀ fun i => (Y+Z i)*(Y+Z i)ᴴ) ≤
    3*allowance Y D Z + 12*∑ i, a₀ i * matHsNorm (act (root D N) (Z i))^2 := by
  rw [exact_difference l (fun i => (Y+Z i)*(Y+Z i)ᴴ) (common D Z)]
  refine (sub_le_self _ (Information.divergence_nonneg (faithful u k l)
    (Trial.enlarge q (e.trans (dominates D Z))))).trans ?_
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (individual q e h Z i (u i)) (k i)).trans_eq ?_
  simp only [mul_add,sum_add_distrib,←Finset.sum_mul,l,one_mul]
  rw [Finset.mul_sum]
  exact congrArg (_+·) (sum_congr rfl fun i _ => by ring)

end Gibbs.Ensemble
