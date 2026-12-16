import Gibbs.Readout.Comparison
import Gibbs.Hamiltonian.Locality

/-! # Bound the cost uniformly for a small starting set -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

lemma cutoff (C J : ℝ) (hC : 0 < C) (p : 0 ≤ J) (d R n : ℕ) (a : 0 < δ) :
    ∃ s : ℕ, ∀ Λ I : Region d, I.card ≤ n →
      cutoffCost J C (hood Λ I (s+R)) I s * 10 ≤ δ := by
  obtain ⟨K,hK,k⟩ := poly_exp d (show (0:ℝ) ≤ 2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num)
  let W : ℝ := 160*J*C*n^2*exp (R/2)
  have w : 0 ≤ W := by unfold W; positivity
  obtain ⟨s,h⟩ := exp_eventually_small (show 0 < (W+1)*K by positivity)
    (by norm_num : (0:ℝ) < 1/4) a
  refine ⟨s,fun Λ I u => ?_⟩
  have q : (I.card:ℝ) ≤ n := Nat.cast_le.mpr u
  have v := (vol_hood Λ I (s+R)).trans (mul_le_mul_of_nonneg_right q (vol_pos _ _).le)
  have e : exp (-(1/2)*(s:ℝ)) = exp ((R:ℝ)/2) * exp (-(1/2)*((s+R:ℕ):ℝ)) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [cutoffCost,e]
  apply le_trans _ (h (s+R) (by omega))
  rw [mul_assoc (W+1)]
  have k' : vol d (s+R) * exp (-(1/2)*((s+R:ℕ):ℝ)) ≤
      K * exp (-(1/4)*((s+R:ℕ):ℝ)) := by
    simpa only [show (1/2:ℝ)/2 = 1/4 by norm_num] using k ((s+R:ℕ):ℝ) (by positivity)
  apply le_trans _ (mul_le_mul (le_add_of_nonneg_right zero_le_one) k'
    (mul_nonneg (vol_pos _ _).le (exp_nonneg _)) (by positivity : 0 ≤ W+1))
  apply le_trans (b := 2*(J*((n:ℝ)*vol d (s+R)))*(C*n*
    (exp (R/2)*exp (-(1/2)*((s+R:ℕ):ℝ))))*8*10) (by
      have := vol_pos d (s+R)
      gcongr)
  apply le_of_eq
  unfold W
  ring

end Gibbs.Readout

