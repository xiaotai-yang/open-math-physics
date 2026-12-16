import Gibbs.Direction.Uniform
import Gibbs.Detector.Selection

/-! # Local averages of the vacuum failure amplitudes -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Smear
open Detector CkgGap Direct Register Purity Alignment Double Remote Rotation Sandwich Weight Nearest
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}

  {ρ : State (D.V Λ)} {ι μ : Type} [Fintype μ] [DecidableEq μ]


lemma sum_amp (ρ : State μ) (V : ι → Op μ) (T : Finset ι) :
    amp ρ (∑ i ∈ T, V i) ≤ ∑ i ∈ T, amp ρ (V i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [amp,matHsNorm,matHsNormSq_eq_sum]
  | @insert i T g ih =>
    rw [sum_insert g,sum_insert g]
    unfold amp at *
    rw [Matrix.add_mul]
    exact (Ordered.hs_add _ _).trans (add_le_add le_rfl ih)

def single (v : Vacuum D) (ρ : State (D.V Λ)) (y : Λ) :=
  amp ρ (miss v Λ {y.val})

def avg (v : Vacuum D) (ρ : State (D.V Λ)) (q : ℕ) (x : Site d) :=
  ∑ y : Λ, w q x y.val * single v ρ y

lemma avg_nn (v : Vacuum D) (ρ : State (D.V Λ)) (q : ℕ) (x : Site d) :
    0 ≤ avg v ρ q x :=
  sum_nonneg fun _ _ => mul_nonneg (w_pos _ _ _).le (nn _ _)

lemma compare (v : Vacuum D) (ρ : State (D.V Λ)) (q : ℕ) (x y : Site d) :
    avg v ρ q y ≤ width x y ^ q * avg v ρ q x := by
  rw [avg,avg,mul_sum]
  apply sum_le_sum
  intro z _
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (nn _ _)
  rw [←inv_mul_le_iff₀ (pow_pos (Weight.pos _ _) _)]
  exact w_mul _ _ _ _

end Gibbs.Smear
