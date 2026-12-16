import Gibbs.Smear.Paired

/-! # Schur bounds for a polynomial tail -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Smear
open Detector CkgGap Direct Register Purity Alignment Double Remote Rotation Sandwich Weight Nearest
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}

  {ρ : State (D.V Λ)} {ι μ : Type} [Fintype μ] [DecidableEq μ]


lemma average_sq (f g : ι → ℝ) (S : Finset ι) (h : ∀ i, 0 ≤ f i) :
    (∑ i ∈ S, f i*g i)^2 ≤ (∑ i ∈ S, f i) * (∑ i ∈ S, f i*g i^2) := by
  have e := sum_mul_sq_le_sq_mul_sq S (fun i => √(f i)) (fun i => √(f i)*g i)
  simpa only [←mul_assoc,←sq,mul_pow,sq_sqrt (h _)] using e

lemma row (Λ : Region d) (x : Site d) (l : step d ≤ q) :
    ∑ y : Λ, w q x y.val ≤ Weight.budget d :=
  (sum_le_sum fun _ _ => w_le l _ _).trans (Weight.row Λ x)

lemma column (Λ : Region d) (x : Site d) (l : step d ≤ q) :
    ∑ y : Λ, w q y.val x ≤ Weight.budget d :=
  (sum_le_sum fun _ _ => w_le l _ _).trans (Weight.column Λ x)

def localCost (v : Vacuum D) (ρ : State (D.V Λ)) (q : ℕ) (x : Site d) :=
  ∑ y : Λ, w q x y.val * wt ρ (miss v Λ {y.val})

lemma local_cost (v : Vacuum D) (ρ : State (D.V Λ)) (l : step d ≤ q) (x : Site d) :
    avg v ρ q x ^ 2 ≤ Weight.budget d * localCost v ρ q x := by
  apply (average_sq (fun y : Λ => w q x y.val) (single v ρ) univ
    (fun y => (w_pos _ _ _).le)).trans
  unfold single localCost
  simp only [amp_pass ρ (miss_proj _ _ _)]
  exact mul_le_mul_of_nonneg_right (row Λ x l)
    (sum_nonneg fun _ _ => mul_nonneg (w_pos _ _ _).le (wt_nonneg _ (miss_proj _ _ _)))

end Gibbs.Smear
