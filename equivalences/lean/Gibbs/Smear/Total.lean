import Gibbs.Smear.Schur

/-! # Summable costs on any finite shape -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Smear
open Detector CkgGap Direct Register Purity Alignment Double Remote Rotation Sandwich Weight Nearest
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}

  {ρ : State (D.V Λ)} {ι μ : Type} [Fintype μ] [DecidableEq μ]


def totalCost (v : Vacuum D) (ρ : State (D.V Λ)) :=
  ∑ y : Λ, wt ρ (miss v Λ {y.val})

lemma local_nn (v : Vacuum D) (ρ : State (D.V Λ)) (q : ℕ) (x : Site d) :
    0 ≤ localCost v ρ q x :=
  sum_nonneg fun _ _ => mul_nonneg (w_pos _ _ _).le (wt_nonneg _ (miss_proj _ _ _))

lemma sum_cost (v : Vacuum D) (ρ : State (D.V Λ)) (l : step d ≤ q) :
    ∑ x : Λ, localCost v ρ q x.val ≤ Weight.budget d * totalCost v ρ := by
  unfold totalCost localCost
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (column Λ j.val l) (wt_nonneg _ (miss_proj _ _ _))

lemma sum_avg (v : Vacuum D) (ρ : State (D.V Λ)) (l : step d ≤ q) :
    ∑ x : Λ, avg v ρ q x.val ^ 2 ≤ Weight.budget d ^ 2 * totalCost v ρ := by
  refine (sum_le_sum fun i _ => local_cost v ρ l i.val).trans ?_
  rw [←mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_cost _ _ l) (budget_pos _).le

theorem family (v : Vacuum D) (ρ : State (D.V Λ)) (l : step d ≤ q)
    (Z : Λ → Op (D.V Λ)) (h : ∀ i : Λ, Tiny D i.val q a (Z i))
    (g : ∀ i, Z i * (v.state Λ).mat = 0) :
    ∑ i, amp ρ (Z i)^2 ≤ (factor q*a*Weight.budget d)^2 * totalCost v ρ := by
  refine (sum_le_sum fun i _ => pow_le_pow_left₀ (nn _ _) (first_bound (h i) (g i) ρ) 2).trans ?_
  simp only [mul_pow,←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_avg v ρ l)
    (sq_nonneg a)) (sq_nonneg _)

end Gibbs.Smear
