import JointAreaLaws.Reflected
import JointAreaLaws.Truncation

/-! Equations (104), (105), (107), and (108) use s = t / β. -/
noncomputable section
namespace JointAreaLaws

open Gibbs CkgGap Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker

def timeScale (b s : ℝ) := √(1+b) + b * |s| / √(1+b)

theorem timeScale_nonneg {b : ℝ} (hb : 0 ≤ b) (s : ℝ) : 0 ≤ timeScale b s := by
  unfold timeScale
  positivity

theorem thermal_time {b s c : ℝ} (hb : 0 ≤ b) (ht : |s| ≤ c) :
    timeScale b s ≤ (1+c) * √(1+b) := by
  have hc := (abs_nonneg s).trans ht
  rw [timeScale, add_mul, one_mul]
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity), mul_assoc, mul_self_sqrt (by positivity)]
  nlinarith

/-- Exponential version of (107), including P = 0. -/
def DynamicalSumLaw : Prop :=
  ∀ d R k : ℕ, 1 ≤ R → ∃ K : ℝ, 0 < K ∧
    ∀ b : ℝ, 0 < b → ∀ (Λ : Box 1 d) (H : Λ.Local R b) (A : Λ.Region)
      (P : Op Λ.Config), Λ.Probe k P → ∀ s : ℝ,
      schmidtSum (Λ.across A (H.probeWord s P)) ≤ exp (K * Λ.boundary A * timeScale b s)

def DynamicalSchmidtLaw : Prop :=
  ∀ d R k : ℕ, 1 ≤ R → ∃ K : ℝ, 0 < K ∧
    ∀ b : ℝ, 0 < b → ∀ (Λ : Box 1 d) (H : Λ.Local R b) (A : Λ.Region)
      (P : Op Λ.Config), Λ.Probe k P → ∀ s : ℝ,
      let X := Λ.across A (H.probeWord s P)
      log (schmidtSum X) ≤ K * Λ.boundary A * timeScale b s ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      log (approxRank X ε) ≤ K * (Λ.boundary A * timeScale b s + log (1/ε))

theorem DynamicalSumLaw.rank (h : DynamicalSumLaw) : DynamicalSchmidtLaw := by
  intro d R k hR
  obtain ⟨K,hk,bound⟩ := h d R k hR
  refine ⟨2*(K+1),by positivity,?_⟩
  intro b hb Λ H A P hp s
  let X := Λ.across A (H.probeWord s P)
  let y := timeScale b s
  have hy : 0 ≤ y := timeScale_nonneg hb.le s
  have hA : 0 ≤ (Λ.boundary A : ℝ) := by positivity
  have hB : 0 ≤ K * Λ.boundary A * y := by positivity
  have hsum := bound b hb Λ H A P hp s
  constructor
  · have e : log (schmidtSum X) ≤ K * Λ.boundary A * y := by
      rcases (trNorm_nonneg (flatten X)).eq_or_lt with he|he
      · rw [schmidtSum, ← he, log_zero]; exact hB
      · exact (log_le_iff_le_exp he).mpr hsum
    exact e.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hA) hy)
  · intro ε hε h1
    have hl := log_nonneg ((one_le_div hε).mpr h1.le)
    apply (log_approxRank_le X hB hsum hε h1.le).trans
    change _ ≤ 2*(K+1) * ((Λ.boundary A : ℝ) * y + log (1/ε))
    linarith [mul_nonneg hA hy, mul_nonneg hk.le hl]

section Products
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Local factors can be multiplied before taking the projective infimum. -/
theorem schmidt_product {α γ : Type} [Fintype α] [Fintype γ]
    (L : α → Op ι) (R : α → Op κ) (M : γ → Op ι) (N : γ → Op κ) :
    schmidtSum ((∑ i, L i ⊗ₖ R i) * (∑ j, M j ⊗ₖ N j)) ≤
    (∑ i, schattenNorm 4 (L i) * schattenNorm 4 (R i)) *
    (∑ j, schattenNorm 4 (M j) * schattenNorm 4 (N j)) := by
  let A := fun t : α × γ => L t.1 * M t.2
  let B := fun t : α × γ => R t.1 * N t.2
  have h : (∑ i, L i ⊗ₖ R i) * (∑ j, M j ⊗ₖ N j) = ∑ t, A t ⊗ₖ B t := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, Fintype.sum_prod_type, A, B, mul_kronecker_mul]
    rw [Finset.sum_comm]
  apply (schmidt_le_cost _ (show (∑ t, schattenNorm 2 (A t) * schattenNorm 2 (B t)) ∈
    costs 2 _ from ⟨α × γ,inferInstance,A,B,h,rfl⟩)).trans
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul
    (schattenNorm_mul_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _)
    (schattenNorm_mul_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _)
    (schattenNorm_nonneg _ _) (mul_nonneg (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _))

end Products
end JointAreaLaws
