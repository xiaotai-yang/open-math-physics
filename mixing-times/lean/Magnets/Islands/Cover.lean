import Magnets.Islands.Site
import Gibbs.Small.Mixing

/-! # From component gaps to full trace-distance mixing, including entangled inputs -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Islands
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}

open Gibbs.CKG
variable [DecidableEq μ] [DecidableEq ι] {D : Energy μ} {K : Energy ι}
  {P A : Op μ} {B C : Op ι} {f : Op μ →⋆ₐ[ℂ] Op ι}

variable {d : ℕ} {Λ I U : Region d} {H : Energy (Bits Λ)}
  {G : Energy (Bits I)} {J : Energy (Bits U)}
  {i : I ⊆ Λ} {j : U ⊆ Λ}

variable {S : Sample d} {r : I ⊆ S.sites} {γ C₀ m : ℝ}


def Covered (S : Sample d) (q m γ : ℝ) : Prop :=
  ∀ z ∈ S.sites, ∃ (I : Region d) (i : I ⊆ S.sites),
    z ∈ I ∧ Separate S i ∧ (I.card:ℝ) ≤ m ∧ ‖(S.piece i).mat‖ ≤ q * I.card ∧
    GapAt (dynamics (S.piece i)) (S.piece i).gibbs γ

lemma Covered.decay (h : Covered S C₀ m γ) (k : 0 ≤ C₀) (p : 0 ≤ t) (A : Op S.Space)
    (ρ : State S.Space) :
    ‖ρ.mean (flow S.sampler t A)-S.target.mean A‖ ≤
      64 * S.size * exp (growth C₀*m-γ*t) * ‖A‖ := by
  have y (z) (b : z ∈ S.sites) :
      ‖osc S.sites z (flow S.sampler t A)‖ ≤ 32 * exp (growth C₀*m-γ*t) * ‖A‖ := by
    obtain ⟨I,i,a,j,r,e,g⟩ := h z b
    apply (osc_site j g p e a A).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left r
        (growth_pos k).le) le_rfl)) (by norm_num)) (norm_nonneg _)
  rw [← flow_stationary _ S.stationary t A]
  refine (oscillation_bound _ _ _).trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum y) zero_le_two).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Sample.size]
  ring

def budget (q m N : ℝ) := growth q * m + log (128*(N+1))

theorem Covered.upper (h : Covered S C₀ m γ) (k : 0 ≤ C₀) (u : 0 ≤ m)
    (a : 0 < γ) : Upper S (budget C₀ m S.size / γ) := by
  have b : 1 ≤ 128*((S.size:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) S.size]
  have p : 0 ≤ budget C₀ m S.size / γ := div_nonneg
    (add_nonneg (mul_nonneg (growth_pos k).le u) (log_nonneg b)) a.le
  refine At.upper ⟨p, fun ρ A => (h.decay k p A ρ).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_div_cancel₀ _ a.ne',budget,sub_add_cancel_left,exp_neg,exp_log (by positivity),
    ← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

end Magnets.Islands
