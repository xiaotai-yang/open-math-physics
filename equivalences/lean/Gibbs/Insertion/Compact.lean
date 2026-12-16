import Gibbs.Insertion.Comparison

/-! # A finite starting bound for each finite system -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {z ζ : ℂ} {φ : Op μ →L[ℂ] ℂ} {H₀ D₀ : Energy μ}


lemma exp_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) : Continuous (fun z : ℂ => Rows.exponential (z • L)) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_exp_smul_const L z).continuousAt

lemma run_cont (H : Op μ) : Continuous (run H) := exp_cont _

lemma vertical_cont : Continuous vertical := by unfold vertical; fun_prop

lemma track_cont (φ : Op μ →L[ℂ] ℂ) (G : Energy μ) (H : Op μ) (x u : ℝ) :
    Continuous (track φ G H x u) := by
  have p := run_cont H
  have k := run_cont G.mat
  have q := vertical_cont
  unfold track
  fun_prop

lemma bound_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : ℝ → E →L[ℂ] ℂ} (h : Continuous T) (p : 0 ≤ u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc 0 u, ∀ A, ‖T t A‖ ≤ K * ‖A‖ := by
  obtain ⟨v,_,m⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr p) h.norm.continuousOn
  exact ⟨_,norm_nonneg (T v),fun t i A => ((T t).le_opNorm A).trans
    (mul_le_mul_of_nonneg_right (m i) (norm_nonneg A))⟩

lemma finite_guard {T : ℝ → Op (Bits Λ) →L[ℂ] ℂ}
    (h : Continuous T) (p : 0 ≤ u) (X : Region d) (R : ℕ) (j : 0 ≤ J) (e : 0 ≤ ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc 0 u, Guard (T t) X R J ε K t := by
  obtain ⟨K,c,k⟩ := bound_clm h p
  refine ⟨K,c,fun t i Y _ A _ => ?_⟩
  exact (k t i A).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right c (guard_large R j e _ _ i.1)) (norm_nonneg _))

end Gibbs.Insertion

