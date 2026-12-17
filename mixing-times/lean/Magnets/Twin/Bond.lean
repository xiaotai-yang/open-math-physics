import Magnets.Twin.Copies

/-! # Uniform imaginary-time bound for one crossing bond -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

variable {d R : ℕ} {Λ I L W : Region d} {H : Energy (Bits Λ)} {M N : Op (Bits Λ)}

open Gibbs.Copy
variable {V : Interaction d} {J : ℝ}

open Gibbs.Exchange
variable {E : Finset (Edge d)} {e : Edge d} {w : Coupling d} {h : ℝ}

lemma small_prod (a : SmallSlide D s A) (b : SmallSlide D s B) :
    ‖D.slide s (A*B)‖ ≤ 4 := by
  rw [slide_prod]
  exact (norm_mul_le _ _).trans ((mul_le_mul a b (norm_nonneg _)
    zero_le_two).trans_eq (by norm_num))

lemma translate_diff (D : Energy μ) (A B Y Z : Op μ) (s : ℝ)
    (u : ‖D.slide s A‖ ≤ 4) (v : ‖D.slide s B‖ ≤ 4)
    (p : ‖D.slide s Y‖ ≤ 4) (q : ‖D.slide s Z‖ ≤ 4) :
    ‖D.slide s ((A+B)-(Y+Z))‖ ≤ 16 := by
  have f : D.slide s ((A+B)-(Y+Z)) =
      D.slide s A + D.slide s B - (D.slide s Y + D.slide s Z) := by
    simp only [Energy.slide,Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul]
  rw [f]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
  linarith

lemma two_site (i k : Λ) (a : Axis) (W : Region d)
    (u : SmallSlide H s (onsite Λ (i,a))) (v : SmallSlide H s (onsite Λ (k,a))) :
    ‖strain H W s (onsite Λ (i,a) * onsite Λ (k,a))‖ ≤ 16 := by
  let P := onsite Λ (i,a)
  let Q := onsite Λ (k,a)
  change ‖(H.pair H).slide s (tandem (P*Q) - Patch.flip Λ W (tandem (P*Q)))‖ ≤ 16
  simp only [tandem,map_mul,map_add]
  have f := site_flip _ _ W u
  have g := site_flip _ _ W v
  exact translate_diff _ _ _ _ _ _ (small_prod (left_small _ u) (left_small _ v))
    (small_prod (right_small _ u) (right_small _ v))
    (small_prod f.1 g.1) (small_prod f.2 g.2)

lemma pair_strain (b : ends e ⊆ Λ) (j : ∀ a, |w e a| ≤ J)
    (u : ∀ i, SmallSlide H s (onsite Λ i)) (W : Region d) :
    ‖strain H W s (localOp b (pairTerm w e))‖ ≤ 48 * J := by
  rw [pairTerm,map_sum,map_sum]
  apply (norm_sum_le _ _).trans
  have k (a : Axis) :
      ‖strain H W s (localOp b ((w e a:ℂ) • two e a))‖ ≤ J*16 := by
    rw [map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,two,
      map_mul,local_site,local_site]
    exact (mul_le_mul_of_nonneg_left (two_site _ _ _ W (u _) (u _)) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (j a) (by norm_num))
  refine (sum_le_sum fun a _ => k a).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Magnets.Twin
