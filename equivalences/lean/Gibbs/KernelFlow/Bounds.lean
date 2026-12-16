import Gibbs.KernelFlow.Cross

/-! # Uniform trace costs for both inputs of the metric -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.KernelFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}

lemma pair_tr (t : ‖A‖ ≤ 1) (X : Op μ) : |pair X A| ≤ trNorm X := by
  rw [Skew.symm,pair]
  refine (Complex.abs_re_le_norm _).trans
    ((norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_)
  apply mul_le_of_le_one_left (trNorm_nonneg _)
  exact (l2_opNorm_conjTranspose _).le.trans t

local instance : CStarAlgebra (Op μ) where

lemma effect (v : 0 ≤ A) (l : A ≤ 1) (X : Op μ) : |pair X A| ≤ trNorm X :=
  pair_tr ((CStarAlgebra.norm_le_one_iff_of_nonneg _ v).mpr l) _

lemma deficit (p : D.PosDef) (q : S.PosDef) (l : S ≤ D) (F : Op μ) :
    |pair F (slack D S)| ≤ trNorm F :=
  effect (order p q.posSemidef.nonneg l).1 (order p q.posSemidef.nonneg l).2 F

lemma polar (p : D.PosDef) (q : S.PosDef) (A Z : Op μ) :
    2 * pair Z (K D S A) ≤ Information.metric D S A + Information.metric D S Z := by
  have v := Information.nonneg p q (A-Z)
  have e : K D S (A-Z) = K D S A - K D S Z := by
    rw [eq_sub_iff_add_eq,←Loewner.add p q,sub_add_cancel]
  have r := (adjoint p q A Z).symm.trans (Skew.symm _ _)
  rw [Information.metric,e,Skew.sub,Skew.symm _ (K D S A),Skew.symm _ (K D S Z),
    Skew.sub,Skew.sub,Skew.symm (K D S A) A,Skew.symm (K D S A) Z,
    Skew.symm (K D S Z) A,Skew.symm (K D S Z) Z,r] at v
  unfold Information.metric
  linarith

end Gibbs.KernelFlow
