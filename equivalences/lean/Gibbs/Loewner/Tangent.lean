import Gibbs.Loewner.Positive

/-! # The two tangents of the matrix logarithm -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


lemma sub (p : X.PosDef) (q : Z.PosDef) (A B : Matrix μ κ ℂ) :
    K X Z (A-B) = K X Z A - K X Z B := by
  rw [K,K,K,←intervalIntegral.integral_sub (finite p q A) (finite p q B)]
  simp only [integrand,Matrix.mul_sub,Matrix.sub_mul]

lemma tangent_point (p : X.PosDef) (q : Y.PosDef) (h : t ∈ Set.Icc (0:ℝ) 1) :
    integrand X X (X-Y) t ≤ integrand X Y (X-Y) t := by
  have e := variation q p (1:Op μ) h
  rw [integrand,mul_one,one_mul,one_mul,mul_one,←neg_sub X Y,Matrix.mul_neg,
    Matrix.neg_mul,smul_neg,←neg_sub (resolvent Y t) (resolvent X t)] at e
  have e := neg_inj.mp e
  rw [Matrix.le_iff,integrand,integrand,←Matrix.mul_sub,←e,Matrix.mul_smul]
  have k := (floor_pos q h).posSemidef.mul_mul_conjTranspose_same (resolvent X t * (X-Y))
  rw [conjTranspose_mul,(floor_pos p h).isHermitian.eq,(p.isHermitian.sub q.isHermitian).eq] at k
  simp only [Matrix.mul_assoc] at k ⊢
  exact CkgGap.posSemidef_smul_nonneg k h.1

theorem lower (p : X.PosDef) (q : Y.PosDef) :
    K X X (X-Y) ≤ lg X - lg Y := by
  rw [←difference p q]
  exact interval_order (finite p p _) (finite p q _) fun _ => tangent_point p q

theorem upper (p : X.PosDef) (q : Y.PosDef) :
    lg X-lg Y ≤ K Y Y (X-Y) := by
  have e := neg_le_neg (lower q p)
  rw [neg_sub,sub q q,neg_sub,←sub q q] at e
  exact e

theorem logarithm_mono (p : X.PosDef) (q : Y.PosDef) (h : Y ≤ X) : lg Y ≤ lg X :=
  sub_nonneg.mp ((positive p (sub_nonneg.mpr h)).trans (lower p q))

end Gibbs.Loewner

