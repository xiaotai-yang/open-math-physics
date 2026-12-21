import JointAreaLaws.Wire.Gap

/-! The inverse coupling matrix solves two commutator equations.
Taking the commutator at the opposite end gives the large inverse entry
without summing a trigonometric series. -/
noncomputable section
namespace JointAreaLaws.Wire
open Matrix Finset Gibbs
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
namespace Pair
variable (G : Pair I X)

omit [Fintype I] in
theorem left_piece (i j k : I) :
    G.L.op i * G.R.op j * G.L.op k - G.L.op k * (G.L.op i * G.R.op j) =
      if i = k then (-2:ℂ) • G.R.op j else 0 := by
  rw [Matrix.mul_assoc,(G.cross k j).symm,Matrix.mul_neg,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,sub_eq_add_neg,← neg_add,← Matrix.add_mul,G.L.car]
  split
  · rw [Matrix.smul_mul,one_mul,neg_smul]
  rw [zero_mul,neg_zero]

omit [Fintype I] in
theorem right_piece (i j k : I) :
    G.L.op i * G.R.op j * G.R.op k - G.R.op k * (G.L.op i * G.R.op j) =
      if j = k then (2:ℂ) • G.L.op i else 0 := by
  rw [← Matrix.mul_assoc (G.R.op k),(G.cross i k).symm,Matrix.neg_mul,
    sub_neg_eq_add,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_add,G.R.car]
  split
  · rw [Matrix.mul_smul,mul_one]
  rw [Matrix.mul_zero]

theorem bilinear_L (A : Mat I) (k : I) :
    G.bilinear A * G.L.op k - G.L.op k * G.bilinear A =
      ∑ j, (-2*Complex.I*(A k j:ℂ)) • G.R.op j := by
  simp only [bilinear,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← sum_sub_distrib,← smul_sub,G.left_piece,smul_ite,smul_zero,← ite_sum_zero,
    sum_ite_eq',mem_univ,if_true,smul_smul]
  apply sum_congr rfl
  intro j _
  congr 1;ring

theorem bilinear_R (A : Mat I) (k : I) :
    G.bilinear A * G.R.op k - G.R.op k * G.bilinear A =
      ∑ i,(2*Complex.I*(A i k:ℂ)) • G.L.op i := by
  simp only [bilinear,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← sum_sub_distrib,← smul_sub,G.right_piece,smul_ite,smul_zero,
    sum_ite_eq',mem_univ,if_true,smul_smul]
  apply sum_congr rfl
  intro i _
  congr 1;ring

theorem bilinear_lin_L {A B : Mat I} (h : B*A = 1) (k : I) :
    G.bilinear A * lin G.L.op (B k) - lin G.L.op (B k) * G.bilinear A =
      (-2*Complex.I) • G.R.op k := by
  have he (j : I) : ∑ i, ((B k i:ℂ) * (-2*Complex.I*(A i j:ℂ))) =
      if k = j then (-2*Complex.I) else 0 := by
    calc
      _ = -2*Complex.I * ((↑((B*A) k j)):ℂ) := by
        rw [Matrix.mul_apply,Complex.ofReal_sum,mul_sum]
        apply sum_congr rfl;intro i _;rw [Complex.ofReal_mul];ring
      _ = _ := by rw [h,one_apply];split <;> simp
  simp only [lin,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← sum_sub_distrib,← smul_sub,G.bilinear_L,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,he,ite_smul,zero_smul,sum_ite_eq,mem_univ,if_true]

theorem bilinear_lin_R {A B : Mat I} (h : A*B = 1) (k : I) :
    G.bilinear A * lin G.R.op (fun j => B j k) - lin G.R.op (fun j => B j k) * G.bilinear A =
      (2*Complex.I) • G.L.op k := by
  have he (i : I) : ∑ j, ((B j k:ℂ) * (2*Complex.I*(A i j:ℂ))) =
      if i = k then 2*Complex.I else 0 := by
    calc
      _ = 2*Complex.I * ((↑((A*B) i k)):ℂ) := by
        rw [Matrix.mul_apply,Complex.ofReal_sum,mul_sum]
        apply sum_congr rfl;intro j _;rw [Complex.ofReal_mul];ring
      _ = _ := by rw [h,one_apply];split <;> simp
  simp only [lin,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← sum_sub_distrib,← smul_sub,G.bilinear_R,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,he,ite_smul,zero_smul,sum_ite_eq',mem_univ,if_true]

end Pair

theorem Family.anti_lin (F : Family I X) (i : I) (a : I → ℝ) :
    F.op i * lin F.op a + lin F.op a * F.op i = (2*(a i:ℂ)) • (1:Op X) := by
  simp only [lin,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← sum_add_distrib,← smul_add,F.car,smul_ite,smul_zero,smul_smul,
    sum_ite_eq,mem_univ,if_true]
  rw [mul_comm]

end JointAreaLaws.Wire
