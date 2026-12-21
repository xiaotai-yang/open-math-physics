import JointAreaLaws.Wire.Singular
import JointAreaLaws.Plane.Metric

/-! Real orthogonal changes of basis for the two Majorana families. -/
noncomputable section
namespace JointAreaLaws.Wire
open Matrix Finset Real Gibbs
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def Anti (A B : Op X) := A*B = -(B*A)

namespace Anti
variable {A B C : Op X}

omit [DecidableEq X] in
theorem symm (h : Anti A B) : Anti B A := by rw [Anti,h];exact (neg_neg _).symm

omit [DecidableEq X] in
theorem add (h : Anti A B) (g : Anti A C) : Anti A (B+C) := by
  rw [Anti,Matrix.mul_add,Matrix.add_mul,h,g];abel

omit [DecidableEq X] in
theorem mul (h : Anti A B) (g : Anti A C) : Commute A (B*C) := by
  change _ * _ = _ * _
  rw [← Matrix.mul_assoc,h,Matrix.neg_mul,Matrix.mul_assoc,g,Matrix.mul_neg,← Matrix.mul_assoc]
  exact neg_neg _

omit [DecidableEq X] in
theorem smul (h : Anti A B) (z : ℂ) : Anti A (z • B) := by
  rw [Anti,Matrix.mul_smul,Matrix.smul_mul,h,smul_neg]

omit [DecidableEq X] [DecidableEq I] in
theorem sum {F : I → Op X} (h : ∀ i, Anti A (F i)) : Anti A (∑ i,F i) := by
  rw [Anti,Matrix.mul_sum,Matrix.sum_mul,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => h i

end Anti

structure Family (I X : Type) [Fintype X] [DecidableEq X] where
  op : I → Op X
  star : ∀ i, (op i)ᴴ = op i
  square : ∀ i, op i * op i = 1
  anti : ∀ {i j}, i ≠ j → Anti (op i) (op j)

def lin (A : I → Op X) (v : I → ℝ) := ∑ i, (v i:ℂ) • A i

namespace Family
variable (F : Family I X)

omit [Fintype I] [DecidableEq I] in
theorem unit (i : I) : F.op i ∈ unitary (Op X) := by
  constructor <;> rw [star_eq_conjTranspose,F.star,F.square]

omit [Fintype I] in
theorem car (i j : I) :
    F.op i*F.op j + F.op j*F.op i = if i = j then (2:ℂ) • (1:Op X) else 0 := by
  by_cases h : i = j
  · subst j;rw [F.square,if_pos rfl,two_smul]
  rw [F.anti h,neg_add_cancel,if_neg h]

omit [DecidableEq I] in
theorem lin_star (v : I → ℝ) : (lin F.op v)ᴴ = lin F.op v := by
  unfold lin
  rw [conjTranspose_sum]
  apply sum_congr rfl
  intro i _
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,F.star]

theorem lin_car (v w : I → ℝ) :
    lin F.op v * lin F.op w + lin F.op w * lin F.op v =
    ((↑(∑ i,v i*w i):ℂ)*2) • (1:Op X) := by
  unfold lin
  rw [Matrix.sum_mul,Matrix.mul_sum,← sum_add_distrib]
  simp only [Matrix.mul_sum,Matrix.sum_mul,← sum_add_distrib]
  rw [Complex.ofReal_sum,Finset.sum_mul,Finset.sum_smul]
  apply sum_congr rfl
  intro i _
  have he (j : I) :
      (v i:ℂ) • F.op i * ((w j:ℂ) • F.op j) +
        (w j:ℂ) • F.op j * ((v i:ℂ) • F.op i) =
      ((v i:ℂ)*w j) • (F.op i*F.op j + F.op j*F.op i) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,mul_comm (w j:ℂ) (v i:ℂ)]
  simp only [he,F.car,smul_ite,smul_zero,sum_ite_eq,mem_univ,if_true,smul_smul,Complex.ofReal_mul]

def rotate {V : Mat I} (h : Vᴴ * V = 1) : Family I X where
  op j := lin F.op (fun i => V i j)
  star _ := F.lin_star _
  square i := by
    have he := F.lin_car (fun j => V j i) (fun j => V j i)
    rw [real_ortho h,if_pos rfl,Complex.ofReal_one,one_mul,two_smul] at he
    rw [← two_smul ℂ,← two_smul ℂ] at he
    exact smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) he
  anti := by
    intro i j hij
    have he := F.lin_car (fun k => V k i) (fun k => V k j)
    rw [real_ortho h,if_neg hij,Complex.ofReal_zero,zero_mul,zero_smul] at he
    exact eq_neg_of_add_eq_zero_left he

end Family

structure Pair (I X : Type) [Fintype X] [DecidableEq X] where
  L : Family I X
  R : Family I X
  cross : ∀ i j, Anti (L.op i) (R.op j)

namespace Pair
variable (G : Pair I X)

def rotate {U V : Mat I} (h : Uᴴ*U=1) (k : Vᴴ*V=1) : Pair I X where
  L := G.L.rotate h
  R := G.R.rotate k
  cross _ _ := Anti.sum (fun j => (Anti.sum (fun i =>
    ((G.cross i j).symm.smul _))).symm.smul _)

end Pair
end JointAreaLaws.Wire
