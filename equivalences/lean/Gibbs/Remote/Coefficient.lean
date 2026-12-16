import Gibbs.Remote.Reset

/-!
# Entries relative to a tensor factor without choosing a basis on its complement

The matrix entries are operators in the commutant. In particular, tests
commuting with a middle algebra can be decomposed without counting the
number of terms in a trace-norm estimate.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable (e : Op ι →⋆ₐ[ℂ] Op μ) (A : Op μ)

def entry (i j : ι) :=
  ∑ k, e (Matrix.single k i 1) * A * e (Matrix.single j k 1)

lemma entry_right (i j a b : ι) (z : ℂ) :
    entry e A i j * e (Matrix.single a b z) =
      e (Matrix.single a i 1) * A * e (Matrix.single j b z) := by
  rw [entry,Finset.sum_mul,Finset.sum_eq_single a]
  · rw [Matrix.mul_assoc,← map_mul,single_mul_single_same,one_mul]
  · intro k _ h
    rw [Matrix.mul_assoc,← map_mul,single_mul_single_of_ne _ _ _ _ h,map_zero,mul_zero]
  · simp

lemma entry_left (i j a b : ι) (z : ℂ) :
    e (Matrix.single a b z) * entry e A i j =
      e (Matrix.single a i z) * A * e (Matrix.single j b 1) := by
  rw [entry,Finset.mul_sum,Finset.sum_eq_single b]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,single_mul_single_same,mul_one]
  · intro k _ h
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,single_mul_single_of_ne _ _ _ _ h.symm,
      map_zero,zero_mul,zero_mul]
  · simp

lemma entry_commutes (i j : ι) (B : Op ι) : Commute (entry e A i j) (e B) := by
  rw [matrix_eq_sum_single B,map_sum]
  refine Commute.sum_right _ _ _ (fun a _ => ?_)
  rw [map_sum]
  refine Commute.sum_right _ _ _ (fun b _ => ?_)
  rw [Commute,SemiconjBy,entry_left,entry_right]
  have g (x y : ι) : e (Matrix.single x y (B a b)) =
      B a b • e (Matrix.single x y 1) := by rw [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  rw [g,g,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]

lemma entries (e : Op ι →⋆ₐ[ℂ] Op μ) (A : Op μ) :
    A = ∑ i, ∑ j, e (Matrix.single i j 1) * entry e A i j := by
  simp only [entry_left,← Finset.mul_sum,← map_sum,Matrix.sum_single_one,map_one,mul_one]
  rw [← Finset.sum_mul,← map_sum,Matrix.sum_single_one,map_one,one_mul]

lemma entry_preserves {B : Op μ} (c : Commute A B) (h : ∀ X, Commute (e X) B)
    (i j : ι) : Commute (entry e A i j) B :=
  Commute.sum_left _ _ _ fun _ _ => ((h _).mul_left c).mul_left (h _)

lemma entry_star (i j : ι) : (entry e A i j)ᴴ = entry e Aᴴ j i := by
  simp only [entry,conjTranspose_sum,conjTranspose_mul,← embed_star,conjTranspose_single,
    star_one,Matrix.mul_assoc]

end Remote
end Gibbs
