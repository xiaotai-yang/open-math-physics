import Gibbs.Alignment.Vector

/-! # The orbit matrix and its Gram matrix -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
namespace Alignment
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable (f : Op ι →⋆ₐ[ℂ] Op μ) (x y : Ket μ)

def orbit : Matrix μ (ι × ι) ℂ :=
  Matrix.of fun u p => (f (Matrix.single p.1 p.2 1) * x) u ()

lemma orbit_pull : (orbit f x)ᴴ * y = vec (compress f (y*xᴴ)) := by
  ext ⟨i,j⟩ z : 1
  cases z
  have k : ((orbit f x)ᴴ * y) (i,j) () =
      trace ((f (Matrix.single i j 1) * x)ᴴ * y) := by
    rw [scalar_entry,Matrix.mul_apply,Matrix.mul_apply]
    rfl
  rw [k,conjTranspose_mul,← embed_star,conjTranspose_single,star_one,
    trace_mul_comm,← Matrix.mul_assoc,← compress_trace,trace_mul_comm,trace_single_mul,one_smul]
  rfl

lemma orbit_gram : (orbit f x)ᴴ * orbit f x =
    (1 : Op ι) ⊗ₖ (compress f (x*xᴴ))ᵀ := by
  ext ⟨i,j⟩ ⟨a,b⟩ : 1
  have k := congrArg (fun w : Ket (ι × ι) => w (i,j) ())
    (orbit_pull f x (f (Matrix.single a b 1) * x))
  dsimp only at k
  rw [Matrix.mul_assoc (f _),compress_left,vec,of_apply] at k
  change ((orbit f x)ᴴ * (f (Matrix.single a b 1) * x)) (i,j) () = _
  rw [k,kroneckerMap_apply,transpose_apply,one_apply]
  by_cases h : i = a
  · subst i;rw [if_pos rfl,single_mul_apply_same]
  · rw [if_neg h,zero_mul,single_mul_apply_of_ne _ _ _ _ _ h]

lemma orbit_apply (A : Op ι) : orbit f x * vec A = f A * x := by
  conv => rhs; rw [matrix_eq_sum_single A]
  ext u z : 1
  cases z
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [map_sum,Matrix.sum_mul,Matrix.sum_apply,orbit,vec,of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have a : Matrix.single i j (A i j) = A i j • (Matrix.single i j 1 : Op ι) := by
    rw [smul_single,smul_eq_mul,mul_one]
  rw [a,map_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,mul_comm]

omit [Fintype μ] [DecidableEq μ] in
lemma by_kets {A B : Matrix μ (ι × ι) ℂ}
    (h : ∀ X : Op ι, A * vec X = B * vec X) : A = B := by
  ext i ⟨a,b⟩ : 1
  have e (T : Matrix μ (ι × ι) ℂ) :
      (T * vec (Matrix.single a b 1)) i () = T i (a,b) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp [vec,Matrix.single_apply,ite_and]
  rw [← e A,h,e]

lemma orbit_intertwines (A : Op ι) :
    f A * orbit f x = orbit f x * leftOp ι ι A := by
  apply by_kets
  intro X
  rw [Matrix.mul_assoc,orbit_apply,Matrix.mul_assoc (orbit _ _),left_test,vec_action,
    transpose_one,mul_one,orbit_apply,map_mul,Matrix.mul_assoc]

end Alignment
end Gibbs
