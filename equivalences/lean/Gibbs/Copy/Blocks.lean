import Gibbs.Copy.Span

/-! # Individual blocks are contractions in operator norm -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
open Double Recovery Regularization
namespace Copy

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {β : ℝ}

variable [Nonempty ι]

def place (f : ι → κ) := (1:Op κ).submatrix id f

omit [Fintype ι] [Nonempty ι] in
lemma place_iso (f : ι → κ) (p : Function.Injective f) :
    (place f)ᴴ * place f = 1 := by
  rw [place,conjTranspose_submatrix,conjTranspose_one,
    show id = (Equiv.refl κ : κ → κ) from rfl,
    submatrix_mul_equiv,one_mul,submatrix_one f p]

lemma place_norm (f : ι → κ) (p : Function.Injective f) : ‖place f‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq,←l2_opNorm_conjTranspose_mul_self,place_iso f p,norm_one,one_pow]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma place_block (f g : ι → κ) (A : Op κ) :
    (place f)ᴴ*A*place g = A.submatrix f g := by
  rw [place,place,conjTranspose_submatrix,conjTranspose_one]
  have e : (1:Op κ).submatrix f id * A = A.submatrix f id := by
    simpa only [one_mul,Equiv.coe_refl,submatrix_id_id] using
      submatrix_mul_equiv (1:Op κ) A f (Equiv.refl κ) id
  rw [e,show id = (Equiv.refl κ : κ → κ) from rfl,submatrix_mul_equiv,mul_one]

lemma block_norm (L : Op (ι × κ)) (i j : κ) : ‖blockMap i j L‖ ≤ ‖L‖ := by
  have k (i : κ) := place_norm (fun u : ι => (u,i)) (fun _ _ p => congrArg Prod.fst p)
  change ‖L.submatrix (fun u => (u,i)) (fun u => (u,j))‖ ≤ _
  rw [←place_block]
  apply (l2_opNorm_mul _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (k j)).trans
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_left (norm_nonneg _) (k i)

omit [Nonempty ι] in
lemma single_norm (i j : ι) : ‖Matrix.single i j (1:ℂ)‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq,←l2_opNorm_conjTranspose_mul_self,conjTranspose_single,star_one,
    single_mul_single_same,mul_one,one_pow]
  have h : Matrix.single j j (1:ℂ) = diagonal (fun k => if j=k then (1:ℂ) else 0) := by
    ext a b : 1
    rw [single_apply,diagonal_apply]
    split_ifs <;> grind
  rw [h,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by split <;> simp

end Copy
end Gibbs
