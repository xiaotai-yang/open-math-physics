import Gibbs.Marginals.Reflection

/-! # A reflection maximizing a real linear test in a prescribed eigenbasis -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Marginals
open Pieces Remote
variable {d : ℕ} {Λ I U V F X Y Z J R : Region d} {i : I ⊆ Λ} {u : U ⊆ Λ} {w : F ⊆ Λ}
  {ρ σ τ η : State (Bits Λ)} {ε δ c : ℝ}
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B : Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
def rank (D : Energy μ) (i : μ) := D.U * Matrix.single i i (1 : ℂ) * D.Uᴴ

lemma expand (D : Energy μ) (v : μ → ℝ) :
    Energy.mat {D with E := v} = ∑ i, v i • rank D i := by
  have k : diagonal (fun i => (v i:ℂ)) = ∑ i, v i • (Matrix.single i i 1 : Op μ) := by
    ext i j : 1
    rw [Matrix.sum_apply,diagonal_apply,sum_eq_single i]
    · simp [Matrix.single_apply]
    · intro l _ h
      simp [h]
    · simp
  simp only [Energy.mat,k,Matrix.mul_sum,Matrix.sum_mul,rank,smul_mul_assoc,mul_smul_comm]

lemma involution (D : Energy μ) (h : ∀ i, D.E i * D.E i = 1) :
    D.mat * D.mat = 1 := by
  simp only [Energy.mat,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc D.Uᴴ D.U,D.star_mul_U,one_mul,←Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  simp only [←Complex.ofReal_mul,h,Complex.ofReal_one,diagonal_one,one_mul,D.U_mul_star]

lemma extreme [Nonempty μ] (L : Op μ →ₗ[ℝ] ℝ) (h : A.IsHermitian) (v : ‖A‖ ≤ 1) :
    ∃ B : Op μ, B.IsHermitian ∧ B*B=1 ∧ ‖B‖ ≤ 1 ∧ L A ≤ L B := by
  let D := Energy.ofHermitian A h
  let s := fun i => if 0 ≤ L (rank D i) then (1:ℝ) else -1
  let G := {D with E := s}
  have r : G.mat * G.mat = 1 := involution G fun i => by
    change s i * s i = 1
    unfold s
    split <;> norm_num
  have u : G.mat ∈ unitary (Op μ) := by
    rw [Unitary.mem_iff,Matrix.star_eq_conjTranspose,G.hermitian.eq]
    exact ⟨r,r⟩
  refine ⟨G.mat,G.hermitian,r,(CStarRing.norm_of_mem_unitary u).le,?_⟩
  have e : A = ∑ i, D.E i • rank D i :=
    (Energy.ofHermitian_mat A h).symm.trans (expand D D.E)
  rw [e,show G.mat = _ from expand D s,map_sum,map_sum]
  refine sum_le_sum fun i _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have p := abs_le.mp ((D.energy_bound i).trans (by simpa [D] using v))
  unfold s
  split
  · exact mul_le_mul_of_nonneg_right p.2 (by assumption)
  · exact mul_le_mul_of_nonpos_right p.1 (le_of_not_ge (by assumption))

end Gibbs.Marginals
