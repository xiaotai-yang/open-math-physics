import Magnets.Signal.Mass
import Gibbs.Conditioning.Estimate
import Gibbs.CKG.Speed

/-!
# Centered probes on one spin
Conjugating X into the eigenbasis of the marginal works in the absence
of any symmetry of the Hamiltonian.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Op ι}

structure Reflection (A : Op ι) : Prop where
  herm : A.IsHermitian
  square : A*A = 1

lemma Reflection.map (p : Reflection A) (f : Op ι →⋆ₐ[ℂ] Op κ) :
    Reflection (f A) := ⟨embed_hermitian _ p.herm,by rw [← map_mul,p.square,map_one]⟩

lemma Reflection.unit (p : Reflection A) : A ∈ unitary (Op ι) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose,p.herm.eq]
  exact ⟨p.square,p.square⟩

lemma Reflection.norm [Nonempty ι] (p : Reflection A) : ‖A‖ = 1 :=
  CStarRing.norm_of_mem_unitary p.unit

lemma spin_probe (ρ : State ι) (e : ι ≃ Bool) :
    ∃ A, Reflection A ∧ ρ.mean A = 0 := by
  let X := renameOp e (pauli 0)
  have p : Reflection X := (Reflection.mk (pauli_hermitian 0) (pauli_square 0)).map _
  refine ⟨ρ.U * X * ρ.Uᴴ,⟨?_,?_⟩,?_⟩
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      p.herm.eq,Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ρ.Uᴴ,ρ.star_mul_U,one_mul,← Matrix.mul_assoc X,p.square,one_mul,ρ.U_mul_star]
  · rw [State.mean_diag]
    simp only [Matrix.mul_assoc,ρ.star_mul_U,mul_one]
    simp only [← Matrix.mul_assoc,ρ.star_mul_U,one_mul]
    refine sum_eq_zero fun i _ => ?_
    change (ρ.p i : ℂ) * pauli 0 (e i) (e i) = 0
    simp [pauli]
end

abbrev point {Λ : Region d} (x : Λ) : ({x.val} : Region d) ⊆ Λ :=
  singleton_subset_iff.mpr x.property

structure Probe (S : Sample d) (x : S.sites) where
  test : Op (Bits ({x.val} : Region d))
  reflection : Reflection test
  centered : S.target.mean (localOp (point x) test) = 0

namespace Probe
variable {x : S.sites} (P : Probe S x)

theorem exists_at (S : Sample d) (x : S.sites) : Nonempty (Probe S x) := by
  obtain ⟨A,h,c⟩ := spin_probe (reduce (point x) S.target) (readBit x.val)
  rw [reduce_mean] at c
  exact ⟨⟨A,h,c⟩⟩

def obs := localOp (point x) P.test

lemma refl : Reflection P.obs := P.reflection.map _

lemma comm (b : Incident S.sites S.D J) :
    ‖S.energy.mat * P.obs - P.obs * S.energy.mat‖ ≤ 2*J := by
  rw [S.energy_mat,total,Matrix.sum_mul,Matrix.mul_sum,← sum_sub_distrib]
  have e := mul_le_mul_of_nonneg_left (b x.val x.property) zero_le_two
  rw [mul_sum] at e
  apply (norm_sum_le _ _).trans (le_trans _ e)
  apply sum_le_sum
  intro X hx
  split
  · apply (commutator_cost _ _).trans
    rw [P.refl.norm,mul_one]
    exact mul_le_mul_of_nonneg_left (term_bound _ _ _) zero_le_two
  · next h =>
      have q := (mem_supports.mp hx).2
      rw [obs,term_eq q,(localOp_disjoint q (point x)
        (disjoint_singleton_right.mpr h) (S.D X) P.test).eq,sub_self,norm_zero,mul_zero]

lemma mass (b : Incident S.sites S.D J) : exp (-J) ≤ (S.energy.form P.obs P.obs).re :=
  unitary_mass _ _ P.refl.unit (P.comm b)

end Probe
end Magnets
