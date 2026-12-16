import Gibbs.CKG.Basis

/-!
# The exact CKG generator for a list of Hermitian seeds

Every seed separately fixes the Gibbs state, including when the Hamiltonian
contains an unbounded exterior perturbation on an enlarged finite system.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] (D : Energy ι)

def single (P : Op ι) : Generator ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => D.fromBasis (seed D.E (D.toBasis P) (D.toBasis A))
      map_add' := by
        intro A B
        apply D.toBasis_injective
        simp only [Energy.toBasis_add, Energy.to_from, map_add]
      map_smul' := by
        intro z A
        apply D.toBasis_injective
        rw [RingHom.id_apply, D.toBasis_smul, D.toBasis_smul, D.to_from, D.to_from, map_smul] }

@[simp] lemma single_basis (P A : Op ι) :
    D.toBasis (single D P A) = seed D.E (D.toBasis P) (D.toBasis A) :=
  D.to_from _

@[simp] lemma single_unital (P : Op ι) : single D P 1 = 0 := by
  apply D.toBasis_injective
  simp

lemma single_balance {P : Op ι} (hp : P.IsHermitian) (A B : Op ι) :
    kms D.root A (single D P B) = kms D.root (single D P A) B := by
  rw [D.kms_basis, D.kms_basis, single_basis, single_basis]
  exact seed_balance _ _ (D.toBasis_hermitian hp) _ _

theorem single_stationary [Nonempty ι] {P : Op ι} (hp : P.IsHermitian) :
    Stationary (single D P) D.gibbs := by
  intro A
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr D.Z_pos.ne')
  rw [← D.kms_one, single_balance D hp, single_unital, kms, conjTranspose_zero,
    zero_mul, trace_zero, mul_zero]

/-- A jump representation in the physical basis. -/
theorem single_kraus (P : Op ι) :
    ∃ (B : Op ι) (F : ι × ι → Op ι), ∀ A,
      single D P A = (∑ n, (F n)ᴴ * A * F n) - Bᴴ * A - A * B := by
  obtain ⟨F, hF⟩ := gain_kraus D.E (D.toBasis P)
  refine ⟨D.fromBasis (drift D.E (D.toBasis P)), fun n => D.fromBasis (F n), ?_⟩
  intro A
  apply D.toBasis_injective
  simp only [single_basis, seed_apply, hF, Energy.toBasis_sub, Energy.toBasis_sum,
    Energy.toBasis_star, Energy.toBasis_mul, Energy.to_from]

variable [Fintype κ] (P : κ → Op ι)

def generator : Generator ι := ∑ k, single D (P k)

lemma generator_apply (A : Op ι) : generator D P A = ∑ k, single D (P k) A :=
  ContinuousLinearMap.sum_apply _ _ _

@[simp] theorem unital : generator D P 1 = 0 := by simp [generator_apply]

theorem balance (hp : ∀ k, (P k).IsHermitian) (A B : Op ι) :
    kms D.root A (generator D P B) = kms D.root (generator D P A) B := by
  simp only [kms, generator_apply, conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  exact sum_congr rfl fun k _ => single_balance D (hp k) A B

variable [Nonempty ι]

theorem stationary (hp : ∀ k, (P k).IsHermitian) : Stationary (generator D P) D.gibbs := by
  intro A
  rw [generator_apply, ← State.meanMap_apply, map_sum]
  exact sum_eq_zero fun k _ => single_stationary D (hp k) A

theorem preserves (hp : ∀ k, (P k).IsHermitian) (t : ℝ) :
    Evolves (generator D P) t D.gibbs D.gibbs :=
  fun A => (flow_stationary _ (stationary D P hp) t A).symm

end Gibbs.CKG
