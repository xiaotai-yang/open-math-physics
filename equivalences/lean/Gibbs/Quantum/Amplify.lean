import Gibbs.Quantum.Flow
import Gibbs.Quantum.Tensor

/-!
# A genuinely idle memory

The amplified map applies the original map independently to each matrix block
indexed by two memory indices. The exponential commutes with amplification.
-/
noncomputable section
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
namespace Gibbs
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def blockMap (a b : κ) : Op (ι × κ) →L[ℂ] Op ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A.submatrix (fun i => (i,a)) (fun j => (j,b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] lemma blockMap_apply (a b : κ) (A : Op (ι × κ)) (i j : ι) :
    blockMap a b A i j = A (i,a) (j,b) := rfl

omit [DecidableEq ι] [DecidableEq κ] in
lemma blockMap_tensor (a b : κ) (A : Op ι) (B : Op κ) :
    blockMap a b (A ⊗ₖ B) = B a b • A := by
  ext i j : 1
  rw [blockMap_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

def amplify (L : Generator ι) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Generator (ι × κ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.of fun x y => L (blockMap x.2 y.2 A) x.1 y.1
      map_add' := by
        intro A B
        ext i j : 1
        simp
      map_smul' := by
        intro z A
        ext i j : 1
        simp }

lemma amplify_block (L : Generator ι) (a b : κ) (A : Op (ι × κ)) :
    blockMap a b (amplify L κ A) = L (blockMap a b A) := by
  ext i j : 1
  rfl

lemma amplify_tensor (L : Generator ι) (A : Op ι) (B : Op κ) :
    amplify L κ (A ⊗ₖ B) = L A ⊗ₖ B := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [← blockMap_apply a b (amplify L κ (A ⊗ₖ B)), amplify_block, blockMap_tensor, map_smul,
    Matrix.smul_apply, smul_eq_mul, kronecker_apply, mul_comm]

lemma flow_amplify (L : Generator ι) (t : ℝ) :
    flow (amplify L κ) t = amplify (flow L t) κ := by
  apply ContinuousLinearMap.ext
  intro A
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [← blockMap_apply a b (flow (amplify L κ) t A),
    ← blockMap_apply a b (amplify (flow L t) κ A), amplify_block]
  have h : ∀ X, blockMap a b (((t : ℂ) • amplify L κ) X) =
      ((t : ℂ) • L) (blockMap a b X) := by
    intro X
    rw [ContinuousLinearMap.smul_apply, map_smul, amplify_block, ContinuousLinearMap.smul_apply]
  exact congrArg (fun Y : Op ι => Y i j) (exp_intertwine (blockMap a b) h A)

lemma flow_tensor (L : Generator ι) (t : ℝ) (A : Op ι) (B : Op κ) :
    flow (amplify L κ) t (A ⊗ₖ B) = flow L t A ⊗ₖ B := by
  rw [flow_amplify, amplify_tensor]

lemma Evolves.marginal {L : Generator ι} {t : ℝ} {ρ σ : State (ι × κ)} {η : State κ}
    (h : Evolves (amplify L κ) t ρ σ) (hu : L 1 = 0) (hρ : ρ.Marginal η) :
    σ.Marginal η := by
  intro B
  rw [h, flow_tensor, flow_unital L hu, hρ B]

end Gibbs
