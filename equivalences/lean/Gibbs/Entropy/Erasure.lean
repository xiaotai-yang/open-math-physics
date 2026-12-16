import Gibbs.Entropy.AmplifiedReset
import Gibbs.Locality.Supported

/-!
# What is left when every physical site has been averaged?

Every memory block of a fixed observable is a scalar matrix. Its expectation
is therefore determined entirely by the memory marginal. No inverse of the
memory state is used.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α : Type*} [DecidableEq α] {Λ : Finset α}

lemma memory_only {A : Op (Bits Λ × κ)}
    (h : ∀ x : Λ, amplify (twirl x) κ A = A) :
    ∃ B : Op κ, A = (1 : Op (Bits Λ)) ⊗ₖ B := by
  have z (a b : κ) : ∃ w : ℂ, blockMap a b A = w • (1 : Op (Bits Λ)) := by
    apply Supported.scalar
    intro x _
    have e : twirl x (blockMap a b A) = blockMap a b A := by
      rw [← amplify_block, h x]
    exact e ▸ twirl_central x (blockMap a b A)
  choose w k using z
  refine ⟨Matrix.of w,block_ext fun a b => ?_⟩
  rw [blockMap_tensor,k]
  rfl

lemma mean_memory {A : Op (ι × κ)} {ρ σ : State (ι × κ)} {η : State κ}
    (h : ρ.Marginal η) (g : σ.Marginal η) (k : ∃ B : Op κ, A = (1 : Op ι) ⊗ₖ B) :
    ρ.mean A = σ.mean A := by
  obtain ⟨B,rfl⟩ := k
  exact (h B).trans (g B).symm

lemma mean_pinch {ρ : State ι} {P : Op ι} (e : P*P = 1) (p : Commute P ρ.mat) :
    Push (pinch P) ρ ρ := by
  intro A
  have k : ρ.mean (P*A*P) = ρ.mean A := by
    rw [State.mean, ← Matrix.mul_assoc, trace_mul_comm _ P, ← Matrix.mul_assoc P,
      p.eq, Matrix.mul_assoc ρ.mat, ← Matrix.mul_assoc P P, e, one_mul, State.mean]
  rw [pinch_apply,State.mean_smul,State.mean_add,k]
  ring

lemma uniform_commute {ρ : State ι} (c : ∀ X, Commute X ρ.mat)
    (η : State κ) (P : Op ι) : Commute (P ⊗ₖ (1 : Op κ)) (ρ.prod η).mat := by
  show _ * _ = _ * _
  rw [State.prod_mat, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, (c P).eq]

lemma uniform_reset {ρ : State (Bits Λ)} (c : ∀ X, Commute X ρ.mat)
    (η : State κ) (x : Λ) :
    Push (amplify (twirl x) κ) (ρ.prod η) (ρ.prod η) := by
  have g (j : Axis) :
      Push (pinch (onsite Λ (x,j) ⊗ₖ (1 : Op κ))) (ρ.prod η) (ρ.prod η) :=
    mean_pinch (by rw [← mul_kronecker_mul,onsite_square,one_mul,one_kronecker_one])
      (uniform_commute c η _)
  rw [twirl_mul,amplify_mul,amplify_pinch,amplify_pinch]
  exact (g 2).comp (g 0)

end Gibbs
