import Gibbs.Quantum.Amplify
import Gibbs.Quantum.Mixing

/-!
# Complete entropy decay implies ordinary decay at the identical rate

Memory is an arbitrary finite matrix algebra. The reference is the tensor
product of the target with the input memory marginal. Both input and output
have that marginal, so a singular memory can always be restricted to its support.
-/
noncomputable section
open Matrix Real
open scoped Kronecker Matrix.Norms.L2Operator
namespace Gibbs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def CompleteAt (L : Generator ι) (τ : State ι) (α : ℝ) : Prop :=
  ∀ (m : ℕ) (η : State (Fin m)) (ρ : State (ι × Fin m)), ρ.Marginal η →
    ∀ t : ℝ, 0 ≤ t → ∃ σ : State (ι × Fin m),
      Evolves (amplify L (Fin m)) t ρ σ ∧ σ.Marginal η ∧
      σ.entropy (τ.prod η) ≤ exp (-α*t) * ρ.entropy (τ.prod η)

namespace State

def trivial : State (Fin 1) where
  U := 1
  unit := one_mem _
  p _ := 1
  pos _ := zero_le_one
  sum := by simp

omit [Fintype ι] [DecidableEq ι] in
lemma tensor_trivial (A : Op ι) :
    A ⊗ₖ (1 : Op (Fin 1)) =
      A.submatrix (Equiv.prodUnique ι (Fin 1)) (Equiv.prodUnique ι (Fin 1)) := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [kronecker_apply, Subsingleton.elim b a, one_apply_eq, mul_one]
  rfl

lemma prod_trivial (ρ : State ι) :
    ρ.prod trivial = ρ.relabel (Equiv.prodUnique ι (Fin 1)) := by
  unfold prod trivial relabel
  congr 1
  · exact tensor_trivial _
  · funext x
    exact mul_one _

lemma discard_mean (ρ : State (ι × Fin 1)) (A : Op ι) :
    (ρ.relabel (Equiv.prodUnique ι (Fin 1)).symm).mean A = ρ.mean (A ⊗ₖ (1 : Op (Fin 1))) := by
  let e := Equiv.prodUnique ι (Fin 1)
  have k := (ρ.relabel e.symm).relabel_mean e A
  rw [tensor_trivial]
  have a := ρ.relabel_cancel e.symm
  rw [Equiv.symm_symm] at a
  rw [a] at k
  exact k.symm

lemma discard_entropy (ρ : State (ι × Fin 1)) (τ : State ι) :
    (ρ.relabel (Equiv.prodUnique ι (Fin 1)).symm).entropy τ =
      ρ.entropy (τ.prod trivial) := by
  rw [prod_trivial, ← relabel_entropy _ _ (Equiv.prodUnique ι (Fin 1)).symm,
    relabel_cancel]

end State

theorem CompleteAt.toMLSI {L : Generator ι} {τ : State ι} {α : ℝ}
    (h : CompleteAt L τ α) : MLSIAt L τ α := by
  intro ρ t ht
  obtain ⟨σ, he, _, hb⟩ := h 1 State.trivial (ρ.prod State.trivial)
    (ρ.prod_marginal _) t ht
  refine ⟨σ.relabel (Equiv.prodUnique ι (Fin 1)).symm, ?_, ?_⟩
  · intro A
    rw [State.discard_mean, he, flow_tensor, State.prod_mean, State.mean_one, mul_one]
  · rw [State.discard_entropy]
    simpa only [State.prod_trivial, State.relabel_entropy] using hb

end Gibbs
