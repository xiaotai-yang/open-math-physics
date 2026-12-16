import Gibbs.Entropy.Reset

/-!
# Unitary conjugation is an entropy-preserving operation
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L T : Generator ι} {ρ σ τ υ : State ι}

def State.conjBy (ρ : State ι) {U : Op ι} (h : U ∈ unitary (Op ι)) : State ι :=
  { ρ with U := U * ρ.U, unit := (unitary _).mul_mem h ρ.unit }

lemma State.eval_conjBy {U : Op ι} (h : U ∈ unitary (Op ι)) (f : ℝ → ℝ) :
    (ρ.conjBy h).eval f = U * ρ.eval f * Uᴴ := by
  simp only [State.conjBy, State.eval, conjTranspose_mul, Matrix.mul_assoc]

def conjugation (U : Op ι) : Generator ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => Uᴴ * X * U
    map_add' := by intro A B; rw [Matrix.mul_add,Matrix.add_mul]
    map_smul' := by intro c A; rw [RingHom.id_apply,mul_smul_comm,smul_mul_assoc] }

lemma conjugation_apply (U X : Op ι) : conjugation U X = Uᴴ * X * U := rfl

lemma push_conjugation {U : Op ι} (h : U ∈ unitary (Op ι)) :
    Push (conjugation U) ρ (ρ.conjBy h) := by
  intro X
  rw [State.mean,State.mat,State.eval_conjBy,conjugation_apply,State.mean,State.mat,
    Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm U]
  simp only [Matrix.mul_assoc]

lemma conjugation_process {U : Op ι} (h : U ∈ unitary (Op ι)) :
    Processes (conjugation U) := by
  have e : Uᴴ * U = 1 := h.1
  have k : U * Uᴴ = 1 := h.2
  apply Processes.of_schwarz (fun _ p => p.conjTranspose_mul_mul_same U)
  · rw [conjugation_apply,mul_one,e]
  refine ⟨fun X => ?_,fun X => ?_⟩
  · simp only [conjugation_apply,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  · simp only [conjugation_apply,conjTranspose_mul,conjTranspose_conjTranspose]
    have q (B : Op ι) : U * (Uᴴ * B) = B := by rw [← mul_assoc,k,one_mul]
    simp only [Matrix.mul_assoc, q, sub_self]
    exact PosSemidef.zero

end Gibbs
