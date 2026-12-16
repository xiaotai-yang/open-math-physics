import Gibbs.Production.Cancel
import Gibbs.Quantum.Dual

/-! # A state and a unitary on the imaginary axis -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

lemma conjugate_state (S : State μ) (h : U ∈ unitary (Op μ)) :
    ∃ T : State μ, T.mat = U * S.mat * Uᴴ := by
  have a : trace (U * S.mat * Uᴴ) = 1 := by
    rw [trace_mul_cycle,show Uᴴ * U = 1 from h.1,one_mul,S.trace_mat]
  exact ⟨State.ofMatrix _ (S.psd.mul_mul_conjTranspose_same U) a,State.ofMatrix_mat _ _ _⟩

lemma edge_unit (B S : State μ) (h : z.re = 0) : X B S z ∈ unitary (Op μ) := by
  have k := pw_unit B (z := -z/2) (by simp [h])
  exact (unitary (Op μ)).mul_mem ((unitary (Op μ)).mul_mem k (pw_unit S h)) k

lemma edge_state (p : B.Faithful) (q : S.Faithful) (h : z.re = 0) :
    ∃ T : State μ, tilt B (X B S (1-z)) = T.mat * (X B S z)ᴴ := by
  obtain ⟨T,e⟩ := conjugate_state S (pw_unit B (z := z/2) (by simp [h]))
  rw [pw_star,map_div₀,map_ofNat,show conj z = -z by apply Complex.ext <;> simp [h],
    ←strip_cancel p q] at e
  refine ⟨T,?_⟩
  rw [e,Matrix.mul_assoc,show X B S z * (X B S z)ᴴ = 1 from (edge_unit B S h).2,mul_one]

end Gibbs.Production
