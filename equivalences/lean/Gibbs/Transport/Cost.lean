import Gibbs.Transport.Reorder

/-! # The entropy price of replacing one side by its marginal -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {α β : State ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {T S : Generator ι} {L : Generator μ} {e : μ ≃ ι × κ}
  {a b c t δ ε : ℝ}
def Reads (f : Op ι →⋆ₐ[ℂ] Op μ) (ρ : State μ) (α : State ι) :=
  ∀ X, α.mean X = ρ.mean (f X)

lemma reads (f : Op ι →⋆ₐ[ℂ] Op μ) (ρ : State μ) :
    Reads f ρ (ρ.onAlgebra f) := State.onAlgebra_mean _ _

lemma replacement_entropy (g : Push (replace (onFactor e) α) ρ τ) :
    τ.vonNeumann = α.vonNeumann + (ρ.relabel e.symm).second.vonNeumann := by
  rw [←Marginals.relabel τ e.symm,State.vonNeumann_congr (independent g),
    State.vonNeumann,State.negEntropy_prod]
  unfold State.vonNeumann
  ring

lemma cost (r : Reads (onFactor e) ρ α) (a : α.Faithful)
    (g : Push (replace (onFactor e) α) ρ τ) :
    ρ.entropy τ = α.vonNeumann + (ρ.relabel e.symm).second.vonNeumann - ρ.vonNeumann := by
  have d := (ρ.relabel e.symm).marginal_second.log_product a
  have y : right e 1 = 1 := by simp [right,submatrix_one_equiv]
  rw [tensor,y,mul_one,←r,State.log_self] at d
  rw [←State.relabel_entropy ρ τ e.symm,State.entropy_congr rfl (independent g),
    State.entropy,State.mean_diff,Complex.sub_re,State.log_self,d]
  have h := Marginals.relabel ρ e.symm
  unfold State.vonNeumann at h ⊢
  linarith

end Gibbs.Transport
