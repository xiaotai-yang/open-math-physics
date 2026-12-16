import Gibbs.Contraction.Lyapunov

/-! # The regression equation for a commuting signal -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

structure Signal (e : Op κ →⋆ₐ[ℂ] Op μ) (Z : Op μ) : Prop where
  herm : Z.IsHermitian
  bound : ‖Z‖ ≤ 1
  comm : ∀ A, Commute Z (e A)

def Equation (ρ : State μ) (Z : Op μ) (e : Op κ →⋆ₐ[ℂ] Op μ) (F : Op κ) : Prop :=
  ∀ A, ρ.mean (e F * e A) + ρ.mean (e A * e F) =
    ρ.mean (Z * e A) + ρ.mean (Z * e A)

variable {ρ : State μ} {Z : Op μ} {e : Op κ →⋆ₐ[ℂ] Op μ}
  {F : Op κ}

lemma datum (ρ : State μ) (Z : Op μ) (e : Op κ →⋆ₐ[ℂ] Op μ) (A : Op κ) :
    trace (compress e (ρ.mat * Z) * A) = ρ.mean (Z * e A) := by
  rw [compress_trace,Matrix.mul_assoc]
  rfl

lemma Signal.datum_herm (p : Signal e Z) (ρ : State μ) :
    (compress e (ρ.mat * Z)).IsHermitian := by
  apply trace_identifies
  intro A
  rw [trace_mul_comm _ A,← conjTranspose_conjTranspose A,← conjTranspose_mul _ Aᴴ,
    trace_conjTranspose,datum,datum,← State.mean_star,conjTranspose_mul,p.herm.eq,
    ← embed_star,conjTranspose_conjTranspose,(p.comm _).eq]

lemma solve (h : ρ.Faithful) (p : Signal e Z) :
    ∃ F : Op κ, F.IsHermitian ∧ Equation ρ Z e F := by
  obtain ⟨F,b,a⟩ := lyapunov (State.onAlgebra_faithful h e) (p.datum_herm ρ)
  refine ⟨F,b,fun A => ?_⟩
  have t := congrArg (fun W => trace (W*A)) a
  dsimp only at t
  rw [Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,Matrix.mul_assoc,
    Matrix.mul_assoc F,trace_mul_comm F,Matrix.mul_assoc,datum] at t
  rw [← map_mul,← map_mul,← State.onAlgebra_mean,← State.onAlgebra_mean]
  exact t

lemma Equation.symmetric (d : Equation ρ Z e F) (A : Op κ) (a : Commute A F) :
    ρ.mean (Z * e A) = ρ.mean (e F * e A) := by
  have t := d A
  rw [(a.map e).eq] at t
  linear_combination -t / 2

end Contraction
end Gibbs
