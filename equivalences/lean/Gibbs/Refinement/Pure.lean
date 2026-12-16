import Gibbs.Refinement.Continuous

/-! # Peeling off a pure marginal leaves a pure state -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {ρ σ : State μ} {τ : State κ} {ξ : State (μ × κ)}

lemma pure_rotate {V : Op μ} (p : Pure ρ) (u : V ∈ unitary _) : Pure (ρ.conjBy u) := by
  obtain ⟨x,h⟩ := p
  refine ⟨V*x,?_⟩
  rw [Renders,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc V x,
    show x*xᴴ = ρ.mat from h,State.mat,State.mat,State.eval_conjBy]

lemma amplitude {x : Ket μ} (h : Renders x ρ) : ∃ i, x i () ≠ 0 := by
  by_contra! v
  have a : x = 0 := by ext i t : 1; cases t; exact v i
  have m := h.unit
  simp [unitVec,a] at m

lemma pure_right (p : Pure ρ) (q : Pure (ρ.prod τ)) : Pure τ := by
  obtain ⟨x,h⟩ := p
  obtain ⟨u,a⟩ := q
  obtain ⟨i,b⟩ := amplitude h
  let y : Ket κ := Matrix.of fun j _ => (x i ())⁻¹ * u (i,j) ()
  refine ⟨y,?_⟩
  rw [Renders,State.prod_mat,← show x*xᴴ = ρ.mat from h] at a
  rw [Renders]
  ext j l : 1
  have t := congrArg (fun X => X (i,j) (i,l)) a
  simp only [kronecker_apply,mul_apply,Fintype.sum_unique,conjTranspose_apply] at t
  simp only [y,mul_apply,Fintype.sum_unique,Matrix.of_apply,conjTranspose_apply,StarMul.star_mul,star_inv₀]
  calc
    _ = (x i ())⁻¹ * (u (i,j) () * star (u (i,l) ())) * (star (x i ()))⁻¹ := by ring
    _ = τ.mat j l := by
      have k : star (x i default) ≠ 0 := by simpa using b
      rw [t]
      field_simp

lemma separate_pure (p : Pure ρ) (q : Pure ξ)
    (h : Within (ξ.onAlgebra (leftOp μ κ)) ρ 0) :
    ∃ τ : State κ, Pure τ ∧ ξ.mat = (ρ.prod τ).mat := by
  let τ := ξ.onAlgebra (rightOp μ κ)
  have t : Within ξ (ρ.prod τ) 0 := by
    apply tensor_states
    intro X Y
    rw [State.prod_mean,← Register.left_right,(Register.lr μ κ X Y).eq,
      pure_factor p h (fun Z => (Register.lr μ κ Z Y).symm),mul_comm]
    exact congrArg (fun z => ρ.mean X * z) (ξ.onAlgebra_mean (rightOp μ κ) Y).symm
  have a := mean_mat (same_tests t)
  exact ⟨τ,pure_right p (pass_pure q a),a⟩

end Refinement
end Gibbs
