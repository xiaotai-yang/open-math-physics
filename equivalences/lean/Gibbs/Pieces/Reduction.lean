import Gibbs.Pieces.Product

/-! # Compression of Hermitian tests in the KMS pairing -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pieces
open Feedback Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {β : State ι} {X Y Z : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ} {n k d : ℕ}
  {e : Op ι →⋆ₐ[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
variable {X₀ : Op κ}

lemma pullback (f : Op κ →⋆ₐ[ℂ] Op μ) (p : ρ.Faithful) (x : X.IsHermitian)
    (u : ‖X‖ ≤ 1) :
    ∃ Z : Op κ, ‖Z‖ ≤ 1 ∧ Z.IsHermitian ∧
      ∀ Y, m (ρ.onAlgebra f).mat Z Y = m ρ.mat X (f Y) := by
  let Q := root ρ.mat
  have a : (1+X).PosSemidef := by
    simpa using (sub_nonneg.mpr (order_upper x.neg (by simpa using u))).posSemidef
  have b : (1-X).PosSemidef := (sub_nonneg.mpr (order_upper x u)).posSemidef
  have l := compress_pos f (a.mul_mul_conjTranspose_same Q)
  have r := compress_pos f (b.mul_mul_conjTranspose_same Q)
  have k : Qᴴ = Q := root_star _
  have j : Q*Q = ρ.mat := square ρ.psd
  rw [k,Matrix.mul_add,mul_one,Matrix.add_mul,j,compress_add,Alignment.algebra_mat] at l
  rw [k,Matrix.mul_sub,mul_one,Matrix.sub_mul,j,compress_sub,Alignment.algebra_mat] at r
  obtain ⟨Z,z,y,g⟩ := normalize_order (Flux.faithful (State.onAlgebra_faithful p f)) l r
  refine ⟨Z,z,y,fun Y => ?_⟩
  rw [g,compress_trace,m,Skew.pair,x.eq,←Matrix.mul_assoc X,trace_mul_cycle X]
  simp only [Q,Matrix.mul_assoc]

end Gibbs.Pieces
