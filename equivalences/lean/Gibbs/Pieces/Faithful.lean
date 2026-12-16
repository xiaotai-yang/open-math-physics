import Gibbs.Pieces.Replace

/-! # Replacing a factor by a faithful state preserves faithfulness -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pieces
open Feedback Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {β : State ι} {X Y Z : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ} {n k d : ℕ}
  {e : Op ι →⋆ₐ[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
lemma criterion (h : ∀ X, σ.mean (Xᴴ*X) = 0 → X = 0) : σ.Faithful := by
  intro i
  by_contra! u
  have e := le_antisymm u (σ.pos i)
  let A : Op μ := Matrix.single i i 1
  have p : Aᴴ*A = A := by simp [A,conjTranspose_single,single_mul_single_same]
  have z : σ.mean ((A*σ.Uᴴ)ᴴ * (A*σ.Uᴴ)) = 0 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc,
      Matrix.mul_assoc σ.U _ A,p,State.mean_diag]
    simp only [←Matrix.mul_assoc,State.star_mul_U,one_mul]
    simp only [Matrix.mul_assoc,State.star_mul_U,mul_one]
    simp [A,Matrix.single_apply,e]
  have s := congrArg (fun W => W*σ.U) (h _ z)
  simp only [Matrix.mul_assoc,State.star_mul_U,mul_one,zero_mul] at s
  simpa [A] using congrArg (fun W => W i i) s

lemma keeps_positive (p : ρ.Faithful) (b : β.Faithful) (g : Push (replace e β) ρ σ) :
    σ.Faithful := by
  apply criterion
  intro X u
  let V := fun i => e (element β i)
  have a (i : ι × ι) : 0 ≤ ρ.mean ((X*V i)ᴴ * (X*V i)) :=
    ρ.mean_nonneg (posSemidef_conjTranspose_mul_self _)
  have z : ∑ i, ρ.mean ((X*V i)ᴴ * (X*V i)) = 0 := by
    rw [g,replace_apply,reset,sum_mean] at u
    simpa only [V,conjTranspose_mul,Matrix.mul_assoc] using u
  have s (i : ι) : X * V (i,i) = 0 :=
    mean_square_zero p ((sum_eq_zero_iff_of_nonneg (fun i _ => a i)).mp z _ (mem_univ _))
  have l : X * e (root β.mat) = 0 := by
    rw [root_eval,←mul_one (β.eval _),←Matrix.sum_single_one,
      Matrix.mul_sum,map_sum,Matrix.mul_sum]
    exact sum_eq_zero fun i _ => s i
  apply ((invertible (Flux.faithful b)).map e).mul_right_cancel
  rw [l,zero_mul]

end Gibbs.Pieces
