import Gibbs.Purity.Reference
import Gibbs.Contraction.Effects

/-! # A subnormalized test with a prescribed output on one register -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace Purity
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

structure Compression (f : Op ι →⋆ₐ[ℂ] Op μ) (r : Op ι →⋆ₐ[ℂ] Op α)
    (σ : State ι) (P : Op α) (T : Matrix α μ ℂ) : Prop where
  proj : Projection P
  inside : ∀ A, P * r A * P = σ.mean A • P
  intertwines : ∀ A, T * f A = r A * T
  bound : ‖T‖ ≤ 1

def accepts (P : Op α) (T : Matrix α μ ℂ) := Tᴴ * P * T

variable {P : Op α} {T : Matrix α μ ℂ} {σ : State ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {r : Op ι →⋆ₐ[ℂ] Op α}

omit [Fintype μ] [DecidableEq μ] [DecidableEq α] in
lemma gram_accepts (h : Projection P) (T : Matrix α μ ℂ) :
    (P*T)ᴴ * (P*T) = accepts P T := by
  rw [accepts,conjTranspose_mul,h.herm.eq,← Matrix.mul_assoc,Matrix.mul_assoc _ P P,h.sq]

lemma Compression.positive (k : Compression f r σ P T) : (accepts P T).PosSemidef :=
  k.proj.pos.conjTranspose_mul_mul_same _

lemma Compression.failed (k : Compression f r σ P T) : (1-accepts P T).PosSemidef := by
  rw [← gram_accepts k.proj]
  exact gram_small ((Matrix.l2_opNorm_mul P T).trans
    (mul_le_one₀ k.proj.bound (norm_nonneg _) k.bound))

lemma Compression.good (k : Compression f r σ P T) : ‖accepts P T‖ ≤ 1 :=
  from_positive k.positive k.failed

lemma Compression.effect (k : Compression f r σ P T) :
    Contraction.Effect (1-accepts P T) := by
  refine ⟨k.failed,from_positive k.failed ?_⟩
  rw [sub_sub_cancel]
  exact k.positive

lemma compressed_commutes {g : Op κ →⋆ₐ[ℂ] Op μ} {s : Op κ →⋆ₐ[ℂ] Op α}
    (w : ∀ A, T*g A = s A*T) (h : ∀ A, Commute P (s A)) :
    Fixed g (1-accepts P T) := by
  intro A
  refine (Commute.one_left _).sub_left ?_
  have f := congrArg Matrix.conjTranspose (w Aᴴ)
  rw [conjTranspose_mul,conjTranspose_mul,← embed_star,← embed_star,
    conjTranspose_conjTranspose] at f
  rw [accepts,Commute,SemiconjBy,Matrix.mul_assoc,w,← Matrix.mul_assoc,
    Matrix.mul_assoc Tᴴ P,(h A).eq,← Matrix.mul_assoc,← f]
  simp only [Matrix.mul_assoc]

end Purity
end Gibbs
