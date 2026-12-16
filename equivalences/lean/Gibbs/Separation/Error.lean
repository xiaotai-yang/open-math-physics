import Gibbs.Separation.Mass

/-! # Applying the joint regression estimate to an interior test times a shell test -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Separation
open Contraction Recovery Planar
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ : ℝ}
variable {ω : State κ} {M : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {G P : Op ι}

variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {j : Op ι₁ →⋆ₐ[ℂ] Op ι₂} {k : Op ι₂ →⋆ₐ[ℂ] Op κ}

lemma response (h : Pair ω M f ν ρ) (e : Estimates ω M j k (f.comp g) G ε)
    (q : Layer j k (f.comp g)) (z : ∃ V, M = k (j V)) (b : M.IsHermitian)
    (d : G.IsHermitian) (c : Commute P G) (w : P - G*P = (δ:ℂ) • (1-P))
    (l : Effect P) (s : Signal g X) (t : Contraction.Remote j k (f X)) :
    ‖ρ.mean (X*g P) - (δ:ℂ)*(ω.mean (f X)-ω.mean (f (X*g P)))‖ ≤ 4 * √ε := by
  have o : Contraction.Remote j k (f (X*g P)) := by
    rw [map_mul]
    exact fun A => (t A).mul_left (q.distant P A)
  have y : (f (X*g P)).IsHermitian := by
    apply embed_hermitian
    rw [IsHermitian,conjTranspose_mul,s.herm.eq,(embed_hermitian g l.1.isHermitian).eq,
      (s.comm P).eq]
  have v : ‖f (X*g P)‖ ≤ 1 :=
    (embed_norm _ _).trans ((norm_mul_le _ _).trans
      (mul_le_one₀ s.bound (norm_nonneg _) ((embed_norm _ _).trans l.2)))
  have m : Commute M (f (X*g P)) := by
    obtain ⟨U,rfl⟩ := z
    exact (o U).symm
  have n : Commute (f (g G)) (f (X*g P)) := by
    rw [map_mul f X]
    exact ((s.comm G).symm.map f).mul_right ((c.symm.map g).map f)
  have a := e _ o y v
  change |(ω.mean ((M-f (g G)) * f (X*g P))).re| ≤ 4 * √ε at a
  rw [← commute_real ω (b.sub (embed_hermitian f (embed_hermitian g d))) y (m.sub_left n),
    Matrix.sub_mul,State.mean_diff,h.2] at a
  have i : f (g G) * f (X * g P) = f (X * g (G*P)) := by
    rw [map_mul g G,← map_mul f,← Matrix.mul_assoc,← (s.comm G).eq,Matrix.mul_assoc]
  have r : X*g P - X*g (G*P) = (δ:ℂ) • (X-X*g P) := by
    rw [← Matrix.mul_sub,← map_sub,w,map_smul,map_sub,map_one,Matrix.mul_smul,
      Matrix.mul_sub,Matrix.mul_one]
  rw [norm_sub_rev]
  refine le_trans (le_of_eq (congrArg norm ?_)) a
  rw [i,← State.mean_diff,← map_sub,← State.mean_smul,← map_smul,← r,
    map_sub,State.mean_diff]
  ring

end Gibbs.Separation
