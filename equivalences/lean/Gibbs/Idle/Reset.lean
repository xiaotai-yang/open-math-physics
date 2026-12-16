import Gibbs.Idle.Trajectory

/-! # The reset certificate for every idle spin -/
noncomputable section
open Finset Real MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Idle
open Alignment Purity CompactChange Double CkgGap Layer
variable {d n : ℕ} {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {C P A : Op μ} {W : Op (μ × μ)} {S : State μ}
  {z y : K.sites} {j : Axis} {t : ℝ} {ρ : State (H.Space × κ)} {σ : State κ}
  {R : State (Block K × κ)} {Ξ : ℝ → State (Block K × κ)}
  {Λ : Region n} {x : Λ}
open Rotation

def extra (K : Sample n) (I : Region n) :=
  univ.filter fun z : K.sites => z.val ∉ I

lemma extra_iff {I : Region n} : z ∈ extra K I ↔ z.val ∉ I := by
  simp [extra]

lemma fixed (h : Free K z) (σ : State κ) :
    Push (amplify (twirl z) κ) (K.target.prod σ) (K.target.prod σ) := by
  have g (j : Axis) :
      Push (pinch (onsite K.sites (z,j) ⊗ₖ (1 : Op κ))) (K.target.prod σ) (K.target.prod σ) := by
    apply mean_pinch
    · rw [←mul_kronecker_mul,onsite_square,Matrix.one_mul,one_kronecker_one]
    have e : Commute (onsite K.sites (z,j)) K.target.mat := density (h j)
    rw [State.prod_mat,Commute,SemiconjBy,←mul_kronecker_mul,←mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul,e.eq]
  rw [twirl_mul,amplify_mul,amplify_pinch,amplify_pinch]
  exact (g 2).comp (g 0)

theorem reset (w : Copy H K φ) : Scatter.Idle K (extra K (H.sites.map φ)) where
  vacuum _ g := vacuum (w.free (extra_iff.mp g))
  fixed _ _ _ σ _ g := fixed (w.free (extra_iff.mp g)) σ


end Gibbs.Idle
