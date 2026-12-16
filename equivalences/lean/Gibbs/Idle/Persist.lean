import Gibbs.Idle.Separate
import Gibbs.Idle.Local
import Gibbs.Ordered.Hilbert
import Gibbs.Grow.Evolution

/-! # A Bell test passed initially stays passed in the presence of a memory -/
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

lemma weight_zero (v : Projection P) (h : wt S P ≤ 0) : P * S.mat = 0 := by
  have m := wt_norm S v
  rw [←Ordered.flat_norm,h.antisymm (wt_nonneg S v),Real.sqrt_zero,norm_eq_zero] at m
  have g : P * S.eval sqrt = 0 := by
    ext i j : 1
    exact congrArg (fun x : Ordered.E (μ × μ) => x (i,j)) m
  rw [←S.sqrt_square,←Matrix.mul_assoc,g,Matrix.zero_mul]

lemma monotone (h : Free K z) (S : State (Block K)) :
    wt S (Synthesis.sampler K (1-test z)) ≤ 0 * wt S (1-test z) := by
  have p : 0 ≤ Synthesis.sampler K (test z) := by
    rw [Synthesis.sampler,ContinuousLinearMap.sum_apply]
    refine sum_nonneg ?_
    rintro ⟨y,j⟩ _
    by_cases g : y = z
    · subst y
      exact positive h j
    exact (separate h (fun t => g (Subtype.ext t)) j).ge
  rw [map_sub,(Synthesis.doubled K).unit,zero_sub,wt,State.mean_neg,Complex.neg_re,zero_mul]
  exact neg_nonpos.mpr (Complex.nonneg_iff.mp (S.mean_nonneg
    (Matrix.nonneg_iff_posSemidef.mp p))).1

def Pass (z : K.sites) (R : State (Block K × κ)) :=
  leftOp (Block K) κ (test z) * R.mat = R.mat

lemma persist (h : Free K z) (y : Decay.Run (amplify (Synthesis.sampler K) κ) R Ξ)
    (w : R.mean (leftOp (Block K) κ (1-test z)) = 0) (g : 0 ≤ t) : Pass z (Ξ t) := by
  have b := Grow.memory (monotone h) y g
  rw [wt,wt,w,Complex.zero_re,mul_zero] at b
  have e := weight_zero (S:=Ξ t) ((projection h).other.embed (leftOp (Block K) κ)) b
  rw [map_sub,map_one,Matrix.sub_mul,Matrix.one_mul] at e
  exact (sub_eq_zero.mp e).symm


end Gibbs.Idle
