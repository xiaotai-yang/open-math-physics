import Gibbs.Grow.Differential

/-! # Integrating an observable inequality along any amplified flow -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Grow
open Alignment Double Register Direct Purity CompactChange Rotation Sandwich Weight
open Smear Nearest
variable {d p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {C K b c a r u v : ℝ} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {U : Op (Block H × G.V H.sites)}
  {τ : State (G.V H.sites)} {M : H.sites → Op (Block H)} {ρ : State (Block H)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

variable {L : Generator μ} {A : Op μ} {t : ℝ}

def watch (L : Generator μ) (S : State μ) (A : Op μ) (t : ℝ) :=
  wt S (flow L t A)

lemma differentiates (L : Generator μ) (S : State μ) (A : Op μ) (t : ℝ) :
    HasDerivAt (watch L S A) (watch L S (L A) t) t := by
  have c : Commute L (flow L t) := Ordered.evo_comm _ _
  have v := DFunLike.congr_fun c.eq A
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply] at v
  have h := observed_deriv L S.meanMap A t
  rw [v] at h
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem evolve (k : ∀ ρ, wt ρ (L A) ≤ K * wt ρ A)
    {S : State μ} {R : ℝ → State μ} (h : Decay.Run L S R) (e : 0 ≤ t) :
    wt (R t) A ≤ exp (K*t) * wt S A := by
  have l (s : ℝ) (g : 0 ≤ s) (B : Op μ) : watch L S B s = wt (R s) B :=
    congrArg Complex.re (h.map s g B).symm
  have c : Continuous (watch L S A) :=
    continuous_iff_continuousAt.mpr fun s => (differentiates _ _ _ s).continuousAt
  have y := Decay.integrating (α:=-K) e c.continuousOn (fun s g =>
    ⟨_,_,differentiates L S A s,by
      rw [l s g.1.le,l s g.1.le,neg_mul]
      exact neg_le_neg (k _),rfl,fun _ _ => le_rfl⟩)
  rwa [l t e,l 0 le_rfl,h.start,neg_neg] at y

theorem memory (k : ∀ ρ, wt ρ (L A) ≤ K * wt ρ A)
    {S : State (μ × κ)} {R : ℝ → State (μ × κ)}
    (h : Decay.Run (amplify L κ) S R) (e : 0 ≤ t) :
    wt (R t) (leftOp μ κ A) ≤ exp (K*t) * wt S (leftOp μ κ A) := by
  refine evolve (A:=leftOp μ κ A) (fun ρ => ?_) h e
  have j := k (ρ.onAlgebra (leftOp μ κ))
  rw [wt,wt,State.onAlgebra_mean,State.onAlgebra_mean,left_test,left_test] at j
  rw [left_test,amplify_tensor]
  exact j


end Gibbs.Grow
