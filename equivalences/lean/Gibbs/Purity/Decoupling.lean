import Gibbs.Purity.Domination
import Gibbs.Purity.Tests

/-! # One test works for all input states and all memories -/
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
variable {α ν : Type*} [Fintype α] [DecidableEq α] [Fintype ν] [DecidableEq ν]
  {P : Op α} {T : Matrix α μ ℂ} {σ : State ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {r : Op ι →⋆ₐ[ℂ] Op α}
open Contraction
universe w

def Decouples (f : Op ι →⋆ₐ[ℂ] Op μ) (σ : State ι) (F : Op μ) :=
  ∀ {ν : Type w} [Fintype ν] [DecidableEq ν] (ω : State (μ × ν)),
    Within (ω.onAlgebra (levels ν f)) (σ.prod (ω.onAlgebra (rightOp μ ν)))
      (4*Real.sqrt (ω.mean (leftOp μ ν F)).re) ∧
    ∀ A, Effect A → (ω.mean (levels ν f A)).re = 0 →
      ((σ.prod (ω.onAlgebra (rightOp μ ν))).mean A).re ≤ 2*(ω.mean (leftOp μ ν F)).re

lemma lift_effect (e : Op ι →⋆ₐ[ℂ] Op μ) {X : Op ι} (p : Effect X) : Effect (e X) :=
  ⟨Channel.embed_positive e p.1,(embed_norm e X).trans p.2⟩

lemma Compression.decouples (k : Compression f r σ P T) :
    Decouples f σ (1-accepts P T) := by
  intro ν _ _ ω
  have x := lift_effect (leftOp μ ν) k.effect
  rw [map_sub,map_one] at x ⊢
  constructor
  · rw [show (4:ℝ)=2*2 by norm_num,mul_assoc]
    apply effect_tests
    intro A a
    have s := gentle ω x (lift_effect (levels ν f) a)
    rw [sub_sub_cancel] at s
    rw [State.onAlgebra_mean]
    exact s.trans (add_le_add_left (k.dominate ω a.1) _)
  · intro A a h
    have s := gentle_zero ω x (lift_effect (levels ν f) a) h
    rw [sub_sub_cancel,← show levels ν f (1 - A) = 1 - levels ν f A by rw [map_sub,map_one]] at s
    have j := s.trans (k.dominate ω (smaller a.1 a.2))
    rw [State.mean_diff (σ.prod _),State.mean_one,Complex.sub_re,Complex.one_re] at j
    linarith

end Purity
end Gibbs
