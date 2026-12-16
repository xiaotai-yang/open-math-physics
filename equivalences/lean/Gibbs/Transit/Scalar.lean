import Gibbs.Transit.Trajectory

/-! # Integrate four genuine derivatives, including the endpoint at zero -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transit
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError TraceDual MovingMetric
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
variable {P : Matrix (H.Space × κ) (H.Space × ν) ℂ} {ρ : State (H.Space × κ)}
  {σ : State κ} {R : State (Block H × κ)} {L : H.sites → Op (Block H)}
  {D : H.sites → Op (H.Space × κ)} {T : H.sites → Op (H.Space × ν)}
  {B : Binning.Bins r δ} {M₀ : Op (Block H × κ)}
  {χ : Site d → ℝ}
  {B₁ B₂ : Op (Block H)}
variable {J₀ : Op (Block H × κ)} {j : Axis}
variable {Ξ : ℝ → State (Block H × κ)} {l : Data S}

open Set ChangeLevel

lemma integrate {x y : ℝ} {f g h l : ℝ → ℝ} (p : 0 ≤ t) (z : 0 ≤ c)
    (r : ∀ s, 0 ≤ s → ChangeLevel.Rates f g h l c s)
    (u : ∀ s, 0 ≤ s → f s ≤ f 0)
    (v : ∀ s, 0 ≤ s → 0 ≤ g s ∧ 0 ≤ h s ∧ 0 ≤ l s)
    (i : g 0 ≤ a*l 0) (j : h 0 ≤ b*x) (k : l 0 ≤ y*x)
    (m : 0 ≤ a) (n : 0 ≤ b) :
    f 0 - f t ≤ (exp (5*c*t) * (b + (2*a+b+1)*y)) * x := by
  have w : ContinuousOn (ChangeLevel.total f g h l) (Icc 0 t) := by
    intro s b
    obtain ⟨_,_,_,_,_,r₁,r₂,r₃,r₄,_⟩ := r s b.1
    exact ((((r₁.const_sub (f 0)).add (r₂.const_mul 2)).add r₃).add r₄).continuousAt.continuousWithinAt
  have j' := j.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (v 0 le_rfl).2.2) n)
  have l₀ (s) (q : s ∈ Ioc 0 t) :=
    And.intro (u s q.1.le) (And.intro (v s q.1.le).1 (And.intro (v s q.1.le).2.1 (r s q.1.le)))
  obtain ⟨a₁,a₂,a₃⟩ := v t p
  apply (ChangeLevel.loss z w p l₀ a₁ a₂ a₃ i j').trans
  rw [mul_assoc (exp _),add_mul _ (_ * y),mul_assoc _ y]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left k (by positivity))) (exp_pos _).le


end Gibbs.Transit
