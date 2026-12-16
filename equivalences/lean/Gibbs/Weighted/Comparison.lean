import Gibbs.Weighted.Frequency

/-! # Sum the same comparison before and after adding a skew contribution -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Weighted
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}

structure Comparison (rate square extra cost : ℝ) : Prop where
  lower : 2*square ≤ rate+cost
  upper : rate ≤ 2*square+extra+cost

lemma Comparison.weaken (h : Comparison s t u v) (e : v ≤ b) :
    Comparison s t u b :=
  ⟨h.lower.trans (by gcongr),h.upper.trans (by gcongr)⟩

lemma Comparison.correct (h : Comparison s t u v) (e : |a| ≤ b) :
    Comparison (s+2*a) t u (v+2*b) := by
  obtain ⟨l,k⟩ := abs_le.mp e
  exact ⟨by linarith only [l,h.lower],by linarith only [k,h.upper]⟩

lemma Comparison.sum {I : Type} [Fintype I] {w x y z : I → ℝ}
    (h : ∀ i, Comparison (w i) (x i) (y i) (z i)) :
    Comparison (∑ i, w i) (∑ i, x i) (∑ i, y i) (∑ i, z i) := by
  constructor
  · rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).lower
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (h i).upper

def squares (D : Op μ) (N : Op κ) (Y : Matrix μ κ ℂ) (J : ℝ → Op (μ × κ)) :=
  ∫ u, squareAt D N Y (J u)

def extra (D : Op μ) (Y : Matrix μ κ ℂ) (J : ℝ → Op (μ × κ)) :=
  ∫ u, surplus D Y (J u)

def rate (m : Op μ) (Y : Matrix μ κ ℂ) (J : ℝ → Op (μ × κ)) :=
  2 * (∫ u, current (vec Y) (testOp m Y) (J u))

end Gibbs.Weighted
