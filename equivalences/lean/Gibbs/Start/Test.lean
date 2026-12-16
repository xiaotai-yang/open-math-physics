import Gibbs.Start.Weight

/-! # The same Bessel estimate for squared norms on arbitrary rectangular amplitudes -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Start
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux Weighted Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ}

omit [DecidableEq μ] [DecidableEq κ] in
lemma monotone (Y : Matrix μ κ ℂ) {A D : Op (μ × κ)} (e : A ≤ D) :
    Flux.sample (vec Y) (vec Y) A ≤ Flux.sample (vec Y) (vec Y) D := by
  have h := pair_mono e Y
  rw [←vec_pair,←vec_pair Y (Shift.act D Y),Shift.vec_act,Shift.vec_act] at h
  exact h

lemma eval (Y : Matrix μ κ ℂ) (D : Op μ) (T : Op κ) (A : Op (μ × κ)) :
    Flux.sample (vec Y) (vec Y) ((root D T * A)ᴴ * (root D T * A)) =
      squareAt D T Y A := by
  rw [test_gram,diag_pair,Flux.transport,squareAt,Shift.act_mul]

theorem squares_le (B : Binning.Bins r δ) (L : Energy ι) (P : Op ι)
    (f : Op (ι × ι) →⋆ₐ[ℂ] Op (μ × κ)) (Y : Matrix μ κ ℂ) (D : Op μ) (T : Op κ) :
    ∑ u ∈ B.points, squareAt D T Y (f (Binning.packet B L P u)) ≤
      squares D T Y (jump L P f) := by
  have z := monotone Y (bessel B L P f (root D T))
  rw [map_sum,←ContinuousLinearMap.integral_comp_comm _ (finite L P f (root D T))] at z
  simpa only [eval] using z

end Gibbs.Start
