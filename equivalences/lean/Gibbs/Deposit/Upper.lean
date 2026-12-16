import Gibbs.Deposit.Static

/-! # Control physical entropy production by the moving metric and the surplus -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Deposit
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Weighted ApplyWeight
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
  {U₀ : H.sites → Op (H.Space × κ)}

def charge (b : Constants S) (H : Sample d) (Q V J E ε : ℝ) :=
  2 * (jumpFee b * (Q+V+ApplyWeight.overhead S * amount S H E ε)) +
    (J + expense S * Weighted.coeff S * E) + b.cost * amount S H E ε

lemma with_noise [Nonempty κ] [Nonempty ν] (b : Constants S)
    (k : H ∈ F) (t₀ : Reduction.Ready w₀ U τ S.A S.c)
    (m : ∀ i : H.sites, Direct.Readout w₀ U τ i.val (L i))
    (y : ρ.mat = P*Pᴴ) (j : ρ.Faithful) (o : σ.Faithful) (z : Lift.Amplitude R P)
    (a : Start.Covers S.bins H (leftOp H.Space κ) (leftOp H.Space ν) P U₀)
    (u : ∀ i, atSite H κ i R.mat ≤ U₀ i) (η : 0 < ε) :
    production H σ ρ ≤ charge b H
      (Start.potential S.bins H (leftOp H.Space κ) (leftOp H.Space ν) P U₀)
      (∑ i, Envelope.mass (U₀ i)) (∑ i, term H R (P*Pᴴ) U₀ i) (Grow.energy L R) ε := by
  obtain ⟨D,T,l,p⟩ := b.physical k t₀ m y j o z η
  have c := Flux.faithful j
  rw [y] at c
  have f := jumps l k RealForm.left η.le b a c
  have r := (change z c (fun i => (l i).row.lower) u).trans
    (add_le_add_right (combined l b.order) _)
  rw [←Grow.amplitude t₀ m z] at f r
  exact p.upper.trans (add_le_add_left
    (add_le_add (mul_le_mul_of_nonneg_left f (by norm_num)) r) _)

end Gibbs.Deposit
