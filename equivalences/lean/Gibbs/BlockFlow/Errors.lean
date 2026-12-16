import Gibbs.BlockFlow.Combination

/-! # The two choices of second factor -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.BlockFlow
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

lemma extra_square [Nonempty κ] (z : Lift.Amplitude R P) (s : Shape q χ) (h : Reading H P q χ)
    (t : Tiny (Layout.data d) x (depth d q) b B₁)
    (u : Tiny (Layout.data d) y (depth d q) a B₂)
    (k : B₁ * (reference H).mat = 0) (l : B₂ * (reference H).mat = 0) :
    trNorm (extra R.mat B₁ B₁ B₂) ≤
      a^2 * (2 * unitCost d q * b^2 * χ x^2 * w (step d) x y) := by
  have r := comm h t u k l
  obtain ⟨e,f⟩ := both_products s h t u k l
  have m := product_bound q x y (matHsNorm_nonneg _) (matHsNorm_nonneg _) r e
  have n := product_bound q x y (matHsNorm_nonneg _) (matHsNorm_nonneg _) r f
  rw [mul_comm (length P (Lift.bracket _ _))] at n
  rw [extra]
  exact (trNorm_add_le _ _).trans
    ((add_le_add ((bound z _ _).trans m) ((bound z _ _).trans n)).trans_eq (by ring))

lemma extra_cross [Nonempty κ] (z : Lift.Amplitude R P) (s : Shape q χ) (h : Reading H P q χ)
    (t : Tiny (Layout.data d) x (depth d q) b B₁)
    (u : Tiny (Layout.data d) y (depth d q) a B₂)
    (k : B₁ * (reference H).mat = 0) (l : B₂ * (reference H).mat = 0) :
    trNorm (extra R.mat B₁ 1 B₂) ≤
      a^2 * (unitCost d q * b * χ x^2 * w (step d) x y) := by
  have r := comm h t u k l
  have e : length P B₂ ≤ 1*(a*(width x y ^ q * χ x)) := by
    rw [one_mul]
    exact (h (Moment.lower u (broad _ _)) l).trans
      (mul_le_mul_of_nonneg_left (s.near _ _) (Moment.nonneg u))
  have m := product_bound q x y (matHsNorm_nonneg _) (matHsNorm_nonneg _) r e
  have v : block κ (B₂*B₁) (Lift.bracket 1 B₂) R.mat = 0 := by
    simp [Lift.bracket,strip,remove]
  rw [extra,v,add_zero,Matrix.one_mul]
  rw [mul_one] at m
  exact (bound z _ _).trans m


end Gibbs.BlockFlow
