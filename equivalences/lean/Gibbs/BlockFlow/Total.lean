import Gibbs.BlockFlow.Errors

/-! # Integrate each seed then sum by distance -/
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

def total (d : ℕ) (r a : ℝ) := 3 * ApplyWeight.integralFee r a * budget d

lemma total_nn (d : ℕ) (r a : ℝ) : 0 ≤ total d r a :=
  mul_nonneg (mul_nonneg (by norm_num) (ApplyWeight.integralFee_nn _ _)) (budget_pos _).le

lemma remainder_bound [Nonempty κ] (e : Reach.Estimates F (depth d q) r a) (k : H ∈ F)
    (g : 0 ≤ c)
    (v : ∀ {A : Op (Block H)} {y : Site d} {u : ℝ},
      Tiny (Layout.data d) y (depth d q) u A → A * (reference H).mat = 0 →
        trNorm (extra R.mat B₁ B₂ A) ≤ u^2 * (c * w (step d) x y)) :
    trNorm (remainder H R.mat B₁ B₂) ≤ total d r a * c := by
  let gain (j : H.sites × Axis) :=
    ∑ m, extra R.mat B₁ B₂ (Flux.finitePart H.energy (onsite H.sites j) m)
  have r₀ (i : H.sites) (j : Axis) :
      trNorm (gain (i,j)) ≤ ApplyWeight.integralFee r a * (c * w (step d) x i.val) :=
    integrated e.rate (mul_nonneg g (w_pos _ _ _).le) (extra R.mat B₁ B₂)
      (sum_extra _ _ _ _ _) (fun u => v (e.jump k i j u) (Weighted.kills H _ _))
  have w₀ := ApplyWeight.integralFee_nn r a
  apply (sum_norm univ gain).trans
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum fun i _ => axes (r₀ i)).trans
  rw [←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Weight.row _ _) g) w₀) (by norm_num : (0:ℝ) ≤ 3)).trans_eq
    (by unfold total;ring)


end Gibbs.BlockFlow
