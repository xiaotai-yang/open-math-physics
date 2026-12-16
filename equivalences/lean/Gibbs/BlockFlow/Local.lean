import Gibbs.BlockFlow.Total

/-! # Local bounds for the linear error and the derivative of a square -/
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

def crossCost (d q : ℕ) (r a : ℝ) := total d r a * unitCost d q
def squareCost (d q : ℕ) (r a : ℝ) := 2 * (pushFee d q a + crossCost d q r a)

lemma crossCost_nn (d q : ℕ) (r a : ℝ) : 0 ≤ crossCost d q r a :=
  mul_nonneg (total_nn _ _ _) (unitCost_pos _ _).le

lemma squareCost_nn (d q : ℕ) (r : ℝ) (v : 0 < a) : 0 ≤ squareCost d q r a :=
  mul_nonneg (by norm_num) (add_nonneg (pushFee_pos _ _ v).le (crossCost_nn _ _ _ _))

theorem cross [Nonempty κ] (e : Reach.Estimates F (depth d q) r a)
    (k : H ∈ F) (z : Lift.Amplitude R P) (s : Shape q χ) (h : Reading H P q χ)
    (t : Tiny (Layout.data d) x (depth d q) b B₁) (m : B₁ * (reference H).mat = 0) :
    trNorm (remainder H R.mat B₁ 1) ≤ crossCost d q r a * b * χ x^2 := by
  have g := Moment.nonneg t
  have j := unitCost_pos d q
  exact (remainder_bound (B₂:=1) e k (by positivity : 0 ≤ unitCost d q * b * χ x^2)
    (fun u l => extra_cross z s h t u m l)).trans_eq (by unfold crossCost;ring)

theorem square [Nonempty κ] (e : Reach.Estimates F (depth d q) r a)
    (k : H ∈ F) (z : Lift.Amplitude R P) (s : Shape q χ) (h : Reading H P q χ)
    (t : Tiny (Layout.data d) x (depth d q) b B₁) (m : B₁ * (reference H).mat = 0) :
    trNorm (change H R.mat (block κ B₁ B₁)) ≤ b^2 * (squareCost d q r a * χ x^2) := by
  have j := unitCost_pos d q
  have u := remainder_bound e k (by positivity : 0 ≤ 2 * unitCost d q * b^2 * χ x^2)
    (B₁:=B₁) (B₂:=B₁) (R:=R) (x:=x) (fun v l => extra_square z s h t v m l)
  have i : length P B₁ ≤ b * χ x := h (Moment.lower t (broad d q)) m
  have g : length P (push H B₁) ≤ pushFee d q a * b * χ x :=
    h (small_push (lower e (deep d q)) k (Moment.lower t (deep d q))) (push_vanish m)
  have l := (bound z (push H B₁) B₁).trans
    (mul_le_mul g i (matHsNorm_nonneg _) ((matHsNorm_nonneg _).trans g))
  have n := (bound z B₁ (push H B₁)).trans
    (mul_le_mul i g (matHsNorm_nonneg _) ((matHsNorm_nonneg _).trans i))
  rw [motion]
  exact (trNorm_add_le _ _).trans
    ((add_le_add ((trNorm_add_le _ _).trans (add_le_add l n)) u).trans_eq
      (by unfold squareCost crossCost;ring))


end Gibbs.BlockFlow
