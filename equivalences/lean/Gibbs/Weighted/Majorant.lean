import Gibbs.Weighted.Charge

/-! # Separate the frequency integral from the spatial profile -/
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

def fee (p q : ℕ) (c a : ℝ) :=
  (3+c^2)*a^2 * (3^(q+p+q))^2 * 4

lemma fee_nn (p q : ℕ) (c a : ℝ) : 0 ≤ fee p q c a := by unfold fee;positivity

lemma major (t₀ : 0 ≤ ε) (h : 0 < r) (b₀ : Site d → ℝ) (x : Site d)
    (c a u : ℝ) (p q : ℕ) :
    (3+c^2)*(a*Reach.envelope r u)^2 * scaleAt b₀ (q+p+q) x ε x ^ 2 ≤
      fee p q c a * (b₀ x^2+ε) * Reach.envelope r u := by
  let w := Reach.envelope r u
  have f : w^2 ≤ 2*w := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Reach.at_most h u) (Reach.pos r u).le
  have e : (b₀ x+√ε)^2 ≤ 2*(b₀ x^2+ε) := by
    nlinarith only [sq_nonneg (b₀ x - √ε),Real.sq_sqrt t₀]
  have g := mul_le_mul f e (sq_nonneg _) (mul_nonneg (by norm_num) (Reach.pos r u).le)
  have s : Weight.width x x = 3 := by simp [Weight.width,Weight.same]
  rw [scaleAt,s,fee]
  exact le_trans (le_of_eq (by unfold w;ring))
    ((mul_le_mul_of_nonneg_left g
      (show 0 ≤ (3+c^2)*a^2 * (3^(q+p+q))^2 by positivity)).trans_eq (by unfold w;ring))

end Gibbs.Weighted
