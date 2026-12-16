import Gibbs.LogScale.Residual

/-! # Domination by any fixed power costs at most a linear distance -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ReverseCell
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ} {R : H.sites → Op μ} {j : H.sites × Axis}

def factor (a : ℝ) (p q : ℕ) := 3+2*(a+(↑(q+p):ℝ))

lemma factor_nn (z : 0 ≤ a) (p q : ℕ) : 0 ≤ factor a p q := by unfold factor;positivity

lemma log_le (z : 0 ≤ a) (r : 1 ≤ t) (p q : ℕ) :
    3+log (((1+a)*t^(q+p))^2) ≤ factor a p q * t := by
  have e := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a)
  have v : 0 < t := lt_of_lt_of_le zero_lt_one r
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos v)
    (Nat.cast_nonneg (q+p) (α:=ℝ))
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,factor]
  push_cast
  push_cast at h
  nlinarith only [e,h,r,mul_le_mul_of_nonneg_left r z, show (0:ℝ) ≤ q+p by positivity]

lemma control (z : 0 ≤ a) (s : 1 ≤ q) (x y : Site d) (p : ℕ) :
    3+log (((1+a)*width x y^(q+p))^2) ≤ factor a p q * (width x y^q)^2 := by
  have t : 1 ≤ width x y := le_trans (by norm_num) (Weight.three x y)
  apply (log_le z t p q).trans
  rw [←pow_mul]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [pow_one] using (pow_le_pow_right₀ t (show 1 ≤ q*2 by omega)))
    (factor_nn z _ _)

end Gibbs.ReverseCell
