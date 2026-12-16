import Gibbs.ApplyWeight.Uniform

/-! # Integrate a squared jump bound with one exponential majorant -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ApplyWeight
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Information ReverseCell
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
  {D W : Op (μ × κ)}

def integralFee (r a : ℝ) := 2 * a^2 * DecaySpace.mass r

lemma integralFee_nn (r a : ℝ) : 0 ≤ integralFee r a :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (DecaySpace.mass_pos _).le

lemma integrate {F : ℝ → ℝ} (j : 0 < r) (l : 0 ≤ b) (p : Integrable F)
    (g : ∀ u, F u ≤ (a*Reach.envelope r u)^2 * b) :
    (∫ u, F u) ≤ integralFee r a * b := by
  have v : 0 ≤ 2*a^2*b := by positivity
  apply le_trans (b:=∫ u, 2*a^2*b * Reach.envelope r u)
  · apply integral_mono p ((Reach.finite j).const_mul _)
    intro u
    refine (g u).trans ?_
    have y := mul_le_mul_of_nonneg_right (Reach.at_most j u) (Reach.pos r u).le
    have t := mul_le_mul_of_nonneg_left y (mul_nonneg (sq_nonneg a) l)
    linarith only [t]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (DecaySpace.below r) v).trans_eq
    (by unfold integralFee;ring)

lemma seed [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g i.val ε X N)
    (k : H ∈ F) (v : RealForm g) (e : 0 ≤ ε) (s : step d ≤ q)
    (m : Start.Covers S.bins H f g Y R) (j : Axis)
    (u : Reach.Estimates F (Skew.demand d p q) r a) :
    Weighted.squares (Y*Yᴴ+X) (Yᴴ*Y+N) Y (Weighted.row H f g (i,j)) ≤
      integralFee r a * allowance S H f g Y R (S.profile t₀ h f g) ε i := by
  have z := Flux.seed H.energy (onsite_hermitian H.sites (i,j)) (tensorOp f g)
  exact integrate u.rate (allowance_nn _ _ _ _ _ _ _ _ _) (z.squares Y _ _) fun t =>
    one l k v e s m (Moment.lower (u.jump k i j t) (Weighted.order_le _ _ _)) (Weighted.kills H _ t)

end Gibbs.ApplyWeight
