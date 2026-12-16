import Gibbs.Weighted.Theorem
import Gibbs.ChangeLevel.Loss

/-! # A common left multiplier can be included before frequency binning -/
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

lemma finite (D : Energy ι) (P : Op ι)
    (f : Op (ι × ι) →⋆ₐ[ℂ] Op μ) (W : Op μ) :
    Integrable (fun v => (W*jump D P f v)ᴴ * (W*jump D P f v)) := by
  simpa only [conjTranspose_mul,Matrix.mul_assoc] using Flux.finite D P f (Wᴴ*W)

lemma bessel (B : Binning.Bins r δ) (D : Energy ι) (P : Op ι)
    (f : Op (ι × ι) →⋆ₐ[ℂ] Op μ) (W : Op μ) :
    ∑ u ∈ B.points, (W * f (Binning.packet B D P u))ᴴ * (W * f (Binning.packet B D P u)) ≤
      ∫ v, (W * jump D P f v)ᴴ * (W * jump D P f v) := by
  let T := ((LinearMap.mulLeft ℂ W).comp f.toLinearMap).toContinuousLinearMap
  have h (u : ℝ) : W * f (Binning.packet B D P u) =
      ∫ v in B.cell u, W * jump D P f v :=
    (T.integral_comp_comm (Binning.row_int D P).integrableOn).symm
  simp_rw [h]
  exact Binning.bessel B (T.integrable_comp (Binning.row_int D P)) (finite _ _ _ _)
    (Binning.volume_finite B) (Binning.volume_le B)

end Gibbs.Start
