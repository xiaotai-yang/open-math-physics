import Gibbs.Start.Cost

/-! # Compare the whole moving metric to the true weighted jump integral -/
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

variable {R D : H.sites → Op μ} {T : H.sites → Op κ}

lemma triple (H : Sample d) (z : H.sites → ℝ) (b : ℝ) :
    ∑ i : H.sites × Axis, b * (z i.1 ^2) = 3*b*(∑ i, z i ^2) := by
  simpa only [add_zero,mul_zero] using Weighted.triple H z b 0

def scale (S : Setup F p q) := 3*fee S * Weighted.coeff S

lemma scale_nn (S : Setup F p q) : 0 ≤ scale S :=
  mul_nonneg (mul_nonneg (by norm_num) (fee_nn _)) (sq_nonneg _)

lemma Covers.bound (m : Covers S.bins H f g Y R) (s : step d ≤ q)
    (l : ∀ i : H.sites, S.Valid t₀ h f g i.val ε (D i) (T i)) :
    potential S.bins H f g Y R ≤ 2*totalSq H f g Y D T +
      scale S * Smear.totalCost w₀ (LocalError.prepared f g h t₀) := by
  let z := fun i : H.sites => S.profile t₀ h f g i.val
  have j := Finset.sum_le_sum (s:=univ) fun (i : H.sites × Axis) _ => one (l i.1) m i.2
  rw [Finset.sum_add_distrib,←Finset.mul_sum,triple H z] at j
  refine j.trans (add_le_add le_rfl ?_)
  rw [scale,mul_assoc (3*fee S)]
  exact mul_le_mul_of_nonneg_left (S.budget t₀ h s f g)
    (mul_nonneg (by norm_num) (fee_nn _))

end Gibbs.Start
