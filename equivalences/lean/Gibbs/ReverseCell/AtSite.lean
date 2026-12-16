import Gibbs.ReverseCell.Bill

/-! # Recover the site sum used in the moving metric -/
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

def site (B : Binning.Bins r δ) (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) (R : H.sites → Op μ)
    (i : H.sites) := ∑ j : Axis, Start.amountAt B H f g Y R (i,j)

lemma total (B : Binning.Bins r δ) (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) (R : H.sites → Op μ) :
    ∑ i, site B H f g Y R i = Start.potential B H f g Y R := by
  rw [Start.potential,Fintype.sum_prod_type];rfl

lemma each_nn (a : Start.Covers B H f g Y R) (p : (Y*Yᴴ).PosDef)
    (j : H.sites × Axis) (u : ℝ) :
    0 ≤ metric (Y*Yᴴ+R j.1) (Y*Yᴴ) (Start.cross Y (Start.cell B H f g j u)) :=
  Information.nonneg (p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp
    (a.positive j.1))) p _

lemma site_nn (a : Start.Covers B H f g Y R) (p : (Y*Yᴴ).PosDef) (i : H.sites) :
    0 ≤ site B H f g Y R i :=
  sum_nonneg fun j _ => sum_nonneg fun u _ => each_nn a p (i,j) u

lemma each_le (a : Start.Covers B H f g Y R) (p : (Y*Yᴴ).PosDef)
    (j : H.sites × Axis) (u : ↥B.points) :
    metric (Y*Yᴴ+R j.1) (Y*Yᴴ) (Start.cross Y (Start.cell B H f g j u.val)) ≤
      site B H f g Y R j.1 :=
  (single_le_sum (fun u _ => each_nn a p j u) u.property).trans
    (single_le_sum (fun k _ => sum_nonneg fun v _ => each_nn a p (j.1,k) v)
      (mem_univ j.2))

end Gibbs.ReverseCell
