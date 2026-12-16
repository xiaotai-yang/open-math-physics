import Gibbs.ReverseCell.AtSite

/-! # The reverse comparison for one cell and an arbitrary center -/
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
open FilteredList
variable {I : ↥H.sites × Index S.bins}

def source (S : Setup F p q) (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) (R : H.sites → Op μ)
    (b : Site d → ℝ) (i : H.sites) :=
  site S.bins H f g Y R i + Envelope.mass (R i) + remoteFee S * b i.val^2

def center (S : Setup F p q) (b : Site d → ℝ) (x : Site d) (ε : ℝ) :=
  localFee S * (b x^2+ε)

lemma reduced [Nonempty κ] (l : S.Valid t₀ h f g x ε X N)
    (v : RealForm g) (e : 0 ≤ ε) (s : 1 ≤ q)
    (a : Start.Covers S.bins H f g Y R) (j : H.sites × Axis) (u : ↥S.bins.points) :
    2 * Flux.squareAt (Y*Yᴴ+X) (Yᴴ*Y+N) Y (Start.cell S.bins H f g j u.val) ≤
      site S.bins H f g Y R j.1 +
        (width x j.1.val^q)^2 * (remoteFee S * S.profile t₀ h f g j.1.val ^ 2) +
        center S (S.profile t₀ h f g) x ε + Envelope.mass (R j.1) := by
  let I : ↥H.sites × Index S.bins := (j.1,j.2,false,some u)
  let Z := Shift.act (Start.cell S.bins H f g j u.val) Y
  have z : Z = residual S H f g Y I := by
    unfold Z Start.cell
    rw [Binning.packet_eq,apply_test f v]
    rfl
  have m := letter l I
  rw [←z] at m
  have b := LogScale.residual l.positive l.row.lower (l.col.base.trans l.col.lower)
    (a.positive j.1) l.right (f (list S.bins S.cutoff H I))
      (g (right S.bins S.cutoff H I)) z m (slack_one S _ _)
  have t := there l s I
  rw [←z] at t
  exact b.trans (add_le_add_left (add_le_add (add_le_add
    (each_le a l.positive j u) t) (here l e I)) _)

end Gibbs.ReverseCell
