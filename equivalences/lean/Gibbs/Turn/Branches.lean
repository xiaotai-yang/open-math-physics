import Gibbs.Turn.Work

/-! # Bound a whole sum of local skew generators by one failure count -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Turn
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
variable {J₀ : Op (Block H × κ)} {j : Axis}
variable {K₀ : Generator (Block H)} {curve : ℝ → Op (Block H × κ)} {V₀ : H.sites → Op (Block H)}

structure Directions (H : Sample d) (p q : ℕ) (a : ℝ) (V : H.sites → Op (Block H)) : Prop where
  nonneg : 0 ≤ a
  skew : ∀ i, (V i)ᴴ = -V i
  vacuum : ∀ i, V i * (reference H).mat = 0
  small : ∀ i, Tiny (Layout.data d) i.val (Skew.demand d p q) a (V i)

lemma Directions.total (l : Directions H p q a V₀) :
    (∑ i, V₀ i)ᴴ = -∑ i, V₀ i := by
  rw [conjTranspose_sum]
  simp only [l.skew,Finset.sum_neg_distrib]

theorem Directions.estimate [Nonempty μ] [Nonempty κ]
    (l : Directions H p q a V₀) (b : Skew.Rates S)
    (w : step d ≤ q) (k : H ∈ F) (r : RealForm g)
    (h : unitVec (vec Y)) (u : (Y*Yᴴ).PosDef) (t₀ : Reduction.Ready w₀ U τ S.A S.c) :
    |Skew.work H f g Y (∑ i, V₀ i)| ≤ b.cost * a *
      Smear.totalCost w₀ (LocalError.prepared f g h t₀) := by
  rw [Skew.work,map_sum,Skew.sum_pair]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (s := univ) (fun i _ ↦
    Skew.physical (f:=f) k r h u t₀ b.fromProduct b.toProduct
      (l.skew i) (l.vacuum i) (l.small i))).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (S.budget t₀ h w f g)
    (mul_nonneg (Skew.constant_nn _ b.positive.le _) l.nonneg)).trans_eq ?_
  unfold Skew.Rates.cost
  ring


end Gibbs.Turn
