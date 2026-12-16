import Gibbs.ReverseCell.Shape

/-! # A commutator bound transfers a weighted square through a coefficient -/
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

lemma expands (p : X.PosDef) (q : N.PosSemidef) (Y : Matrix μ κ ℂ) :
    matHsNorm Y ≤ matHsNorm (Shift.act (root X N) Y) := by
  apply le_of_sq_le_sq _ (matHsNorm_nonneg _)
  rw [Information.square p q]
  refine le_add_of_nonneg_right (mul_nonneg (by norm_num) ?_)
  rw [gapLog,Shift.act_sub,Skew.sub,Shift.act_left,←logarithm_left p,sub_nonneg]
  exact pair_mono (Loewner.logarithm_mono (Shift.sum_pd p q)
    (LogBound.row_positive p _) (Information.row_le q X)) Y

lemma move (L V : Op ι) (P : Matrix ι ν ℂ) (k : matHsNorm P ≤ matHsNorm (L*P)) :
    matHsNorm (L*(V*P)) ≤ charge L V * matHsNorm (L*P) := by
  have a : L*(V*P) = V*(L*P)+(L*V-V*L)*P := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,add_sub_cancel]
  rw [a,FirstOrder.charge,add_mul]
  apply (Ordered.hs_add _ _).trans
  exact add_le_add (matHsNorm_mul_le_opNorm_mul_hsNorm _ _)
    ((matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
      (mul_le_mul_of_nonneg_left k (norm_nonneg _)))

lemma norm (W : Op (μ × κ)) (Y : Matrix μ κ ℂ) (X : Op μ) (N : Op κ) :
    matHsNorm (root X N * (W*vec Y))^2 = Flux.squareAt X N Y W := by
  rw [Flux.squareAt,←Shift.vec_act,Flux.transport]

end Gibbs.ApplyWeight
