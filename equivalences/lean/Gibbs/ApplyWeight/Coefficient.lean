import Gibbs.ApplyWeight.Charge

/-! # Control both the norm and the commutator at a common center -/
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

lemma charged (L T M V : Op ι) (a : ‖V‖ ≤ b)
    (e : Trim.combined L T M V ≤ K*b) :
    FirstOrder.charge (LogBound.weight L T) V ≤ (1+K)*b := by
  rw [FirstOrder.charge,add_mul,one_mul]
  apply add_le_add a
  apply le_trans _ e
  exact (le_add_of_nonneg_left
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (le_add_of_nonneg_right (norm_nonneg _))

def cost (S : Setup F p q) := 1 + S.comm * 3^(q+p)

lemma cost_pos (S : Setup F p q) : 0 < cost S := by
  have := S.comm_pos
  unfold cost
  positivity

lemma coefficient [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g x ε X N)
    (e : Tiny (Layout.data d) x (index d p q) a A) :
    FirstOrder.charge (root (Y*Yᴴ+X) (Yᴴ*Y+N)) (tensorOp f g A) ≤ cost S * a := by
  have u := l.regular.localized e
  rw [show width x x = 3 by simp [Weight.width,Weight.same]] at u
  refine (charged _ _ _ _ ((embed_norm _ _).trans e.1) u).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Moment.nonneg e)
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end Gibbs.ApplyWeight
