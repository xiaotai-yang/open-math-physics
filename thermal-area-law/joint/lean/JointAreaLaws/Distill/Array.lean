import JointAreaLaws.Distill.Tiling

/-! An array of independent copies. The interaction strength at a
physical site is bounded by that of the single register containing it. -/
noncomputable section
namespace JointAreaLaws.Distill
open Finset Real Matrix Gibbs Equiv
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

namespace Tiling
variable {m n d e R r : ℕ} {Λ : Box m d} {Γ : Box n e} {I : Type} [Fintype I] [DecidableEq I]
  (K : Tiling Λ Γ I)

variable {b : ℝ} (H : Λ.Local R b)

def coord (p : I × Λ.Region) : Γ.Region := K.region p.1 p.2
def term (p : I × Λ.Region) := K.liftRow p.1 (H.term p.2)
def group (U : Γ.Region) := ∑ p with K.coord p = U,K.term H p
def energy := (Lower.tensorHeat I H.E).relabel K.view

theorem total : (K.energy H).mat = ∑ U,K.group H U := by
  rw [energy,Energy.relabel_mat,Lower.tensorHeat_mat]
  change renameOp K.view (∑ i : I,Lower.oneFactor i H.E.mat) = _
  unfold group
  rw [sum_fiberwise,Fintype.sum_prod_type,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Decode.factor_ident,H.total,map_sum,map_sum]
  rfl

theorem cost (z : Γ.Point) :
    ∑ U : Γ.Region with z ∈ U, ‖K.group H U‖ ≤ b := by
  let f (p : I × Λ.Region) := if z ∈ K.coord p then ‖H.term p.2‖ else 0
  have he : ∑ p,f p = ∑ U with (K.addr z).2 ∈ U,‖H.term U‖ := by
    unfold f coord
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [mem,ite_and,sum_ite_eq,mem_univ,if_true,sum_filter]
  apply le_trans _ (he.le.trans (H.strength _))
  rw [← sum_fiberwise univ K.coord f,sum_filter]
  refine sum_le_sum fun U _ => ?_
  split
  · rename_i h
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
    rw [show f p = ‖H.term p.2‖ from if_pos (by rw [(mem_filter.mp hp).2];exact h)]
    exact embed_norm (K.liftRow _) _
  exact sum_nonneg fun i _ => by unfold f;split <;> first | exact le_rfl | exact norm_nonneg _

def replicate (h : K.Range R r) : Γ.Local r b where
  E := K.energy H
  term := K.group H
  total := K.total H
  hermitian U := by
    unfold group
    rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun p _ => (embed_hermitian (K.liftRow p.1) (H.hermitian p.2)).eq
  support _ := Box.Supported.sum _ _ (fun p hp =>
    (mem_filter.mp hp).2 ▸ K.support p.1 (H.support p.2))
  range U hn := by
    by_contra he
    apply hn
    refine sum_eq_zero fun p hp => ?_
    by_cases hx : H.term p.2=0
    · rw [term,hx,map_zero]
    apply False.elim
    apply he
    rw [← (mem_filter.mp hp).2]
    intro x hx' y hy
    have hx₁ := (K.mem _ _ _).mp hx'
    have hy₁ := (K.mem _ _ _).mp hy
    exact h _ _ (hx₁.1.trans hy₁.1.symm) (H.range _ hx _ hx₁.2 _ hy₁.2)
  strength := K.cost H

theorem gibbs (h : K.Range R r) (x y) :
    (K.replicate H h).σ.mat x y = ∏ i,H.σ.mat (K.view x i) (K.view y i) := by
  change (K.energy H).gibbs.mat x y = _
  rw [energy,Energy.relabel_gibbs,Decode.tensor_gibbs,State.relabel_mat,Decode.ensemble_mat]
  rfl

end Tiling
end JointAreaLaws.Distill
