import ThermalSeparability.Receivers.Tomography
import ThermalSeparability.Receivers.Alternative

/-! A finite upper bound for the sum of all test credits. The number of
leaves is unrestricted. This bound will only ensure that a supremum is
finite and will not enter the final constant. -/
noncomputable section
namespace ThermalSeparability.Receivers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {R W A C U : Type} [Fintype R] [Fintype W] [Fintype A] [Fintype C] [Fintype U]
  [DecidableEq R] [DecidableEq W] [DecidableEq A] [DecidableEq C] [DecidableEq U]
  {n d : ℕ} {f : Panel R W}

def unwrap (ρ : State (R × W × U)) (e : A × C ≃ W) :=
  onRight ρ (expand (Equiv.refl (W × U)) e)

theorem unwrap_first (ρ : State (R × W × U)) (e : A × C ≃ W) :
    (pairLeft (unwrap ρ e)).mat = (part (pairLeft ρ) e).mat := by
  ext i j : 1
  rw [pairLeft_mat,part_mat,read_apply]
  simp only [unwrap,onRight,State.relabel_mat,submatrix_apply,Fintype.sum_prod_type,
    pairLeft_mat]
  rfl

theorem unwrap_second (ρ : State (R × W × U)) (e : A × C ≃ W) :
    (pairLeft (pairRight (unwrap ρ e))).mat = (part (pairLeft ρ) (rev e)).mat := by
  ext i j : 1
  rw [pairLeft_mat,part_mat,read_apply]
  simp only [unwrap,onRight,State.relabel_mat,submatrix_apply,pairRight_mat,pairLeft_mat]
  rw [sum_comm]
  rfl

theorem unwrap_last (ρ : State (R × W × U)) (e : A × C ≃ W) :
    (pairRight (pairRight (unwrap ρ e))).mat = (pairRight ρ).mat := by
  ext i j : 1
  rw [pairRight_mat,pairRight_mat ρ,← e.sum_comp (fun w => ρ.mat (i.1,w,i.2) (j.1,w,j.2))]
  simp only [pairRight_mat,unwrap,onRight,State.relabel_mat,submatrix_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  rfl

theorem cap_zero (R W : Type) [Fintype R] [Fintype W] [DecidableEq R] [DecidableEq W]
    (d : ℕ) : Cap (reserve R d) (0 : Panel R W) := by
  intro ρ
  exact mul_nonneg (reserve_nonneg _ _) (sub_nonneg.mpr (purity_le_one _))

theorem cap_with_rest (hf : Family R d n f) {g : Panel R U} (hg : Cap (reserve R d) g)
    (ρ : State (R × W × U)) :
    f (pairLeft ρ).mat + g (pairRight ρ).mat ≤ reserve R d * (1 - matHsNorm (left ρ).mat ^2) := by
  induction hf generalizing U with
  | idle =>
    simpa only [LinearMap.zero_apply,zero_add,pairRight_ref] using hg (pairRight ρ)
  | leaf M q h hd hm hh hq => exact cap_single hd hm hh hq hg ρ
  | @join A C W _ _ _ _ _ _ e n m f k hf hk ih jh =>
    have hj : Cap (reserve R d) (plus (Equiv.refl (C × U)) k g) := by
      intro σ
      rw [plus_pair]
      exact jh hg σ
    have hh := ih hj (unwrap ρ e)
    rw [unwrap_first,plus_pair,unwrap_second,unwrap_last,unwrap,onRight_left] at hh
    rw [plus_eval,add_assoc]
    exact hh

theorem family_cap (hf : Family R d n f) : Cap (reserve R d) f := by
  intro ρ
  let τ := onRight ρ (putUnit W)
  have ht : (pairLeft τ).mat = ρ.mat := by
    ext i j : 1
    rw [pairLeft_mat,Fintype.sum_unique]; unfold τ; rw [onRight,State.relabel_mat];rfl
  have h := cap_with_rest hf (cap_zero R Unit d) τ
  rwa [ht,LinearMap.zero_apply,add_zero,show τ = onRight ρ _ from rfl,onRight_left] at h

theorem finite_score (hf : Family R d n f) (ρ : State (R × W)) :
    f ρ.mat ≤ reserve R d :=
  (family_cap hf ρ).trans (mul_le_of_le_one_right (reserve_nonneg _ _) (sub_le_self _ (sq_nonneg _)))

end ThermalSeparability.Receivers
