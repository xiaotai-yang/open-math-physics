import JointAreaLaws.Search.Progress

/-! The conditional objective for a cut is a sum of two log partition functions with opposite perturbations on the same register. -/
noncomputable section
namespace JointAreaLaws.Search
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Stitch
variable {A B T : Type} [Fintype A] [Fintype B] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq T] [Nonempty A] [Nonempty T] [Nonempty B]

variable {L : Op (A × T)} {R : Op (B × T)} {U V : Op T}

def testValue (ρ : State (A × T)) (V : Op T) := ((right ρ).mean V).re
def difference (D : Energy (A × T)) (G : Energy (B × T)) (V : Op T) :=
  testValue G.gibbs V - testValue D.gibbs V

theorem difference_linear (D : Energy (A × T)) (G : Energy (B × T))
    {I : Type} [Fintype I] (d : I → Op T) (z : I → ℝ) :
    difference D G (∑ i,(z i:ℂ) • d i) = ∑ i,z i*difference D G (d i) := by
  have he (ρ : State T) :
      (ρ.mean (∑ i,(z i:ℂ) • d i)).re = ∑ i,z i*(ρ.mean (d i)).re := by
    rw [show ρ.mean (∑ i,(z i:ℂ) • d i) = ∑ i,ρ.mean ((z i:ℂ) • d i) by
      rw [State.mean,Matrix.mul_sum,trace_sum];rfl]
    simp only [Complex.re_sum,State.mean_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
  simp only [difference,testValue,he,mul_sub,sum_sub_distrib]

theorem couple_lower (D : Energy (A × T)) (hd : D.mat = couple L U) (hl : L.IsHermitian)
    (hv : V.IsHermitian) :
    pressure (couple L U) - testValue D.gibbs (V-U) ≤ pressure (couple L V) := by
  let F := Energy.ofHermitian _ (couple_h hl hv)
  have h := D.gibbs.entropy_nonneg _ F.faithful
  rw [D.entropy_gibbs F,← logZ,← logZ,hd,show F.mat = couple L V from Energy.ofHermitian_mat _ _] at h
  have he : couple L V - couple L U = (1:Op A) ⊗ₖ (V-U) := by
    rw [couple,couple,add_sub_add_left_eq_sub,← map_sub,Cells.right_eq]
  rw [he,← right_mean] at h
  rw [testValue];linarith

theorem tangent (D : Energy (A × T)) (G : Energy (B × T))
    (hd : D.mat = couple L U) (hg : G.mat = couple R (-U))
    (hl : L.IsHermitian) (hr : R.IsHermitian) (hv : V.IsHermitian) :
    loss L R U + difference D G (V-U) ≤ loss L R V := by
  have h₁ := couple_lower D hd hl hv
  have h₂ := couple_lower G hg hr hv.neg
  rw [show -V - -U = -(V-U) by abel,testValue,State.mean_neg,Complex.neg_re] at h₂
  unfold loss difference testValue;unfold testValue at h₁;linarith

theorem trial (D : Energy (A × T)) (G : Energy (B × T))
    (hd : D.mat = couple L U) (hg : G.mat = couple R (-U))
    (hv : V.IsHermitian) (hn : ‖V‖ ≤ 1) (s : ℝ) :
    loss L R (U+(s:ℂ) • V) ≤ loss L R U + s*difference D G V + 2*s^2 := by
  have h₁ := side_step D hd hv s
  have h₂ := side_step G hg hv (-s)
  rw [show couple (couple L U) ((s:ℂ) • V) = couple L (U + (s:ℂ) • V) by
      rw [couple,couple,couple,map_add,add_assoc]] at h₁
  rw [show couple (couple R (-U)) ((↑(-s:ℝ):ℂ) • V) = couple R (-(U + (s:ℂ) • V)) by
      rw [couple,couple,couple,Complex.ofReal_neg,neg_smul,neg_add,map_add,add_assoc],neg_sq] at h₂
  have he := mul_le_of_le_one_right (sq_nonneg s) (pow_le_one₀ (norm_nonneg _) hn (n := 2))
  unfold loss difference testValue
  linarith

theorem coercive (hl : L.IsHermitian) (hr : R.IsHermitian)
    (D : Energy A) (G : Energy B) (hu : U.IsHermitian) :
    loss L R 0 ≤ loss L R U + radius L R D G := by
  obtain ⟨c,hc⟩ := span_bound hu
  have hZ : pressure (0:Op T) = log (Fintype.card T) := by
    have he := logZ (zeroEnergy T)
    rwa [zeroEnergy_mat,zeroEnergy_Z] at he
  have hG := separated hr G (isHermitian_zero (n := T) (α := ℂ))
  have hD := separated hl D (isHermitian_zero (n := T) (α := ℂ))
  unfold loss;rw [neg_zero];unfold radius
  linarith [(abs_le.mp hD).2,(abs_le.mp hG).2,(abs_le.mp (separated hl D hu)).1,
      (abs_le.mp (separated hr G hu.neg)).1,norm_nonneg (U-(c:ℂ) • (1:Op T))]

omit [Nonempty A] [Nonempty B] in
theorem radius_nonneg (L : Op (A × T)) (R : Op (B × T)) (D : Energy A) (G : Energy B) :
    0 ≤ radius L R D G := by
  have hl : 0 ≤ log (Fintype.card T) := log_nonneg (by exact_mod_cast Fintype.card_pos (α := T))
  unfold radius;positivity


end JointAreaLaws.Search
