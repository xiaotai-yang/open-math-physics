import ThermalSeparability.Columns.Weighted
import ThermalSeparability.Columns.Close

/-! Compensation of a real-time rotation by the same shift in the
reset angle. Both boundaries are norm one, with no auxiliary
continuous label. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

variable {W : ℂ → I → Op X}

structure Balanced (W : ℂ → I → Op X) : Prop extends Field W where
  left : ∀ t, Iso (W (axis t))
  right : ∀ t, Iso (reverse (W (axis t-1/2)))

def Covariant (ρ : State X) (P : Powers.Site X) (W : ℂ → I → Op X) :=
  ∀ z s i, W (z+s) i = Powers.liftPower P ρ z * W s i * Powers.liftPower P ρ (-z)

theorem orbit_strip (hp : ρ.Faithful) (h : Balanced W) (v : ℝ)
    {z : ℂ} (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) :
    matHsNorm (orbit ρ W v z) ≤ 1 := by
  refine interpolate hp (h.toField.shift (axis v)) zero_le_one ?_ ?_ hl hr
  · intro t
    rw [show axis v - axis t = axis (v-t) by simp [axis,sub_mul]]
    exact (h.left _).size_eq _ |>.le
  · intro t
    rw [show axis v - edge t = axis (v-t)-1/2 by simp [axis,edge,line];ring]
    exact (h.right _).size_eq _ |>.le

omit [Fintype I] [DecidableEq I] in
theorem orbit_entire (hp : ρ.Faithful) (h : Field W) (v : ℝ) :
    Entire (orbit ρ W v) := ((h.shift (axis v)).weighted hp).entire

theorem orbit_max (_hp : ρ.Faithful) (h : Field W) (r : ℝ) (hr : 0 ≤ r) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ v : ℝ, ∀ z : ℂ, |z.re| ≤ r → matHsNorm (orbit ρ W v z) ≤ b := by
  obtain ⟨K,hK,hb⟩ := h.bound r hr
  let a := ‖cp ρ (-r)‖
  let M := a*K*a
  have ha : 0 ≤ a := norm_nonneg _
  have hm : 0 ≤ M := mul_nonneg (mul_nonneg ha hK) ha
  refine ⟨‖stack I X‖*M*matHsNorm (1:Op X),mul_nonneg (by positivity)
    (matHsNorm_nonneg _),fun v z hz => ?_⟩
  have k (i : I) : ‖cp ρ z * W (axis v-z) i * cp ρ (1/2-z)‖ ≤ M := by
    have hl := cp_cap ρ (abs_le.mp hz).1
    have hg : ‖cp ρ (1/2-z)‖ ≤ a := cp_cap ρ (by simp;linarith [(abs_le.mp hz).2])
    have e := hb (axis v-z) (by simpa using hz) i
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hl e (norm_nonneg _) ha)) hg (norm_nonneg _) (mul_nonneg ha hK))
  have ht := matHsNorm_mul_le_opNorm_mul_hsNorm (orbit ρ W v z) (1:Op X)
  rw [Matrix.mul_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (col_bound _ hm k) (matHsNorm_nonneg _))

omit [Fintype I] [DecidableEq I] in
theorem orbit_start (hp : ρ.Faithful) (W : ℂ → I → Op X) (v : ℝ) :
    orbit ρ W v 0 = amp ρ (W (axis v)) := by
  simp only [orbit,weigh,cp_full _ hp,sub_zero,one_mul,cp_half];rfl

omit [Fintype I] [DecidableEq I] in
theorem orbit_stop (hp : ρ.Faithful) (W : ℂ → I → Op X) (v : ℝ) :
    orbit ρ W v (1/2) = rightAmp ρ (W (axis v - 1/2)) := by
  simp only [orbit,weigh,sub_self,cp_full _ hp,mul_one,cp_half];rfl

omit [Fintype I] [DecidableEq I] in
theorem orbit_left (ρ : State X) (W : ℂ → I → Op X) (v t : ℝ) :
    orbit ρ W v (-axis t) = amp ρ (act ρ t (W (axis (v+t)))) := by
  rw [orbit,left_axis,show axis v - -axis t = axis (v+t) by simp [axis,add_mul]]

omit [Fintype I] [DecidableEq I] in
theorem orbit_right (ρ : State X) (W : ℂ → I → Op X) (v t : ℝ) :
    orbit ρ W v (1/2-axis t) = rightAmp ρ (act ρ t (W (axis (v+t)-1/2))) := by
  rw [orbit,right_axis,show axis v - (1/2-axis t) = axis (v+t)-1/2 by simp [axis];ring]

end ThermalSeparability.Columns
