import ThermalSeparability.Columns.Angles

/-! The two edge deficits of a single scalar function control the
distance between the reset on the inner and the outer prefix. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix hiding col
open Locality Columns
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

theorem ptr_support (h : (P.add A).Contains X) : P.Contains (matPtrace1 X) := by
  obtain ⟨M,rfl⟩ := h
  change Op (A × P.L) at M
  exact ⟨_,(Typical.ptr_local P M).symm⟩

theorem reset_mean (h : ρ.Faithful) (m : (P.add A).Contains X) (v : ℝ) :
    Columns.size ρ (paired X (takeOut ρ P v))^2 =
      ((right ρ).mean (matPtrace1 (Xᴴ * X))).re := by
  let T := sndOp A B (matPtrace1 (Xᴴ*X))
  have hm : (P.skip A).Contains T := (ptr_support ((supports_adj m).mul m)).snd
  have hz : star (axis v) = -axis v := by simp [axis]
  have k := turn_mean h hm (axis v)
  have hc : (P.add A).Contains (Powers.turn (P.skip A) ρ (axis v) T) :=
    (turn_inside hm _ _).mono P.skip_before
  have e : (takeOut ρ P v)ᴴ * T * takeOut ρ P v =
      Powers.turn (P.add A) ρ (-axis v) (Powers.turn (P.skip A) ρ (axis v) T) := by
    simp only [Powers.turn,takeOut,β,α,conjTranspose_mul,lp_star,star_neg,hz,neg_neg,Matrix.mul_assoc]
  rw [Columns.size_sq,paired_cross,e,turn_mean h hc,k]
  exact congrArg Complex.re (mean_snd _ _)

def discrepancy (ρ : State (A × B)) (P Q : Powers.Site B) (v : ℝ) :=
  1 - (scalar ρ (reset ρ Q (axis v)) (reset ρ P (axis v))).re

theorem discrepancy_eq (h : ρ.Faithful) (P Q : Powers.Site B) (v : ℝ) :
    2*discrepancy ρ P Q v =
      Columns.size ρ (reset ρ P (axis v) - reset ρ Q (axis v))^2 := by
  unfold discrepancy
  rw [←(reset_iso h Q v).deficit (reset_iso h P v)]
  simp only [Columns.size,amp_sub,matHsNorm,matHsNormSq_eq_sum,Matrix.sub_apply,
    norm_sub_rev (amp ρ (reset ρ Q (axis v)) _ _)]

theorem discrepancy_nonneg (h : ρ.Faithful) (P Q : Powers.Site B) (v : ℝ) :
    0 ≤ discrepancy ρ P Q v := by
  nlinarith only [discrepancy_eq h P Q v,
    sq_nonneg (Columns.size ρ (reset ρ P (axis v) - reset ρ Q (axis v)))]

theorem discrepancy_bound (h : ρ.Faithful) (k : P.Before Q) (v : ℝ) :
    discrepancy ρ P Q v ≤
      2*(1-(score ρ Q [P] (axis (-v))).re) + 2*(1-(score ρ Q [P] (edge (-v))).re) := by
  let U := paired (putBack ρ P v) (takeOut ρ Q v)
  let X := reset ρ P (axis v)
  let Y := reset ρ Q (axis v)
  have hh : Columns.size ρ (X-Y) ≤ Columns.size ρ (X-U) + Columns.size ρ (U-Y) := by
    simp only [Columns.size,amp_sub]
    exact hs_triangle _ _ _
  have a : Columns.size ρ (X-U)^2 ≤ 2*(1-(score ρ Q [P] (axis (-v))).re) := by
    unfold X U
    rw [reset_axis,paired_right_sub,paired_norm (put_iso h P v)]
    have g := take_error h (L:=[P]) (by simp [nested]) (by simp) (Q:=Q) (by simpa) v
    have e : chain ρ [P] (axis (-v)/([P].length:ℂ)) = takeOut ρ P v := by
      rw [one_chain,show axis (-v) = -axis v by simp [axis],neg_neg];rfl
    rw [e] at g
    rw [show takeOut ρ P v - takeOut ρ Q v = -(takeOut ρ Q v - takeOut ρ P v) by abel,
      Matrix.neg_mul]
    simpa only [matHsNorm,matHsNormSq_eq_sum,Matrix.neg_apply,norm_neg] using g
  have b : Columns.size ρ (U-Y)^2 ≤ 2*(1-(score ρ Q [P] (edge (-v))).re) := by
    unfold U Y
    rw [reset_axis,paired_left_sub,reset_mean h (supports_sub ((put_support ..).mono k.add)
      (put_support ..))]
    exact put_error h k v
  have h₀ : 0 ≤ Columns.size ρ (X-Y) := matHsNorm_nonneg _
  have he : 2*discrepancy ρ P Q v = Columns.size ρ (X-Y)^2 := discrepancy_eq h P Q v
  nlinarith only [pow_le_pow_left₀ h₀ hh 2,he,a,b,
    sq_nonneg (Columns.size ρ (X-U)-Columns.size ρ (U-Y))]

theorem local_profile (h : ρ.Faithful) (k : P.Before Q) :
    Analysis.Profile (score ρ Q [P]) (Typical.residue ρ P - Typical.residue ρ Q) := by
  simpa [bill] using profile (ρ:=ρ) h (L:=[P]) (by simp [nested]) (by simp) (Q:=Q) (by simpa)

end ThermalSeparability.Rotation
