import JointAreaLaws.Scales.Near
import JointAreaLaws.Lower.Line

/-! Theorem 3. Use the multi-channel array up to the crossover
and one longer path beyond it. One set of constants works in both
geometries and for all distances. -/
noncomputable section
namespace JointAreaLaws
open Gibbs Real Finset

namespace Box
variable {D d e k : ℕ} {b : ℝ}

def allow (Λ : Box D d) (hd : d ≤ e) : Box D e := ⟨Λ.side,Λ.spin,fun i => (Λ.bound i).trans hd⟩

def Local.allow {Λ : Box D d} (H : Λ.Local k b) (hd : d ≤ e) : (Λ.allow hd).Local k b :=
  ⟨H.E,H.term,H.total,H.hermitian,H.support,H.range,H.strength⟩

end Box

variable {d e R r : ℕ} {b c c' C C' p u l : ℝ}

theorem LineExample.weaken (h : LineExample d R b c) (hd : d ≤ e) (hc : c' ≤ c) :
    LineExample e R b c' := by
  obtain ⟨Λ,H,A,ha,hi⟩ := h
  refine ⟨Λ.allow hd,H.allow hd,A,ha,le_trans ?_ hi⟩
  rw [lineRate,lineRate]
  by_cases hb : 0 ≤ b
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sqrt_nonneg _))
      (rpow_nonneg (log_nonneg (by linarith)) _)
  rw [sqrt_eq_zero_of_nonpos (le_of_not_ge hb),mul_zero,mul_zero]

theorem PlaneExample.weaken (h : PlaneExample d b c C p l u r) (hb : 0 < b)
    (hd : d ≤ e) (h₀ : 0 < c') (hc : c' ≤ c) (hC : C ≤ C') :
    PlaneExample e b c' C' p l u r := by
  obtain ⟨Λ,H,A,Z,hs,hl,hu,hδ,hg,hi⟩ := h
  refine ⟨Λ.allow hd,H.allow hd,A,Z,hs,hl,hu,hδ,hg,le_trans ?_ hi⟩
  change planeRate b c' C' p (Λ.boundary A) r ≤ _
  have hh : 0 < log (2+b) := log_pos (by linarith)
  have hc0 := h₀.trans_le hc
  unfold planeRate
  gcongr

namespace Scales

def lowerConstant := min (1/1000000000000) (min coefficient (Plane.constant/6))
def decayConstant := max exponent (30*π+1/cutoff)

theorem lower_pos : 0 < lowerConstant :=
  lt_min (by norm_num) (lt_min coefficient_pos (div_pos Plane.constant_pos (by norm_num)))
theorem decay_pos : 0 < decayConstant := exponent_pos.trans_le (le_max_left _ _)

theorem dimension_le : 128 ≤ Plan.dimension := by
  exact le_trans (by decide : 128 ≤ Router.siteDim) (Nat.le_mul_of_pos_right _ (by positivity))

theorem plane_all (hb : limit ≤ b) (hr : 1 ≤ r) :
    PlaneExample Plan.dimension b lowerConstant decayConstant power 1 6 r := by
  have hb' := limit_pos.trans_le hb
  rcases le_total (r:ℝ) (cutoff*b*log b) with h|h
  · exact (near_plane hb hr h).weaken hb' le_rfl lower_pos
      ((min_le_right _ _).trans (min_le_left _ _)) (le_max_left _ _)
  have hs := Plane.far_plane (by linarith [limit_two hb] : 1 ≤ b)
    power_pos.le cutoff_pos hr h
  exact hs.weaken hb' ((by decide : 2 ≤ 128).trans dimension_le)
    lower_pos ((min_le_right _ _).trans (min_le_right _ _)) (le_max_right _ _)

end Scales

open Scales Lower.Tape

/-- The planar lower bound of the short draft with the exact box distance. -/
theorem matching_plane (hb : Scales.limit ≤ b) (hr : 1 ≤ r) :
    PlaneExample Plan.dimension b lowerConstant decayConstant power 1 6 r :=
  plane_all hb hr

/-- Theorem 3, including one local dimension and one prefactor for
the chain and the plane. -/
theorem matching_lower_bounds : MatchingLowerBounds := by
  refine ⟨Plan.dimension,2,lowerConstant,decayConstant,power,1,6,max Scales.limit (budgetFor 8),
    lt_of_lt_of_le (by decide : 0 < 128) dimension_le,by decide,lower_pos,decay_pos,power_pos,
    by norm_num,by norm_num,limit_pos.trans_le (le_max_left _ _),?_⟩
  intro b hb
  obtain ⟨hl,hr⟩ := max_le_iff.mp hb
  exact ⟨(matching_line b hr).weaken dimension_le (min_le_left _ _),
    fun _ h => matching_plane hl h⟩

end JointAreaLaws
