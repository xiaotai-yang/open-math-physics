import JointAreaLaws.Lower.World

/-! Comparison with a tape in the idle sector. The test is a squared
unitary defect, so the bound holds for correlated data on all tapes. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Real

variable {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] {U T : E → E}

def defect (T : E → E) (x : E) := ‖x-T x‖^2
theorem defect_nn (T : E → E) (x : E) : 0 ≤ defect T x := sq_nonneg _

theorem defect_compare (ht : Isometry T) (x y : E) :
    defect T x ≤ 8*‖x-y‖^2 + 2*defect T y := by
  have he : ‖T y-T x‖ = ‖x-y‖ := by rw [← dist_eq_norm_sub,ht.dist_eq,dist_comm,dist_eq_norm_sub]
  have h : ‖x-T x‖ ≤ 2*‖x-y‖+‖y-T y‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub x y (T x),
      norm_sub_le_norm_sub_add_norm_sub y (T y) (T x)]
  unfold defect
  linarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (2*‖x-y‖-‖y-T y‖)]

theorem mass_sector (a : Access) : ∑ c ∈ sector a m, weight c ≤ 3*baseMass m := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (weight_pos i).le)).trans
  refine (total_le m).trans ?_
  unfold baseMass
  linarith [show 0 ≤ (m:ℝ)*Fintype.card (Bits (2*m)) by positivity]

theorem weight_idle (a : Access) :
    ∑ c ∈ sector a m, (if reach c.1 = 0 then weight c else 0) = baseMass m := by
  unfold sector
  rw [sum_filter,Fintype.sum_prod_type,Fintype.sum_sum_type,Fin.sum_univ_succ]
  simp [Access.permits,reach,NeZero.ne m,weight,baseMass,mul_comm]

variable [NormedSpace ℝ E] (a : Access) (V : Clock m → E)

theorem compare_center (ht : Isometry T) (hu : Isometry U) :
    ∑ c ∈ sector a m, weight c * defect T (V c) ≤
    6400*cube m * cost a U V + 6*baseMass m*defect T (center V) := by
  have h := sector_deviation a U V hu
  calc
    _ ≤ ∑ c ∈ sector a m, weight c * (8*‖V c-center V‖^2+2*defect T (center V)) :=
      sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (defect_compare ht _ _) (weight_pos c).le
    _ = 8*(∑ c ∈ sector a m, weight c*‖V c-center V‖^2) +
        (∑ c ∈ sector a m, weight c)*(2*defect T (center V)) := by
      rw [mul_sum, sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (mass_sector (m := m) a) (defect_nn T (center V))]

def idleCost (T : E → E) (a : Access) (V : Clock m → E) :=
  ∑ c ∈ sector a m, weight c * (if reach c.1 = 0 then defect T (V c) else 0)

theorem compare_idle (ht : Isometry T) (hu : Isometry U) :
    ∑ c ∈ sector a m, weight c * defect T (V c) ≤
    44800*cube m * cost a U V + 12*idleCost T a V := by
  have h : baseMass m * defect T (center V) ≤
      8*(∑ c ∈ sector a m, weight c*‖V c-center V‖^2)+2*idleCost T a V := by
    rw [← weight_idle a,Finset.sum_mul,idleCost,Finset.mul_sum,Finset.mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    by_cases e : reach c.1 = 0
    · rw [if_pos e,if_pos e]
      have h := defect_compare ht (center V) (V c)
      rw [norm_sub_rev (center V)] at h
      linarith [mul_le_mul_of_nonneg_left h (weight_pos c).le]
    · rw [if_neg e,if_neg e,zero_mul,mul_zero,mul_zero,add_zero]
      have := weight_pos c
      positivity
  linarith [sector_deviation a U V hu,compare_center a V ht hu]

theorem compare_free (hu : Isometry U) :
    ∑ c ∈ sector .full m,weight c * defect U (V c) ≤
      17200*cube m * cost .full U V := by
  have h := signed_sector U V hu
  have e := compare_center .full V hu hu
  unfold defect at *
  linarith

end JointAreaLaws.Lower.Tape
