import JointAreaLaws.Lower.ProjectionHeat
import JointAreaLaws.Lower.DataEstimate

/-! The three admissible sectors are nested. Their weighted constant
vectors lie in one common three-dimensional space. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Matrix Real Finset

variable {m n : ℕ}

def zone (c : Clock m) : Access :=
  if reach c.1 = 0 then .closed else if reach c.1 ≤ m then .half else .full

theorem zone_eq {c d : Clock m} (h : zone c = zone d) (a : Access) :
    weight c = weight d ∧ (a.permits c ↔ a.permits d) := by
  have hc := reach_le c.1
  have hd := reach_le d.1
  unfold zone at h
  unfold weight Access.permits
  cases a <;> simp only [Access.cap] <;> split_ifs at h ⊢ <;>
    first | contradiction | exact ⟨rfl,by omega⟩

def price (m : ℕ) := log (Fintype.card (Clock m))
def clockHeat (m : ℕ) := resHeat (zone (m := m)) (price m)

theorem clockHeat_Z (m : ℕ) : (clockHeat m).Z ≤ 4 := by
  have h : 0 < (Fintype.card (Clock m):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (resHeat_bound _ _).trans ?_
  rw [price,exp_neg,exp_log h,mul_inv_cancel₀ h.ne',show Fintype.card Access = 3 by decide]
  norm_num

theorem price_pos (m : ℕ) : 0 ≤ price m :=
  log_nonneg (by exact_mod_cast (Fintype.card_pos (α := Clock m)))

variable [NeZero m]

theorem price_le (m : ℕ) [NeZero m] : price m ≤ 6*(m:ℝ) := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have h : Fintype.card (Clock m) = (2*m+1+m)*2^(2*m) := by simp [Clock,Phase,Bits]
  rw [price,h]
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow]
  push_cast
  have hl := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2*(m:ℝ)+1+m)
  have hr := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  nlinarith

def weighted (a : Access) (V : Clock m → Wave m n) (d : Data m n) (c : Clock m) : ℂ :=
  if a.permits c then (√(weight c) : ℂ) * V c d else 0

omit [NeZero m] in
theorem weighted_const (a : Access) (w : Wave m n) (d : Data m n) (c c' : Clock m)
    (h : zone c = zone c') :
    weighted a (fun _ => w) d c = weighted a (fun _ => w) d c' := by
  obtain ⟨hw,ha⟩ := zone_eq h a
  simp only [weighted,hw,ha]

theorem projected_cost (a : Access) (V : Clock m → Wave m n) (e : Fin n) :
    ∑ d, form (residual zone) (weighted a V d) ≤ 800*cube m*cost a (action e) V := by
  have hi := sector_deviation a (action e) V (action_iso _)
  apply le_trans _ hi
  have h (d : Data m n) := res_le zone (weighted a V d) _ (weighted_const a (center V) d)
  refine (sum_le_sum fun d _ => h d).trans ?_
  simp only [mass,Pi.sub_apply]
  rw [sum_comm,sum_filter]
  apply sum_le_sum
  intro c _
  by_cases he : a.permits c
  · simp only [weighted,if_pos he,← mul_sub,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,sq_sqrt (weight_pos c).le,EuclideanSpace.norm_sq_eq,
      PiLp.sub_apply,mul_sum,le_refl]
  simp [weighted,he]

theorem clock_cost (a : Access) (V : Clock m → Wave m n) (e : Fin n) :
    ∑ d, form (clockHeat m).mat (weighted a V d) ≤
      4800*m*cube m*cost a (action e) V := by
  simp only [clockHeat,resHeat_mat,form_scale,← mul_sum]
  refine (mul_le_mul (price_le m) (projected_cost a V e)
    (sum_nonneg fun d _ => ?_) (by positivity)).trans_eq (by ring)
  rw [res_form];exact sum_nonneg fun _ _ => sq_nonneg _

end JointAreaLaws.Lower.Tape
