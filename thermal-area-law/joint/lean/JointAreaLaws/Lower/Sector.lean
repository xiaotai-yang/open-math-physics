import JointAreaLaws.Lower.Clock

/-! A single tape with neighbors fixed. Both the exchange test and the
deviation estimate compare to an average only over the idle string. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Real Equiv

variable {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def prep (V : Clock m → E) (r : ℕ) (x : Bits (2*m)) := V (arm r,x)
def cycle (V : Clock m → E) (q : Fin m) (x : Bits (2*m)) := V (wind q,x)
def center (V : Clock m → E) := mean (prep V 0)

def cost (a : Access) (U : E → E) (V : Clock m → E) :=
  prefixCost (prep V) (a.cap m) +
    if a = .full then ringCost U (cycle V) + linkCost (prep V) (cycle V) else 0

variable (a : Access) (U : E → E) (V : Clock m → E)

omit [NormedSpace ℝ E] in
theorem cost_full : cost .full U V = fullCost U (prep V) (cycle V) := by
  simp [cost,Access.cap,fullCost,add_assoc]

omit [NormedSpace ℝ E] in
theorem cost_prefix : prefixCost (prep V) (a.cap m) ≤ cost a U V := by
  unfold cost
  apply le_add_of_nonneg_right
  split
  · exact add_nonneg (ring_nn _ _) (link_nn _ _)
  · exact le_rfl

omit [NormedSpace ℝ E] in
theorem cost_nn : 0 ≤ cost a U V := (prefix_nn _ _).trans (cost_prefix _ _ _)

def baseMass (m : ℕ) := 2*(m:ℝ)*Fintype.card (Bits (2*m))
def cube (m : ℕ) := (2*(m:ℝ))^3

theorem base_pos (m : ℕ) [NeZero m] : 0 < baseMass m := by
  have := NeZero.pos m
  unfold baseMass
  exact mul_pos (by positivity) (Nat.cast_pos.mpr Fintype.card_pos)

theorem cube_pos (m : ℕ) [NeZero m] : 0 < cube m := by have := NeZero.pos m; unfold cube;positivity

theorem signed_sector (hu : Isometry U) :
    baseMass m * ‖center V - U (center V)‖^2 ≤ 1800*cube m * cost .full U V := by
  have h := signed_cost (prep V) (cycle V) hu (by omega)
  rw [cost_full]
  unfold baseMass center cube
  push_cast at h
  linarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2*m)]

theorem phase_budget (hu : Isometry U) (p : Phase m)
    (hp : reach p ≤ a.cap m) :
    ∑ x : Bits (2*m), ‖V (p,x) - center V‖^2 ≤ 320*(2*(m:ℝ))^2 * cost a U V := by
  cases p with
  | inl r =>
    have he := return_prefix (prep V) (show r.val ≤ a.cap m from hp) a.bound
    have h : arm r.val = (Sum.inl r : Phase m) := by
      unfold arm
      exact congrArg Sum.inl (Fin.ext (index_val r.isLt))
    change dev (fun x => V (Sum.inl r,x)) (fun _ => center V) ≤ _
    rw [← h]
    refine he.trans ?_
    push_cast
    exact mul_le_mul (by nlinarith [sq_nonneg (m:ℝ)]) (cost_prefix _ _ _)
      (prefix_nn _ _) (by positivity)
  | inr q =>
    have h : a = .full := (a.wind_iff q (fun _ => false)).mp hp
    subst a
    rw [cost_full]
    have he := return_ring (prep V) (cycle V) hu (by omega) q
    push_cast at he
    exact he

theorem phase_mass (m : ℕ) [NeZero m] :
    ∑ p : Phase m, weight ((p,fun _ => false) : Clock m) = 5*(m:ℝ) := by
  have hm : 2*m ≠ 0 := by have := NeZero.pos m; omega
  rw [Fintype.sum_sum_type,Fin.sum_univ_succ]
  simp [weight,reach,hm]
  ring

theorem sector_deviation (hu : Isometry U) :
    ∑ c ∈ sector a m, weight c * ‖V c - center V‖^2 ≤ 800*cube m*cost a U V := by
  let B := 320*(2*(m:ℝ))^2 * cost a U V
  have hb : 0 ≤ B := by have := cost_nn a U V;unfold B;positivity
  unfold sector
  rw [sum_filter,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ p : Phase m, weight ((p,fun _ => false) : Clock m)*B := by
      refine sum_le_sum fun p _ => ?_
      by_cases he : reach p ≤ a.cap m
      · have heq (x : Bits (2*m)) : a.permits (p,x) := he
        simp only [if_pos (heq _)]
        change (∑ x, weight ((p,fun _ => false) : Clock m) * ‖V (p,x) - center V‖^2) ≤ _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (phase_budget a U V hu p he)
          (weight_pos (p,fun _ => false)).le
      · simp only [Access.permits,if_neg he,sum_const_zero]
        exact mul_nonneg (weight_pos _).le hb
    _ = _ := by rw [← Finset.sum_mul,phase_mass];unfold B cube;ring

theorem center_bound :
    baseMass m*‖center V‖^2 ≤ ∑ c ∈ sector a m, weight c * ‖V c‖^2 := by
  let n := (Fintype.card (Bits (2*m)):ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Bits (2*m) => (1:ℝ))
    (fun x => ‖prep V 0 x‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hcs
  have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ (prep V 0)) 2).trans hcs
  have hk : n * ‖center V‖ ^ 2 ≤ ∑ x, ‖prep V 0 x‖ ^ 2 := by
    rw [center,mean,norm_smul]
    change n * (‖n⁻¹‖ * _)^2 ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    field_simp
    exact h
  unfold sector
  rw [sum_filter,Fintype.sum_prod_type]
  apply le_trans _ (single_le_sum
    (f := fun p : Phase m => ∑ x : Bits (2*m),
      if a.permits (p,x) then weight (p,x)*‖V (p,x)‖^2 else 0)
    (fun _ _ => sum_nonneg fun _ _ => by split;exact mul_nonneg (weight_pos _).le (sq_nonneg _);exact le_rfl)
    (mem_univ (arm 0)))
  simp only [Access.permits,reach_arm (Nat.zero_le _),Nat.zero_le,if_true,weight_zero,
    ← Finset.mul_sum]
  rw [baseMass,mul_assoc]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

end JointAreaLaws.Lower.Tape
