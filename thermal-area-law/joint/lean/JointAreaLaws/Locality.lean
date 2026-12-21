import JointAreaLaws.Shells
import JointAreaLaws.Conditional

/-! Ordered real-time estimate in the tilted form used on the rectangle.
All constants are independent of the exterior dimensions and of distance. -/
noncomputable section
namespace JointAreaLaws.Box
open Matrix Gibbs CkgGap Real Finset
open scoped Matrix.Norms.L2Operator

variable {D d R r : ℕ} {Λ : Box D d} {b y : ℝ}

theorem far_weight {A C Z : Λ.Region} (hgap : Λ.Gap A C r) (hr : 0 < R)
    (hz : Λ.InRange Z R) (hc : ¬ Z ⊆ Cᶜ) (hy : 1 ≤ y) (i : Λ.Point) (hi : i ∈ Z) :
    Λ.boundaryWeight A R y i ≤ (y/y^steps R r) * Λ.boundaryWeight A R 1 i := by
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hc
  have yp := zero_lt_one.trans_le hy
  unfold boundaryWeight
  rw [Finset.mul_sum]
  refine sum_le_sum fun e he => ?_
  have h : r ≤ Λ.distance e.1 i + R :=
    (hgap.2 e.1 (mem_filter.mp he).2.1 j (by simpa using hj')).trans
      ((Λ.distance_triangle _ i _).trans (Nat.add_le_add_left (hz i hi j hj) _))
  have hle := pow_le_pow_right₀ hy (steps_add hr h)
  rw [pow_succ] at hle
  unfold shell
  rw [mul_one,mul_pow,mul_inv, mul_comm _ ((growthBase D ^ _)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by unfold growthBase; positivity)
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm y]
  exact hle

theorem weighted_charge (H : Λ.Local R b) (S : Finset Λ.Region)
    (a : Λ.Point → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ Z ∈ S, ‖H.term Z‖ * ∑ i ∈ Z, a i ≤ (∑ i, a i) * b := by
  calc
    _ = ∑ Z ∈ S, ∑ i, a i * (if i ∈ Z then ‖H.term Z‖ else 0) := by
      apply sum_congr rfl
      intro Z _
      rw [mul_comm,Finset.sum_mul]
      simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    _ ≤ _ := by
      rw [sum_comm,Finset.sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum,← sum_filter]
      apply mul_le_mul_of_nonneg_left _ (ha i)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
        (fun _ _ _ => norm_nonneg _)).trans (H.strength i)

namespace Window
variable (W : Λ.Window R b)

theorem charge_bound (hr : 0 < R) (hb : 0 < b) (hy : 1 ≤ y) (gap : Λ.Gap W.A W.C r) :
    W.charge (Λ.boundaryWeight W.A R y) ≤
      (y/y^steps R r)*(Λ.boundary W.A * (volumeCost D R*2))*b := by
  have hp := zero_lt_one.trans_le hy
  let a := fun i => (y/y^steps R r) * Λ.boundaryWeight W.A R 1 i
  have ha (i) : 0 ≤ a i := by
    unfold a boundaryWeight shell growthBase
    positivity
  let s := univ.filter (fun Z : Λ.Region => ¬ Z ⊆ W.AB)
  calc
    _ ≤ ∑ Z ∈ s, ‖W.H.term Z‖ * ∑ i ∈ Z, a i := by
      apply sum_le_sum
      intro Z hz
      by_cases he : W.H.term Z = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_left (sum_le_sum
        (far_weight gap hr (W.H.range Z he) (mem_filter.mp hz).2 hy)) (norm_nonneg _)
    _ ≤ _ := by
      apply (weighted_charge W.H s a ha).trans
      unfold a
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Λ.total_weight _ hr) (by positivity)) hb.le

def velocity (D d R : ℕ) : ℝ := 2 * localCost D d R * growthBase D

theorem velocity_pos (D R : ℕ) (hd : 1 ≤ d) : 0 < velocity D d R :=
  mul_pos (mul_pos (by norm_num) (localCost_pos D R hd)) (zero_lt_one.trans_le (growthBase_ge D))

theorem path_bound (hr : 0 < R) (hb : 0 < b) (hy : 1 ≤ y)
    (gap : Λ.Gap W.A W.C r) {f : TestFn Λ} (hf : W.Ordered f) {t : ℝ} (ht : 0 ≤ t) :
    ‖f (flow W.K t)‖ ≤
      exp (volumeCost D R * Λ.boundary W.A * tailBudget (steps R r) (velocity D d R) b y t) := by
  obtain ⟨i,hi,j,hj,_⟩ := gap.1
  obtain ⟨e,he,_⟩ := Λ.first_exit W.A i j hi (disjoint_right.mp W.disjoint hj)
  have hw := W.weight hr hy ⟨e,he⟩
  let v := velocity D d R*b*y
  let c := volumeCost D R * Λ.boundary W.A * v / y^steps R r
  have hvol := zero_lt_one.trans_le (volume_one D R)
  have hbase := growthBase_ge D
  have hsite : 0 ≤ siteCost D d R := by unfold siteCost; positivity
  have hvel := velocity_pos D R Λ.size_pos
  have yp := zero_lt_one.trans_le hy
  have vp : 0 < v := by unfold v; positivity
  have cp : 0 ≤ c := by unfold c; positivity
  have ev : v = 2 * localCost D d R * (growthBase D*y)*b := by unfold v velocity; ring
  have hc : siteCost D d R * volumeCost D R * W.charge (Λ.boundaryWeight W.A R y) ≤ c := by
    apply (mul_le_mul_of_nonneg_left (W.charge_bound hr hb hy gap) (by positivity :
      0 ≤ siteCost D d R * volumeCost D R)).trans
    unfold c v velocity localCost
    calc
      _ = volumeCost D R * Λ.boundary W.A *
        (1*(2*siteCost D d R*volumeCost D R)*1*b*y) / y^steps R r := by ring
      _ ≤ _ := by gcongr; linarith
  have h := ordered_flow hf hw hb ev cp hc ht
  apply h.trans_eq
  unfold tailBudget
  rw [abs_of_nonneg ht]
  change exp (c/v * (exp (v*t) - 1 - v*t)) =
    exp (volumeCost D R * Λ.boundary W.A * ((exp (v*t) - 1 - v*t)/_))
  congr 1
  unfold c
  field_simp

end Window

def signedPhase (t : ℝ) := if 0 ≤ t then -Complex.I else Complex.I

theorem phase_time (t : ℝ) : (↑|t|:ℂ) * signedPhase t = -((t:ℂ)*Complex.I) := by
  unfold signedPhase
  split
  · rename_i h; rw [abs_of_nonneg h,mul_neg]
  · rename_i h; rw [abs_of_neg (lt_of_not_ge h),Complex.ofReal_neg,neg_mul]

def window (H : Λ.Local R b) (A C : Λ.Region) (gap : Λ.Gap A C r)
    (hd : R < r) (t : ℝ) : Λ.Window R b where
  H := H
  A := A
  C := C
  far i hi j hj := hd.trans_le (gap.2 i hi j hj)
  phase := signedPhase t
  conj := by unfold signedPhase; split <;> simp
  modulus := by unfold signedPhase; split <;> simp

/-- The ordered locality estimate tested against an arbitrary continuous
linear functional. The phase in the imaginary power has modulus one. -/
theorem ordered_locality (H : Λ.Local R b) (hr : 0 < R) (hb : 0 < b)
    {A C : Λ.Region} (gap : Λ.Gap A C r) (hd : R < r)
    (t : ℝ) (hy : 1 ≤ y) (f : Window.TestFn Λ)
    (hf : (window H A C gap hd t).Ordered f) :
    ‖f (cp H.σ (t * Complex.I))‖ ≤
      exp (Window.volumeCost D R * Λ.boundary A *
        tailBudget (steps R r) (Window.velocity D d R) b y t) := by
  let W := window H A C gap hd t
  have he : flow W.K |t| = heat H.E (t * Complex.I) := by
    change NormedSpace.exp ((↑|t|:ℂ) • signedPhase t • H.E.mat) = _
    rw [smul_smul,phase_time,heat]
  have h := W.path_bound hr hb hy gap hf (abs_nonneg t)
  rw [he] at h
  rw [Local.σ, cp_from_heat,map_smul,smul_eq_mul,norm_mul,Complex.norm_exp]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, zero_mul, mul_zero, sub_zero,neg_zero,exp_zero,one_mul]
  simpa only [tailBudget,abs_abs] using h

end JointAreaLaws.Box
