import JointAreaLaws.Growth
import JointAreaLaws.Cutoff

/-!
Geometric weights based at physical boundary edges. Summing a geometric
majorant over shells replaces reverse counting of paths. Each path still
has to cross at least ceil(r/R) interaction ranges.
-/
noncomputable section
namespace JointAreaLaws
open Finset Real

theorem steps_le_iff {R r n : ℕ} (hr : 0 < R) : steps R r ≤ n ↔ r ≤ n*R := by
  rw [steps,Nat.ceil_le,div_le_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

theorem steps_add {R r s : ℕ} (hr : 0 < R) (h : r ≤ s + R) :
    steps R r ≤ steps R s + 1 := by
  have he : s ≤ steps R s * R := (steps_le_iff hr).mp le_rfl
  rw [steps_le_iff hr,add_mul,one_mul]
  omega

theorem half_series (N : ℕ) : ∑ i ∈ range N, (1/2:ℝ)^i ≤ 2 := by
  have h (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^i = 2-2*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

namespace Box
open Window
variable {D d R : ℕ} (Λ : Box D d)

def growthBase (D : ℕ) := 2 * (2:ℝ)^D

theorem growthBase_ge (D : ℕ) : 1 ≤ growthBase D :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

theorem shell_scalar (D R m : ℕ) :
    (((2*(m*R)+1)^D : ℕ) : ℝ) / growthBase D ^ m ≤ volumeCost D R * (1/2:ℝ)^m := by
  have he : 2 * (m*R)+1 ≤ (2*R+1)*2^m := by
    have h : m < 2^m := Nat.lt_two_pow_self
    nlinarith
  have hle : (((2*(m*R)+1)^D : ℕ) : ℝ) ≤ (((2*R+1)^D * (2^D)^m:ℕ) : ℝ) := by
    rw [← pow_mul, Nat.mul_comm D m,pow_mul,← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left he D
  unfold growthBase volumeCost
  apply (div_le_div_of_nonneg_right hle (by positivity)).trans_eq
  push_cast
  rw [mul_pow 2 ((2:ℝ)^D), one_div,inv_pow]
  field_simp

def shell (R : ℕ) (x : Λ.Point) (y : ℝ) (i : Λ.Point) :=
  ((growthBase D*y) ^ steps R (Λ.distance x i))⁻¹

theorem shell_sum (hr : 0 < R) (x : Λ.Point) :
    ∑ i, Λ.shell R x 1 i ≤ volumeCost D R * 2 := by
  let f := fun i => steps R (Λ.distance x i)
  let N := univ.sup f + 1
  have h (i : Λ.Point) (hi : i ∈ univ) : f i ∈ range N :=
    mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := f) hi))
  rw [← sum_fiberwise_of_maps_to h]
  calc
    _ ≤ ∑ m ∈ range N, volumeCost D R * (1/2:ℝ)^m := by
      refine sum_le_sum fun m _ => ?_
      let s := univ.filter fun i => f i = m
      have hc : s.card ≤ (2*(m*R)+1)^D := by
        apply le_trans _ (Λ.ball_card x (m*R))
        apply card_le_card
        exact fun i hi => mem_filter.mpr ⟨mem_univ _,(steps_le_iff hr).mp
          (le_of_eq (mem_filter.mp hi).2)⟩
      apply le_trans _ (shell_scalar D R m)
      calc
        _ = ∑ _ ∈ s, (growthBase D ^ m)⁻¹ := by
          refine sum_congr rfl fun i hi => ?_
          unfold shell
          rw [mul_one,show steps R (Λ.distance x i) = m from (mem_filter.mp hi).2]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
            (by unfold growthBase; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (half_series N) (by unfold volumeCost; positivity)

def boundaryWeight (A : Λ.Region) (R : ℕ) (y : ℝ) (i : Λ.Point) :=
  ∑ e ∈ Λ.edges A, Λ.shell R e.1 y i

theorem total_weight (A : Λ.Region) (hr : 0 < R) :
    ∑ i, Λ.boundaryWeight A R 1 i ≤ Λ.boundary A * (volumeCost D R*2) := by
  unfold boundaryWeight
  rw [sum_comm]
  apply (sum_le_sum fun e _ => Λ.shell_sum hr e.1).trans_eq
  rw [sum_const,nsmul_eq_mul]
  rfl

namespace Window
variable {Λ} {b y : ℝ} (W : Λ.Window R b)

theorem weight (hr : 0 < R) (hy : 1 ≤ y) (ha : (Λ.edges W.A).Nonempty) :
    W.Weight (Λ.boundaryWeight W.A R y) (growthBase D*y) := by
  have hp := one_le_mul_of_one_le_of_one_le (growthBase_ge D) hy
  have hpos := zero_lt_one.trans_le hp
  refine ⟨?_,?_,?_,hp⟩
  · exact fun i => sum_pos (fun e _ => by unfold shell; positivity) ha
  · intro i _ j _ hd
    unfold boundaryWeight
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro e _
    have ht : Λ.distance e.1 i ≤ Λ.distance e.1 j + R :=
      (Λ.distance_triangle _ j _).trans (Nat.add_le_add_left
        ((Λ.distance_symm _ _).trans_le hd) _)
    have hle := pow_le_pow_right₀ hp (steps_add hr ht)
    rw [pow_succ] at hle
    unfold shell
    rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul,mul_comm] using hle
  · intro i hi j hj hd
    obtain ⟨z,hz,hlt⟩ := Λ.first_exit W.Aᶜ i j hi (fun h => mem_compl.mp h hj)
    obtain ⟨hz₁,hz₂,hz₃⟩ := (mem_filter.mp hz).2
    let e := (z.2,z.1)
    have he : e ∈ Λ.edges W.A := mem_filter.mpr ⟨mem_univ _,by simpa using hz₂,
      mem_compl.mp hz₁,(Λ.distance_symm _ _).trans hz₃⟩
    have hd' : steps R (Λ.distance e.1 i) ≤ 1 := by
      rw [steps_le_iff hr,one_mul]
      exact (Λ.distance_triangle _ z.1 _).trans (by
        change Λ.distance z.2 z.1 + _ ≤ _
        rw [Λ.distance_symm z.2 z.1,hz₃]; omega)
    have hle := single_le_sum (s := Λ.edges W.A) (f := fun e => Λ.shell R e.1 y i)
      (fun _ _ => by unfold shell; positivity) he
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hpos.le)
    change 1 ≤ growthBase D*y * Λ.shell R e.1 y i
    rw [shell,← div_eq_mul_inv,one_le_div (by positivity)]
    simpa using pow_le_pow_right₀ hp hd'

end Window
end Box
end JointAreaLaws
