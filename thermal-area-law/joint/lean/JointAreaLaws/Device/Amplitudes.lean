import JointAreaLaws.Device.Price

/-! Amplitudes on all the leads, grouped by physical-memory index.
The placement and propagation bounds apply without a product assumption. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Finset Real Equiv Tree Clock
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {R Y : Type} [Fintype R] [DecidableEq R] [Fintype Y] {m n : ℕ}

abbrev Waves (Y : Type) [Fintype Y] := EuclideanSpace ℂ Y
abbrev Index (R : Type) (m n : ℕ) := World R m n × Vault R m n
def merge (j : Index R m n) (x : Book R m n) : Raw R m n := (j.1,x,j.2)

theorem split {G : Type} [AddCommMonoid G] (F : Raw R m n → G) :
    ∑ z,F z = ∑ j : Index R m n, ∑ x, F (merge j x) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁ := World R m n) (α₂ := Vault R m n)]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type,sum_comm];rfl

variable (v : Raw R m n × Y → ℂ)

def wave (z : Raw R m n) : Waves Y := WithLp.toLp 2 fun y => v (z,y)
def slice (j : Index R m n) (x : Book R m n) := wave v (merge j x)
def across (y : Y) (z : Raw R m n) := v (z,y)

omit [Fintype R] [DecidableEq R] in
theorem wave_norm (z) : ‖wave v z‖^2 = ∑ y, ‖across v y z‖^2 := EuclideanSpace.norm_sq_eq _

theorem wave_mass : ∑ z, ‖wave v z‖^2 = Lower.mass v := by
  simp only [wave_norm,Lower.mass]
  conv_rhs => rw [Fintype.sum_prod_type]
  rfl

theorem across_mass : ∑ y, Lower.mass (across v y) = Lower.mass v := by
  simp only [Lower.mass];rw [Fintype.sum_prod_type,sum_comm];rfl

def average (v : Raw R m n × Y → ℂ) (g : Raw R m n → ℝ) :=
  ∑ z,g z * ‖wave v z‖^2

theorem average_by (g) : average v g = ∑ y,∑ z,g z*‖across v y z‖^2 := by
  simp only [average,wave_norm,mul_sum];rw [sum_comm]

theorem avg_mono {f g : Raw R m n → ℝ} (h : ∀ z,f z ≤ g z) : average v f ≤ average v g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (h z) (sq_nonneg _)

theorem slice_mass : ∑ j,Tree.mass (slice v j) = Lower.mass v := by
  rw [← wave_mass,split];rfl

omit [Fintype R] in
theorem inner_load (j : Index R m n) (x : Book R m n) (e : Joint R m n) :
    loadCost (alphabet m) (slice v j) e x ≤ ∑ y, task e (across v y) (merge j x) := by
  let z := merge j x
  rw [loadCost]
  split
  · rename_i h
    have he : openEdge (alphabet m) e z.2.1 := h
    rw [EuclideanSpace.norm_sq_eq]
    apply sum_le_sum
    intro y _
    change _ ≤ task e _ z
    rw [task,if_pos he]
    apply le_add_of_le_of_nonneg _ (by split;exact sq_nonneg _;exact le_rfl)
    rw [gateCost,PiLp.sub_apply,PiLp.smul_apply]
    exact le_rfl
  exact sum_nonneg fun _ _ => task_nn _ _ _

theorem slice_toll :
    ∑ j, movement (alphabet m) (slice v j) ≤ ∑ y, jobs (across v y) := by
  unfold movement jobs
  rw [sum_comm,sum_comm (s := univ) (t := univ)
    (f := fun y e => capacityEdge e.2 * ∑ z, task (m := m) (n := n) e (across v y) z)]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_sum,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (capacity_pos _).le
  rw [sum_comm (s := univ) (f := fun y z => task e (across v y) z),split]
  exact sum_le_sum fun j _ => sum_le_sum fun x _ => inner_load v j x e

theorem slice_jam (j : Index R m n) :
    blockage (alphabet m) (slice v j) =
      ∑ x,blocked x * ‖slice v j x‖^2 := by
  unfold blockage blocked
  simp only [jam,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun e _ => ?_
  unfold jamCost
  rw [mul_assoc]
  by_cases h : splitEdge e.2 = true
  · simp [h,full,both,empty,bit,ite_mul,jamWeight]
  simp [jamWeight,h]

theorem total_jam :
    ∑ j, blockage (alphabet m) (slice v j) = average v (fun z => blocked z.2.1) := by
  simp_rw [slice_jam]
  rw [average,split];rfl

end JointAreaLaws.Device
