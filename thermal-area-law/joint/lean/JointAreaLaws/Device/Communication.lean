import JointAreaLaws.Device.Amplitudes

/-! Sum the tree inequalities across private work and control slices.
The estimates hold for vectors with arbitrary lead entanglement. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Real Finset Equiv Tree Clock
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {R Y : Type} [Fintype R] [DecidableEq R] [Fintype Y] {m n : ℕ} {q b : ℝ}
  (O : Address R m → Tree.Test (Waves Y)) (v : Raw R m n × Y → ℂ)

def energy (hq : |q| ≤ 1) (v : Raw R m n × Y → ℂ) := ∑ y, Clock.cost hq (across v y)

def dataCost (v : Raw R m n × Y → ℂ) := ∑ y, jobs (across v y)

def message (O : Address R m → Tree.Test (Waves Y)) (v : Raw R m n × Y → ℂ)
    (f : Book R m n → Address R m → Bool) :=
  ∑ z, idealValue O (f z.2.1) (wave v z)

def output (O : Address R m → Tree.Test (Waves Y)) (v : Raw R m n × Y → ℂ) :=
  ∑ z,contact O (coded z) (wave v z)

theorem energy_nn (hq : |q| ≤ 1) : 0 ≤ energy hq v :=
  sum_nonneg fun _ _ => cost_pos _ _

theorem data_pay (hq : |q| ≤ 1) (hℓ : leakage m q ≤ 1) :
    q^2*dataCost v ≤ 1680000*Clock.expense m*energy hq v := by
  rw [dataCost,energy,Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun _ _ => hard_comparison _ _ hℓ

theorem price_overhead (hq : |q| ≤ 1) :
    average v overhead ≤ 6*Clock.expense m*energy hq v +
      6*leakage m q * width R m n * Lower.mass v := by
  rw [average_by,energy,← across_mass,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => overhead_paid _ _

theorem avg_contact :
    |output O v - ∑ z,tip (alphabet m) O z.2.1 (wave v z)| ≤ average v faultTotal := by
  rw [output,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => contact_error _ _ _)

theorem relay (hb : 0 < b) (f : Book R m n → Address R m → Bool) (loss : Book R m n → ℝ)
    (hr : ∀ j, |(∑ x,idealValue O (f x) (slice v j x)) - ∑ x,tip (alphabet m) O x (slice v j x)| ≤
      Tree.expense (alphabet m) (slice v j) b + dilution R m n b * Tree.mass (slice v j) +
        ∑ x,loss x * ‖slice v j x‖^2) :
    |message O v f-output O v| ≤ b*dataCost v +
      2*average v (fun z => blocked z.2.1) + dilution R m n b*Lower.mass v +
      average v (fun z => loss z.2.1) + average v faultTotal := by
  have hc := avg_contact O v
  rw [abs_sub_comm] at hc
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hc)
  rw [message,split,split (fun z => tip (alphabet m) O z.2.1 (wave v z)),
    ← sum_sub_distrib,← total_jam,← slice_mass,average,split]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => hr j)).trans ?_)
  simp only [expense_split,sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (slice_toll v) hb.le) le_rfl) le_rfl) le_rfl

theorem delivered (hb : 0 < b) :
    |message O v (Tree.read (alphabet m))-output O v| ≤ b*dataCost v +
      2*average v (fun z => blocked z.2.1) + dilution R m n b*Lower.mass v +
      average v (fun z => lost (alphabet m) z.2.1) + average v faultTotal :=
  relay O v hb _ (lost (alphabet m)) fun _ => route _ _ _ hb

def Exact (v : Raw R m n × Y → ℂ) :=
  ∀ z,wave v z ≠ 0 → proper (alphabet m) z.2.1 ∧ unique (alphabet m) z.2.1

theorem delivered_exact (hb : 0 < b) (h : Exact v) :
    |message O v (content (alphabet m))-output O v| ≤ b*dataCost v +
      2*average v (fun z => blocked z.2.1) + dilution R m n b*Lower.mass v +
      average v (fun z => extra (alphabet m) z.2.1) + average v faultTotal := by
  refine relay O v hb _ (extra (alphabet m)) fun j => trial_route _ _ _ hb ?_
  intro x hx
  exact (admissible_iff _ _).mp (h (merge j x) hx)

end JointAreaLaws.Device
