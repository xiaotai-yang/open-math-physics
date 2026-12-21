import JointAreaLaws.Device.Communication

/-! The full lower quadratic-form estimate before replacing long
connections. It pays for both the conditional partition and the extra
systems in the buffer. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Real Finset Equiv Tree Clock Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {R Y : Type} [Fintype R] [DecidableEq R] [Fintype Y] {m n : ℕ} {q b h T : ℝ}
  {K : Op (Row m n)} (v : Raw R m n × Y → ℂ)

def bill (R : Type) [Fintype R] [DecidableEq R] {m n : ℕ} (K : Op (Row m n)) (h : ℝ) :=
  reference R K + diagonal (fun z => (surcharge h z:ℂ))

def bookCost (K : Op (Row m n)) (h : ℝ) (v : Raw R m n × Y → ℂ) :=
  ∑ y, form (bill R K h) (across v y)

theorem book_price (hp : Price m n b h K) (hb : 0 < b) (hh : 1 ≤ h) :
    bookCost K h v + average v (fun z => lost (alphabet m) z.2.1) ≤
      (4*b+h+1)*dataCost v + (1+h)*average v (fun z => faultsIn z.2.1) +
      h*average v number := by
  rw [bookCost,dataCost,average_by,average_by,average_by,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [bill,form_add,Core.form_diagonal]
  simp only [surcharge,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum]
  have ht := address_price (across v y) hp hb.le (by linarith)
  linarith

theorem pay_soft (hn : 2^m ≤ n+1) (hh : 1 ≤ h) :
    (1+h)*average v (fun z => faultsIn z.2.1) + h*average v number + h*average v numberOut +
      2*average v (fun z => blocked z.2.1) + average v faultTotal ≤
      average v (fun z => soft (24*h) (coded z)) + 24*h*average v overhead := by
  simp only [average,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  linarith [mul_le_mul_of_nonneg_right (soft_lower z hn hh) (sq_nonneg ‖wave v z‖)]

def overheadRate (m : ℕ) (q b h : ℝ) :=
  ((5*b+h+1)*1680000*Clock.expense m)/(q^2) + 144*h*Clock.expense m

def residual (R : Type) [Fintype R] (m n : ℕ) (q b h : ℝ) :=
  dilution R m n b + 144*h*leakage m q*width R m n

theorem provision (hq : |q| ≤ 1) (h₀ : 0 < q) (hℓ : leakage m q ≤ 1)
    (hb : 0 < b) (hh : 1 ≤ h) (hw : overheadRate m q b h ≤ T) :
    (5*b+h+1)*dataCost v + 24*h*average v overhead ≤
      T * energy hq v + 144*h*leakage m q*width R m n*Lower.mass v := by
  have hi : 0 ≤ 5*b+h+1 := by linarith
  have hc : 0 ≤ 24*h := by linarith
  have ht := mul_le_mul_of_nonneg_left (price_overhead v hq) hc
  have he := mul_le_mul_of_nonneg_right hw (energy_nn v hq)
  have hf : (5*b+h+1)*dataCost v ≤
      (5*b+h+1)*1680000*Clock.expense m / q^2 * energy hq v := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (data_pay v hq hℓ) hi]
  unfold overheadRate at he
  rw [add_mul] at he
  linarith

variable (O : Address R m → Tree.Test (Waves Y))

theorem lower (hq : |q| ≤ 1) (h₀ : 0 < q) (hℓ : leakage m q ≤ 1)
    (hn : 2^m ≤ n+1) (hb : 0 < b) (hh : 1 ≤ h)
    (hp : Price m n b h K) (hw : overheadRate m q b h ≤ T) :
    message O v (Tree.read (alphabet m)) + bookCost K h v + h*average v numberOut ≤
    output O v + average v (fun z => soft (24*h) (coded z)) + T*energy hq v +
      residual R m n q b h*Lower.mass v := by
  have h₁ := (abs_le.mp (delivered O v hb)).2
  have h₂ := pay_soft v hn hh
  have h₃ := provision v hq h₀ hℓ hb hh hw
  have h₄ := book_price v hp hb hh
  unfold residual
  linarith

end JointAreaLaws.Device
