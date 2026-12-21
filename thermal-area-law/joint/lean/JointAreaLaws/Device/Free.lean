import JointAreaLaws.Device.Variational

/-! Free-energy comparison for the full address router and an
arbitrary bank of leads. The input state may itself be the reduction
of a larger device containing the paths. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Real Finset Equiv Tree Clock
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {R Y : Type} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {m n j : ℕ} {q b h T s : ℝ}

def overheadFee (R : Type) [Fintype R] (m n : ℕ) (b h : ℝ) :=
  Fintype.card R * (1 + 15*amount n/b) + tax R m n h

def error (R : Type) [Fintype R] (m n : ℕ) (q b h s : ℝ) :=
  overheadFee R m n b h + residual R m n q b h + trialRate R m n q b h s

structure Scale (m n : ℕ) (q b h T s : ℝ) : Prop where
  length : ∃ j : ℕ, n+1 = 2^j
  large : 2^m < n+1
  amplitude : 0 < q
  small : |q| ≤ 1
  thin : leakage m q ≤ 1
  accuracy : 0 < b
  overhead : 1 ≤ h
  price : unitCost m n ≤ h
  sparse : 0 ≤ s
  capacity : 2^m ≤ ((n+1-2^m:ℕ):ℝ)*s
  budget : overheadRate m q b h ≤ T

theorem information_tax (H : Scale m n q b h T s) (ρ : State (Raw R m n × Y)) (hp : ρ.Faithful) :
    ∃ K : Op (Row m n), Price m n b h K ∧
      S ρ ≤ S (requested ρ) + overheadFee R m n b h +
        ((left (decoded ρ)).mean (bill R K h)).re := by
  obtain ⟨j,hj⟩ := H.length
  obtain ⟨K,hk,hK⟩ := price_exists _ hj H.accuracy H.price
  refine ⟨K,hK,?_⟩
  have h₁ := Decode.read_entropy (observe_surj (R := R) H.large.le) (with_aux R hk h)
    (decoded ρ) (decoded_faithful hp)
  rw [show S (decoded ρ) = S ρ from S_relabel _ _] at h₁
  exact h₁

def billOut (h : ℝ) (ρ : State (Raw R m n × Y)) :=
  h * ((left ρ).mean (asNumber number)).re

theorem free_gap (H : Scale m n q b h T s) (L : Fields R Y m)
    (D : Energy (Input R m × Y)) (hD : D.mat = Decode.block L.aim)
    (ρ : State (Raw R m n × Y)) (hp : ρ.Faithful) :
    (requested ρ).entropy D.gibbs + billOut h ρ ≤
      ρ.entropy (L.virtual H.small n h T).gibbs + error R m n q b h s := by
  obtain ⟨K,hk,he⟩ := information_tax H ρ hp
  have h₁ := L.lower_mean ρ H.small H.amplitude H.thin H.large.le H.accuracy
    H.overhead hk H.budget
  have h₂ := L.trial_bound D hD H.small H.amplitude H.thin T H.accuracy H.overhead
    H.sparse H.capacity H.large
  rw [Energy.entropy_formula,Energy.entropy_formula,hD,error,billOut]
  unfold S at he
  linarith

theorem request_faithful {ρ : State (Raw R m n × Y)} (hp : ρ.Faithful) (hn : 2^m ≤ n+1) :
    (requested ρ).Faithful :=
  Decode.read_herald observe (observe_surj hn) (decoded_faithful hp)

end JointAreaLaws.Device
