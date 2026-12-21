import JointAreaLaws.Device.Registers

/-! The same Hamiltonian pays for both the ideal input term and the
entropy of the address multiplicities. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Real Finset Tree Clock Core Lower
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {h t : ℝ}

def Price (m n : ℕ) (t h : ℝ) (K : Op (Row m n)) := ∀ u,
  form K u + (1+unitCost m n)*(∑ a, ((alphabet m).junk a:ℝ)*‖u a‖^2) ≤
    (4*t+h+1)*amount n^2*(alphabet m).swaps u + (1+h)*(alphabet m).invalid u

theorem price_exists (m : ℕ) {j : ℕ} (hn : n+1 = 2^j) (ht : 0 < t) (hh : unitCost m n ≤ h) :
    ∃ K : Op (Row m n), Decode.conditionalHeat (alphabet m).occupied K
      (penalty (alphabet m)) (1+15*amount n/t) ∧ Price m n t h K := by
  obtain ⟨K,hk,hp⟩ := (alphabet m).price hn ht
  refine ⟨K,hk,fun u => ?_⟩
  have he := hp u
  rw [form_add,form_diagonal] at he
  simp only [penalty,mul_assoc (fee _ _),← Finset.mul_sum] at he
  have hd := (alphabet m).junk_cost u
  have hs := mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg (amount n))
    ((alphabet m).swaps_nn u))
  have hi := mul_le_mul_of_nonneg_right hh ((alphabet m).invalid_nn u)
  unfold unitCost amount at *
  linarith

variable {K : Op (Row m n)} (v : Raw R m n → ℂ)

theorem row_estimate (r : R) (hp : Price m n t h K) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    form (rowCharge r K) v + (1+unitCost m n)*(∑ z,
      ((alphabet m).junk (bank z.2.1 r):ℝ)*‖v z‖^2) ≤
      (4*t+h+1)*amount n^2*(∑ z,cellJob v r z) +
        (1+h)*(∑ z,cellFault z r*‖v z‖^2) := by
  rw [row_form]
  simp only [mul_sum,← sum_add_distrib]
  rw [split_row r,split_row r (fun z => (4*t+h+1)*amount n^2*cellJob v r z +
    (1+h)*(cellFault z r * ‖v z‖^2))]
  refine sum_le_sum fun f _ => sum_le_sum fun y _ => ?_
  let u (a : Row m n) := v ((separate R m n).symm (Function.update y r a,f))
  have he (a : Row m n) :
      bank ((separate R m n).symm (Function.update y r a,f)).2.1 r = a := by
    change Function.update y r a r = a;rw [Function.update_self]
  have hs : (alphabet m).swaps u ≤
      ∑ a,cellJob v r ((separate R m n).symm (Function.update y r a,f)) := by
    unfold cellJob
    rw [sum_comm]
    exact sum_le_sum fun e _ => sum_le_sum fun a _ => job_slice _ _ _ _ _ _
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  simp only [cellFault,he,eval_slice]
  have hu := hp u
  rw [form_pair] at hu
  apply hu.trans
  exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl

theorem jobs_first :
    amount n^2 * (∑ r, ∑ z,cellJob v r z) ≤ jobs v := by
  simp_rw [cellJob_eq]
  let f (p : R × Fin n) : Joint R m n := (p.1,aisle p.2)
  have hi : Function.Injective f := fun _ _ he => Prod.ext (congrArg (fun z : Joint R m n => z.1) he)
    (Sum.inl.inj (congrArg Prod.snd he))
  rw [← Fintype.sum_prod_type',mul_sum]
  apply Lower.Tape.sum_embed f (fun _ => mul_nonneg (capacity_pos _).le (sum_nonneg fun _ _ =>
    task_nn _ _ _)) (fun _ _ => mem_univ _) hi.injOn
  intro i _;exact le_rfl

theorem address_price (hp : Price m n t h K) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    form (reference R K) v + (1+unitCost m n)*(∑ z, lost (alphabet m) z.2.1 * ‖v z‖^2) ≤
      (4*t+h+1)*jobs v + (1+h)*(∑ z,faultsIn z.2.1*‖v z‖^2) := by
  have h₀ := sum_le_sum (s := univ) fun r _ => row_estimate v r hp ht hh
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h₀
  have hl : ∑ z, lost (alphabet m) z.2.1 * ‖v z‖^2 =
      ∑ r, ∑ z,((alphabet m).junk (bank z.2.1 r):ℝ)*‖v z‖^2 := by
    simp only [lost,sum_mul];rw [sum_comm]
  have hf : ∑ z,faultsIn z.2.1 * ‖v z‖^2 =
      ∑ r,∑ z,cellFault z r * ‖v z‖^2 := by
    simp only [faultsIn,sum_mul,cellFault]
    rw [sum_comm]
  rw [hf,hl,reference,map_sum,form_sum]
  refine h₀.trans (add_le_add ?_ le_rfl)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (jobs_first v) (by positivity)

end JointAreaLaws.Device
