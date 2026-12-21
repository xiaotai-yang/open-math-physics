import JointAreaLaws.Distill.Coherent

/-! Convert the abstract protocol certificate to the three physical
observables controlled by the winding chain. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Finset Real
open JointAreaLaws.Distill.Slots
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536
variable {m n k : ℕ} [NeZero m]

def mix (k : ℕ) (ρ : State (Space m n)) :=
  Distill.present ρ (splitCut m n k)

variable (ρ : State (Space m n))

theorem decode_column (k : ℕ) (i : Space m n) :
    (mix k ρ).ket i ∘ (sides m n k) = column ρ i ∘ code m n := by
  funext p
  change column ρ i ((splitCut m n k) ((splitCut m n k).symm (code m n p))) = _
  rw [Equiv.apply_symm_apply];rfl

theorem accepted_eq (k : ℕ) :
    1 - accepted (mix k ρ) (sides m n k) = illegalMass ρ := by
  have he : (∑ p : Good m n,diag ρ (code m n p)) + illegalMass ρ = 1 :=
    total_discarded ρ (code m n)
  suffices h : accepted (mix k ρ) (sides m n k) =
      ∑ p : Good m n,diag ρ (code m n p) by rw [h];linarith
  simp only [accepted,decode_column]
  simp only [diag_columns,mass,Function.comp_apply,mul_sum]
  rw [sum_comm];rfl

theorem missed_le (hn : n+1 = 2^m) (hk : n+1 = 2*k) :
    missed (mix k ρ) (sides m n k) (west n k) (east n k) ≤ vacancies ρ + 2 := by
  apply le_trans _ (vacancy_sum ρ hn hk)
  simp only [missed,decode_column]
  simp only [deficits,diag_columns,Function.comp_apply,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun p _ => sum_le_sum fun i _ => ?_
  change ρ.p i * (defectCount (west n k) (east n k) p.2 * ‖column ρ i (code m n p)‖^2) ≤
    ρ.p i * ‖column ρ i (code m n p)‖^2 * defectCount (west n k) (east n k) p.2
  exact le_of_eq (by ring)

omit [NeZero m] in
theorem cross_le (v : Data m n → ℂ) (S T : Finset (Fin (n+1))) :
    ∑ i ∈ S, ∑ j ∈ T,form (bond (Bits m) i j) v ≤ 4*(n+1:ℝ)^3 * form (path m n) v := by
  have hh := complete_compare v (show 0+(n+1) ≤ n+1 by omega)
  rw [show segment (N := n+1) 0 (n+1) = univ by ext; simp [mem_segment]; omega,
      complete,form_sum,Nat.cast_add,Nat.cast_one] at hh
  simp only [form_sum] at hh
  apply le_trans _ hh
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => sum_nonneg fun _ _ => bond_nonneg _ _ _))
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => bond_nonneg _ _ _)

theorem distill_price_le (k : ℕ) (v : Space m n → ℂ) :
    Distill.Slots.price (west n k) (east n k) (v ∘ code m n) ≤
      468000000 * (n+1:ℝ) * rate m n * form (ham m n) v := by
  let g (x : World m n) := form (path m n) (lookup v x)
  have hh : ∑ x : ↥(legal m n),g x ≤ 117000000*cube m*form (ham m n) v := by
    simpa only [g] using (show ∑ x : ↥(legal m n),g x.val ≤ _ from
      (Finset.sum_subtype (legal m n) (p := fun x => x ∈ legal m n)
        (fun _ => Iff.rfl) g).symm.le.trans (register_energy v))
  apply le_trans (b := ∑ x : ↥(legal m n),4*(n+1:ℝ)^3*g x)
  · exact sum_le_sum fun x _ => cross_le (lookup v x) _ _
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  unfold rate;ring

theorem billed_le (k : ℕ) :
    billed (mix k ρ) (sides m n k) (west n k) (east n k) ≤
      468000000 * (n+1:ℝ) * rate m n * (ρ.mean (ham m n)).re := by
  rw [billed,mean_form,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [decode_column,mul_left_comm _ (ρ.p i)]
  exact mul_le_mul_of_nonneg_left (distill_price_le k _) (ρ.pos _)

end JointAreaLaws.Lower.Tape
