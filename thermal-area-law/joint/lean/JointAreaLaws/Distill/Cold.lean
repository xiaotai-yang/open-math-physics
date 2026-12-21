import JointAreaLaws.Distill.RegisterCost

/-!
Cooling the existing chain by a larger fixed constant makes the
certificate strong enough for the explicit parity protocol. The length
and the power of the logarithm are unchanged.
-/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Finset Real
open JointAreaLaws.Distill.Slots
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536
variable {m n k : ℕ} [NeZero m]

def cold (m n : ℕ) [NeZero m] : ℝ := 100000000 * cooling m n

theorem cold_pos (m n : ℕ) [NeZero m] : 0 < cold m n :=
  mul_pos (by norm_num) (cooling_pos m n)

theorem illegal_cost (ρ : State (Space m n)) :
    illegalMass ρ ≤ (ρ.mean (ham m n)).re := by
  rw [illegal_eq,mean_form]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (off_bound _) (ρ.pos _)

variable (hn : n+1=2^m) (hk : n+1=2*k) (hL : 100000000000 ≤ k)
  (E : Energy (Space m n)) (he : E.mat = (cold m n:ℂ) • ham m n)

include hn he in
theorem cold_energy :
    rate m n * (E.gibbs.mean (ham m n)).re ≤ (n+1:ℝ)/100000000000000000000 := by
  have ht := pressure_bound E hn (show 3000000000*rate m n ≤ cold m n from by
    unfold cold cooling;linarith [rate_pos (m := m) (n := n)]) he
  have hh := (mean_exp E).trans ht
  have hs := (le_mul_of_one_le_left (exp_pos _).le (ground_bound hn E he)).trans hh
  rw [exp_le_exp,he,State.mean_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hs
  unfold cold cooling at hs
  linarith [show (0:ℝ) ≤ n by positivity]

include hn he in
theorem cold_legal (k : ℕ) :
    1 - accepted (mix k E.gibbs) (sides m n k) ≤ 1/10000000000 := by
  rw [accepted_eq]
  apply (illegal_cost E.gibbs).trans
  have h : (n:ℝ)+1 ≤ rate m n :=
    (le_mul_of_one_le_right (by positivity) (show 1 ≤ (m:ℝ) by exact_mod_cast NeZero.pos m)).trans
      (rate_volume _ _)
  apply le_of_mul_le_mul_left _ (rate_pos (m := m) (n := n))
  refine (cold_energy hn E he).trans ?_
  linarith [show (0:ℝ) ≤ n by positivity]

include hn hk he in
theorem cold_billed :
    billed (mix k E.gibbs) (sides m n k) (west n k) (east n k) ≤ (k:ℝ)^2/10000000000 := by
  have h : (n:ℝ)+1 = 2*k := by exact_mod_cast hk
  apply (billed_le E.gibbs k).trans
  rw [mul_assoc (468000000 * (n+1:ℝ))]
  apply (mul_le_mul_of_nonneg_left (cold_energy hn E he) (by positivity)).trans
  rw [h]
  linarith [sq_nonneg (k:ℝ)]

include hn hk hL he in
theorem cold_missed :
    missed (mix k E.gibbs) (sides m n k) (west n k) (east n k) ≤ (k:ℝ)/10000000000 := by
  have h : (n:ℝ)+1 = 2*k := by exact_mod_cast hk
  have hk' : (100000000000:ℝ) ≤ k := by exact_mod_cast hL
  apply (missed_le E.gibbs hn hk).trans
  have h₁ := vacancies_le E.gibbs
  have h₂ := cold_energy hn E he
  linarith

abbrev FlagsA (m n k : ℕ) [NeZero m] := Tag (ZMod k) (LeftHalf m n k)
abbrev FlagsB (m n k : ℕ) [NeZero m] := Tag (ZMod k) (RightHalf m n k)

include hn hk hL he in
theorem cold_decoder [NeZero k] :
    ∃ D : Distill.Decoder (LeftHalf m n k) (RightHalf m n k) (FlagsA m n k)
      (FlagsB m n k) (ZMod k), (k:ℝ)*(6/25) < D.mean (mix k E.gibbs) := by
  let r : Bits m ≃ ZMod k × Distill.B2 :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod,ZMod.card,ZMod.card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← hn,hk,mul_comm])
  obtain ⟨t,h⟩ := certificate (mix k E.gibbs) r (coherent_cut m n k)
    (by rw [ZMod.card,west_card hk];omega) (by rw [ZMod.card,east_card hk];omega)
    (cold_legal hn E he k) (by rw [ZMod.card];exact cold_missed hn hk hL E he)
    (by rw [ZMod.card];exact cold_billed hn hk E he)
  rw [ZMod.card] at h
  exact ⟨_,h⟩

end JointAreaLaws.Lower.Tape
