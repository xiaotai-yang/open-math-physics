import Magnets.Time.Volume

/-!
# Universal logarithmic lower bound for the exact rate-one Pauli sampler
No assumption on equilibrium correlations enters the proof. The constants
are uniform over all samples with the stated range and incident norm.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {F : Family d}

theorem logarithmic_lower (h : Regular F) : ∃ c : ℝ, 0 < c ∧
    ∀ S ∈ F, Lower S (c * log (2+S.size)) := by
  obtain ⟨R,J,u⟩ := h
  obtain ⟨k⟩ := cone_exists d R u.nonneg
  obtain ⟨W,p,w⟩ := k.bank_variance
  let A := log 3 + log 16 + log W + 2*log 4 + 2*J + 8*d*(k.slope+1)
  let B := 8*k.M+1+2*k.rate+8*d*k.slope
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have z := k.rate_pos
  let C := |A| * (k.rate/log 2) + |B| + 1
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C⁻¹,by positivity,fun S hs t ht => ?_⟩
  have hr := u.range S hs
  have hj := u.incident S hs
  obtain ⟨r,e,m⟩ := k.room ht.1
  obtain ⟨D,hD,b⟩ := pack S.sites r
  obtain ⟨P,q⟩ := k.bank_signal D hr hj hD ht.1 m
  have v := ht.diameter (bank_herm D P) (bank_center D P) (w S hr hj D P ht.1)
  have i := cardinal_log p S.size_pos b ((pow_le_pow_left₀ (by positivity) q 2).trans v) e
  have a : log (2+S.size) ≤ A+B*t := by
    have j : (1:ℝ) ≤ S.size := by exact_mod_cast S.size_pos
    have l := log_le_log (by positivity : 0 < 2+(S.size:ℝ))
      (show 2+(S.size:ℝ) ≤ 3*S.size by linarith)
    rw [log_mul (by norm_num) (by positivity)] at l
    unfold A B
    linarith only [i,l]
  rw [inv_mul_le_iff₀ pc]
  apply a.trans
  have r : 1 ≤ k.rate/log 2*t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₂,one_mul]
    exact k.speed_limit hr hj ht
  unfold C
  linarith only [ht.1,le_abs_self A,mul_le_mul_of_nonneg_left r (abs_nonneg A),
    mul_le_mul_of_nonneg_right (le_abs_self B) ht.1]

theorem logarithmic_upper (h : Rapid F) : ∃ C : ℝ, 0 < C ∧
    ∀ S ∈ F, Upper S (C * log (2+S.size)) := by
  obtain ⟨A,B,ha,hb,p⟩ := h
  refine ⟨A+2*B,by positivity,fun S hs => ?_⟩
  have e := mixTime_nonneg S.size ha.le hb.le (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  refine ⟨_,⟨e,fun ρ O => (p S hs _ (by norm_num) (by norm_num) _ le_rfl ρ O).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg O))⟩,?_⟩
  have l := log_le_log (by norm_num : (0:ℝ) < 2)
    (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) S.size))
  rw [mixTime,show ((1:ℝ)/4)⁻¹ = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left l hb.le]

/-- Two-sided finite-volume bounds for each sample with at least two sites. -/
def LogTime (F : Family d) : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ S ∈ F, 2 ≤ S.size → c*log S.size ≤ time S ∧ time S ≤ C*log S.size

theorem logarithmic (h : Regular F) (p : Rapid F) : LogTime F := by
  obtain ⟨c,hc,k⟩ := logarithmic_lower h
  obtain ⟨C,hC,g⟩ := logarithmic_upper p
  refine ⟨c,2*C,hc,by positivity,fun S hs e => ?_⟩
  have z : (2:ℝ) ≤ S.size := by exact_mod_cast e
  have q := log_le_log (by linarith : (0:ℝ) < S.size)
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))
  have l := log_le_log (by positivity : 0 < 2+(S.size:ℝ))
    (show 2+(S.size:ℝ) ≤ (S.size:ℝ)^2 by nlinarith)
  rw [log_pow,Nat.cast_ofNat] at l
  exact ⟨(mul_le_mul_of_nonneg_left q hc.le).trans ((k S hs).le_time (g S hs)),
    (g S hs).time_le.trans (by linarith only [mul_le_mul_of_nonneg_left l hC.le])⟩

end Magnets
