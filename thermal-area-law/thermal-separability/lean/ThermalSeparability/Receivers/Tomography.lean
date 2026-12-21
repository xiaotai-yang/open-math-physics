import ThermalSeparability.Receivers.Measure
import ThermalSeparability.Hot.Polarization

/-!
A finite measurement gives a bound uniform in the number of outputs.
We reuse the four phases of the deletion proof. The deliberately loose
constant here disappears when the information estimate is bootstrapped.
-/
noncomputable section
namespace ThermalSeparability.Receivers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Hot
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

abbrev Outcome (A : Type) := A × A × Fin 4

variable {Y R W : Type} [Fintype Y] [Fintype R] [Fintype W]
  [DecidableEq Y] [DecidableEq R] [DecidableEq W]

def effect (u : Outcome Y) : Op Y :=
  (2 * (Fintype.card Y : ℂ))⁻¹ • ket (ray u.1 u.2.1 u.2.2)

theorem effect_psd (u : Outcome Y) : (effect u).PosSemidef := by
  apply PosSemidef.smul (ket_psd _)
  have h : (2 * (Fintype.card Y : ℂ))⁻¹ = (((2 * (Fintype.card Y : ℝ))⁻¹:ℝ):ℂ) := by
    push_cast; rfl
  rw [h]
  exact Complex.nonneg_iff.mpr ⟨by simp,by simp⟩

theorem effect_sum [Nonempty Y] : (∑ u : Outcome Y, effect u) = 1 := by
  simp only [Fintype.sum_prod_type,effect,← Finset.smul_sum, rays_total]
  exact inv_smul_smul₀ (show (2 * (Fintype.card Y:ℂ)) ≠ 0 by
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) _

theorem effect_le (u : Outcome Y) : effect u ≤ 1 := by
  letI : Nonempty Y := ⟨u.1⟩
  rw [← effect_sum (Y := Y)]
  exact single_le_sum (f := effect) (fun i _ => (effect_psd i).nonneg) (mem_univ u)

theorem effect_single (i j : Y) :
    Matrix.single i j (1:ℂ) =
      (2*(Fintype.card Y:ℂ)) • (∑ z, phase z • effect (i,j,z)) := by
  letI : Nonempty Y := ⟨i⟩
  have hz : 2 * (Fintype.card Y:ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  rw [Finset.smul_sum,←reconstruct]
  exact sum_congr rfl fun z _ => by
    rw [smul_comm, effect,smul_inv_smul₀ hz]

theorem sample_single (X : Op (R × Y)) (r s : R) (i j : Y) :
    sample X (Matrix.single j i 1) r s = X (r,i) (s,j) := by
  simp [sample_apply,single_apply,ite_and,mul_ite]

omit [DecidableEq R] in
theorem hs_entry (X : Op R) (r s : R) : ‖X r s‖ ≤ matHsNorm X := by
  apply le_of_sq_le_sq _ (matHsNorm_nonneg _)
  rw [matHsNorm_sq,matHsNormSq_eq_sum]
  exact (single_le_sum (f := fun i => ‖X r i‖^2) (fun _ _ => sq_nonneg _) (mem_univ s)).trans
    (single_le_sum (f := fun i => ∑ j, ‖X i j‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ r))

theorem pick_effect [Nonempty Y] (X : Op (R × Y)) :
    ∃ u : Outcome Y, ∀ i j : R × Y,
      ‖X i j‖ ≤ 2*Fintype.card Y * (4*matHsNorm (sample X (effect u))) := by
  obtain ⟨u,_,hu⟩ := exists_max_image univ
    (fun u : Outcome Y => matHsNorm (sample X (effect u))) univ_nonempty
  refine ⟨u,?_⟩
  rintro ⟨r,i⟩ ⟨s,j⟩
  rw [← sample_single X r s i j, effect_single, map_smul,map_sum,Matrix.smul_apply,Matrix.sum_apply,
    smul_eq_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _z : Fin 4, matHsNorm (sample X (effect u)) := by
      apply sum_le_sum
      intro z _
      rw [map_smul,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_phase,one_mul]
      exact (hs_entry _ _ _).trans (hu _ (mem_univ _))
    _ = _ := by simp [nsmul_eq_mul]

theorem trace_entry_bound (X M : Op R) (hM : ‖M‖ ≤ 1) {b : ℝ}
    (h : ∀ i j, ‖X i j‖ ≤ b) :
    ‖trace (X*M)‖ ≤ (Fintype.card R:ℝ)^2 * b := by
  rw [Matrix.trace]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : R, ∑ _j : R, b := by
      apply sum_le_sum
      intro i _
      rw [Matrix.diag_apply,Matrix.mul_apply]
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun j _ => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) ((Gibbs.entry_le_norm M j i).trans hM)).trans
          (h i j)
    _ = _ := by simp [sq,nsmul_eq_mul,mul_assoc]

def reserve (R : Type) [Fintype R] (d : ℕ) :=
  (((Fintype.card R:ℝ)*d)^2 * (2*d*4))^2

theorem reserve_nonneg (R : Type) [Fintype R] (d : ℕ) : 0 ≤ reserve R d := sq_nonneg _

theorem first_gain (ρ : State (R × Y)) {M : Op (R × Y)} {h : ℝ}
    (hm : Admissible M) (hh : productBound M h) {d : ℕ} (hd : Fintype.card Y ≤ d) :
    ∃ u : Outcome Y, squareGain (ρ.mean M).re h ≤
      reserve R d * matHsNorm (sample (correlation ρ) (effect u)) ^ 2 := by
  letI : Nonempty Y := (nonempty_state ρ).map Prod.snd
  obtain ⟨u,hu⟩ := pick_effect (correlation ρ)
  refine ⟨u,?_⟩
  have ht := trace_entry_bound _ _ hm.2.1 hu
  let z := matHsNorm (sample (correlation ρ) (effect u))
  have hz : 0 ≤ z := matHsNorm_nonneg _
  have he : (ρ.mean M).re - h ≤ ‖trace (correlation ρ*M)‖ := by
    have hb := hh (left ρ) (right ρ)
    rw [correlation,Matrix.sub_mul,trace_sub]
    exact le_trans (sub_le_sub le_rfl hb)
      ((le_abs_self _).trans (by rw [abs_sub_comm,← Complex.sub_re];exact Complex.abs_re_le_norm _))
  unfold squareGain reserve
  rw [←mul_pow]
  apply pow_le_pow_left₀ (le_max_left _ _)
  apply max_le (by positivity)
  apply (he.trans ht).trans
  rw [Fintype.card_prod,Nat.cast_mul]
  change _ * (_ * (4*z)) ≤ _ * z
  rw [← mul_assoc (2 * (Fintype.card Y:ℝ)) 4, ←mul_assoc]
  gcongr

theorem cap_single {d : ℕ} {M : Op (R × Y)} {q h : ℝ}
    (hd : Fintype.card Y ≤ d) (hm : Admissible M) (hh : productBound M h) (hq : 0 ≤ q)
    {g : Panel R W} (hg : Cap (reserve R d) g) (ρ : State (R × Y × W)) :
    mark M q h (pairLeft ρ).mat + g (pairRight ρ).mat ≤
      reserve R d * (1-matHsNorm (left ρ).mat ^2) := by
  obtain ⟨u,hu⟩ := first_gain (pairLeft ρ) hm hh hd
  rw [add_comm]
  exact (add_le_add le_rfl ((mark_le _ hq _ _).trans hu)).trans
    (piece_bound hg (reserve_nonneg _ _) ρ (effect_psd u) (effect_le _))

end ThermalSeparability.Receivers
