import Gibbs.Analysis.Duhamel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From one weighted commutator estimate to finite speed

Fix any time horizon. A bound R on that entire interval improves to
2 B + R / 2 by a single comparison. Taking the infimum removes R.
No estimate of the dimension or the number of sites enters the answer.
-/
noncomputable section
open Real Set
namespace Gibbs

lemma improve_by_half {P : ℝ → Prop} {B q : ℝ} (exists_bound : ∃ R, P R)
    (nonneg : ∀ R, P R → 0 ≤ R) (improve : ∀ R, P R → P (2 * B + R / 2))
    (bound : ∀ R, P R → q ≤ R) : q ≤ 4 * B := by
  let S := {R | P R}
  have he : S.Nonempty := exists_bound
  have hb : BddBelow S := ⟨0, fun R h => nonneg R h⟩
  have h : 2 * sInf S - 4 * B ≤ sInf S := le_csInf he fun R hR => by
    have hh := csInf_le hb (show 2 * B + R / 2 ∈ S from improve R hR)
    linarith
  exact (le_csInf he (fun R hR => bound R hR)).trans (by linarith)

lemma exp_barrier (a v : ℝ) (s : ℝ) :
    HasDerivAt (fun u => a * exp (v * u)) (a * (exp (v * s) * v)) s := by
  simpa only [mul_one] using (((hasDerivAt_id' s).const_mul v).exp.const_mul a)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] {ι : Type*}

/-- Weighted localization of an orbit. Both the weights and the observables
measuring its variation can be chosen after the generator is fixed. On the
output side each site may use a different contractive comparison evolution. -/
theorem finite_speed_to (V : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ V, 0 < w i)
    (δ : ι → X →L[ℂ] X) (hd : ∀ i ∈ V, ∀ x, ‖δ i x‖ ≤ 2 * ‖x‖)
    (L : X →L[ℂ] X) (Pout : ι → X →L[ℂ] X)
    (flow : ∀ i ∈ V, ∀ t : ℝ, 0 ≤ t → ∀ x, ‖evolution (Pout i) t x‖ ≤ 2 * ‖x‖)
    {M : ℝ} (hM : 0 ≤ M)
    (comm : ∀ x R, 0 ≤ R → (∀ j ∈ V, ‖δ j x‖ ≤ R * w j) →
      ∀ i ∈ V, ‖defect L (Pout i) (δ i) x‖ ≤ M * R * w i)
    {A : X} {B : ℝ} (hB : 0 ≤ B) (init : ∀ i ∈ V, ‖δ i A‖ ≤ B * w i)
    {t : ℝ} (ht : 0 ≤ t) (i : ι) (hi : i ∈ V) :
    ‖δ i (evolution L t A)‖ ≤ 4 * B * w i * exp (4 * M * t) := by
  let v := 4 * M
  have hv : 0 ≤ v := by unfold v; positivity
  let P := fun R : ℝ => 0 ≤ R ∧ ∀ j ∈ V, ∀ s ∈ Icc 0 t,
    ‖δ j (evolution L s A)‖ ≤ R * w j * exp (v * s)
  have base : ∃ R, P R := by
    have cts : Continuous (fun u : ℝ => ‖evolution L u A‖) :=
      continuous_iff_continuousAt.mpr fun u => (orbit_deriv L A u).continuousAt.norm
    obtain ⟨s₀,_,maximal⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) cts.continuousOn
    let r := fun j => 2 * ‖evolution L s₀ A‖ / w j
    have hr (j) (hj : j ∈ V) : 0 ≤ r j := div_nonneg (by positivity) (hw j hj).le
    have hsum := Finset.sum_nonneg hr
    refine ⟨∑ j ∈ V, r j, hsum, fun j hj s hs => ?_⟩
    have h := (div_le_iff₀ (hw j hj)).mp (show r j ≤ ∑ k ∈ V, r k from
      Finset.single_le_sum hr hj)
    have h₁ := (hd j hj _).trans (mul_le_mul_of_nonneg_left (maximal hs) (by norm_num))
    exact h₁.trans (h.trans
      (le_mul_of_one_le_right (mul_nonneg hsum (hw j hj).le)
        (one_le_exp (mul_nonneg hv hs.1))))
  have better (R : ℝ) (hR : P R) : P (2 * B + R / 2) := by
    have hn := hR.1
    refine ⟨by positivity, fun j hj s hs => ?_⟩
    have hwj := hw j hj
    have h := duhamel_bound (L := L) (M := Pout j) (δ j) A hs.1
      (exp_barrier (R * w j / 2) v) (by
        intro u hu
        have h₁ (k) (hk : k ∈ V) :
            ‖δ k (evolution L u A)‖ ≤ R * exp (v * u) * w k := by
          rw [mul_right_comm]
          exact hR.2 k hk u ⟨hu.1, hu.2.trans hs.2⟩
        apply (flow j hj _ (sub_nonneg.mpr hu.2) _).trans
        apply (mul_le_mul_of_nonneg_left (comm _ _ (by positivity) h₁ j hj)
          (show (0:ℝ) ≤ 2 by norm_num)).trans
        exact le_of_eq (by unfold v; ring))
    have h' := (flow j hj s hs.1 (δ j A)).trans
      (mul_le_mul_of_nonneg_left (init j hj) (by norm_num))
    apply (norm_le_norm_sub_add _ (evolution (Pout j) s (δ j A))).trans
    rw [mul_zero, exp_zero] at h
    have h'' := le_mul_of_one_le_right (show 0 ≤ B * w j by positivity)
      (one_le_exp (mul_nonneg hv hs.1))
    linarith [mul_nonneg hn hwj.le]
  rw [mul_assoc (4 * B), ← div_le_iff₀ (mul_pos (hw i hi) (exp_pos _))]
  apply improve_by_half base (fun _ h => h.1) better
  intro R hR
  rw [div_le_iff₀ (mul_pos (hw i hi) (exp_pos _)), ← mul_assoc]
  exact hR.2 i hi t (right_mem_Icc.mpr ht)

theorem finite_speed (V : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ V, 0 < w i)
    (δ : ι → X →L[ℂ] X) (hd : ∀ i ∈ V, ∀ x, ‖δ i x‖ ≤ 2 * ‖x‖)
    (L : X →L[ℂ] X) (flow : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖evolution L t x‖ ≤ 2 * ‖x‖)
    {M : ℝ} (hM : 0 ≤ M)
    (comm : ∀ x R, 0 ≤ R → (∀ j ∈ V, ‖δ j x‖ ≤ R * w j) →
      ∀ i ∈ V, ‖defect L L (δ i) x‖ ≤ M * R * w i)
    {A : X} {B : ℝ} (hB : 0 ≤ B) (init : ∀ i ∈ V, ‖δ i A‖ ≤ B * w i)
    {t : ℝ} (ht : 0 ≤ t) (i : ι) (hi : i ∈ V) :
    ‖δ i (evolution L t A)‖ ≤ 4 * B * w i * exp (4 * M * t) :=
  finite_speed_to V w hw δ hd L (fun _ => L) (fun _ _ => flow) hM comm hB init ht i hi

end Gibbs

