import JointAreaLaws.Lower.RegisterBound

/-!
Energy estimates using finite spectral measures. Tangent lines of the
exponential suffice for both partition and mean energy bounds.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Gibbs Real Finset
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] in
@[simp] theorem mass_zero : mass (0 : X → ℂ) = 0 := by simp [mass]
omit [DecidableEq X] in
theorem mass_nn (v : X → ℂ) : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _
omit [DecidableEq X] in
theorem mass_pos {v : X → ℂ} (h : v ≠ 0) : 0 < mass v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

theorem spectral_form (E : Energy X) (v : X → ℂ) :
    form E.mat v = ∑ i, E.E i * ‖(E.Uᴴ *ᵥ v) i‖^2 := by
  have h : form E.mat v =
      form (diagonal (fun i => (E.E i : ℂ))) (E.Uᴴ *ᵥ v) := by
    rw [form,Energy.mat,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]
    simp only [form,star_mulVec,conjTranspose_conjTranspose]
  rw [h,form_pair]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal,← pairing_self,pairing,pairing,mul_left_comm,Complex.mul_re]
  simp

theorem mass_unitary {U : Op X} (h : U ∈ unitary (Op X)) (v : X → ℂ) :
    mass (U *ᵥ v) = mass v := by rw [← form_gram,show Uᴴ*U=1 from h.1,form_one]

theorem spec_mass (E : Energy X) (v : X → ℂ) :
    (∑ i,‖(E.Uᴴ *ᵥ v) i‖^2) = mass v := by
  rw [← mass_unitary (show E.Uᴴ ∈ unitary (Op X) from Unitary.star_mem E.unit) v];rfl

theorem Z_ground (E : Energy X) (v : X → ℂ) (hne : v ≠ 0) (h : form E.mat v ≤ 0) :
    1 ≤ E.Z := by
  by_cases h₀ : ∃ i, E.E i ≤ 0
  · obtain ⟨i,hi⟩ := h₀
    exact (one_le_exp_iff.mpr (neg_nonneg.mpr hi)).trans
      (single_le_sum (f := fun i => exp (-E.E i)) (fun _ _ => (exp_pos _).le) (mem_univ i))
  push Not at h₀
  have h₁ : ∃ i, 0 < ‖(E.Uᴴ *ᵥ v) i‖^2 := by
    by_contra! h'
    have ht := sum_nonpos (s := univ) (fun i _ => h' i)
    rw [spec_mass] at ht
    exact (mass_pos hne).not_ge ht
  obtain ⟨i,hi⟩ := h₁
  rw [spectral_form] at h
  exact (h.not_gt (sum_pos' (fun j _ => mul_nonneg (h₀ j).le (sq_nonneg _))
    ⟨i,mem_univ _,mul_pos (h₀ i) hi⟩)).elim

def halfZ (E : Energy X) := ∑ i, exp (-(E.E i/2))

theorem exp_tan (x y : ℝ) : exp y * (1+x-y) ≤ exp x := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,add_sub_cancel] at h
  linarith

theorem spec_tan (E : Energy X) (v : X → ℂ) (z : ℝ) :
    exp (-z) * (mass v * (1+z) - form E.mat v) ≤
      ∑ i, ‖(E.Uᴴ *ᵥ v) i‖^2 * exp (-E.E i) := by
  rw [spectral_form,← spec_mass E v,sum_mul,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (exp_tan (-E.E i) (-z)) (sq_nonneg ‖(E.Uᴴ *ᵥ v) i‖)
  linarith

variable [Nonempty X]

theorem mean_exp (E : Energy X) :
    E.Z * exp ((E.gibbs.mean E.mat).re / 2) ≤ halfZ E := by
  let y := (E.gibbs.mean E.mat).re / 2
  have h : ∑ i, E.gibbs.p i * E.E i = 2*y := by
    simp only [y,mean_form,energy_mean _ _ (show E.gibbs.U = E.U from rfl)]
    ring
  have hi (i : X) : E.gibbs.p i * (exp y * (1+E.E i/2-y)) ≤ exp (-(E.E i/2))/E.Z := by
    refine (mul_le_mul_of_nonneg_left (exp_tan _ _) (E.gibbs.pos i)).trans_eq ?_
    change exp (-E.E i) / E.Z * exp (E.E i / 2) = _
    rw [div_mul_eq_mul_div,← exp_add]
    congr 2
    ring
  have ht := sum_le_sum (s := univ) fun i _ => hi i
  have he (i : X) : E.gibbs.p i * (exp y * (1+E.E i/2-y)) =
      exp y * ((1-y)*E.gibbs.p i + E.gibbs.p i * E.E i/2) := by ring
  simp only [he,← sum_div,← mul_sum,sum_add_distrib,h,E.gibbs.sum] at ht
  rw [← le_div_iff₀' E.Z_pos]
  apply le_trans _ ht
  change exp y ≤ _
  exact le_of_eq (by ring)

end JointAreaLaws.Lower
