import Gibbs.Threshold.Cut

/-! # Uniform height and gain, with a localized derivative -/
noncomputable section
open Polynomial Finset Real Filter
namespace Gibbs.Threshold
variable {p q g h : ℝ[X]} {a b c x y z δ ε ζ L M C : ℝ}

lemma Cut.range (h : Cut a δ p) (m : x ∈ Set.Icc (0:ℝ) 1) :
    p.eval x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨u,v⟩ := m
  exact ⟨h.zero ▸ growth h.increasing le_rfl u v,
    h.one ▸ growth h.increasing u v le_rfl⟩

lemma Cut.top (h : Cut a δ p) (u : 0 < a) (m : x ∈ Set.Icc (0:ℝ) 1) :
    x ≤ 2*a + p.eval x := by
  rcases le_total x (2*a) with t|t
  · exact t.trans (le_add_of_nonneg_right (h.range m).1)
  obtain ⟨z,⟨i,j⟩,e⟩ := point p m.2
  have q := (h.slope z ⟨m.1.trans i,j⟩
    ((show a/100 ≤ z-a by linarith).trans (le_abs_self _))).trans (min_le_right _ _)
  linarith [h.one,mul_le_mul_of_nonneg_right q (sub_nonneg.mpr m.2)]

lemma Cut.gain (h : Cut a δ p) (u : 0 < a) (v : a ≤ 1/4) (m : x ∈ Set.Icc (0:ℝ) 1) :
    p.eval x ≤ (2/a)*x := by
  rw [div_mul_eq_mul_div,le_div_iff₀ u]
  rcases le_total (a/2) x with t|t
  · linarith [mul_le_mul_of_nonneg_right (h.range m).2 u.le]
  obtain ⟨z,⟨i,j⟩,e⟩ := point p m.1
  have q := (h.slope z ⟨i,j.trans m.2⟩
    ((show a/100 ≤ -(z-a) by linarith).trans (neg_le_abs _))).trans (min_le_right _ _)
  have w : p.eval x ≤ x := by linarith [h.zero,mul_le_mul_of_nonneg_right q m.1]
  linarith [mul_le_mul_of_nonneg_right w u.le,mul_le_mul_of_nonneg_right v m.1]

lemma Cut.tight (h : Cut a δ p) (u : 0 < a) (v : a ≤ 1/4)
    (m : x ∈ Set.Icc (0:ℝ) 1) :
    ((x-a)*(derivative p).eval x)^2 ≤ (a/100)^2*((derivative p).eval x)^2 + δ^2 := by
  rw [mul_pow]
  rcases le_total (a/100) |x-a| with t|t
  · apply le_add_of_nonneg_of_le (by positivity)
    apply (mul_le_of_le_one_left (sq_nonneg _) (unit u v m)).trans
    exact pow_le_pow_left₀ (h.increasing x m) ((h.slope _ m t).trans (min_le_left _ _)) _
  apply le_add_of_le_of_nonneg _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right
    ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) t 2)) (sq_nonneg _)

end Gibbs.Threshold
