import JointAreaLaws.Wire.Ends

/-! Two-sided, uniform estimates by completing the square. An
unnormalized trial vector loses only a second-order amount in norm. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix Real Lower
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] [DecidableEq X] {g : ℝ} {D : Gapped X g} {A : Op X}
  {u : X → ℂ}

namespace Gapped

theorem component_energy (D : Gapped X g) (v : X → ℂ) :
    form D.H.mat (D.component v) = form D.H.mat v := by
  rw [form_eq,component,mulVec_sub,mulVec_smul,D.ground,smul_zero,sub_zero,
    pair_sub,pair_smul,← pair_selfadj D.H.hermitian D.Ω,D.ground,zero_pair,
    mul_zero,sub_zero,form_eq]

theorem component_mass (D : Gapped X g) (v : X → ℂ) : ‖pair D.Ω v‖^2 ≤ mass v := by
  have ht := pair_cauchy D.Ω v
  rw [D.unit_len,one_mul] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (len_sq _)

end Gapped

theorem square_lower (D : Gapped X g) (u w : X → ℂ) (c : ℂ) {b : ℝ} (hb : 0 < b) :
    -(‖c‖^2*form D.H.mat u) ≤ b * (b*form D.H.mat w + 2*(c*pair w (D.H.mat *ᵥ u)).re) := by
  have he := D.energy_nn ((b:ℂ) • w + c • u)
  rw [diagonal_sum D.H.hermitian,form_scalar,form_scalar,Complex.norm_real,Real.norm_of_nonneg hb.le,
    mulVec_smul,pair_smul,pair_smul',Complex.star_def,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  linarith

namespace Response
variable (h : Response D A u)
include h

theorem form_split (v : X → ℂ) : form A v = form A (D.component v) +
    2*(pair D.Ω v * pair (D.component v) (D.H.mat *ᵥ u)).re := by
  have he := diagonal_sum h.herm (D.component v) (pair D.Ω v • D.Ω)
  rw [add_comm (D.component v),D.component_decomp,form_scalar,
    form_eq A D.Ω,h.centered,Complex.zero_re,mul_zero,add_zero,mulVec_smul,pair_smul',← h.eq] at he
  exact he

theorem lower {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/4) (ha : g*‖A‖ ≤ ε) (v : X → ℂ) :
    ε*form D.H.mat v - (1+4*ε)*form D.H.mat u*mass v ≤ form (D.H.mat+A) v := by
  have hv := D.energy_nn v
  have hu := D.energy_nn u
  have hp := D.perp _ (D.component_orth v)
  rw [D.component_energy] at hp
  have hf : -ε*form D.H.mat v ≤ form A (D.component v) := by
    have h₁ := (form_abs A (D.component v)).trans
      (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    rw [mul_left_comm,← mul_assoc] at h₁
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right ha hv)
    linarith [(abs_le.mp h₂).1]
  have hs := square_lower D u (D.component v) (pair D.Ω v)
    (by linarith : 0 < 1-2*ε)
  rw [D.component_energy] at hs
  rw [form_add,h.form_split]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-2*ε)
  have hc : 1 ≤ (1-2*ε)*(1+4*ε) := by nlinarith
  have hm := (mul_le_mul_of_nonneg_left (D.component_mass v) hu).trans
    (le_mul_of_one_le_left (mul_nonneg hu (mass_nn _)) hc)
  linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ 1-2*ε by linarith)]

theorem trial_mass : mass (D.Ω-u) = 1 + mass u := by
  have he : pair D.Ω (-u) = 0 := by rw [← neg_one_smul ℂ u,pair_smul',h.orth,mul_zero]
  rw [sub_eq_add_neg,mass_orth _ _ he,D.mass_ground,← neg_one_smul ℂ u,mass_scale]
  simp

theorem trial_energy : form (D.H.mat+A) (D.Ω-u) = -form D.H.mat u + form A u := by
  rw [form_add,diagonal_diff D.H.hermitian,diagonal_diff h.herm,form_eq D.H.mat D.Ω,D.ground,
    pair_zero,form_eq A D.Ω,h.centered,← pair_selfadj D.H.hermitian,D.ground,zero_pair,
    ← pair_selfadj h.herm,← h.eq,pair_selfadj D.H.hermitian,← form_eq,Complex.zero_re]
  ring

theorem upper {ε : ℝ} (ha : g*‖A‖ ≤ ε) (he : ε ≤ 1) :
    form (D.H.mat+A) (D.Ω-u) ≤
      (-form D.H.mat u + 2*ε*(g*‖A‖^2))*mass (D.Ω-u) := by
  have hε : 0 ≤ ε := le_trans (mul_nonneg D.pos.le (norm_nonneg _)) ha
  have hu : mass u ≤ ε^2 :=
    (len_sq _).symm.trans_le (pow_le_pow_left₀ (len_nn _) (h.size.trans ha) 2)
  have hv : form A u ≤ ε*(g*‖A‖^2) := by
    have h₁ := (form_abs A u).trans (mul_le_mul_of_nonneg_left
      (D.perp _ h.orth) (norm_nonneg _))
    have h₂ := mul_le_mul ha h.energy_bound (D.energy_nn _) hε
    linarith [le_abs_self (form A u)]
  have hm := mul_le_mul h.energy_bound (hu.trans (by nlinarith : ε^2 ≤ ε)) (mass_nn u)
    (mul_nonneg D.pos.le (sq_nonneg _))
  rw [h.trial_energy,h.trial_mass]
  linarith [mul_nonneg (mul_nonneg hε (mul_nonneg D.pos.le (sq_nonneg ‖A‖))) (mass_nn u)]

end Response
end JointAreaLaws.Wire
