import Gibbs.Direct.Small

/-! # Stretched decay for the two-copy comparison at aspect ratio two -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

lemma double_profile (h : Bounds F R J) (q : Stretched F) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ᶠ s : ℕ in atTop, DoubleAt F 2 6 s (profile d A a s) := by
  obtain ⟨C,c,p,u,k⟩ := q
  obtain ⟨D,v,w⟩ := absorb_aspect p u d (2+12)
  obtain ⟨B,b,y,z,t⟩ := h.double 2 6
  let a := min (c/2/2) b
  have i : 0 < a := lt_min (half_pos (half_pos u)) z
  refine ⟨18*√D+B,a,by positivity,i,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop 1] with s g j
  have o : BoundaryAt F (2+12) s (profile d D (c/2) s) :=
    fun H e I l m x => (k H e I l m s).relax le_rfl
      (w s j _ m.card_pos (small_card x m))
  apply (t F (Set.Subset.refl F) s g _ (profile_pos _ v _ _).le o).relax
  rw [sqrt_profile v]
  unfold profile
  rw [add_mul,mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (less_decay _ _ (min_le_left _ _)) (by positivity))
      (by norm_num))
    (mul_le_mul_of_nonneg_left (from_exp d z (min_le_right _ _) j) y.le)

end Direct
end Gibbs
