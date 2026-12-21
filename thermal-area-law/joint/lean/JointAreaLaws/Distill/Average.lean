import JointAreaLaws.Distill.Matches

/-! Averaging the number of positions that can be kept. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Matches
variable {C J : Type} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J] [AddCommGroup J]


theorem count_arithmetic {a b c d k m h : ℝ}
    (hl : a+b ≤ k) (hh : k ≤ a+b+m) (h₁ : k ≤ a+c+m) (h₂ : k ≤ b+d+m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hx : a*d ≤ h) (hy : b*c ≤ h) :
    k^2 / 4 - k*m ≤ h := by
  have he : k*(a+b) - 2*(a*b) - (a+b)*m ≤ 2*h := by
    linarith [mul_le_mul_of_nonneg_left h₁ hb,mul_le_mul_of_nonneg_left h₂ ha]
  nlinarith [sq_nonneg (a-b),mul_le_mul_of_nonneg_right hl hm,
    mul_le_mul_of_nonneg_left hh hk, mul_nonneg hk hm]

theorem shared_count (r : C ≃ J × B2) (L R : Finset C)
    (hl : L.card ≤ Fintype.card J) (hr : R.card ≤ Fintype.card J) :
    (Fintype.card J:ℝ)^2/4 - Fintype.card J * (missing L R:ℝ) ≤
      ∑ t,(↑(shared (slide r t) L R).card:ℝ) := by
  have hu : Fintype.card J ≤ L.card + missing L R := by
    have h := card_union_le L R
    have hc : Fintype.card C = Fintype.card J * 2 :=
      (Fintype.card_congr r).trans ((Fintype.card_prod _ _).trans (by rw [ZMod.card]))
    rw [missing,card_compl,hc]
    omega
  have hv := matches_one r R L
  simp only [shared,inter_comm (seen _ R)] at hv
  refine count_arithmetic (a := (row r L 0).card) (b := (row r L 1).card)
    (c := (row r R 0).card) (d := (row r R 1).card) ?_ ?_ ?_ ?_
    (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_
  · exact_mod_cast (rows_card r L).le.trans hl
  · exact_mod_cast (show Fintype.card J ≤
      (row r L 0).card+(row r L 1).card+missing L R by rw [rows_card];exact hu)
  · exact_mod_cast missing_row r L R 0
  · exact_mod_cast missing_row r L R 1
  · exact_mod_cast matches_one r L R
  · rw [mul_comm]
    unfold shared;exact_mod_cast hv

omit [DecidableEq J] [AddCommGroup J] in
theorem repeated (r : C ≃ J × B2) (L R : Finset C)
    (hl : L.card ≤ Fintype.card J) (hr : R.card ≤ Fintype.card J) :
    (L ∩ R).card ≤ missing L R := by
  have hc : Fintype.card C = Fintype.card J * 2 :=
    (Fintype.card_congr r).trans ((Fintype.card_prod _ _).trans (by rw [ZMod.card]))
  rw [missing,card_compl,hc]
  have := card_union_add_card_inter L R
  omega

end Matches
end JointAreaLaws.Distill
