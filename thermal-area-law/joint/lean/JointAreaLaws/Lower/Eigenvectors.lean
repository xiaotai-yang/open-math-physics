import JointAreaLaws.Lower.Symmetry

/-! The spectral subspace below the illegal penalty lies wholly in
the code, even when the energy frame mixes degenerate eigenvectors. -/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Gibbs Real Finset
variable {X : Type} [Fintype X] [DecidableEq X]

theorem diag_columns (ρ : State X) (y : X) :
    Lower.diag ρ y = ∑ i, ρ.p i * ‖column ρ i y‖^2 := by
  rw [Lower.diag,State.mat,State.eval,Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_diagonal,conjTranspose_apply,← pairing_self]
  change (ρ.U y i * (ρ.p i:ℂ) * star (ρ.U y i)).re = ρ.p i * (star (ρ.U y i) * ρ.U y i).re
  rw [show ρ.U y i * (ρ.p i:ℂ) * star (ρ.U y i) =
      (ρ.p i:ℂ) * (star (ρ.U y i) * ρ.U y i) by ring,Complex.mul_re]
  simp

omit [DecidableEq X] in
theorem eigen_form {M : Op X} {v : X → ℂ} {r : ℝ} (h : M *ᵥ v = (r:ℂ) • v) :
    form M v = r*mass v := by
  rw [form_pair,h,mass,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,← pairing_self,pairing,pairing,mul_left_comm,Complex.mul_re]
  simp

theorem eigen_column [Nonempty X] (E : Energy X) (i : X) :
    E.mat *ᵥ column E.gibbs i = (E.E i : ℂ) • column E.gibbs i := by
  have h : E.mat * E.U = E.U * diagonal fun j => (E.E j:ℂ) := by
    rw [Energy.mat,Matrix.mul_assoc _ E.Uᴴ E.U,E.star_mul_U,Matrix.mul_one]
  funext y
  change (E.mat * E.U) y i = (E.E i:ℂ) * E.U y i
  rw [h,mul_diagonal,mul_comm]

namespace Tape
variable {m n : ℕ} [NeZero m]

def forbidden (m n : ℕ) [NeZero m] : Op (Space m n) :=
  1 - partialPerm (code m n) id

theorem forb_good (v : Space m n → ℂ) (p : Good m n) :
    (forbidden m n *ᵥ v) (code m n p) = 0 := by
  rw [forbidden,sub_mulVec,one_mulVec,Pi.sub_apply,partial_apply];simp

theorem forb_bad (v : Space m n → ℂ) (y : Space m n) (h : y ∉ Set.range (code m n)) :
    (forbidden m n *ᵥ v) y = v y := by
  rw [forbidden,sub_mulVec,one_mulVec,Pi.sub_apply,partial_away _ _ _ _ h,sub_zero]

theorem forb_mass (v : Space m n → ℂ) :
    mass (forbidden m n *ᵥ v) = off v := by
  apply sum_congr rfl
  intro y _
  split
  · rename_i h;obtain ⟨p,rfl⟩ := h;rw [forb_good];simp
  · rename_i h;rw [forb_bad _ _ h]

theorem forb_off (v : Space m n → ℂ) : off (forbidden m n *ᵥ v) = off v := by
  apply sum_congr rfl
  intro y _
  split
  · rfl
  · rename_i h; rw [forb_bad _ _ h]

variable (E : Energy (Space m n)) {β : ℝ} (he : E.mat = (β:ℂ) • ham m n)
include he

theorem low_column (hb : 0 ≤ β) (i : Space m n) (hi : E.E i < β) :
    off (column E.gibbs i) = 0 := by
  let v := column E.gibbs i
  let w := forbidden m n *ᵥ v
  have h : Commute (forbidden m n) E.mat :=
    (Commute.one_left E.mat).sub_left (legal_projector E he)
  have hw : E.mat *ᵥ w = (E.E i:ℂ) • w := by
    unfold w
    rw [mulVec_mulVec,← h.eq,← mulVec_mulVec,eigen_column,mulVec_smul]
  have ht := eigen_form hw
  rw [he,form_scale,show mass w = _ from forb_mass v] at ht
  have ho := mul_le_mul_of_nonneg_left (off_bound w) hb
  rw [show off w = _ from forb_off v,ht] at ho
  exact le_antisymm (le_of_not_gt fun h' => ho.not_gt (mul_lt_mul_of_pos_right hi h')) (off_nonneg v)

open Classical in
def illegalMass (ρ : State (Space m n)) :=
  ∑ y, if y ∈ Set.range (code m n) then 0 else Lower.diag ρ y

omit he in
theorem illegal_eq (ρ : State (Space m n)) :
    illegalMass ρ = ∑ i, ρ.p i * off (column ρ i) := by
  simp only [illegalMass,off,mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun i y =>
    ρ.p i * (if y ∈ Set.range (code m n) then 0 else ‖column ρ i y‖^2))]
  refine sum_congr rfl fun y _ => ?_
  split
  · simp only [mul_zero,sum_const_zero]
  · simp only [diag_columns]

theorem illegal_rare (hn : n+1 = 2^m) (hb : 0 ≤ β) :
    illegalMass E.gibbs ≤ Fintype.card (Space m n)*exp (-β) := by
  rw [illegal_eq,← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro i _
  rcases lt_or_ge (E.E i) β with hi|hi
  · rw [low_column E he hb i hi,mul_zero]; exact (exp_pos _).le
  have hv := expand_mass (column E.gibbs i)
  rw [norm_column] at hv
  have hp : E.gibbs.p i ≤ exp (-β) := by
    exact (div_le_self (exp_pos _).le (ground_bound hn E he)).trans
      (exp_le_exp.mpr (neg_le_neg hi))
  exact (mul_le_of_le_one_right (E.gibbs.pos _) (by linarith [mass_nn (expand (column E.gibbs i))])).trans hp

end Tape
end JointAreaLaws.Lower
