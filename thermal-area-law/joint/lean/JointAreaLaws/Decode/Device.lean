import JointAreaLaws.Decode.Reduction

/-! Information delivered by a bank of leads. The input to the ideal
model is the occupancy bit at each address. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Real Gibbs Lower Plane Equiv Finset

abbrev Data (I : Type) := I → Bool
abbrev Leads (I : Type) (m : ℕ) := (I → Mid m) × (I → Bool)
def unpack (I : Type) (m : ℕ) : (Data I × Leads I m) ≃ (I → Lead m) :=
  (Equiv.prodAssoc _ _ _).symm.trans (array I Bool (Mid m) Bool)

def ideal (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) (t : ℝ) :
    Energy (Data I × Leads I m) :=
  (tensorHeat I (lead m t)).relabel (unpack I m)

def perLead (m : ℕ) (t : ℝ) := signal (m+1) t ^ 6 / 8388608

variable {I X Aux : Type} [Fintype I] [Fintype X] [Fintype Aux]
  [DecidableEq I] [DecidableEq X] [DecidableEq Aux]
  {m k : ℕ} {t a : ℝ}

theorem perLead_pos (m : ℕ) (t : ℝ) : 0 < perLead m t :=
  div_pos (pow_pos (signal_pos _ _) _) (by norm_num)

theorem bank (σ : State (Data I × Leads I m)) (hs : σ.Faithful)
    (hm : m = 4*k) (ht : 0 < t) (ha : 0 < a) (ha' : a ≤ 1) :
    (Fintype.card I:ℝ)*(perLead m t - 16*a) - 4*σ.entropy (ideal I m t).gibbs/a^4 ≤
    conditional (σ.relabel (Equiv.prodAssoc _ _ _)) := by
  let τ := σ.relabel (unpack I m).symm
  have h := many_leads (ρ := τ) (fun _ => hs _) hm ht ha ha'
  have e : τ.entropy (tensorHeat I (lead m t)).gibbs = σ.entropy (ideal I m t).gibbs := by
    rw [ideal,Energy.relabel_gibbs,← State.relabel_entropy _ _ (unpack I m).symm,
      State.relabel_cancel]
  rw [e] at h
  have he : (τ.relabel (array I Bool (Mid m) Bool)).mat =
      (σ.relabel (Equiv.prodAssoc _ _ _)).mat := by
    simp only [τ,State.relabel_mat,unpack,submatrix_submatrix]
    rfl
  have hc {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
      (α β : State ((X × Y) × Z)) (hh : α.mat = β.mat) : conditional α = conditional β := by
    have hu : (left α).mat = (left β).mat := by rw [left_mat,hh,left_mat]
    have hv : (right (left α)).mat = (right (left β)).mat := by rw [right_mat,hu,right_mat]
    have hw : (right (orient α)).mat = (right (orient β)).mat := by
      simp only [right_mat,orient,State.relabel_mat,hh]
    rw [conditional,conditional,S_congr hu,S_congr hv,S_congr hw,S_congr hh]
  exact h.trans_eq (hc _ _ he)

variable [Nonempty X] [Nonempty Aux]

set_option synthInstance.maxSize 512 in
theorem device_bound (f : X → Data I) (hf : Function.Surjective f)
    (ρ : State ((X × Leads I m) × Aux)) (hp : ρ.Faithful) (hm : m = 4*k)
    (ht : 0 < t) (ha : 0 < a) (ha' : a ≤ 1)
    {δ : ℝ} (hδ : (read f (left ρ)).entropy (ideal I m t).gibbs + S (right ρ) ≤ δ) :
    (Fintype.card I:ℝ)*(perLead m t-16*a) - 4*δ/a^4 ≤
    conditional (ρ.relabel (physical X (I → Mid m) (I → Bool) Aux)) := by
  have h := bank _ (read_herald f hf (faithful_left hp)) hm ht ha ha'
  refine le_trans ?_ (information_read f ρ)
  have hε : 2*S (right ρ) ≤ 4*S (right ρ)/a^4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_one₀ ha.le ha' (n := 4),entropy_nn (right ρ)]
  have hi := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ)≤4))
    (show 0 ≤ a^4 by positivity)
  rw [mul_add,add_div] at hi
  linarith

end JointAreaLaws.Decode
