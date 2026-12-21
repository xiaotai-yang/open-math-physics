import JointAreaLaws.Lower.PhysicalEnergy

/-! Decoded register energy and the number of missing labels. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Matrix Equiv Real Finset
variable {m n : ℕ}

abbrev path (m n : ℕ) := pathEnergy (n+1) (Bits m) 0 (n+1)

theorem path_eq (m n : ℕ) : path m n =
    ∑ e : Fin n, bond (Bits m) e.castSucc e.succ := by
  rw [path,pathEnergy,zero_add,Nat.Ico_zero_eq_range,sum_range_succ,
    nextBond,dif_neg (lt_irrefl _),add_zero,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by
    rw [nextBond,dif_pos (show i.val+1 < n+1 by omega)]
    rfl

theorem action_signed (e : Fin n) (w : Wave m n) :
    ⇑(action e w) = signed (Bits m) e.castSucc e.succ *ᵥ ⇑w := by
  have he : e.castSucc ≠ e.succ := by simp [Fin.ext_iff]
  funext d
  rw [signed,if_neg he,neg_mulVec,Pi.neg_apply,onSlots_apply]
  rfl

theorem defect_path (w : Wave m n) :
    ∑ e, defect (action e) w = 2*form (path m n) ⇑w := by
  rw [path_eq,form_sum,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [defect,EuclideanSpace.norm_sq_eq,bond_mass,bond,sub_mulVec,one_mulVec,
    ← action_signed,mass]
  rfl

variable [NeZero m] (v : Space m n → ℂ)

theorem lookup_form (x : World m n) (M : Op (Data m n)) :
    form M (lookup v x) = wt x * form M ⇑(amplitudes v x) := by
  have he : lookup v x = (√(wt x):ℂ) • ⇑(amplitudes v x) := funext fun d => amplitudes_spec v x d
  rw [he,form,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,Complex.star_def,Complex.conj_ofReal,← mul_assoc,
    ← Complex.ofReal_mul,← sq,Real.sq_sqrt (wt_pos _).le,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem register_energy :
    ∑ x ∈ legal m n, form (path m n) (lookup v x) ≤ 117000000*cube m * form (ham m n) v := by
  have h := charge_total (amplitudes v) action (fun _ => action_iso _)
  simp only [defect_path,mul_left_comm (wt _) (2:ℝ),← lookup_form,← mul_sum] at h
  have he := mul_le_mul_of_nonneg_left (dirichlet_bound v) (cube_pos m).le
  linarith

theorem register_mass :
    ∑ x ∈ legal m n, mass (lookup v x) ≤ mass v := by
  rw [Finset.sum_subtype (legal m n) (p := fun x => x ∈ legal m n) (fun _ => Iff.rfl)]
  simp only [mass]
  rw [← Fintype.sum_prod_type']
  exact sum_embed (code m n) (fun _ => sq_nonneg _) (fun _ _ => mem_univ _)
    (code m n).injective.injOn (fun _ _ => le_rfl)

def rate (m n : ℕ) : ℝ := ((n:ℝ)+1)^2 * cube m

theorem rate_pos : 0 < rate m n := mul_pos (by positivity) (cube_pos _)

theorem missing_energy :
    ∑ x ∈ legal m n, defectEnergy (lookup v x) ≤ mass v + 468000000 * rate m n * form (ham m n) v := by
  refine (sum_le_sum fun x _ => defects_path (lookup v x) (Nat.succ_pos _)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  refine add_le_add (register_mass v) ?_
  push_cast
  refine (mul_le_mul_of_nonneg_left (register_energy v) (by positivity)).trans_eq ?_
  unfold rate;ring

theorem data_pressure (hn : n+1 = 2^m) :
    ∃ R : Energy (Data m n), log R.Z ≤ 17*(n+1:ℝ) ∧
      ∀ v : Space m n → ℂ, ∑ x ∈ legal m n, form R.mat (lookup v x) ≤
        936000000 * rate m n * form (ham m n) v := by
  obtain ⟨R,hR,h⟩ := register_comparison (C := Bits m) (by simp [Bits,hn]) hn
  refine ⟨R,by push_cast at hR; exact hR,fun v => ?_⟩
  refine (sum_le_sum fun x _ => h (lookup v x)).trans ?_
  rw [← mul_sum]
  push_cast
  refine (mul_le_mul_of_nonneg_left (register_energy v) (by positivity)).trans_eq ?_
  unfold rate;ring

end JointAreaLaws.Lower.Tape
