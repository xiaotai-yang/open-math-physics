import JointAreaLaws.Distill.Coding

/-! A concrete positive-rate purification theorem. For every t > 0,
96t pairs give 32t Bell pairs whenever the bit and phase labels each
differ from the singlet labels in at most t places. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {I : Type} [Fintype I] [DecidableEq I]

def weight (x : Str I) := (univ.filter fun i => x i ≠ 1).card
def small (I : Type) [Fintype I] [DecidableEq I] (t : ℕ) : Finset (Str I) :=
  univ.filter fun x => weight x ≤ t

theorem weight_sum :
    ∑ x : Str I, ((1:ℝ)/32)^weight x = (1+1/32:ℝ)^Fintype.card I := by
  let f (_i : I) (b : B2) : ℝ := if b ≠ 1 then 1/32 else 1
  have h (i) : ∑ b, f i b = 1+1/32 := by
    rw [show (univ : Finset B2) = {0,1} by decide]
    simp [f,add_comm]
  have hp (x : Str I) : (1/32:ℝ)^weight x = ∏ i,f i (x i) := by
    simp only [f,weight,← prod_filter,prod_const]
  simp_rw [hp]
  rw [← Fintype.prod_sum (κ := fun _ => B2) f]
  simp [h]

theorem small_bound {t : ℕ} (hc : Fintype.card I = 96*t) :
    (small I t).card ≤ 2^(11*t) := by
  have ht : ((small I t).card:ℝ)*(1/32:ℝ)^t ≤ (1+1/32:ℝ)^Fintype.card I := by
    rw [← weight_sum,← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (fun x hx => pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/32)
      (by norm_num) (show weight x ≤ t from (mem_filter.mp hx).2))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have ha : (1+1/32:ℝ)^32 ≤ 4 := by norm_num
  rw [hc,show 96*t = 32*(3*t) by ring,pow_mul] at ht
  have h := ht.trans (pow_le_pow_left₀ (by norm_num) ha (3*t))
  have he : (4:ℝ)^(3*t) = 2^(11*t) * (1/32:ℝ)^t := by
    rw [pow_mul,pow_mul,← mul_pow];norm_num
  rw [he] at h
  exact_mod_cast le_of_mul_le_mul_right h (by positivity : (0:ℝ)<(1/32:ℝ)^t)

theorem css {t : ℕ} (ht : 0 < t) (hI : Fintype.card I = 32*t) :
    Corrects (Str I) (fun e : Label (I ⊕ I ⊕ I) =>
      weight e.1 ≤ t ∧ weight e.2 ≤ t) := by
  have hc : Fintype.card (I ⊕ I ⊕ I) = 96*t := by simp only [Fintype.card_sum,hI];omega
  let S := small (I ⊕ I ⊕ I) t
  have hs : S.card^2 < size I := by
    rw [size,size_str,hI]
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (small_bound hc) 2)
    rw [← pow_mul];exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨M,hM⟩ := collision_free S hs
  obtain ⟨L,hL⟩ := collision_free (S.image (phase M)) ((Nat.pow_le_pow_left card_image_le 2).trans_lt hs)
  have endgame : Corrects (Str I) (fun e : Label I => e.1=0 ∧ e.2=0) := by
    refine ⟨_,.stop,?_⟩
    rintro ⟨u,v⟩ ⟨(hu : u=0),(hv : v=0)⟩
    subst u v
    have hb : bell ((0,0) : Label I) = epr (Str I) := by
      funext z; simp only [bell,add_zero_bit,chi_zero,epr]
    rw [hb,rest,br_self,epr_mass,Complex.ofReal_natCast,div_self
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul,sub_self,mass_zero]
  have last := check_step L _ hL (fun x => x=0) endgame
  have mid : Corrects (Str I) (fun e : Label (I ⊕ I) =>
      e.1=0 ∧ e.2 ∈ S.image (phase M)) := by
    apply last.flip.mono
    intro e h;exact ⟨h.2,by simp only [h.1,phase_zero]⟩
  apply (check_step M S hM (fun x => x ∈ S.image (phase M)) mid).mono
  exact fun e h => ⟨mem_filter.mpr ⟨mem_univ _,h.1⟩,
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h.2⟩)⟩

end JointAreaLaws.Distill
