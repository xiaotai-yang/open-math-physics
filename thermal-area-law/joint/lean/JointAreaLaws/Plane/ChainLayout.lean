import JointAreaLaws.Plane.Pairs
import JointAreaLaws.Plane.Layout
import JointAreaLaws.Lower.Assembly

/-! The lead can be placed on any simple nearest-neighbor path. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs CkgGap Real Finset Equiv
open scoped Matrix.Norms.L2Operator
variable {m d : ℕ}

theorem slot_change (e : Fin (m+1)) (x : Lead m) (j : Fin (m+2)) :
    slots m (bondChange e x) j =
      if 0 < j.val ∧ j.val < m+1 ∧ (j = e.castSucc ∨ j = e.succ) then !slots m x j else slots m x j := by
  cases j using Fin.cases with
  | zero => simp only [slots_head,Fin.val_zero,lt_self_iff_false,false_and,if_false];rfl
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      rw [show (Fin.last m).succ = Fin.last (m+1) from rfl,slots_last,if_neg (by simp),slots_last]
      rfl
    | cast i =>
      rw [slots_mid,slots_mid]
      simp only [bondChange,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      split
      · simp only [turn]
        split_ifs <;> first | rfl | omega
      simp only [turn]
      split_ifs <;> first | rfl | omega

theorem mark_agree (e : Fin (m+1)) {x y : Lead m}
    (h : slots m x e.castSucc = slots m y e.castSucc)
    (h' : slots m x e.succ = slots m y e.succ) : bondMark e x = bondMark e y := by
  rw [bondMark,bondMark,h,ending,ending]
  by_cases he : e = Fin.last m
  · subst e
    rw [show (Fin.last m).succ = Fin.last (m+1) from rfl,slots_last,slots_last] at h'
    rw [h']
  simp [he]

abbrev pathCode (L : Layout (Fin (m+2)) d) := (slots m).trans L.pack

def bondRegion (L : Layout (Fin (m+2)) d) (e : Fin (m+1)) : L.box.Region :=
  {L.loc e.castSucc,L.loc e.succ}

def pairTerm (a : ℕ → ℝ) (e : Fin (m+1)) :=
  (cliff m).piece a e.castSucc e.succ

theorem pair_sum (a : ℕ → ℝ) (m : ℕ) :
    (model m a).mat = ∑ e : Fin (m+1),pairTerm a e := by
  rw [model_eq,Majorana.energy,Fin.sum_univ_castSucc]
  have ht (j) : (cliff m).piece a (Fin.last (m+1)) j = 0 := by
    rw [Majorana.piece,forward,if_neg (by simp [Fin.val_last];omega),mul_zero,zero_smul]
  simp only [ht,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro e _
  rw [sum_eq_single e.succ]
  · rfl
  · intro j _ hj
    rw [Majorana.piece,forward,if_neg (by intro he;exact hj (Fin.ext he)),mul_zero,zero_smul]
  simp

theorem pair_bound {t : ℝ} (ht : 1 ≤ t) (e : Fin (m+1)) :
    ‖pairTerm (profile (m+1) t) e‖ ≤ t/2 := by
  have h₁ : 1 ≤ √t := one_le_sqrt.mpr ht
  have hp (i : ℕ) : ‖(profile (m+1) t i:ℂ)‖ ≤ √t := by
    rw [Complex.norm_real,Real.norm_of_nonneg (profile_pos _ (by linarith) _).le]
    unfold profile;split <;> first | exact h₁ | exact le_rfl
  rw [pairTerm,Majorana.piece_norm,forward,if_pos (by simp),norm_mul]
  exact div_le_div_of_nonneg_right ((mul_le_mul (hp _) (hp _) (norm_nonneg _) (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt (by linarith))) (by norm_num)

variable (L : Layout (Fin (m+2)) d)

theorem pair_supported (a : ℕ → ℝ) (e : Fin (m+1)) :
    L.box.Supported (bondRegion L e)
      ((pairTerm a e).submatrix (pathCode L).symm (pathCode L).symm) := by
  have he (x y) (A : L.box.Region) :
      L.box.Agree A (pathCode L x) (pathCode L y) ↔
        ∀ i, L.loc i ∈ A → slots m x i = slots m y i := L.agree _ _ _
  rw [pairTerm,Majorana.piece,show (cliff m).op = major m from rfl,lead_pair,submatrix_smul]
  apply Box.Supported.smul
  apply mono_supported
  · intro x y h
    rw [he] at h
    refine ⟨mark_agree _ (h _ (mem_insert_self _ _))
      (h _ (mem_insert_of_mem (mem_singleton_self _))), (he _ _ _).mpr ?_⟩
    intro i hi
    rw [slot_change,slot_change,h i hi]
  intro x
  apply (he _ _ _).mpr
  intro i hi
  rw [slot_change,if_neg]
  rintro ⟨_,_,e'|e'⟩ <;> subst i <;> apply (mem_compl.mp hi)
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_singleton_self _)

theorem atMostTwo (h : Function.Injective L.loc) (p : L.box.Point) :
    (univ.filter fun e => p ∈ bondRegion L e).card ≤ 2 := by
  by_cases hp : ∃ i,L.loc i = p
  · obtain ⟨i,rfl⟩ := hp
    have ht : (univ.filter fun e => L.loc i ∈ bondRegion L e).image Fin.val ⊆ {i.val,i.val-1} := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      rcases mem_insert.mp (mem_filter.mp hj).2 with he|he
      · rw [h he];simp
      · rw [h (mem_singleton.mp he)];simp
    rw [← card_image_of_injective _ Fin.val_injective]
    exact (card_le_card ht).trans card_le_two
  have he : (univ.filter fun e => p ∈ bondRegion L e) = ∅ := by
    ext i;simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    intro h
    rcases mem_insert.mp h with h|h
    · exact hp ⟨_,h.symm⟩
    exact hp ⟨_,(mem_singleton.mp h).symm⟩
  rw [he,card_empty];decide

theorem embed_lead (h : Function.Injective L.loc) (hr : ∀ e,L.box.InRange (bondRegion L e) 1)
    {t : ℝ} (ht : 1 ≤ t) :
    ∃ H : L.box.Local 1 t, H.σ.mat = ((lead m t).gibbs.relabel (pathCode L).symm).mat := by
  let T (e : Fin (m+1)) := (pairTerm (profile (m+1) t) e).submatrix (pathCode L).symm (pathCode L).symm
  have hs (e) : (T e)ᴴ = T e := by
    unfold T
    rw [conjTranspose_submatrix]
    simp only [pairTerm,Majorana.star_piece]
  have hn (e) : ‖T e‖ ≤ t/2 := by
    have he := sx_relabel 0 (pairTerm (profile (m+1) t) e) (pathCode L).symm
    rw [sx_zero,sx_zero] at he
    exact he.trans_le (pair_bound ht _)
  obtain ⟨H,hH⟩ := Box.assemble (b := t) _ T 2 hs (pair_supported L _) hr (atMostTwo L h) hn
    (by linarith) (by norm_num;linarith)
  refine ⟨H,?_⟩
  rw [← Energy.relabel_gibbs]
  apply Energy.gibbs_congr
  rw [hH,Energy.relabel_mat,lead,pair_sum]
  ext i j; simp [T,Matrix.sum_apply]

end JointAreaLaws.Plane
