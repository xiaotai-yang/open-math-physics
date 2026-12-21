import JointAreaLaws.Core.Entropy

/-! Count repetitions by distinguishing the last occurrence of each
valid label. Vacant words are ignored. -/
noncomputable section
namespace JointAreaLaws.Core.Alphabet
open Matrix Gibbs Real Finset Lower

variable {L C I : Type} [Fintype L] [DecidableEq C] (D : Alphabet L C)

def faulty (c : C) := c ≠ D.blank ∧ ¬D.valid c
instance (c : C) : Decidable (D.faulty c) := by unfold faulty;infer_instance

omit [Fintype L] [DecidableEq C] in
@[simp] theorem valid_code (i : L) : D.valid (D.code i) := ⟨_,rfl⟩
omit [Fintype L] [DecidableEq C] in
@[simp] theorem invalid_blank : ¬D.valid D.blank := fun ⟨i,h⟩ => D.ne i h
omit [Fintype L] [DecidableEq C] in
@[simp] theorem good_blank : ¬D.faulty D.blank := fun h => h.1 rfl
omit [Fintype L] [DecidableEq C] in
@[simp] theorem good_code (i : L) : ¬D.faulty (D.code i) := fun h => h.2 (D.valid_code i)

omit [Fintype L] in
theorem canonical {c : C} (h : ¬D.faulty c) : c = D.blank ∨ ∃ i,D.code i = c := by
  unfold faulty valid at h
  by_cases he : c = D.blank
  · exact Or.inl he
  exact Or.inr (of_not_not fun hn => h ⟨he,hn⟩)

variable [Fintype I] [LinearOrder I]
def repeated (x : I → C) (i : I) := D.valid (x i) ∧ ∃ j, i < j ∧ x j = x i
instance (x : I → C) (i : I) : Decidable (D.repeated x i) := by unfold repeated;infer_instance

theorem count_repeat (x : I → C) (c : C) (hc : D.valid c) :
    ((univ.filter (D.repeated x)).filter fun i => x i = c).card = count x c - 1 := by
  let S := univ.filter fun i => x i = c
  by_cases h : S.Nonempty
  · have he : ((univ.filter (D.repeated x)).filter fun i => x i = c) =
        S.erase (S.max' h) := by
      ext i
      rw [mem_erase,mem_filter,mem_filter,and_iff_right (mem_univ i)]
      constructor
      · rintro ⟨⟨_,j,hj,hv⟩,hi⟩
        have hj' : j ∈ S := mem_filter.mpr ⟨mem_univ _,hv.trans hi⟩
        exact ⟨ne_of_lt (hj.trans_le (S.le_max' _ hj')),mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      rintro ⟨hi,h'⟩
      have he := (mem_filter.mp h').2
      have ht := (mem_filter.mp (S.max'_mem h)).2
      exact ⟨⟨he.symm ▸ hc,S.max' h,lt_of_le_of_ne (S.le_max' _ h') hi,ht.trans he.symm⟩,he⟩
    rw [he,card_erase_of_mem (S.max'_mem h)]
    rfl
  have ht : ∀ i, x i ≠ c := fun i he => h ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  simp [count,ht]

variable [Fintype C]

theorem junk_split (x : I → C) :
    D.junk x = (univ.filter (D.repeated x)).card + (univ.filter fun i => D.faulty (x i)).card := by
  have e (S : Finset I) : S.card = ∑ c, (S.filter fun i => x i = c).card := by
    rw [sum_card_fiberwise_eq_card_filter];simp
  rw [e (univ.filter (D.repeated x)),e (univ.filter fun i => D.faulty (x i)),← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have hv : ((univ.filter fun i => D.faulty (x i)).filter fun i => x i = c) =
      if D.faulty c then (univ.filter fun i => x i = c) else ∅ := by
    ext i
    by_cases hi : x i = c <;> by_cases he : D.faulty c <;> simp [hi,he]
  rw [hv,excess]
  by_cases hc : D.valid c
  · have hne : c ≠ D.blank := fun he => D.invalid_blank (he ▸ hc)
    rw [if_neg hne,if_pos hc,D.count_repeat _ _ hc,if_neg (fun h => h.2 hc),card_empty,add_zero]
  have he : ((univ.filter (D.repeated x)).filter fun i => x i = c) = ∅ := by
    ext i;by_cases h : x i = c <;> simp [h,repeated,hc]
  rw [he,card_empty,zero_add]
  by_cases h : c = D.blank
  · subst c;simp
  rw [if_neg h,if_neg hc,if_pos (show D.faulty c from ⟨h,hc⟩)];rfl

theorem junk_real (x : I → C) :
    (D.junk x:ℝ) = (∑ i,if D.repeated x i then (1:ℝ) else 0) +
      (∑ i,if D.faulty (x i) then (1:ℝ) else 0) := by
  rw [D.junk_split];simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_add]

end JointAreaLaws.Core.Alphabet
