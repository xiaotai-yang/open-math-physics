import JointAreaLaws.Lower.LocalLetters

/-! Activating a cell requires only its two neighbors and a seam check
at the two register boundaries. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape.Cmd
open Equiv Letter
variable {m n : ℕ}

def face (c : Clock m) (i : Fin (2*m)) : Prop :=
  (glyph c i = active ∨ glyph c i = passive) ∧
  (∀ j : Fin (2*m), i.val = j.val+1 → glyph c j ≠ passive) ∧
  (∀ j : Fin (2*m), j.val = i.val+1 → glyph c j = passive)

theorem face_iff (c : Clock m) (i : Fin (2*m)) :
    face c i ↔ c.1 = arm i.val ∨ c.1 = arm (i.val+1) := by
  simp only [face,glyph_live,glyph_off]
  constructor
  · rintro ⟨hv,h₁,h₂⟩
    have h : i.val ≤ reach c.1 ∧ reach c.1 ≤ i.val+1 := by
      constructor
      · by_cases e : i.val = 0
        · omega
        have := h₁ ⟨i.val-1,by omega⟩ (by simp;omega)
        simp only at this; omega
      · by_cases e : i.val+1 < 2*m
        · exact h₂ ⟨_,e⟩ rfl
        exact (reach_le _).trans (by omega)
    obtain ⟨p,x⟩ := c
    cases p with
    | inl r =>
      simp only [reach] at h
      simp only [arm,Sum.inl.injEq, Fin.ext_iff,index_val (by omega : i.val < 2*m+1),
        index_val (by omega : i.val+1 < 2*m+1)]
      omega
    | inr q =>
      simp only [reach] at h
      simp only [glyph,picture,reach] at hv
      split_ifs at hv <;> first | omega | (simp at hv;omega)
  · intro h
    have hr : i.val ≤ reach c.1 ∧ reach c.1 ≤ i.val+1 := by
      rcases h with h|h <;> rw [h,reach_arm (by omega)] <;> omega
    refine ⟨?_,fun j hj => by omega, fun j hj => by omega⟩
    rcases h with h|h
    · right; rw [h,reach_arm (by omega)]
    · left; rw [glyph,h,picture_arm (by omega),if_pos (by omega)]

def permit (x : World m n) (e : Fin n) (i : Fin (2*m)) : Prop :=
  (i.val = 0 → openL x e) ∧ (i.val = m → openR x e)

theorem permit_iff {x : World m n} (h : Legal x) (e : Fin n) (i : Fin (2*m))
    (hf : face (x e) i) : permit x e i ↔ i.val < (access x e).cap m := by
  have hr : i.val ≤ reach (x e).1 := by
    rcases (face_iff _ _).mp hf with ht|ht <;> rw [ht,reach_arm (by omega)]
    omega
  have he : (access x e).permits (x e) := (h.update _ _).mp (by simpa using h)
  unfold permit access
  unfold Access.permits access at he
  by_cases hl : openL x e <;> by_cases ht : openR x e <;> simp [hl,ht,Access.cap] at he ⊢
  all_goals omega

instance (c : Clock m) (i : Fin (2*m)) : Decidable (face c i) := by unfold face;infer_instance
instance (x : World m n) (e : Fin n) (i : Fin (2*m)) : Decidable (permit x e i) := by unfold permit; infer_instance

def change (a : Letter) := if a = passive then active else passive

theorem advance_show (a : Access) (c : Clock m) (i j : Fin (2*m)) :
    picture (advance a i c.1 c.2) c.2 j =
      if j = i ∧ c.2 i = false ∧ i.val < a.cap m ∧ face c i then
        change (glyph c i) else glyph c j := by
  classical
  simp only [face_iff,advance,glyph]
  by_cases hx : c.2 i = false ∧ i.val < a.cap m
  · rw [if_pos hx,swap_apply_def]
    by_cases h : c.1 = arm i.val
    · rw [if_pos h,h,picture_arm (by omega),picture_arm (by omega),picture_arm (by omega)]
      simp only [hx.1,hx.2, true_or, and_true, change, lt_self_iff_false, if_false, if_true, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    rw [if_neg h]
    by_cases h' : c.1 = arm (i.val+1)
    · rw [if_pos h',h',picture_arm (by omega),picture_arm (by omega),picture_arm (by omega)]
      simp only [hx.1,hx.2,or_true,and_true,change,if_pos (Nat.lt_succ_self i.val),
        if_neg (show active ≠ passive by decide),Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    simp [h,h']
  · rw [if_neg hx,if_neg (fun h => hx ⟨h.2.1,h.2.2.1⟩)]


theorem step_show [NeZero m] {x : World m n} (h : Legal x) (e : Fin n) (i j : Fin (2*m)) :
    glyph (act (access x e) (x e) (.step i)) j =
      if j = i ∧ (x e).2 i = false ∧ permit x e i ∧ face (x e) i then
        change (glyph (x e) i) else glyph (x e) j := by
  change picture (advance _ _ _ _) (x e).2 j = _
  rw [advance_show]
  by_cases hf : face (x e) i
  · simp only [permit_iff h e i hf]
  simp [hf]

end JointAreaLaws.Lower.Tape.Cmd
