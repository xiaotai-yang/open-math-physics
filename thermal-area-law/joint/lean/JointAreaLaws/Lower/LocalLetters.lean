import JointAreaLaws.Lower.Decode

/-! The decoded moves seen on the actual tape. In particular no long
counter or global occupation test is needed by a local move. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Equiv Finset Letter
variable {m n : ℕ} [NeZero m]

def glyph (c : Clock m) := picture c.1 c.2

omit [NeZero m] in
theorem glyph_live (c : Clock m) (i : Fin (2*m)) :
    glyph c i ≠ passive ↔ i.val < reach c.1 := picture_reach _ _ _

omit [NeZero m] in
theorem glyph_off (c : Clock m) (i : Fin (2*m)) :
    glyph c i = passive ↔ reach c.1 ≤ i.val := by
  rw [← not_lt, ← glyph_live,not_not]

def counterLetter (m : ℕ) (r : Fin m) (j : Fin (2*m)) :=
  if j.val < m+r.val then active else if j.val = m+r.val then mark else tail

theorem final_counter (x : Track m) (q : Fin m) :
    glyph (wind q,x) (endBit (2*m)) = if marker x q = endBit m then mark else tail := by
  rw [glyph,picture_wind,endBit_val]
  have h := NeZero.pos m
  have he : 2*m-1 = m+(marker x q).val ↔ marker x q = endBit m := by
    rw [Fin.ext_iff,endBit_val];omega
  rw [if_neg (by omega),if_congr he rfl rfl]

omit [NeZero m] in
theorem final_arm (x : Track m) (r : Fin (2*m+1)) (i : Fin (2*m)) :
    glyph (.inl r,x) i = if i.val < r.val then active else passive := rfl

namespace Cmd

theorem flip_show (a : Access) (c : Clock m) (i : Fin (2*m)) :
    showTape (act a c (.flip i)) = (glyph c,
      if i.val = 0 ∨ glyph c i = passive then toggle i c.2 else c.2) := by
  obtain ⟨p,x⟩ := c
  simp only [glyph_off]
  simp only [act,showTape,glyph]
  split
  · rename_i h
    cases p with
    | inl => rfl
    | inr q =>
      change i.val = 0 ∨ 2*m ≤ i.val at h
      congr 1; funext j
      simp only [picture,marker_first x i (h.resolve_right (not_le.mpr i.isLt))]
  · rfl

theorem counter_turn (x : Track m) (q : Fin m) :
    marker (toggle (endBit (2*m)) x) (turn x q) = marker x q := by
  unfold turn
  split
  · rename_i h
    conv_rhs => rw [marker_exit _ h]
    rfl
  · rename_i h
    have he : toggle (endBit (2*m)) x (endBit (2*m)) = true := by simp [toggle,h]
    rw [marker_exit _ he,Perm.mul_apply,Equiv.symm_apply_apply]
    simp [toggle]

theorem exit_show (a : Access) (c : Clock m) :
    showTape (act a c .exit) = (glyph c,
      if glyph c (endBit (2*m)) = mark ∨ glyph c (endBit (2*m)) = tail
      then toggle (endBit (2*m)) c.2 else c.2) := by
  rcases c with ⟨p,x⟩
  cases p with
  | inl r => simp only [final_arm]; split <;> simp [act,showTape,glyph]
  | inr q =>
    rw [show Sum.inr q = (wind q : Phase m) from rfl, final_counter]
    have he : (if marker x q = endBit m then mark else tail) = mark ∨
        (if marker x q = endBit m then mark else tail) = tail := by split <;> simp
    rw [if_pos he]
    simp only [showTape,act,glyph,wind]
    congr 1; funext j
    simp only [picture,counter_turn]

theorem exit_sign (c : Clock m) :
    twist c .exit = decide (glyph c (endBit (2*m)) = mark) := by
  rcases c with ⟨p,x⟩
  cases p with
  | inl r => rw [final_arm]; split <;> rfl
  | inr q =>
    rw [show Sum.inr q = (wind q : Phase m) from rfl,final_counter]
    have he : ((if marker x q = endBit m then mark else tail) = mark) ↔ marker x q = endBit m :=
      by split <;> simp_all
    simp only [twist,wind,he]
    split
    · rename_i h; simp only [marker_last_iff _ h]
    · rename_i h
      have h' : toggle (endBit (2*m)) x (endBit (2*m)) = true := by simp [toggle,h]
      have e := marker_last_iff _ h' (finRotate m q)
      rw [show finRotate m q = turn x q by simp [turn,h],counter_turn] at e
      simp only [e,turn,if_neg h]

def markChange : Letter → Letter
  | active => mark
  | mark => active
  | x => x

theorem link_show (a : Access) (c : Clock m) (j : Fin (2*m)) :
    glyph (act a c .link) j =
      if j = endBit (2*m) ∧ c.2 (endBit (2*m)) then markChange (glyph c j) else glyph c j := by
  rcases c with ⟨p,x⟩
  by_cases h : x (endBit (2*m)) = true
  · have hn : 0 < m := NeZero.pos m
    have he : m+(marker x 0).val = 2*m-1 := by rw [marker_last _ h,endBit_val];omega
    have he' : (j = endBit (2*m)) ↔ j.val = 2*m-1 := by rw [Fin.ext_iff,endBit_val]
    have h₁ : picture (arm (2*m)) x j = active := by rw [picture_arm le_rfl,if_pos j.isLt]
    have h₂ : picture (wind 0) x j = if j.val = 2*m-1 then mark else active := by
      rw [picture_wind,he];split_ifs <;> first | rfl | omega
    change picture (connect p x) x j = if j = _ ∧ x _ then markChange (picture p x j) else _
    rw [connect,if_pos h,swap_apply_def]
    by_cases e : p = arm (2*m)
    · subst p; simp [h₁,h₂,h,he',glyph,markChange]
    rw [if_neg e]
    by_cases e' : p = wind 0
    · subst p
      rw [if_pos rfl]
      change _ = if _ then _ else picture (wind 0) x j
      rw [h₁,h₂];split_ifs <;> simp_all [markChange]
    rw [if_neg e']
    change picture p x j = if _ then _ else picture p x j
    split
    · rename_i hcond
      rw [hcond.1]
      cases p with
      | inl r =>
        have ht : r.val ≠ 2*m := by
          intro h'
          exact e (congrArg Sum.inl (Fin.ext (h'.trans (index_val (by omega)).symm)))
        simp only [picture,endBit_val,if_neg (show ¬ 2*m-1 < r.val by omega)]
        rfl
      | inr q =>
        have ht : q ≠ 0 := by intro hq;subst q;exact e' rfl
        have hh := final_counter x q
        simp only [marker_last_iff x h,if_neg ht] at hh
        change glyph (wind q,x) _ = markChange (glyph (wind q,x) _)
        rw [hh];rfl
    · rfl
  · simp [act,glyph,connect,h]

end Cmd
end JointAreaLaws.Lower.Tape
