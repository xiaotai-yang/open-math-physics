import JointAreaLaws.Lower.LocalLetters

/-! A hop on the marker track replaces YB with AY or conversely. It never
needs to read a nonlocal counter. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape.Cmd
open Equiv Letter
variable {m : ℕ} [NeZero m]

def slide (u v : Letter) : Letter × Letter :=
  if u = mark then (active,mark) else if v = mark then (mark,tail) else (u,v)

def stepLetter (i j : Fin (2*m)) (a b : Letter) (k : Fin (2*m)) (c : Letter) :=
  if m ≤ i.val then
    (if k = i then (slide a b).1 else if k = j then (slide a b).2 else c)
  else c

omit [NeZero m] in
theorem slide_count (q : Fin m) {i j : Fin (2*m)} (h : j.val = i.val+1) (k : Fin (2*m)) :
    counterLetter m (localHop m m i.val q) k =
      stepLetter i j (counterLetter m q i) (counterLetter m q j) k (counterLetter m q k) := by
  by_cases e : m ≤ i.val
  · have hlt : i.val-m+1 < m := by omega
    rw [localHop,if_pos e,Tape.hop,dif_pos hlt,swap_apply_def,stepLetter,if_pos e]
    by_cases ha : q.val = i.val-m
    · rw [if_pos (show q = (⟨i.val-m,by omega⟩:Fin m) from Fin.ext ha)]
      have hv : counterLetter m q i = mark := by
        rw [counterLetter,if_neg (by omega),if_pos (by omega)]
      rw [slide,hv,if_pos rfl]
      simp only [counterLetter, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    rw [if_neg (show q ≠ (⟨i.val-m,by omega⟩:Fin m) from fun he => ha (congrArg Fin.val he))]
    by_cases hb : q.val = i.val-m+1
    · rw [if_pos (show q = (⟨i.val-m+1,hlt⟩:Fin m) from Fin.ext hb)]
      have hu : counterLetter m q i = active := by rw [counterLetter,if_pos (by omega)]
      have hv : counterLetter m q j = mark := by
        rw [counterLetter,if_neg (by omega),if_pos (by omega)]
      rw [slide,hu,hv,if_neg (show active ≠ mark by decide),if_pos rfl]
      simp only [counterLetter, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    rw [if_neg (show q ≠ (⟨i.val-m+1,hlt⟩:Fin m) from fun he => hb (congrArg Fin.val he))]
    have ha' : counterLetter m q i ≠ mark := by
      unfold counterLetter; split_ifs <;> first | decide | omega
    have hb' : counterLetter m q j ≠ mark := by
      unfold counterLetter; split_ifs <;> first | decide | omega
    rw [slide,if_neg ha',if_neg hb']
    split_ifs <;> subst_vars <;> rfl
  · simp [localHop,stepLetter,e]

omit [NeZero m] in
theorem hop_glyph (p : Phase m) (x : Track m) {i j : Fin (2*m)}
    (h : j.val = i.val+1) (hne : x i ≠ x j) (k : Fin (2*m)) :
    picture p (push (Tape.hop (2*m) i.val) x) k =
      stepLetter i j (picture p x i) (picture p x j) k (picture p x k) := by
  cases p with
  | inl r =>
    have he (a : Fin (2*m)) : picture (.inl r) x a ≠ mark := by simp [picture]; split <;> decide
    rw [stepLetter,slide,if_neg (he i),if_neg (he j)]
    split_ifs <;> subst_vars <;> rfl
  | inr q =>
    have h' : readBit x i.val ≠ readBit x (i.val+1) := by rw [← h,read_val,read_val]; exact hne
    change counterLetter m (marker _ q) k = _
    rw [marker_hop _ (by omega : i.val+1 < 2*m) h', Perm.mul_apply]
    exact slide_count (marker x q) h k

def doHop (c : Clock m) (i j : Fin (2*m)) := glyph c j ≠ passive ∧ c.2 i ≠ c.2 j

instance (c : Clock m) (i j : Fin (2*m)) : Decidable (doHop c i j) := by unfold doHop; infer_instance

omit [NeZero m] in
theorem pulse_hop (c : Clock m) {i j : Fin (2*m)} (h : j.val = i.val+1) :
    pulse c (.hop i) = if doHop c i j then Equiv.swap i j else 1 := by
  simp only [pulse,← h,read_val,doHop,glyph_live,Tape.hop]
  split_ifs <;> first | rfl | omega

theorem hop_show (a : Access) (c : Clock m) {i j : Fin (2*m)} (h : j.val = i.val+1)
    (k : Fin (2*m)) :
    let d := act a c (.hop i)
    (glyph d k,d.2 k) =
      if doHop c i j then
        (stepLetter i j (glyph c i) (glyph c j) k (glyph c k),c.2 (Equiv.swap i j k))
      else (glyph c k,c.2 k) := by
  have hi : i.val+1 < 2*m := by omega
  by_cases he : c.2 i = c.2 j
  · have he' : push (Tape.hop (2*m) i.val) c.2 = c.2 :=
      same_hop hi c.2 (by simpa [show (⟨i.val+1,hi⟩:Fin (2*m)) = j from Fin.ext h.symm] using he)
    simp [act,doHop,he,he',glyph]
  by_cases ht : j.val < reach c.1
  · have hg := hop_glyph c.1 c.2 h he k
    have hs := changed hi c.2
    rw [show (⟨i.val+1,hi⟩:Fin (2*m)) = j from Fin.ext h.symm] at hs
    have hdo : doHop c i j := ⟨(glyph_live _ _).2 ht,he⟩
    simp only [act, ← h, if_pos ht,if_pos hdo, glyph]
    rw [hg,hs]
    rfl
  simp only [act,← h,doHop,glyph_live,ht,false_and,if_false]

theorem hop_last (a : Access) (c : Clock m) (i : Fin (2*m)) (h : ¬ i.val+1 < 2*m) :
    act a c (.hop i) = c ∧ pulse c (.hop i) = 1 := by
  have h' : ¬ i.val+1 < reach c.1 := fun e => h (e.trans_le (reach_le _))
  simp [act,pulse,h']

end JointAreaLaws.Lower.Tape.Cmd
