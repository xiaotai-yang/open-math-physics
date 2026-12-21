import JointAreaLaws.Lower.Cells

/-! Agreement on a physical window, including the two seam tests. -/
noncomputable section
namespace JointAreaLaws
open Equiv Finset

namespace Box
variable {D d : ℕ} {Λ : Box D d}
def Agree (Λ : Box D d) (A : Λ.Region) (s t : Λ.Config) := ∀ z ∈ A, s z = t z

theorem agree_iff {A : Λ.Region} {s t : Λ.Config} :
    Λ.Agree A s t ↔ ((Λ.split A).symm s).1 = ((Λ.split A).symm t).1 :=
  ⟨fun h => funext fun i => h _ i.property, fun h i hi => congrFun h ⟨i,hi⟩⟩

theorem agree_out {A : Λ.Region} {s t : Λ.Config} :
    Λ.Agree Aᶜ s t ↔ ((Λ.split A).symm s).2 = ((Λ.split A).symm t).2 :=
  ⟨fun h => funext fun i => h _ i.property, fun h i hi => congrFun h ⟨i,hi⟩⟩

end Box

namespace Lower.Tape
open Letter
variable {m n : ℕ} [NeZero m]
abbrev Same (z : Site m n) (s t : Raw m n) :=
  (chain m n).Agree (window z) (physical m n s) (physical m n t)

variable {z : Site m n} {u v : Raw m n} {s t : Logical m n}

theorem same_iff : Same z u v ↔ ∀ w, coord m n w ∈ window z → atCell u w = atCell v w := by
  constructor
  · exact fun h w hw => (physical_iff u v w).mp (h _ hw)
  · intro h p
    obtain ⟨w,rfl⟩ := (coord m n).surjective p
    exact fun hw => (physical_iff u v w).mpr (h _ hw)

theorem sameData (h : Same z u v) (w) (hw : coord m n w ∈ window z) :
    u.1 w.1 w.2 = v.1 w.1 w.2 := ((atCell_iff _ _ _).mp (same_iff.mp h _ hw)).1

theorem sameSlot (h : Same z u v) (e i) (hi : coord m n (place e i) ∈ window z) :
    ((u.2 e).1 i,(u.2 e).2 i) = ((v.2 e).1 i,(v.2 e).2 i) :=
  ((atCell_iff _ _ _).mp (same_iff.mp h _ hi)).2 _ _ rfl

theorem sameGlyph (h : Same z (encode s) (encode t)) (e i)
    (hi : place e i = z) : glyph (s.2 e) i = glyph (t.2 e) i :=
  congrArg Prod.fst (sameSlot h e i (hi.symm ▸ window_here _))

def seam (m : ℕ) [NeZero m] : Fin (2*m) := ⟨m,by have := NeZero.pos m; omega⟩
def start (m : ℕ) [NeZero m] : Fin (2*m) := ⟨0,by have := NeZero.pos m; omega⟩

theorem overlap (a b : Fin n) (hab : b.val = a.val+1) :
    place a (seam m) = place b (start m) := by
  apply serial_inj
  rw [place_serial,place_serial,hab,add_mul,one_mul]
  exact (add_zero _).symm

theorem left_test (c : Clock m) : reach c.1 ≤ m ↔ glyph c (seam m) = passive :=
  (glyph_off c (seam m)).symm

theorem right_test (c : Clock m) : reach c.1 = 0 ↔ glyph c (start m) = passive := by
  rw [glyph_off];exact Nat.le_zero.symm

namespace Cmd

theorem samePermit {e : Fin n} {i : Fin (2*m)} (h : Same (place e i) (encode s) (encode t)) :
    permit s.2 e i ↔ permit t.2 e i := by
  refine and_congr (forall_congr' fun hi => ?_) (forall_congr' fun hi => ?_)
  · refine forall_congr' fun a => forall_congr' fun ha => ?_
    have hp : place a (seam m) = place e i := by rw [overlap a e ha,show i = start m from Fin.ext hi]
    rw [left_test,left_test,sameGlyph h _ _ hp]
  · refine forall_congr' fun b => forall_congr' fun hb => ?_
    have hp : place b (start m) = place e i := by rw [← overlap e b hb,show i = seam m from Fin.ext hi]
    rw [right_test,right_test,sameGlyph h _ _ hp]

theorem sameSees {e : Fin n} {i : Fin (2*m)} (h : Same (place e i) (encode s) (encode t)) :
    sees s.2 t.2 e i := fun j hj => sameSlot h e j ((window_place _ _ _).mpr hj)

def center (e : Fin n) (g : Cmd m) := place e g.whereAt

theorem pulse_fixed (c : Clock m) (e : Fin n) (g : Cmd m) (w : Site m n)
    (hw : coord m n w ∉ window (center e g)) :
    atBond e (pulse c g) w = w := by
  cases g with
  | hop i =>
    by_cases hi : i.val+1 < 2*m
    · let j : Fin (2*m) := ⟨_,hi⟩
      have hj : j.val = i.val+1 := rfl
      have he : w ≠ place e i := by intro h;subst w;exact hw (window_here _)
      have he' : w ≠ place e j := by
        intro h;subst w;exact hw ((window_place _ i _).mpr (by unfold near;omega))
      rw [pulse_hop _ hj]
      split
      · rw [atBond_swap,swap_apply_of_ne_of_ne he he']
      rw [atBond_one];rfl
    rw [(hop_last .full _ _ hi).2,atBond_one];rfl
  | _ => simp [pulse]

theorem sameOutput {e : Fin n} {g : Cmd m} (hs : Legal s.2) (ht : Legal t.2)
    (h : Same (center e g) (encode s) (encode t)) :
    Same (center e g) (encode (move e g s)) (encode (move e g t)) := by
  have hv : sees s.2 t.2 e g.whereAt := sameSees h
  have hp := (hv.local_obs g).2.2
  apply same_iff.mpr
  intro w hw
  rw [atCell_iff,physical_data _ _ _ hs,physical_data _ _ _ ht,hp]
  constructor
  · let P := atBond e (pulse (t.2 e) g)
    have he : coord m n (P.symm w) ∈ window (center e g) := by
      by_contra hn
      have eq : P (P.symm w) = P.symm w := pulse_fixed _ _ _ _ hn
      rw [apply_symm_apply] at eq
      exact hn (eq ▸ hw)
    exact sameData h _ he
  · intro b j he
    subst w
    by_cases hb : b = e
    · subst b
      change read (g.applyAt s.2 e e) j = read (g.applyAt t.2 e e) j
      rw [apply_here,apply_here]
      exact hv.output g hs ht (samePermit h) j ((window_place _ _ _).mp hw)
    change read (g.applyAt s.2 e b) j = read (g.applyAt t.2 e b) j
    rw [apply_other _ _ _ _ hb,apply_other _ _ _ _ hb]
    exact sameSlot h b j hw

theorem outsideOutput (e : Fin n) (g : Cmd m) (hs : Legal s.2) :
    (chain m n).Agree (window (center e g))ᶜ
      (physical m n (encode (move e g s))) (physical m n (encode s)) := by
  intro p
  obtain ⟨w,rfl⟩ := (coord m n).surjective p
  intro hw
  have h := mem_compl.mp hw
  rw [physical_iff,atCell_iff,physical_data _ _ _ hs]
  constructor
  · let P := atBond e (pulse (s.2 e) g)
    have he : P.symm w = w := P.symm_apply_eq.mpr (pulse_fixed _ _ _ _ h).symm
    change (encode s).1 (P.symm w).1 (P.symm w).2 = _
    rw [he]
  · intro b j he
    subst w
    change read (g.applyAt s.2 e b) j = read (s.2 b) j
    by_cases hb : b = e
    · subst b;rw [apply_here]
      exact unchanged g hs e j (fun hj => h ((window_place _ _ _).mpr hj))
    rw [apply_other _ _ _ _ hb]

end Cmd
end Lower.Tape
end JointAreaLaws
