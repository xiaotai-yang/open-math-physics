import JointAreaLaws.Lower.Activation
import JointAreaLaws.Lower.Hops

/-! Observables in a radius-one window on a single tape. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Equiv Letter
variable {m n : ℕ}

def near (i j : Fin (2*m)) := j.val ≤ i.val+1 ∧ i.val ≤ j.val+1
theorem nearby (i : Fin (2*m)) : near i i := by unfold near;omega
def read (c : Clock m) (k : Fin (2*m)) := (glyph c k,c.2 k)

namespace Cmd
def sees (x y : World m n) (e : Fin n) (i : Fin (2*m)) :=
  ∀ j, near i j → read (x e) j = read (y e) j

variable {x y : World m n} {e : Fin n} {i : Fin (2*m)}

theorem sees.label (h : sees x y e i) (j : Fin (2*m)) (hj : near i j) :
    glyph (x e) j = glyph (y e) j := congrArg Prod.fst (h _ hj)

theorem sees.bit (h : sees x y e i) (j : Fin (2*m)) (hj : near i j) :
    (x e).2 j = (y e).2 j := congrArg Prod.snd (h _ hj)

theorem sees.face_eq (h : sees x y e i) : face (x e) i ↔ face (y e) i := by
  unfold face
  rw [h.label _ (nearby i)]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact forall_congr' fun j => forall_congr' fun he =>
      by rw [h.label j (by unfold near;omega)]
  · exact forall_congr' fun j => forall_congr' fun he =>
      by rw [h.label j (by unfold near;omega)]

theorem sees.hop_eq (h : sees x y e i) (j : Fin (2*m)) (hj : near i j) :
    doHop (x e) i j ↔ doHop (y e) i j := by
  unfold doHop;rw [h.label j hj,h.bit i (nearby i),h.bit j hj]

variable [NeZero m]

theorem sees.local_obs (g : Cmd m) (h : sees x y e g.whereAt) :
    scale (x e) g = scale (y e) g ∧ twist (x e) g = twist (y e) g ∧
    pulse (x e) g = pulse (y e) g := by
  cases g with
  | step i =>
    refine ⟨?_,rfl,rfl⟩
    by_cases hi : i.val = 0
    · have ht := (glyph_off (x e) i).symm.trans
        ((show glyph (x e) i = passive ↔ glyph (y e) i = passive by
            rw [h.label _ (nearby i)]).trans (glyph_off _ _))
      simp only [hi,Nat.le_zero] at ht
      simp only [scale,hi,ht]
    simp only [scale,hi,false_and,if_false]
  | exit => simp only [whereAt] at h; exact ⟨rfl,by rw [exit_sign,exit_sign,h.label _ (nearby _)],rfl⟩
  | hop i =>
    simp only [whereAt] at h
    refine ⟨rfl,rfl,?_⟩
    by_cases hi : i.val+1 < 2*m
    · let j : Fin (2*m) := ⟨_,hi⟩
      have hj : j.val = i.val+1 := rfl
      simp only [pulse_hop _ hj, h.hop_eq j (by unfold near;omega)]
    rw [(hop_last .full _ _ hi).2,(hop_last .full _ _ hi).2]
  | _ => exact ⟨rfl,rfl,rfl⟩

theorem flip_read (a : Access) (c : Clock m) (i k : Fin (2*m)) :
    read (act a c (.flip i)) k = (glyph c k,
      if k = i ∧ (i.val = 0 ∨ glyph c i = passive) then !c.2 i else c.2 k) := by
  change ((showTape (act a c (.flip i))).1 k,(showTape (act a c (.flip i))).2 k) = _
  rw [flip_show]
  by_cases h : k = i
  · subst k; split_ifs <;> simp_all [toggle]
  split_ifs <;> simp_all [toggle]

theorem exit_read (a : Access) (c : Clock m) (k : Fin (2*m)) :
    read (act a c .exit) k = (glyph c k,
      if k = endBit (2*m) ∧ (glyph c k = mark ∨ glyph c k = tail) then !c.2 k else c.2 k) := by
  change ((showTape (act a c .exit)).1 k,(showTape (act a c .exit)).2 k) = _
  rw [exit_show]
  by_cases h : k = endBit (2*m)
  · subst k; split_ifs <;> simp_all [toggle]
  split_ifs <;> simp_all [toggle]

theorem sees.output (g : Cmd m) (hx : Legal x) (hy : Legal y)
    (h : sees x y e g.whereAt) (hp : permit x e g.whereAt ↔ permit y e g.whereAt)
    (k : Fin (2*m)) (hk : near g.whereAt k) :
    read (act (access x e) (x e) g) k = read (act (access y e) (y e) g) k := by
  have h₀ := h.label _ (nearby _)
  have h₁ := h.bit _ (nearby _)
  have h₂ := h.label _ hk
  have h₃ := h.bit _ hk
  cases g with
  | flip i => simp only [whereAt] at h₀ h₁; rw [flip_read,flip_read,h₂,h₃,h₀,h₁]
  | exit => rw [exit_read,exit_read,h₂,h₃]
  | link =>
    simp only [whereAt] at h₁
    rw [read,read,link_show,link_show,h₂,h₁]
    exact Prod.ext rfl h₃
  | step i =>
    simp only [whereAt] at h hp h₀ h₁
    rw [read,read,step_show hx,step_show hy]
    simp only [hp,h.face_eq,h₁,h₀,h₂]
    exact Prod.ext rfl h₃
  | hop i =>
    simp only [whereAt] at h h₀ h₁
    by_cases hi : i.val+1 < 2*m
    · let j : Fin (2*m) := ⟨_,hi⟩
      have hj : j.val = i.val+1 := rfl
      have hne : near i j := by unfold near;omega
      have he : near i (swap i j k) := by rw [swap_apply_def];split_ifs;exact hne;exact nearby i;exact hk
      simp only [read,hop_show _ _ hj,h.hop_eq j hne,h.label _ hne,h.bit _ he,h₀,h₂,h₃]
    rw [(hop_last _ _ _ hi).1,(hop_last _ _ _ hi).1]; exact h k hk

theorem unchanged (g : Cmd m) (hx : Legal x) (e : Fin n) (k : Fin (2*m)) (hk : ¬ near g.whereAt k) :
    read (act (access x e) (x e) g) k = read (x e) k := by
  have hn : k ≠ g.whereAt := fun he => hk (he.symm ▸ nearby k)
  cases g <;> simp only [whereAt] at hn hk
  case flip => rw [flip_read,if_neg (fun h => hn h.1)];rfl
  case exit => rw [exit_read,if_neg (fun h => hn h.1)];rfl
  case link => rw [read,link_show,if_neg (fun h => hn h.1)];rfl
  case step => rw [read,step_show hx,if_neg (fun h => hn h.1)];rfl
  case hop i =>
    by_cases hi : i.val+1 < 2*m
    · let j : Fin (2*m) := ⟨_,hi⟩
      have hj : j.val = i.val+1 := rfl
      have hn' : k ≠ j := by unfold near at hk;omega
      simp only [read,hop_show _ _ hj,stepLetter,hn,hn',if_false,ite_self,swap_apply_of_ne_of_ne hn hn']
    rw [(hop_last _ _ _ hi).1]

end Cmd
end JointAreaLaws.Lower.Tape
