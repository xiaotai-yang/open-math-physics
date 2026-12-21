import JointAreaLaws.Clock.Guard
import JointAreaLaws.Clock.Syntax

/-! A local lock at each end. Each vertex is the destination of at
most one edge and is the source of at most two edges. -/
noncomputable section
namespace JointAreaLaws.Clock
open Finset Tree Rune
set_option synthInstance.maxSize 512

abbrev World (R : Type) (m n : ℕ) := Joint R m n → Control m
variable {R : Type} {m n : ℕ}

def incident (e : Joint R m n) (v : Slot R m n) := up e = v ∨ down e = v

def share (e f : Joint R m n) := ∃ v,incident e v ∧ incident f v

theorem share_self (e : Joint R m n) : share e e := ⟨_,Or.inl rfl,Or.inl rfl⟩
theorem share_symm {e f : Joint R m n} (h : share e f) : share f e := by
  obtain ⟨v,h₁,h₂⟩ := h; exact ⟨v,h₂,h₁⟩

def locked (e : Joint R m n) (c : Control m) (v : Slot R m n) :=
  (up e = v ∧ c.1 0 ≠ future) ∨ (down e = v ∧ c.2 = true)

theorem locked_inc {e : Joint R m n} {c} {v} (h : locked e c v) : incident e v :=
  h.imp And.left And.left

theorem unlocked (e : Joint R m n) (v) : ¬locked e (idle m) v := by simp [locked,idle]

theorem locks (e : Joint R m n) (s : Stage m) (v) :
    locked e (showStage s) v ↔ incident e v := by
  have h := (show_ok s).1
  have he : (showStage s).1 0 ≠ future := of_decide_eq_true h.symm
  exact ⟨locked_inc,fun h => h.imp (fun a => ⟨a,he⟩) (fun b => ⟨b,rfl⟩)⟩

def free (y : World R m n) (e : Joint R m n) :=
  ∀ f, f ≠ e → ∀ v, incident e v → ¬ locked f (y f) v

instance (y : World R m n) (e : Joint R m n) : Decidable (free y e) := Classical.propDecidable _

theorem exclusive {y : World R m n} {e f : Joint R m n} (h : free y e) (hf : f ≠ e)
    {s : Stage m} (hs : y f = showStage s) : ¬share e f := by
  rintro ⟨v,hv,ht⟩
  exact h f hf v hv (by rw [hs,locks];exact ht)

variable [DecidableEq R]

@[simp] theorem free_update (y : World R m n) (e : Joint R m n) (c) :
    free (Function.update y e c) e ↔ free y e := by
  exact forall_congr' fun f => forall_congr' fun h =>
    by rw [Function.update_of_ne h]

def active (y : World R m n) (e : Joint R m n) (s : Stage m) :=
  y e = showStage s ∧ free y e

theorem active_stable {y : World R m n} {e f : Joint R m n} (h : free y e) (hf : f ≠ e)
    (c) (s) : active (Function.update y e c) f s ↔ active y f s := by
  unfold active
  rw [Function.update_of_ne hf]
  refine and_congr_right fun hs => ?_
  have hd := exclusive h hf hs
  constructor
  · intro ht j hj v hv
    by_cases he : j = e
    · subst j;exact fun hl => hd ⟨v,locked_inc hl,hv⟩
    have hu := ht j hj v hv
    rw [Function.update_of_ne he] at hu
    exact hu
  intro ht j hj v hv
  by_cases he : j = e
  · subst j;exact fun hl => hd ⟨v,locked_inc hl,hv⟩
  rw [Function.update_of_ne he]
  exact ht _ hj _ hv

instance (e : Joint R m n) (v) : Decidable (incident e v) := by unfold incident;infer_instance
instance (e f : Joint R m n) : Decidable (share e f) := Classical.propDecidable _

variable [Fintype R]

def edgesAt (v : Slot R m n) := univ.filter fun e => incident e v
def near (e : Joint R m n) := univ.filter (share e)

theorem at_le (v : Slot R m n) : (edgesAt v).card ≤ 3 := by
  let f (e : Joint R m n) := if up e = v then some (lane e.2) else none
  have hi : Set.InjOn f (edgesAt v) := by
    intro e he g hg hh
    have h := (mem_filter.mp he).2
    have h' := (mem_filter.mp hg).2
    unfold f at hh
    split_ifs at hh with h₁ h₂ h₂ <;> try contradiction
    · have ht := h₁.trans h₂.symm
      exact Prod.ext (congrArg (fun p : Slot R m n => p.1) ht)
        (src_inj (congrArg Prod.snd ht) (Option.some.inj hh))
    exact down_inj ((h.resolve_left h₁).trans (h'.resolve_left h₂).symm)
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans_eq (by decide)

omit [DecidableEq R] in
@[simp] theorem mem_near {e f : Joint R m n} : f ∈ near e ↔ share e f :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem near_le (e : Joint R m n) : (near e).card ≤ 6 := by
  have he : near e ⊆ edgesAt (up e) ∪ edgesAt (down e) := by
    intro f hf
    obtain ⟨v,hv,ht⟩ := mem_near.mp hf
    rcases hv with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ht⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ht⟩)
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add (at_le _) (at_le _)))

def restOn (y : World R m n) (s : Finset (Joint R m n)) :=
  ∀ e ∈ s, y e = idle m

instance (y : World R m n) (s) : Decidable (restOn y s) := Classical.propDecidable _

omit [DecidableEq R] in
theorem free_of_rest {y : World R m n} {e} (h : restOn y (near e)) : free y e := by
  intro f _ v hv hf
  have he := h f (mem_near.mpr ⟨v,hv,locked_inc hf⟩)
  exact unlocked _ _ (he ▸ hf)

end JointAreaLaws.Clock
