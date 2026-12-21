import JointAreaLaws.Device.Free

/-! The ideal input can be measured inside the square. Deciding which
core permutations to undo only uses the clock and lock data visible
inside, even for words outside the legal sector. -/
noncomputable section
namespace JointAreaLaws.Device
open Clock Tree Equiv Finset
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {R : Type} {m n : ℕ}
def interior : Vertex m n → Prop
  | .inr (some _) => False
  | _ => True

instance (i : Vertex m n) : Decidable (interior i) := Classical.propDecidable _

structure Sees (z w : Raw R m n) : Prop where
  data : ∀ i, interior i.2 → z.2.1 i = w.2.1 i
  clocks : ∀ e, interior (src e.2) → (z.1 e).1 = (w.1 e).1
  work : ∀ e, interior (src e.2) → z.2.2 e = w.2.2 e
  flags : ∀ e, interior (dst e.2) → (z.1 e).2 = (w.1 e).2

theorem strong_inside {e : Edge m n} (h : strong e = true) :
    interior (src e) ∧ interior (dst e) := by
  rcases e with i|(_|(_|u)) <;> first | exact ⟨True.intro,True.intro⟩ | contradiction

theorem meets_core {e : Joint R m n} {r i} (h : incident e (bankSlot r i)) :
    strong e.2 = true := by
  rcases e with ⟨p,j|(_|(_|u))⟩ <;> try rfl
  all_goals rcases h with h|h <;> cases h

theorem Sees.lock {z w : Raw R m n} (h : Sees z w) (e : Joint R m n) (v)
    (hv : interior v.2) : locked e (z.1 e) v ↔ locked e (w.1 e) v := by
  refine or_congr (and_congr_right fun hu => ?_) (and_congr_right fun hu => ?_)
  · subst v;rw [h.clocks e hv]
  · subst v;rw [h.flags e hv]

theorem Sees.selection {z w : Raw R m n} (h : Sees z w) {e : Joint R m n} (he : strong e.2 = true)
    (s : Stage m) : active z.1 e s ↔ active w.1 e s := by
  obtain ⟨hl,hr⟩ := strong_inside he
  have ht : z.1 e = w.1 e := Prod.ext (h.clocks _ hl) (h.flags _ hr)
  rw [active,active,ht]
  refine and_congr_right fun _ => forall_congr' fun f => forall_congr' fun _ =>
    forall_congr' fun v => forall_congr' fun hv => not_congr (h.lock f v ?_)
  rcases hv with rfl|rfl
  · exact hl
  exact hr

variable [DecidableEq R] [Fintype R]

theorem fixed_cell {y : World R m n} {v : Slot R m n}
    (h : ∀ e,incident e v → ∀ s,¬active y e s) (x) :
    (gauge y x).1 v = x.1 v := by
  have ht (S : Finset (Joint R m n)) :
      (S.noncommProd (factor y) (pairwise y S) x).1 v = x.1 v := by
    induction S using Finset.induction_on with
    | empty => rw [noncommProd_empty];rfl
    | insert e S he ih =>
      rw [noncommProd_insert_of_notMem _ _ _ _ he,Perm.mul_apply]
      by_cases hi : incident e v
      · have hf : factor y e = 1 := dif_neg fun ⟨s,hs⟩ => h _ hi s hs
        rw [hf,Perm.one_apply];exact ih
      have hf (a) : (factor y e a).1 v = a.1 v := by
        unfold factor;split
        · rw [lift_apply,put_away hi]
        rfl
      rw [hf];exact ih
  exact ht _

theorem selected {y : World R m n} {e s} (h : active y e s) (x) :
    fetch e (gauge y x) = program e.2 s (fetch e x) := by
  have he := fetch_time h.2 s x
  rwa [localTime,← h.1,Function.update_eq_self] at he

theorem records {x y : Raw R m n} (h : Sees (encode R m n x) (encode R m n y))
    (r : R) (i : Fin (n+1)) : bank x.2.1 r i = bank y.2.1 r i := by
  let v := bankSlot (m := m) r i
  have hs (e) (hv : incident e v) (s) : active x.1 e s ↔ active y.1 e s :=
    h.selection (meets_core hv) s
  by_cases ht : ∃ e,incident e v ∧ ∃ s,active x.1 e s
  · obtain ⟨e,hv,s,he⟩ := ht
    obtain ⟨hl,hr⟩ := strong_inside (meets_core hv)
    have hf : fetch e (gauge x.1 x.2) = fetch e (gauge y.1 y.2) :=
      Prod.ext (h.data (up e) hl) (Prod.ext (h.data (down e) hr) (h.work e hl))
    rw [selected he,selected ((hs e hv s).mp he)] at hf
    have hh := (program e.2 s).injective hf
    change x.2.1 v = y.2.1 v
    rcases hv with h'|h'
    · rw [← h'];exact congrArg Prod.fst hh
    rw [← h'];exact congrArg (fun u => u.2.1) hh
  have hx (e) (hv : incident e v) (s) : ¬active x.1 e s := fun he => ht ⟨e,hv,s,he⟩
  have hy (e) (hv : incident e v) (s) : ¬active y.1 e s := mt (hs e hv s).mpr (hx _ hv s)
  have he : (gauge x.1 x.2).1 v = (gauge y.1 y.2).1 v := h.data v True.intro
  rw [fixed_cell hx,fixed_cell hy] at he;exact he

def readRaw (z : Raw R m n) := observe ((encode R m n).symm z)

theorem read_inside {z w : Raw R m n} (h : Sees z w) : readRaw z = readRaw w := by
  obtain ⟨x,rfl⟩ := (encode R m n).surjective z
  obtain ⟨y,rfl⟩ := (encode R m n).surjective w
  have he : bank x.2.1 = bank y.2.1 := funext fun _ => funext fun _ => records h _ _
  funext a; simp only [readRaw,Equiv.symm_apply_apply,observe,Tree.read,he]

end JointAreaLaws.Device
