import JointAreaLaws.Tree.Slots

/-! Legal initial placements exist for every input string. Occupied
positions can always move to one of many vacant core positions. -/
noncomputable section
namespace JointAreaLaws.Tree
open Finset Core Equiv
set_option synthInstance.maxSize 512
variable {R C : Type} {m n : ℕ} (D : Alphabet (Key m) C)

def rack (e : Key m ↪ Fin (n+1)) : Key m ↪ Vertex m n :=
  ⟨fun i => storage (e i),fun _ _ h => e.injective (Sum.inl.inj h)⟩

def seed (e : Key m ↪ Fin (n+1)) (q : Address R m → Bool) : Data R C m n :=
  fun v => Function.extend (rack e) (fun i => if q (v.1,i) then D.code i else D.blank)
    (fun _ => D.blank) v.2

theorem seed_at (e : Key m ↪ Fin (n+1)) (q : Address R m → Bool) (r : R) (i : Key m) :
    seed D e q (r,rack e i) = if q (r,i) then D.code i else D.blank :=
  (rack e).injective.extend_apply _ _ _

theorem seed_full (e : Key m ↪ Fin (n+1)) (q : Address R m → Bool) (v : Slot R m n)
    (h : seed D e q v ≠ D.blank) :
    ∃ i, rack e i = v.2 ∧ seed D e q v = D.code i ∧ q (v.1,i) := by
  by_cases hv : v.2 ∈ Set.range (rack e)
  · obtain ⟨i,hi⟩ := hv
    have he : seed D e q v = if q (v.1,i) then D.code i else D.blank := by
      rw [← seed_at D e q v.1 i,hi]
    split at he
    · exact ⟨_,hi,he,by assumption⟩
    exact (h he).elim
  exact (h (Function.extend_apply' _ _ _ hv)).elim

variable [DecidableEq C]

theorem seed_sound (e : Key m ↪ Fin (n+1)) (q : Address R m → Bool) :
    sound D (seed D e q) q := by
  refine ⟨fun v => ?_,fun v w hv hw hh => ?_,?_⟩
  · by_cases h : seed D e q v = D.blank
    · exact Or.inl h
    obtain ⟨i,hv,he,_⟩ := seed_full D e q v h
    exact Or.inr ⟨_,he.symm,by rw [← hv];exact True.intro⟩
  · obtain ⟨i,hi,he,_⟩ := seed_full D e q v hh
    obtain ⟨j,hj,hf,_⟩ := seed_full D e q w (by rwa [← hw])
    have h : i = j := D.code.injective (he.symm.trans (hw.trans hf))
    subst j
    exact Prod.ext hv (hi.symm.trans hj)
  funext a
  rw [content,Bool.eq_iff_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨i,_,he,ht⟩ := seed_full D e q (a.1,v) (hv ▸ D.ne _)
    have hi := D.code.injective (he.symm.trans hv)
    subst i;exact ht
  intro ha
  exact ⟨rack e a.2,by rw [seed_at,if_pos ha]⟩

theorem seed_read (e : Key m ↪ Fin (n+1)) (q : Address R m → Bool) : read D (seed D e q) = q := by
  funext a
  rw [read,Bool.eq_iff_iff,D.occupied_iff]
  constructor
  · rintro ⟨i,h⟩
    rw [← (seed_sound D e q).2.2,content,decide_eq_true_eq]
    exact ⟨storage i,h⟩
  intro h
  refine ⟨e a.2,?_⟩
  change seed D e q (a.1,rack e a.2) = _
  rw [seed_at,if_pos h]

def blanks (x : Data R C m n) (r : R) :=
  univ.filter fun i : Fin (n+1) => x (r,storage i) = D.blank

theorem blanks_many {x : Data R C m n} {q} (h : sound D x q) (r : R) :
    n+1-2^m ≤ (blanks D x r).card := by
  let B := blanks D x r
  have hv (i : ↥(Bᶜ : Finset (Fin (n+1)))) :
      ∃ j,D.code j = x (r,storage i.val) := by
    have hi : i.val ∉ B := mem_compl.mp i.property
    have hc := h.1 (r,storage i.val)
    rcases hc with he|⟨j,hj,_⟩
    · exact (hi (mem_filter.mpr ⟨mem_univ _,he⟩)).elim
    exact ⟨j,hj⟩
  choose f hf using hv
  have hi : Function.Injective f := by
    intro i j he
    have hx := h.2.1 (r,storage i.val) (r,storage j.val) rfl
      ((hf i).symm.trans ((congrArg D.code he).trans (hf j))) (by rw [← hf];exact D.ne _)
    exact Subtype.ext (bank_inj r hx)
  have ht := Fintype.card_le_of_injective f hi
  rw [key_card,Fintype.card_coe,card_compl,Fintype.card_fin] at ht
  change _ ≤ B.card
  omega

variable [Fintype R] [DecidableEq R]

def load (x : Data R C m n) := ∏ v, if x v = D.blank then 1 else weightAt v.2

omit [DecidableEq R] in
theorem load_pos (x : Data R C m n) : 0 < load D x :=
  prod_pos fun v _ => by split;exact zero_lt_one;exact at_pos _

theorem load_exchange (x : Data R C m n) {v w : Slot R m n} (h : v ≠ w)
    (hv : x v ≠ D.blank) (hw : x w = D.blank) :
    load D (exchange v w x) * weightAt v.2 = load D x * weightAt w.2 := by
  let f (y : Data R C m n) (i : Slot R m n) := if y i = D.blank then (1:ℝ) else weightAt i.2
  let S := (univ.erase v).erase w
  have he (y) : load D y = f y v * (f y w * ∏ i ∈ S,f y i) := by
    unfold S
    rw [mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm h,mem_univ w⟩),mul_prod_erase]
    · rfl
    exact mem_univ _
  have hm : ∏ i ∈ S,f (exchange v w x) i = ∏ i ∈ S,f x i := by
    refine prod_congr rfl fun i hi => ?_
    have h₁ := (mem_erase.mp hi).1
    have h₂ := (mem_erase.mp (mem_erase.mp hi).2).1
    unfold f;rw [exchange_at,swap_apply_of_ne_of_ne h₂ h₁]
  rw [he,he x,hm]
  simp only [f,exchange_at,swap_apply_left,swap_apply_right,hw,if_true,hv,if_false]
  ring

end JointAreaLaws.Tree
