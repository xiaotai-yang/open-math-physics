import JointAreaLaws.Tree.Placements
import JointAreaLaws.Lower.Budget

/-!
Moving a particle to an empty storage position is injective once
its label is retained. This gives vacancy estimates uniformly in the
chosen set of occupied addresses, even with the clock multiplicities.
-/
noncomputable section
namespace JointAreaLaws.Tree
open Finset Core Equiv
set_option synthInstance.maxSize 512
variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {m n : ℕ}
  (D : Alphabet (Key m) C)

def occupiedAt (v : Slot R m n) (s : Finset (Data R C m n)) :=
  s.filter fun x => x v ≠ D.blank

def moves (v : Slot R m n) (s : Finset (Data R C m n)) :=
  (occupiedAt D v s).sigma fun x => blanks D x v.1

abbrev Move (R C : Type) (m n : ℕ) := Σ _ : Data R C m n,Fin (n+1)

def relocated (v : Slot R m n) (p : Move R C m n) :=
  exchange v (bankSlot v.1 p.2) p.1

variable {q : Address R m → Bool} {s : Finset (Data R C m n)} {v : Slot R m n}

omit [Fintype R] [DecidableEq R] [Fintype C] in
theorem move_mem {p : Move R C m n} (hp : p ∈ moves D v s) :
    p.1 ∈ s ∧ p.1 v ≠ D.blank ∧ p.1 (bankSlot v.1 p.2) = D.blank :=
  ⟨(mem_filter.mp (mem_sigma.mp hp).1).1,(mem_filter.mp (mem_sigma.mp hp).1).2,
    (mem_filter.mp (mem_sigma.mp hp).2).2⟩

omit [Fintype R] [DecidableEq R] [Fintype C] in
theorem move_ne {p : Move R C m n} (hp : p ∈ moves D v s) :
    v ≠ bankSlot v.1 p.2 := fun h => (move_mem D hp).2.1 (by rw [h];exact (move_mem D hp).2.2)

omit [Fintype R] [Fintype C] in
theorem relocate_sound (hs : ∀ x ∈ s,sound D x q) {p : Move R C m n}
    (hp : p ∈ moves D v s) : sound D (relocated v p) q := by
  obtain ⟨hx,he,hw⟩ := move_mem D hp
  apply sound_exchange D (hs p.1 hx) (v := v) (w := bankSlot v.1 p.2) rfl (Or.inl hw)
  obtain ⟨i,hi,_⟩ := ((hs p.1 hx).1 v).resolve_left he
  exact Or.inr ⟨i,hi,True.intro⟩

omit [Fintype R] [DecidableEq C] [Fintype C] in
theorem relocated_at (v : Slot R m n) (p : Move R C m n) :
    relocated v p (bankSlot v.1 p.2) = p.1 v := by rw [relocated,exchange_at,swap_apply_right]

omit [Fintype R] [Fintype C] in
theorem inject_move (hs : ∀ x ∈ s,sound D x q) {p p' : Move R C m n}
    (hp : p ∈ moves D v s) (hp' : p' ∈ moves D v s)
    (he : relocated v p = relocated v p') (hq : p.1 v = p'.1 v) : p = p' := by
  have hv : p.2 = p'.2 := by
    apply bank_inj (m := m) v.1
    apply (relocate_sound D hs hp).2.1 (bankSlot v.1 p.2) (bankSlot v.1 p'.2) rfl
    · rw [relocated_at,he,relocated_at,hq]
    rw [relocated_at];exact (move_mem D hp).2.1
  obtain ⟨x,i⟩ := p
  obtain ⟨y,j⟩ := p'
  change i = j at hv
  subst j
  have ht : x = y := (exchange v (bankSlot v.1 i)).injective he
  rw [ht]

omit [Fintype R] [DecidableEq R] [Fintype C] in
theorem move_label (hs : ∀ x ∈ s,sound D x q) (p : ↥(moves D v s)) :
    ∃ i ∈ activeSet v.2,D.code i = p.val.1 v := by
  have h := move_mem D p.property
  obtain ⟨i,hi,ht⟩ := ((hs _ h.1).1 v).resolve_left h.2.1
  exact ⟨i,bounded ht,hi⟩

omit [Fintype R] [DecidableEq R] [Fintype C] in
theorem many_moves (hs : ∀ x ∈ s,sound D x q) (v : Slot R m n)
    (μ : Data R C m n → ℝ) (hμ : ∀ x, 0 ≤ μ x) :
    ((n+1-2^m:ℕ):ℝ) * ∑ x ∈ occupiedAt D v s,μ x ≤
      ∑ p ∈ moves D v s,μ p.1 := by
  rw [moves,sum_sigma,mul_sum]
  apply sum_le_sum
  intro x hx
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast blanks_many D (hs x (mem_filter.mp hx).1) v.1)
    (hμ _)

def Gentle (μ : Data R C m n → ℝ) (B : ℝ) :=
  (∀ x,0 ≤ μ x) ∧ ∀ v : Slot R m n, ∀ x i, x v ≠ D.blank →
    x (bankSlot v.1 i) = D.blank →
    μ x ≤ B * weightAt v.2 * μ (exchange v (bankSlot v.1 i) x)

omit [Fintype R] [Fintype C] in
theorem few_moves (hs : ∀ x ∈ s,sound D x q) {μ : Data R C m n → ℝ} {B : ℝ}
    (hg : Gentle D μ B) (hb : 0 ≤ B) (v : Slot R m n)
    (hstable : ∀ p ∈ moves D v s, relocated v p ∈ s) :
    ∑ p ∈ moves D v s, μ p.1 ≤ B * 2^m * ∑ x ∈ s,μ x := by
  choose label hl he using move_label D hs (v := v)
  let f (p : ↥(moves D v s)) := (label p,relocated v p.val)
  let g (z : Key m × Data R C m n) := B * weightAt v.2 * μ z.2
  rw [Finset.sum_subtype (moves D v s) (p := fun p => p ∈ moves D v s) (fun _ => Iff.rfl)]
  have ht : ∑ p : ↥(moves D v s), μ p.val.1 ≤ ∑ z ∈ activeSet v.2 ×ˢ s,g z := by
    apply Lower.Tape.sum_embed f
    · exact fun z => mul_nonneg (mul_nonneg hb (at_pos _).le) (hg.1 _)
    · exact fun p _ => mem_product.mpr ⟨hl _,hstable _ p.property⟩
    · intro p _ p' _ h
      exact Subtype.ext (inject_move D hs p.property p'.property (congrArg Prod.snd h)
        (by rw [← he,← he,show label p = label p' from congrArg Prod.fst h]))
    · intro p _
      have h := move_mem D p.property
      exact hg.2 v _ _ h.2.1 h.2.2
  apply ht.trans
  rw [sum_product]
  simp only [g,← mul_sum,sum_const,nsmul_eq_mul]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun x _ => hg.1 x)
  linarith [mul_le_mul_of_nonneg_left (capacity v.2) hb]

omit [Fintype R] [Fintype C] in
theorem sparse (hs : ∀ x ∈ s,sound D x q) {μ : Data R C m n → ℝ} {B r : ℝ}
    (hg : Gentle D μ B) (hb : 0 ≤ B) (v : Slot R m n)
    (hstable : ∀ p ∈ moves D v s, relocated v p ∈ s)
    (hr : B*2^m ≤ ((n+1-2^m:ℕ):ℝ)*r) (hn : 2^m < n+1) :
    ∑ x ∈ occupiedAt D v s, μ x ≤ r * ∑ x ∈ s, μ x := by
  have ht := (many_moves D hs v μ hg.1).trans (few_moves D hs hg hb v hstable)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((n+1-2^m:ℕ):ℝ) from Nat.cast_pos.mpr (by omega))
  rw [← mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_right hr (sum_nonneg fun x _ => hg.1 _))

end JointAreaLaws.Tree
