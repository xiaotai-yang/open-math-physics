import JointAreaLaws.Tree.Graph

/-! Multiple columns have separate address spaces. Only labels from
the same column compete for a storage site. -/
noncomputable section
namespace JointAreaLaws.Tree
open Matrix Finset Core Equiv
set_option synthInstance.maxSize 512

abbrev Slot (R : Type) (m n : ℕ) := R × Vertex m n
abbrev Address (R : Type) (m : ℕ) := R × Key m
abbrev Data (R C : Type) (m n : ℕ) := Slot R m n → C
abbrev Joint (R : Type) (m n : ℕ) := R × Edge m n

variable {R C : Type} {m n : ℕ}

def up (e : Joint R m n) : Slot R m n := (e.1,src e.2)
def down (e : Joint R m n) : Slot R m n := (e.1,dst e.2)

theorem distinct (e : Joint R m n) : up e ≠ down e :=
  fun h => no_loop _ (congrArg Prod.snd h)

theorem down_inj : Function.Injective (down (R := R) (m := m) (n := n)) :=
  fun _ _ h => Prod.ext (congrArg (fun p : Slot R m n => p.1) h) (dst_inj (congrArg Prod.snd h))

def bank (x : Data R C m n) (r : R) : Fin (n+1) → C := fun i => x (r,storage i)

def bankSlot (r : R) (i : Fin (n+1)) : Slot R m n := (r,storage i)

theorem bank_inj (r : R) : Function.Injective (bankSlot (m := m) (n := n) r) :=
  fun _ _ h => Sum.inl.inj (congrArg (fun z : Slot R m n => z.2) h)

theorem bounded {v : Vertex m n} {i : Key m} (h : allowed v i) : i ∈ activeSet v :=
  mem_filter.mpr ⟨mem_univ _,h⟩

variable (D : Alphabet (Key m) C)

def accepts (v : Vertex m n) (c : C) : Prop := c = D.blank ∨ ∃ i,D.code i = c ∧ allowed v i

theorem accepts_storage [DecidableEq C] (c : C) (i : Fin (n+1)) :
    accepts D (storage i) c ↔ ¬ D.faulty c := by
  constructor
  · rintro (h|⟨j,h,_⟩)
    · rw [h];exact D.good_blank
    rw [← h];exact D.good_code _
  intro h
  rcases D.canonical h with h|⟨j,h⟩
  · exact Or.inl h
  exact Or.inr ⟨j,h,True.intro⟩

theorem allowed_code {v : Vertex m n} {i} : accepts D v (D.code i) ↔ allowed v i := by
  constructor
  · rintro (h|⟨j,h,ht⟩)
    · exact (D.ne _ h).elim
    rwa [← D.code.injective h]
  exact fun h => Or.inr ⟨_,rfl,h⟩

def proper (x : Data R C m n) := ∀ v, accepts D v.2 (x v)
def unique (x : Data R C m n) :=
  ∀ v w : Slot R m n, v.1 = w.1 → x v = x w → x v ≠ D.blank → v = w

variable [Fintype R] [DecidableEq R] [DecidableEq C]

instance (v : Vertex m n) (c : C) : Decidable (accepts D v c) := by unfold accepts;infer_instance
instance (x : Data R C m n) : Decidable (proper D x) := by unfold proper;infer_instance
instance (x : Data R C m n) : Decidable (unique D x) := Classical.propDecidable _

def content (x : Data R C m n) (a : Address R m) : Bool :=
  decide (∃ u : Vertex m n, x (a.1,u) = D.code a.2)

def read (x : Data R C m n) (a : Address R m) := D.occupied (bank x a.1) a.2

def sound (x : Data R C m n) (q : Address R m → Bool) :=
  proper D x ∧ unique D x ∧ content D x = q

instance (x : Data R C m n) (q) : Decidable (sound D x q) := by unfold sound;infer_instance

variable [Fintype C] in
def placements (n : ℕ) (q : Address R m → Bool) := univ.filter (fun x : Data R C m n => sound D x q)

theorem sound_iff [Fintype C] (q : Address R m → Bool) (x : Data R C m n) :
    x ∈ placements D n q ↔ sound D x q := by simp [placements]

def exchange (v w : Slot R m n) : Perm (Data R C m n) :=
  Equiv.arrowCongr (Equiv.swap v w) (Equiv.refl _)

omit [Fintype R] [DecidableEq C] in
theorem exchange_at (v w z : Slot R m n) (x : Data R C m n) :
    exchange v w x z = x (Equiv.swap v w z) := rfl

omit [Fintype R] [DecidableEq C] in
@[simp] theorem exchange_twice (v w : Slot R m n) (x : Data R C m n) :
    exchange v w (exchange v w x) = x := by funext z;simp [exchange_at]

omit [Fintype R] in
theorem column_swap {v w : Slot R m n} (h : v.1 = w.1) (z : Slot R m n) :
    (Equiv.swap v w z).1 = z.1 := by
  rw [swap_apply_def];split_ifs <;> subst_vars <;> simp_all

omit [Fintype R] in
theorem content_eq {v w : Slot R m n} (h : v.1 = w.1) (x : Data R C m n) :
    content D (exchange v w x) = content D x := by
  have he (x : Data R C m n) (a : Address R m) (hv : content D x a = true) :
      content D (exchange v w x) a = true := by
    rw [content,decide_eq_true_eq] at hv ⊢
    obtain ⟨u,hu⟩ := hv
    have ht := column_swap h (a.1,u)
    refine ⟨(Equiv.swap v w (a.1,u)).2,?_⟩
    have hg : (a.1,(Equiv.swap v w (a.1,u)).2) = Equiv.swap v w (a.1,u) :=
      Prod.ext ht.symm rfl
    rw [hg,exchange_at,swap_apply_self,hu]
  funext a
  exact Bool.eq_iff_iff.mpr ⟨fun ha => by simpa using he (exchange v w x) a ha,he _ _⟩

omit [Fintype R] in
theorem sound_exchange {q : Address R m → Bool} {x : Data R C m n} (hx : sound D x q)
    {v w : Slot R m n} (h : v.1 = w.1) (hv : accepts D v.2 (x w)) (hw : accepts D w.2 (x v)) :
    sound D (exchange v w x) q := by
  refine ⟨?_,?_,(content_eq _ h x).trans hx.2.2⟩
  · intro i
    rw [exchange_at,swap_apply_def]
    split_ifs <;> subst_vars <;> first | assumption | exact hx.1 _
  · intro i j hij he hn
    apply (Equiv.swap v w).injective
    exact hx.2.1 _ _ (by rw [column_swap h,column_swap h,hij]) he hn

end JointAreaLaws.Tree
