import JointAreaLaws.Clock.Compare

/-! Local reversible transformations act on the two incident records
and the private work bits of an edge. -/
noncomputable section
namespace JointAreaLaws.Clock
open Tree Equiv Finset
set_option synthInstance.maxSize 512

abbrev Vault (R : Type) (m n : ℕ) := Joint R m n → Work m
abbrev Memory (R : Type) (m n : ℕ) := Book R m n × Vault R m n
abbrev Pair (m : ℕ) := Record m × Record m × Work m
abbrev Raw (R : Type) (m n : ℕ) := World R m n × Memory R m n
variable {R : Type} {m n : ℕ}

def fetch (e : Joint R m n) (x : Memory R m n) : Pair m := (x.1 (up e),x.1 (down e),x.2 e)

variable [DecidableEq R]

def put (e : Joint R m n) (z : Pair m) (x : Memory R m n) : Memory R m n :=
  (Function.update (Function.update x.1 (up e) z.1) (down e) z.2.1,Function.update x.2 e z.2.2)

theorem put_left (e : Joint R m n) (z) (x) : (put e z x).1 (up e) = z.1 := by
  simp [put,distinct e]

theorem put_right (e : Joint R m n) (z) (x) : (put e z x).1 (down e) = z.2.1 :=
  Function.update_self _ _ _

theorem put_away {v : Slot R m n} {e} (h : ¬incident e v) (z) (x) :
    (put e z x).1 v = x.1 v := by
  simp only [put,Function.update_of_ne (show v ≠ down e from fun he => h (Or.inr he.symm)),
    Function.update_of_ne (show v ≠ up e from fun he => h (Or.inl he.symm))]

@[simp] theorem fetch_put (e : Joint R m n) (z) (x) : fetch e (put e z x) = z := by
  rw [fetch,put_left,put_right]
  simp [put]

@[simp] theorem put_fetch (e : Joint R m n) (x) : put e (fetch e x) x = x := by simp [put,fetch]

theorem put_put (e : Joint R m n) (z y) (x) : put e z (put e y x) = put e z x := by
  apply Prod.ext
  · funext v
    by_cases h : incident e v
    · rcases h with rfl|rfl <;> simp only [put_left,put_right]
    simp only [put_away h]
  simp [put]

omit [DecidableEq R] in
theorem separate {e f : Joint R m n} (h : ¬share e f) {v} (he : incident e v) :
    ¬incident f v := fun hf => h ⟨_,he,hf⟩

omit [DecidableEq R] in
theorem separate_ne {e f : Joint R m n} (h : ¬share e f) : e ≠ f :=
  fun he => h (he ▸ share_self e)

theorem fetch_local {e f : Joint R m n} (h : ¬share e f) (z x) :
    fetch e (put f z x) = fetch e x := by
  rw [fetch,put_away (separate h (Or.inl rfl)),put_away (separate h (Or.inr rfl))]
  exact Prod.ext rfl (Prod.ext rfl (Function.update_of_ne (separate_ne h) _ _))

theorem put_comm {e f : Joint R m n} (h : ¬share e f) (z w x) :
    put e z (put f w x) = put f w (put e z x) := by
  apply Prod.ext
  · funext v
    by_cases hi : incident e v
    · rw [put_away (separate h hi)]
      rcases hi with rfl|rfl <;> simp only [put_left,put_right]
    rw [put_away hi]
    by_cases hj : incident f v
    · rcases hj with rfl|rfl <;> simp only [put_left,put_right]
    simp only [put_away hi,put_away hj]
  simp only [put,Function.update_comm (separate_ne h)]

def lift (e : Joint R m n) (p : Perm (Pair m)) : Perm (Memory R m n) where
  toFun x := put e (p (fetch e x)) x
  invFun x := put e (p.symm (fetch e x)) x
  left_inv x := by dsimp only;rw [fetch_put,symm_apply_apply,put_put,put_fetch]
  right_inv x := by dsimp only;rw [fetch_put,apply_symm_apply,put_put,put_fetch]

theorem lift_apply (e : Joint R m n) (p x) : lift e p x = put e (p (fetch e x)) x := rfl

@[simp] theorem fetch_lift (e : Joint R m n) (p x) : fetch e (lift e p x) = p (fetch e x) :=
  fetch_put _ _ _

@[simp] theorem lift_one (e : Joint R m n) : lift e 1 = 1 :=
  Equiv.ext (fun x => put_fetch e x)

theorem lift_mul (e : Joint R m n) (p q) : lift e (p*q) = lift e p * lift e q := by
  ext x : 1
  rw [Perm.mul_apply,lift_apply e p,fetch_lift,lift_apply e q,put_put];rfl

theorem lift_comm {e f : Joint R m n} (h : ¬share e f) (p q) :
    Commute (lift e p) (lift f q) := by
  change _ * _ = _ * _
  apply Equiv.ext;intro x
  rw [Perm.mul_apply,Perm.mul_apply,lift_apply f,lift_apply e,fetch_local h,lift_apply e,
    lift_apply f,fetch_local (mt share_symm h),put_comm h]

def flipPair (m : ℕ) : Perm (Pair m) where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem lift_flip (e : Joint R m n) (x) :
    lift e (flipPair m) x = (swapAt e x.1,x.2) := by
  rw [lift_apply]
  apply Prod.ext
  · funext v
    dsimp only
    by_cases h : incident e v
    · rcases h with rfl|rfl <;> first | rw [put_left,swap_up]; rfl | rw [put_right,swap_down];rfl
    rw [put_away h,swapAt,exchange_at,swap_apply_of_ne_of_ne
      (fun he => h (Or.inl he.symm)) (fun he => h (Or.inr he.symm))]
  simp [put,flipPair,fetch]

end JointAreaLaws.Clock
