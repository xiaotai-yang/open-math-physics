import GibbsDepth.ClassicalDigits

/-!
# Sorting networks

Batcher's odd-even merge sort for arrays of records, as a classical circuit of polylogarithmic depth.

* `SortNet.net key m` sorts `2 ^ m` entries. `SortNet.net_perm`: the entries are permuted.
  `SortNet.net_monotone`: the result is sorted, by the zero-one principle (`net_natural`, `net_bool`).
* `SortNet.net_runs_explicit`: explicit costs of the network. `SortNet.net_eq_sort`: for different keys the
  result is the array in the order of the keys.
* `Fast.sort`: the stable sort `x ∘ Tuple.sort (key ∘ x)` of an array of any length, if the order of the
  keys of two records is decided by a circuit. `Fast.sort_in_place` replaces the array by the sorted array
  and leaves a history on the blanks.
-/

noncomputable section
open Matrix Finset

namespace GibbsDepth
open WordPhase (synthDepth synthDepth_mono one_ne_zero_letter)

namespace SortNet

/-! ### Batcher's odd-even merge -/

section Defs
variable {α κ : Type*} [LinearOrder κ]

/-- Compare and exchange at the pairs `{i, p i}`: the entry with the smaller key goes to the smaller place. -/
def exchange (key : α → κ) {n : ℕ} (p : Fin n → Fin n) (x : Fin n → α) (i : Fin n) : α :=
  if i < p i then (if key (x i) ≤ key (x (p i)) then x i else x (p i))
  else if p i < i then (if key (x (p i)) ≤ key (x i) then x i else x (p i))
  else x i

/-- The pairs `{1, 2}, {3, 4}, ...` of the last layer of the merge. -/
def partner {n : ℕ} (i : Fin n) : Fin n :=
  if (i : ℕ) = 0 then i else if (i : ℕ) % 2 = 1 then (if h : (i : ℕ) + 1 < n then ⟨i + 1, h⟩ else i)
    else ⟨i - 1, by have := i.2; omega⟩

/-- An operation on both parts of an array. -/
def onParts {I J : Type*} (e : Fin 2 × J ≃ I) (S : (J → α) → J → α) (x : I → α) (i : I) : α :=
  S (fun j => x (e ((e.symm i).1, j))) (e.symm i).2

/-- The even and the odd places. -/
def eo (k : ℕ) : Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) where
  toFun p := ⟨2 * p.2 + p.1, by have := p.1.2; have := p.2.2; have := pow_succ 2 k; omega⟩
  invFun i := (⟨i % 2, by omega⟩, ⟨i / 2, by have := i.2; have := pow_succ 2 k; omega⟩)
  left_inv p := by
    have := p.1.2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> omega
  right_inv i := Fin.ext (by dsimp only; omega)

/-- The first and the second half. -/
def lh (k : ℕ) : Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) where
  toFun p := ⟨2 ^ k * p.1 + p.2, by
    have h1 := p.1.2; have h2 := p.2.2; have h3 := pow_succ 2 k
    have h4 : 2 ^ k * (p.1 : ℕ) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
    omega⟩
  invFun i := (⟨i / 2 ^ k, by
      have h1 := i.2; have h3 := pow_succ 2 k
      exact Nat.div_lt_of_lt_mul (by omega)⟩, ⟨i % 2 ^ k, Nat.mod_lt _ (by positivity)⟩)
  left_inv p := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only
    · rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt p.2.2, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv i := Fin.ext (Nat.div_add_mod _ _)

/-- **Odd-even merge** of the two halves of an array of length `2 ^ (k + 1)`. -/
def merge (key : α → κ) : (k : ℕ) → (Fin (2 ^ (k + 1)) → α) → Fin (2 ^ (k + 1)) → α
  | 0, x => exchange key Fin.rev x
  | k + 1, x => exchange key partner (onParts (eo (k + 1)) (merge key k) x)

/-- **The sorting network** for `2 ^ m` entries. -/
def net (key : α → κ) : (m : ℕ) → (Fin (2 ^ m) → α) → Fin (2 ^ m) → α
  | 0, x => x
  | m + 1, x => merge key m (onParts (lh m) (net key m) x)

end Defs

/-! ### The entries are permuted -/

section Perm
variable {α κ : Type*} [LinearOrder κ] (key : α → κ)

theorem partner_partner {n : ℕ} (i : Fin n) : partner (partner i) = i := by
  apply Fin.ext
  have h0 := i.2
  by_cases h1 : (i : ℕ) = 0
  · have : partner i = i := if_pos h1
    rw [this, this]
  · by_cases h2 : (i : ℕ) % 2 = 1
    · by_cases h3 : (i : ℕ) + 1 < n
      · have h4 : partner i = ⟨i + 1, h3⟩ := by rw [partner, if_neg h1, if_pos h2, dif_pos h3]
        rw [h4, partner, if_neg (by simp), if_neg (by dsimp only; omega)]
        dsimp only; omega
      · have h4 : partner i = i := by rw [partner, if_neg h1, if_pos h2, dif_neg h3]
        rw [h4, h4]
    · have h4 : partner i = ⟨i - 1, by omega⟩ := by rw [partner, if_neg h1, if_neg h2]
      rw [h4, partner, if_neg (by dsimp only; omega), if_pos (by dsimp only; omega),
        dif_pos (by dsimp only; omega)]
      dsimp only; omega

theorem exchange_perm {n : ℕ} {p : Fin n → Fin n} (hp : ∀ i, p (p i) = i) (x : Fin n → α) :
    ∃ τ : Fin n → Fin n, Function.Injective τ ∧ exchange key p x = x ∘ τ := by
  let τ (i : Fin n) : Fin n :=
    if i < p i then (if key (x i) ≤ key (x (p i)) then i else p i)
    else if p i < i then (if key (x (p i)) ≤ key (x i) then i else p i) else i
  have hτ (i : Fin n) : τ (τ i) = i := by
    have h1 := hp i
    rcases lt_trichotomy i (p i) with h | h | h
    · by_cases hk : key (x i) ≤ key (x (p i))
      · have e : τ i = i := by simp only [τ]; rw [if_pos h, if_pos hk]
        rw [e, e]
      · have e : τ i = p i := by simp only [τ]; rw [if_pos h, if_neg hk]
        rw [e]; simp only [τ]; rw [h1, if_neg h.not_gt, if_pos h, if_neg hk]
    · have e : τ i = i := by simp only [τ]; rw [if_neg h.not_lt, if_neg h.not_gt]
      rw [e, e]
    · by_cases hk : key (x (p i)) ≤ key (x i)
      · have e : τ i = i := by simp only [τ]; rw [if_neg h.not_gt, if_pos h, if_pos hk]
        rw [e, e]
      · have e : τ i = p i := by simp only [τ]; rw [if_neg h.not_gt, if_pos h, if_neg hk]
        rw [e]; simp only [τ]; rw [h1, if_pos h, if_neg hk]
  refine ⟨τ, fun i j h => by rw [← hτ i, h, hτ], funext fun i => ?_⟩
  simp only [exchange, τ, Function.comp]
  split_ifs <;> rfl

theorem onParts_perm {I J : Type*} (e : Fin 2 × J ≃ I) {S : (J → α) → J → α}
    (hS : ∀ x, ∃ τ : J → J, Function.Injective τ ∧ S x = x ∘ τ) (x : I → α) :
    ∃ τ : I → I, Function.Injective τ ∧ onParts e S x = x ∘ τ := by
  choose τ h1 h2 using fun b => hS fun j => x (e (b, j))
  refine ⟨fun i => e ((e.symm i).1, τ (e.symm i).1 (e.symm i).2), fun i i' h => ?_, funext fun i => ?_⟩
  · obtain ⟨h3, h4⟩ := Prod.mk.inj (e.injective h)
    rw [h3] at h4
    exact e.symm.injective (Prod.ext h3 (h1 _ h4))
  · exact congrFun (h2 _) _

theorem comp_perm {I : Type*} {S T : (I → α) → I → α}
    (hS : ∀ x, ∃ τ : I → I, Function.Injective τ ∧ S x = x ∘ τ)
    (hT : ∀ x, ∃ τ : I → I, Function.Injective τ ∧ T x = x ∘ τ) (x : I → α) :
    ∃ τ : I → I, Function.Injective τ ∧ S (T x) = x ∘ τ := by
  obtain ⟨τ, h1, h2⟩ := hT x
  obtain ⟨τ', h1', h2'⟩ := hS (T x)
  exact ⟨τ ∘ τ', h1.comp h1', by rw [h2', h2]; rfl⟩

theorem merge_perm (k : ℕ) (x : Fin (2 ^ (k + 1)) → α) :
    ∃ τ : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)), Function.Injective τ ∧ merge key k x = x ∘ τ := by
  induction k with
  | zero => exact exchange_perm key Fin.rev_rev x
  | succ k ih => exact comp_perm (exchange_perm key partner_partner) (onParts_perm _ ih) x

theorem net_perm (m : ℕ) (x : Fin (2 ^ m) → α) :
    ∃ τ : Fin (2 ^ m) → Fin (2 ^ m), Function.Injective τ ∧ net key m x = x ∘ τ := by
  induction m with
  | zero => exact ⟨id, Function.injective_id, rfl⟩
  | succ m ih => exact comp_perm (merge_perm key m) (onParts_perm _ ih) x

end Perm

/-! ### Monotone maps -/

section Natural
variable {α β κ : Type*} [LinearOrder κ] [LinearOrder β] {key : α → κ} {φ : α → β}

/-- Compare and exchange commutes with maps that are monotone in the key. -/
theorem exchange_natural (hφ : ∀ a b, key a ≤ key b → φ a ≤ φ b) {n : ℕ} (p : Fin n → Fin n) (x : Fin n → α) :
    φ ∘ exchange key p x = exchange id p (φ ∘ x) := by
  have h (a b : α) : φ (if key a ≤ key b then a else b) = if φ a ≤ φ b then φ a else φ b := by
    by_cases h1 : key a ≤ key b
    · rw [if_pos h1, if_pos (hφ a b h1)]
    · rw [if_neg h1]
      have h2 := hφ b a (not_le.mp h1).le
      by_cases h3 : φ a ≤ φ b
      · rw [if_pos h3]; exact le_antisymm h2 h3
      · rw [if_neg h3]
  have h' (a b : α) : φ (if key a ≤ key b then b else a) = if φ a ≤ φ b then φ b else φ a := by
    by_cases h1 : key a ≤ key b
    · rw [if_pos h1, if_pos (hφ a b h1)]
    · rw [if_neg h1]
      have h2 := hφ b a (not_le.mp h1).le
      by_cases h3 : φ a ≤ φ b
      · rw [if_pos h3]; exact le_antisymm h3 h2
      · rw [if_neg h3]
  funext i
  change φ (exchange key p x i) = exchange id p (φ ∘ x) i
  unfold exchange
  by_cases h1 : i < p i
  · rw [if_pos h1, if_pos h1]; exact h _ _
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : p i < i
    · rw [if_pos h2, if_pos h2]; exact h' _ _
    · rw [if_neg h2, if_neg h2]; rfl

omit [LinearOrder β] in
theorem onParts_natural {I J : Type*} (e : Fin 2 × J ≃ I) {S : (J → α) → J → α} {T : (J → β) → J → β}
    (h : ∀ x, φ ∘ S x = T (φ ∘ x)) (x : I → α) : φ ∘ onParts e S x = onParts e T (φ ∘ x) :=
  funext fun i => congrFun (h fun j => x (e ((e.symm i).1, j))) (e.symm i).2

theorem merge_natural (hφ : ∀ a b, key a ≤ key b → φ a ≤ φ b) (k : ℕ) (x : Fin (2 ^ (k + 1)) → α) :
    φ ∘ merge key k x = merge id k (φ ∘ x) := by
  induction k with
  | zero => exact exchange_natural hφ _ x
  | succ k ih => rw [merge, exchange_natural hφ, onParts_natural _ ih]; rfl

theorem net_natural (hφ : ∀ a b, key a ≤ key b → φ a ≤ φ b) (m : ℕ) (x : Fin (2 ^ m) → α) :
    φ ∘ net key m x = net id m (φ ∘ x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [net, merge_natural hφ, onParts_natural _ ih]; rfl

end Natural

/-! ### Words of zeros and ones -/

section ZeroOne

theorem partner_odd {n : ℕ} {i : Fin n} (h : (i : ℕ) % 2 = 1) (h' : (i : ℕ) + 1 < n) :
    (partner i : ℕ) = i + 1 := by
  rw [partner, if_neg (by omega), if_pos h, dif_pos h']

theorem partner_last {n : ℕ} {i : Fin n} (h : (i : ℕ) % 2 = 1) (h' : ¬ (i : ℕ) + 1 < n) : partner i = i := by
  rw [partner, if_neg (by omega), if_pos h, dif_neg h']

theorem partner_even {n : ℕ} {i : Fin n} (h : (i : ℕ) % 2 = 0) (h' : (i : ℕ) ≠ 0) :
    (partner i : ℕ) = i - 1 := by
  rw [partner, if_neg h', if_neg (by omega)]

theorem min_bool (a b : Bool) : (if id a ≤ id b then a else b) = (a && b) := by cases a <;> cases b <;> rfl
theorem max_bool (a b : Bool) : (if id a ≤ id b then b else a) = (a || b) := by cases a <;> cases b <;> rfl

/-- Two sorted halves with `a` and `b` zeros are merged to a sorted word with `a + b` zeros. -/
theorem merge_bool (k : ℕ) {a b : ℕ} (ha : a ≤ 2 ^ k) (hb : b ≤ 2 ^ k) (x : Fin (2 ^ (k + 1)) → Bool)
    (h₁ : ∀ i : Fin (2 ^ (k + 1)), (i : ℕ) < 2 ^ k → x i = decide (a ≤ i))
    (h₂ : ∀ i : Fin (2 ^ (k + 1)), 2 ^ k ≤ (i : ℕ) → x i = decide (b ≤ i - 2 ^ k)) (i : Fin (2 ^ (k + 1))) :
    merge id k x i = decide (a + b ≤ i) := by
  induction k generalizing a b with
  | zero =>
    have hr : ((Fin.rev i : Fin (2 ^ (0 + 1))) : ℕ) = 1 - i := by rw [Fin.val_rev]; norm_num; omega
    have hi := i.2
    rw [pow_zero] at ha hb
    norm_num at hi
    rw [merge, exchange, min_bool, max_bool]
    by_cases h0 : (i : ℕ) = 0
    · rw [if_pos (by rw [Fin.lt_def, hr]; omega), h₁ i (by rw [h0]; norm_num),
        h₂ _ (by rw [hr, h0]; norm_num), hr, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    · rw [if_neg (by rw [Fin.lt_def, hr]; omega), if_pos (by rw [Fin.lt_def, hr]; omega),
        h₁ _ (by rw [hr]; norm_num; omega), h₂ i (by norm_num; omega), hr, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have h3 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
    have hy (i : Fin (2 ^ (k + 1 + 1))) : onParts (eo (k + 1)) (merge id k) x i =
        decide ((a + 1 - i % 2) / 2 + (b + 1 - i % 2) / 2 ≤ i / 2) := by
      refine ih (a := (a + 1 - i % 2) / 2) (b := (b + 1 - i % 2) / 2) (by omega) (by omega) _
        (fun j hj => ?_) (fun j hj => ?_) _
      · have e : ((eo (k + 1) (((eo (k + 1)).symm i).1, j) : Fin (2 ^ (k + 1 + 1))) : ℕ) = 2 * j + i % 2 :=
            rfl
        rw [h₁ _ (by rw [e]; omega), e]
        exact decide_eq_decide.mpr (by omega)
      · have e : ((eo (k + 1) (((eo (k + 1)).symm i).1, j) : Fin (2 ^ (k + 1 + 1))) : ℕ) = 2 * j + i % 2 :=
            rfl
        rw [h₂ _ (by rw [e]; omega), e]
        exact decide_eq_decide.mpr (by omega)
    have hi := i.2
    rw [merge, exchange, min_bool, max_bool, hy, hy]
    rcases Nat.mod_two_eq_zero_or_one i with h4 | h4
    · by_cases h5 : (i : ℕ) = 0
      · have h6 : partner i = i := if_pos h5
        rw [h6, if_neg (lt_irrefl i), if_neg (lt_irrefl i)]
        exact decide_eq_decide.mpr (by omega)
      · have h6 := partner_even h4 h5
        rw [if_neg (by rw [Fin.lt_def]; omega), if_pos (by rw [Fin.lt_def]; omega), h6, Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
    · by_cases h5 : (i : ℕ) + 1 < 2 ^ (k + 1 + 1)
      · have h6 := partner_odd h4 h5
        rw [if_pos (by rw [Fin.lt_def]; omega), h6, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      · have h6 := partner_last h4 h5
        rw [h6, if_neg (lt_irrefl i), if_neg (lt_irrefl i)]
        exact decide_eq_decide.mpr (by omega)

theorem net_bool (m : ℕ) (x : Fin (2 ^ m) → Bool) :
    ∃ z ≤ 2 ^ m, ∀ i, net id m x i = decide (z ≤ (i : ℕ)) := by
  induction m with
  | zero =>
    have hi (i : Fin (2 ^ 0)) : i = ⟨0, Nat.two_pow_pos 0⟩ :=
        Fin.ext (by have := i.2; norm_num at this; omega)
    by_cases h : x ⟨0, Nat.two_pow_pos 0⟩ = true
    · exact ⟨0, by norm_num, fun i => by rw [hi i]; simpa [net] using h⟩
    · exact ⟨1, by norm_num, fun i => by rw [hi i]; simpa [net] using h⟩
  | succ m ih =>
    choose z hz hz' using fun b : Fin 2 => ih fun j => x (lh m (b, j))
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h0 : 0 < 2 ^ m := by positivity
    refine ⟨z 0 + z 1, by have := hz 0; have := hz 1; omega, merge_bool m (hz 0) (hz 1) _ (fun i hi => ?_)
      fun i hi => ?_⟩
    · have e : ((lh m).symm i).1 = 0 := Fin.ext (Nat.div_eq_of_lt hi)
      have e' : (((lh m).symm i).2 : ℕ) = i := Nat.mod_eq_of_lt hi
      rw [onParts, e, hz', e']
    · have hi' := i.2
      have e : ((lh m).symm i).1 = 1 := Fin.ext (by
        change (i : ℕ) / 2 ^ m = 1
        rw [Nat.div_eq_iff h0]; omega)
      have e' : (((lh m).symm i).2 : ℕ) = i - 2 ^ m := by
        change (i : ℕ) % 2 ^ m = _
        rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)]
      rw [onParts, e, hz', e']

/-- **The network sorts.** By the zero-one principle it is enough to sort words of zeros and ones. -/
theorem net_monotone {α κ : Type*} [LinearOrder κ] (key : α → κ) (m : ℕ) (x : Fin (2 ^ m) → α) :
    Monotone (key ∘ net key m x) := by
  intro i j hij
  have h1 := net_natural (key := key) (φ := fun a => decide (key (net key m x i) ≤ key a)) (fun a b hab => by
    rw [Bool.le_iff_imp]
    simp only [decide_eq_true_eq]
    exact fun h => h.trans hab) m x
  obtain ⟨z, -, hz⟩ := net_bool m ((fun a => decide (key (net key m x i) ≤ key a)) ∘ x)
  rw [← h1] at hz
  have h2 := hz i
  have h3 := hz j
  simp only [Function.comp, le_refl, decide_true] at h2 h3
  have h4 : z ≤ (i : ℕ) := of_decide_eq_true h2.symm
  rw [decide_eq_true (h4.trans hij)] at h3
  exact of_decide_eq_true h3

end ZeroOne

/-- For different keys the network gives the array in the order of the keys. -/
theorem net_eq_sort {α κ : Type*} [LinearOrder κ] (key : α → κ) (m : ℕ) (x : Fin (2 ^ m) → α)
    (hx : Function.Injective fun i => key (x i)) : net key m x = x ∘ Tuple.sort fun i => key (x i) := by
  obtain ⟨τ, h1, h2⟩ := net_perm key m x
  have h3 := net_monotone key m x
  rw [h2] at h3 ⊢
  have h4 : Equiv.ofBijective τ (Finite.injective_iff_bijective.mp h1) = Tuple.sort fun i => key (x i) :=
    Tuple.eq_sort_iff.mpr ⟨h3, fun i j hij h => absurd (h1 (hx h)) hij.ne⟩
  rw [← h4]; rfl

/-! ### Circuits for the network -/

section Circuits
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α β κ : Type*} [LinearOrder κ] {a : Code q α} {b : Code q β}
  {L N k n : ℕ} [LogScale q L] {key : α → κ}

theorem exchange_fast [Records L N] (ha : a.size ≤ L ^ k)
    (h : Fast L 1 k (a.prod a) Code.bool fun p => decide (key p.1 ≤ key p.2)) (hn : n ≤ N)
    (p : Fin n → Fin n) : Fast L N (k + 10) (a.pi (Fin n)) (a.pi (Fin n)) (exchange key p) := by
  have h1 := LogScale.le q L
  have ha' : a.size ≤ 1 * L ^ (k + 2) := by
    rw [one_mul]; exact ha.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : Fast L 1 (k + 2) (a.prod a) a Prod.fst := Fast.read (by rwa [one_mul]) Sum.inl fun _ _ => rfl
  have h3 : Fast L 1 (k + 2) (a.prod a) a Prod.snd := Fast.read (by rwa [one_mul]) Sum.inr fun _ _ => rfl
  have h4 := Fast.ite ha' (h.mono_exp (by omega : k ≤ k + 2)) h2 h3
  have h5 := Fast.ite ha' ((Fast.swap h).mono_exp (by omega : k ≤ k + 2)) h2 h3
  let g (i : Fin n) (u : α × α) : α :=
    if i < p i then (if decide (key u.1 ≤ key u.2) then u.1 else u.2)
    else if p i < i then (if decide (key u.2 ≤ key u.1) then u.1 else u.2) else u.1
  have hg (i : Fin n) : Fast L 1 (k + 6) (a.prod a) a (g i) := by
    simp only [g]
    split_ifs
    · exact h4
    · exact h5
    · exact h2.mono_exp (by omega)
  refine (Fast.layer (N := N) p hg (ha.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (by rwa [Fintype.card_fin])).congr fun x => funext fun i => ?_
  simp only [exchange, g, decide_eq_true_eq]

omit hq [LinearOrder κ] in
theorem onParts_runs {d w : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : Fin 2 × J ≃ I) {S : (J → α) → J → α} (h : Runs d w (a.pi J) (a.pi J) S) :
    Runs d (2 * w) (a.pi I) (a.pi I) (onParts e S) := by
  have h1 := Runs.par (I := Fin 2) fun _ => h
  rw [Fintype.card_fin] at h1
  have h2 := h1.wire_in (c := a.pi I) (g := fun x b j => x (e (b, j)))
    ⟨fun s => (e (s.1, s.2.1), s.2.2), fun s s' h => by
      obtain ⟨b, j, t⟩ := s
      obtain ⟨b', j', t'⟩ := s'
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨h3, h4⟩ := Prod.mk.inj (e.injective h1)
      exact Prod.ext h3 (Prod.ext h4 h2)⟩ fun _ _ => rfl
  exact h2.wire_out (c := a.pi I) ⟨fun s => ((e.symm s.1).1, ((e.symm s.1).2, s.2)), fun s s' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact Prod.ext (e.symm.injective (Prod.ext h1 h3)) h4⟩ fun _ _ => rfl

omit hq [LogScale q L] in
theorem merge_runs {D W : ℕ} (hD : ∀ n, 1 ≤ n → n ≤ 2 ^ L → ∀ p : Fin n → Fin n,
    Runs D (n * W) (a.pi (Fin n)) (a.pi (Fin n)) (exchange key p)) (k : ℕ) (hk : k + 1 ≤ L) :
    Runs ((k + 1) * D) ((k + 1) * (2 ^ (k + 1) * W)) (a.pi (Fin (2 ^ (k + 1)))) (a.pi (Fin (2 ^ (k + 1))))
      (merge key k) := by
  induction k with
  | zero =>
    exact (hD _ Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) hk) Fin.rev).mono (by simp) (by simp)
  | succ k ih =>
    have h1 := hD (2 ^ (k + 1 + 1)) Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) hk) partner
    refine (h1.comp (onParts_runs (eo (k + 1)) (ih (by omega)))).mono (le_of_eq (by ring)) (le_of_eq ?_)
    rw [pow_succ 2 (k + 1)]; ring

omit hq [LogScale q L] in
/-- The costs of the network, if one layer of comparisons on `n` entries has depth `D` and `n * W` blanks. -/
theorem net_runs {D W : ℕ} (hD : ∀ n, 1 ≤ n → n ≤ 2 ^ L → ∀ p : Fin n → Fin n,
    Runs D (n * W) (a.pi (Fin n)) (a.pi (Fin n)) (exchange key p)) (m : ℕ) (hm : m ≤ L) :
    Runs ((m + 1) ^ 2 * D) ((m + 1) ^ 2 * (2 ^ m * W)) (a.pi (Fin (2 ^ m))) (a.pi (Fin (2 ^ m)))
      (net key m) := by
  induction m with
  | zero =>
    refine ((hD _ Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) hm) id).mono (by simp)
      (by simp)).congr fun x => funext fun i => ?_
    simp [net, exchange]
  | succ m ih =>
    refine ((merge_runs hD m hm).comp (onParts_runs (lh m) (ih (by omega)))).mono ?_ ?_
    · nlinarith
    · rw [pow_succ 2 m]; nlinarith [Nat.zero_le (2 ^ m * W)]

omit [LogScale q L] in
/-- One layer of comparisons, with explicit costs. -/
theorem exchange_runs {d w m t : ℕ} (h : Runs d w (a.prod a) Code.bool fun p => decide (key p.1 ≤ key p.2))
    (hn : n ≤ 2 ^ m) (ht : 3 * a.size ≤ 2 ^ t) (p : Fin n → Fin n) :
    Runs (d + m + 2 * t + 2 + synthDepth q 4) (n * (w + 6 * a.size)) (a.pi (Fin n)) (a.pi (Fin n))
      (exchange key p) := by
  have h01 := one_ne_zero_letter hq.out
  -- the choice of one of two records
  have h1 {c : α × α → Bool} (hc : Runs d w (a.prod a) Code.bool c) :
      Runs (d + (t + 1 + synthDepth q 4)) (w + 4 * a.size) (a.prod a) a fun u =>
          if c u then u.1 else u.2 := by
    have h2 : Runs (t + 1 + synthDepth q 4) (a.size * 4) ((a.prod a).prod Code.bool) a
        fun y => if y.2 then y.1.1 else y.1.2 := by
      refine Runs.digitwise (c := 3) (fun j => ![.inr (), .inl (.inl j), .inl (.inr j)])
        (fun _ u => if u 0 = 1 then u 1 else u 2) (by rwa [mul_comm]) ?_
      rintro ⟨⟨u, v⟩, s⟩ j
      cases s <;> simp [h01.symm]
    exact (hc.bind h2).snd.mono le_rfl (by omega)
  let g (i : Fin n) (u : α × α) : α :=
    if i < p i then (if decide (key u.1 ≤ key u.2) then u.1 else u.2)
    else if p i < i then (if decide (key u.2 ≤ key u.1) then u.1 else u.2) else u.1
  have hg (i : Fin n) : Runs (d + (t + 1 + synthDepth q 4)) (w + 4 * a.size) (a.prod a) a (g i) := by
    simp only [g]
    split_ifs
    · exact h1 h
    · exact h1 (h.wire_in (c := a.prod a) (g := Prod.swap) (Equiv.sumComm _ _).toEmbedding
        fun z i => by rcases i with i | i <;> rfl)
    · exact (Runs.read (k := t) (by omega) Sum.inl fun _ _ => rfl).mono (by omega) (by omega)
  have h2 : Runs (m + t + 1) (n * (2 * a.size)) (a.pi (Fin n)) ((a.prod a).pi (Fin n))
      fun x i => (x i, x (p i)) := by
    have e : ((a.prod a).pi (Fin n)).size = n * (2 * a.size) := by
      rw [Code.size_pi, Code.size_prod, Fintype.card_fin, two_mul]
    refine (Runs.read (b := (a.prod a).pi (Fin n)) (k := m + t) ?_
      (fun s => Sum.elim (fun j => (s.1, j)) (fun j => (p s.1, j)) s.2) fun x s => ?_).mono le_rfl e.le
    · rw [e, pow_add]; exact Nat.mul_le_mul hn (by omega)
    · obtain ⟨i, j | j⟩ := s <;> rfl
  have h3 := (Runs.par hg).comp h2
  rw [Fintype.card_fin] at h3
  refine (h3.mono (by omega) (le_of_eq (by ring))).congr fun x => funext fun i => ?_
  simp only [exchange, g, decide_eq_true_eq]

omit [LogScale q L] in
/-- **The sorting network with explicit costs.** Let the order of the keys of two records be decided by a
circuit of depth `d` with `w` blanks. Then the network for `2 ^ m` records has depth
`(m + 1) ^ 2 * (d + m + O(log (size)))` and `(m + 1) ^ 2 * 2 ^ m * (w + 6 * size)` blanks. -/
theorem net_runs_explicit {d w t : ℕ} (h : Runs d w (a.prod a) Code.bool fun p => decide (key p.1 ≤ key p.2))
    (ht : 3 * a.size ≤ 2 ^ t) (m : ℕ) :
    Runs ((m + 1) ^ 2 * (d + m + 2 * t + 2 + synthDepth q 4)) ((m + 1) ^ 2 * (2 ^ m * (w + 6 * a.size)))
      (a.pi (Fin (2 ^ m))) (a.pi (Fin (2 ^ m))) (net key m) :=
  net_runs (L := m) (fun _ _ hn p => exchange_runs h hn ht p) m le_rfl

/-- The sorting network in polylogarithmic depth. -/
theorem net_fast (ha : a.size ≤ L ^ k)
    (h : Fast L 1 k (a.prod a) Code.bool fun p => decide (key p.1 ≤ key p.2)) {m : ℕ} (hm : m ≤ L) :
    Fast L (2 ^ m) (k + 13) (a.pi (Fin (2 ^ m))) (a.pi (Fin (2 ^ m))) (net key m) := by
  have h1 := LogScale.le q L
  have h2 := net_runs (a := a) (key := key) (L := L) (D := L ^ (k + 10)) (fun n h1 h2 p => by
    haveI : Records L n := ⟨h1, h2⟩
    exact exchange_fast ha h le_rfl p) m hm
  have h3 : (m + 1) ^ 2 ≤ L ^ 3 := by
    calc (m + 1) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ L ^ 3 := by nlinarith
  refine Runs.mono h2 ?_ ?_
  · calc (m + 1) ^ 2 * L ^ (k + 10) ≤ L ^ 3 * L ^ (k + 10) := Nat.mul_le_mul_right _ h3
      _ = _ := by rw [← pow_add]; congr 1; omega
  · calc (m + 1) ^ 2 * (2 ^ m * L ^ (k + 10)) ≤ L ^ 3 * (2 ^ m * L ^ (k + 10)) := Nat.mul_le_mul_right _ h3
      _ = 2 ^ m * L ^ (3 + (k + 10)) := by rw [pow_add]; ring
      _ = _ := by congr 2; omega

end Circuits

/-! ### Arrays of any length -/

section Pad
variable {α κ : Type*} [LinearOrder κ] {n M : ℕ}

/-- The keys of a padded array: the padding comes last, and equal keys are ordered by the place. -/
def padKey (n : ℕ) (v : Fin M → κ) (i : Fin M) : (Bool ×ₗ κ) ×ₗ Fin M :=
  toLex (toLex (decide (n ≤ (i : ℕ)), v i), i)

theorem padKey_le {v : Fin M → κ} {i j : Fin M} (h : padKey n v i ≤ padKey n v j) :
    (n ≤ (i : ℕ) → n ≤ (j : ℕ)) ∧ ((n ≤ (i : ℕ) ↔ n ≤ (j : ℕ)) → v i ≤ v j ∧ (v i = v j → i ≤ j)) := by
  rw [padKey, padKey, Prod.Lex.toLex_le_toLex] at h
  have h1 : ∀ a b : Bool, a < b → a = false ∧ b = true := by decide
  rcases h with h | ⟨h, h'⟩
  · rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h, h'⟩
    · obtain ⟨h2, h3⟩ := h1 _ _ h
      have h2 := of_decide_eq_false h2
      have h3 := of_decide_eq_true h3
      exact ⟨fun h => absurd h h2, fun h => absurd (h.mpr h3) h2⟩
    · have h2 := decide_eq_decide.mp h
      exact ⟨h2.mp, fun _ => ⟨le_of_lt h', fun h => absurd h (ne_of_lt h')⟩⟩
  · have h2 := Prod.mk.inj (toLex.injective h)
    exact ⟨(decide_eq_decide.mp h2.1).mp, fun _ => ⟨h2.2.le, fun _ => h'⟩⟩

/-- The first part of a sorted padded array is the sorted array. -/
theorem sort_of_pad (hn : n ≤ M) (f : Fin n → κ) {v : Fin M → κ} (hv : ∀ i, v (Fin.castLE hn i) = f i)
    {σ : Fin M → Fin M} (hσ : Function.Injective σ) (hm : Monotone (padKey n v ∘ σ)) (i : Fin n) :
    σ (Fin.castLE hn i) = Fin.castLE hn (Tuple.sort f i) := by
  have h1 (i : Fin n) : (σ (Fin.castLE hn i) : ℕ) < n := by
    by_contra h
    push Not at h
    have hnM : n < M := h.trans_lt (Fin.is_lt _)
    have h2 := Finset.card_le_card_of_injOn (s := Finset.Ici (Fin.castLE hn i)) (t := Finset.Ici ⟨n, hnM⟩) σ
      (fun j hj => by
        rw [Finset.mem_coe, Finset.mem_Ici] at hj
        rw [Finset.mem_coe, Finset.mem_Ici, Fin.le_def]
        exact (padKey_le (hm hj)).1 h) hσ.injOn
    rw [Fin.card_Ici, Fin.card_Ici] at h2
    have := i.2
    simp only [Fin.val_castLE] at h2
    omega
  let τ (i : Fin n) : Fin n := ⟨σ (Fin.castLE hn i), h1 i⟩
  have hτ : Function.Injective τ := fun i j h =>
    Fin.castLE_injective hn (hσ (Fin.ext (congrArg Fin.val h : (τ i : ℕ) = τ j)))
  have e (i : Fin n) : σ (Fin.castLE hn i) = Fin.castLE hn (τ i) := rfl
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ)
  have hπ : π = Tuple.sort f := by
    have h2 {i j : Fin n} (hij : i ≤ j) :=
        (padKey_le (hm (show Fin.castLE hn i ≤ Fin.castLE hn j from hij))).2
      (iff_of_false (not_le.mpr (h1 i)) (not_le.mpr (h1 j)))
    refine Tuple.eq_sort_iff.mpr ⟨fun i j hij => ?_, fun i j hij h => ?_⟩
    · have := (h2 hij).1
      rwa [e, e, hv, hv] at this
    · have h3 := (h2 hij.le).2 (by rw [e, e, hv, hv]; exact h)
      exact lt_of_le_of_ne h3 fun h4 => hij.ne (hτ h4)
  rw [e, ← hπ]; rfl

end Pad

section Sorting
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α β κ κ' : Type*} [LinearOrder κ] [LinearOrder κ']
  {a : Code q α} {b : Code q β} {L N k n : ℕ} [LogScale q L] [Records L N]

/-- **Sorting.** Let the order of the keys of two records be decided by a circuit. Then an array of `n`
records is sorted by a classical circuit of polylogarithmic depth. The output is sorted by the keys, and
records with equal keys keep their order (`Tuple.eq_sort_iff`). -/
theorem _root_.GibbsDepth.Fast.sort {key : α → κ} (ha : a.size ≤ L ^ k)
    (h : Fast L 1 k (a.prod a) Code.bool fun p => decide (key p.1 ≤ key p.2)) (hn : n ≤ N) :
    Fast L N (k + 30) (a.pi (Fin n)) (a.pi (Fin n)) fun x => x ∘ Tuple.sort fun i => key (x i) := by
  have h1 := LogScale.le q L
  have hN : N ≤ 2 ^ L := Records.le
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have h2 : Fast L N (0 + 2) (a.pi (Fin 0)) (a.pi (Fin 0)) fun x => x := by
      refine Fast.read ?_ id fun _ _ => rfl
      rw [Code.size_pi, Fintype.card_fin, zero_mul]; exact Nat.zero_le _
    exact (h2.mono_exp (by omega)).congr fun x => funext fun i => i.elim0
  let m := Nat.clog 2 n
  have hm : n ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) n
  have hmL : m ≤ L := Nat.clog_le_of_le_pow (hn.trans hN)
  have hm2 : 2 ^ m ≤ 2 * n := by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      simp [m]
    · have h3 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h2
      have h4 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h2
      have h5 : 2 ^ m = 2 * 2 ^ (Nat.clog 2 n).pred := by
        rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h4]
      omega
  haveI : Records L (2 ^ m) := ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) hmL⟩
  -- the padded array
  let clamp (i : Fin (2 ^ m)) : Fin n := if h : (i : ℕ) < n then ⟨i, h⟩ else ⟨0, hn0⟩
  let c := (Code.bool.prod a).prod (Code.fin (2 ^ m) : Code q (Fin (2 ^ m)))
  let pad (x : Fin n → α) (i : Fin (2 ^ m)) : (Bool × α) × Fin (2 ^ m) :=
      ((decide (n ≤ (i : ℕ)), x (clamp i)), i)
  let key' (y : (Bool × α) × Fin (2 ^ m)) : (Bool ×ₗ κ) ×ₗ Fin (2 ^ m) :=
      toLex (toLex (y.1.1, key y.1.2), y.2)
  have hfin : (Code.fin (2 ^ m) : Code q (Fin (2 ^ m))).size ≤ L := by
    rw [Code.size_fin]
    exact Nat.clog_le_of_le_pow
        ((Nat.pow_le_pow_right (by norm_num) hmL).trans (Nat.pow_le_pow_left hq.out L))
  have hc : c.size ≤ L ^ (k + 10) := by
    simp only [c]
    rw [Code.size_prod, Code.size_prod, Code.size_bool]
    have h2 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    have h3 : L ≤ L ^ k * L := Nat.le_mul_of_pos_left L h2
    calc 1 + a.size + (Code.fin (2 ^ m) : Code q (Fin (2 ^ m))).size ≤ L ^ k * (2 + L) := by
          rw [mul_add]; omega
      _ ≤ L ^ k * L ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = L ^ (k + 2) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hkey : Fast L 1 (k + 10) (c.prod c) Code.bool fun p => decide (key' p.1 ≤ key' p.2) := by
    have h2 : Fast L 1 1 (Code.bool.prod Code.bool) (Code.bool (q := q)) fun p => decide (id p.1 ≤ id p.2) :=
      Fast.small _ (by simp)
    have h3 := Fast.le_pair_key (h2.mono_exp (by omega : 1 ≤ k + 1)) (h.mono_exp (by omega : k ≤ k + 1))
    have h4 : Fast L 1 (1 + 5) ((Code.fin (2 ^ m)).prod (Code.fin (2 ^ m))) (Code.bool (q := q))
        fun p => decide (id p.1 ≤ id p.2) := by
      refine Fast.le_fin ?_
      rw [pow_one]; exact Nat.pow_le_pow_right (by norm_num) hmL
    exact Fast.le_pair_key (key := fun y : Bool × α => toLex (id y.1, key y.2)) (key' := id)
      (h3.mono_exp (by omega : k + 1 + 4 ≤ k + 6)) (h4.mono_exp (by omega : 1 + 5 ≤ k + 6))
  have hpad : Fast L (2 ^ m) (k + 10) (a.pi (Fin n)) (c.pi (Fin (2 ^ m))) pad := by
    have h2 : Fast L (2 ^ m) (k + 2) (a.pi (Fin n)) (a.pi (Fin (2 ^ m))) fun x i => x (clamp i) := by
      refine Fast.read ?_ (fun s => (clamp s.1, s.2)) fun _ _ => rfl
      rw [Code.size_pi, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ha
    have h3 (i : Fin (2 ^ m)) : Fast L 1 (k + 6) a c fun v => ((decide (n ≤ (i : ℕ)), v), i) := by
      have h4 : Fast L 1 (0 + 3) a (Code.bool (q := q)) fun _ => decide (n ≤ (i : ℕ)) :=
        Fast.const (by simp) _
      have h5 : Fast L 1 (k + 2) a a fun v => v := Fast.read (by rwa [one_mul]) id fun _ _ => rfl
      have h6 : Fast L 1 (1 + 3) a (Code.fin (2 ^ m) : Code q (Fin (2 ^ m))) fun _ => i :=
        Fast.const (by rw [one_mul, pow_one]; exact hfin) _
      exact ((h4.pair h5).pair h6).mono_exp (by omega)
    exact ((Fast.map h3 (by rw [Fintype.card_fin])).comp h2).mono_exp (by omega)
  have hnet := ((net_fast hc hkey hmL).comp hpad).mono_exp (by omega : _ ≤ k + 29)
  have hout := hnet.wire_out (c := a.pi (Fin n)) (g := fun x => x ∘ Tuple.sort fun i => key (x i))
    ⟨fun s => (Fin.castLE hm s.1, .inl (.inr s.2)), fun s s' h => by
      obtain ⟨h2, h3⟩ := Prod.mk.inj h
      exact Prod.ext (Fin.castLE_injective hm h2) (Sum.inr_injective (Sum.inl_injective h3))⟩ fun x s => by
    obtain ⟨σ, hσ, e⟩ := net_perm key' m (pad x)
    have hmono := net_monotone key' m (pad x)
    rw [e] at hmono
    have h2 := sort_of_pad hm (fun i => key (x i)) (v := fun i => key (x (clamp i)))
      (fun i => by simp [clamp]) hσ hmono s.1
    change a.enc (x (Tuple.sort (fun i => key (x i)) s.1)) s.2 =
      a.enc ((net key' m (pad x) (Fin.castLE hm s.1)).1.2) s.2
    rw [e, Function.comp, h2]
    simp [pad, clamp]
  refine Runs.mono hout (Nat.pow_le_pow_right (by omega) (by omega)) ?_
  calc 2 ^ m * L ^ (k + 29) ≤ 2 * n * L ^ (k + 29) := Nat.mul_le_mul_right _ hm2
    _ ≤ L * N * L ^ (k + 29) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hn)
    _ = N * L ^ (k + 30) := by rw [show k + 30 = k + 29 + 1 from rfl, pow_succ L (k + 29)]; ring

/-- **Sorting in place.** The array is replaced by the sorted array, and the blanks hold a history. -/
theorem _root_.GibbsDepth.Fast.sort_in_place {key : α → κ} (ha : a.size ≤ L ^ k)
    (h : Fast L 1 k (a.prod a) Code.bool fun p => decide (key p.1 ≤ key p.2)) (hn : n ≤ N) :
    ∃ (σ : Equiv.Perm (Word ((a.pi (Fin n)).Idx ⊕ Fin (N * L ^ (k + 30))) q))
      (g : (Fin n → α) → Word (Fin (N * L ^ (k + 30))) q), PermDepth (L ^ (k + 30) + 1) σ ∧
      ∀ x, σ (Sum.elim ((a.pi (Fin n)).enc x) 0) =
        Sum.elim ((a.pi (Fin n)).enc (x ∘ Tuple.sort fun i => key (x i))) (g x) :=
  Runs.exists_in_place (Fast.sort ha h hn)

end Sorting

end SortNet

end GibbsDepth
