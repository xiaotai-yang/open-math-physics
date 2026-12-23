import GibbsDepth.ClassicalFast
import Mathlib.Order.Fin.Tuple

/-!
# Numbers and orders in classical circuits

Functions that are computed by finite automata, digit by digit, in polylogarithmic depth (`Fast`).

* `Runs.automaton`, `Fast.automaton`: all states of a finite automaton that reads a few letters in every step.
* `Fast.eq_test`: equality of two elements of any type with a code.
* `Fast.le_num`, `Fast.lt_num`, `Fast.add_num`, `Fast.sub_num`, `Fast.succ_num`, `Fast.add_const_num`,
  `Fast.le_const_num`: numbers `Fin (q ^ m)` in base `q`, with the least significant letter first
  (`Code.num`). `Fast.le_fin` is for numbers below any `n`.
* `lexNum`: the words of length `m`, in the lexicographic order, are the numbers below `q ^ m`, with the
  most significant letter first. `Fast.le_word`, `Fast.lt_word`, `Fast.succ_word` are the comparisons of
  words.
* `Fast.le_pair`, `Fast.le_pair_key`, `Fast.le_key`, `Fast.on_pair`: lexicographic order of pairs, and
  functions of the keys of two records. `Fast.bool₂`, `Fast.not`: Boolean functions of tests.
-/

noncomputable section
open Matrix Finset

namespace GibbsDepth
open WordPhase (synthDepth synthDepth_mono one_ne_zero_letter)

section Numbers
variable {q : ℕ} [NeZero q] {α β γ κ κ' S : Type*} {a : Code q α} {b : Code q β} {g : Code q γ} {s : Code q S}
  {κc : Code q κ} {κc' : Code q κ'} {L N k k' m n : ℕ} [LogScale q L] [Records L N]

omit [LogScale q L] [Records L N] in
/-- **Automata, with explicit costs.** All states of a finite automaton during `m` steps. In every step it
reads some letters of the input. The depth is linear in `m`, with a constant that depends on the number of
letters that are read and on the number of letters of a state. -/
theorem Runs.automaton {rd : ℕ → α → γ}
    (hrd : ∀ i < m, ∃ p : g.Idx ↪ a.Idx, ∀ x j, g.enc (rd i x) j = a.enc x (p j)) {st : ℕ → α → S} (s₀ : S)
    (h₀ : ∀ x, st 0 x = s₀) (δ : ℕ → γ × S → S) (h : ∀ i < m, ∀ x, st (i + 1) x = δ i (rd i x, st i x)) :
    Runs (1 + synthDepth q 1 + m * synthDepth q (g.size + 2 * s.size)) ((m + 1) * s.size) a
      (s.pi (Fin (m + 1))) fun x i => st i x := by
  have h1 : ∀ i < m, Runs (synthDepth q (g.size + 2 * s.size)) s.size (a.prod s) s
      fun p => δ i (rd i p.1, p.2) := by
    intro i hi
    obtain ⟨p, hp⟩ := hrd i hi
    refine ((Runs.synth (a := g.prod s) (b := s) (δ i)).mono (synthDepth_mono (by rw [Code.size_prod]; omega))
      le_rfl).wire_in (g := fun p : α × S => (rd i p.1, p.2)) (p.sumMap (Function.Embedding.refl _))
      fun z j => ?_
    rcases j with j | j
    · exact hp z.1 j
    · rfl
  exact (Runs.trajectory m ((Runs.const s₀).congr h₀) h1 h).mono le_rfl (le_of_eq (by ring))

/-- **Automata.** The state of a finite automaton after `m` steps. In every step it reads some letters of the
input. -/
theorem Fast.automaton (hsize : g.size + 2 * s.size ≤ 16) (hm : m ≤ L ^ k) {rd : ℕ → α → γ}
    (hrd : ∀ i < m, ∃ p : g.Idx ↪ a.Idx, ∀ x j, g.enc (rd i x) j = a.enc x (p j)) {st : ℕ → α → S} (s₀ : S)
    (h₀ : ∀ x, st 0 x = s₀) (δ : ℕ → γ × S → S) (h : ∀ i < m, ∀ x, st (i + 1) x = δ i (rd i x, st i x)) :
    Fast L N (k + 5) a (s.pi (Fin (m + 1))) fun x i => st i x := by
  have h1 := LogScale.le q L
  have hN : 1 ≤ N := Records.pos (L := L)
  have h2 : Fast L N 4 a s (st 0) := by
    refine (Fast.const (k := 1) ?_ s₀).congr h₀
    rw [pow_one]
    exact (by omega : s.size ≤ 1 * L).trans (Nat.mul_le_mul_right _ hN)
  have h3 : ∀ i < m, Fast L N 1 (a.prod s) s fun p => δ i (rd i p.1, p.2) := by
    intro i hi
    obtain ⟨p, hp⟩ := hrd i hi
    refine (Fast.small (a := g.prod s) (b := s) (δ i) (by rw [Code.size_prod]; omega)).wire_in
      (g := fun p : α × S => (rd i p.1, p.2)) (p.sumMap (Function.Embedding.refl _)) fun z j => ?_
    rcases j with j | j
    · exact hp z.1 j
    · rfl
  exact (Fast.trajectory hm h2 h3 h).mono_exp (by omega)

/-- The last state of an automaton. -/
theorem Fast.automaton_last (hsize : g.size + 2 * s.size ≤ 16) (hm : m ≤ L ^ k) {rd : ℕ → α → γ}
    (hrd : ∀ i < m, ∃ p : g.Idx ↪ a.Idx, ∀ x j, g.enc (rd i x) j = a.enc x (p j)) {st : ℕ → α → S} (s₀ : S)
    (h₀ : ∀ x, st 0 x = s₀) (δ : ℕ → γ × S → S) (h : ∀ i < m, ∀ x, st (i + 1) x = δ i (rd i x, st i x)) :
    Fast L N (k + 5) a s (st m) :=
  (Fast.automaton hsize hm hrd s₀ h₀ δ h).wire_out
    ⟨fun j => (Fin.last m, j), fun _ _ h => (Prod.mk.inj h).2⟩ fun _ _ => rfl

omit [NeZero q] in
/-- Two letters at different places. -/
theorem Fast.exists_pair (i j : a.Idx) (hij : i ≠ j) : ∃ p : (Code.word q (Fin 2)).Idx ↪ a.Idx,
    ∀ x l, (Code.word q (Fin 2)).enc ![a.enc x i, a.enc x j] l = a.enc x (p l) :=
  ⟨⟨![i, j], fun l l' h => by fin_cases l <;> fin_cases l' <;> simp_all [eq_comm]⟩, fun x l => by
    fin_cases l <;> rfl⟩

variable [hq : Fact (2 ≤ q)]

/-- Equality of two elements of a type with a code. -/
theorem Fast.eq_test [DecidableEq α] (ha : a.size ≤ L ^ k) :
    Fast L N (k + 5) (a.prod a) Code.bool fun p => decide (p.1 = p.2) := by
  let e : Fin a.size ≃ a.Idx := (Fintype.equivFin a.Idx).symm
  let rd (i : ℕ) (p : α × α) : Word (Fin 2) q :=
    if h : i < a.size then ![a.enc p.1 (e ⟨i, h⟩), a.enc p.2 (e ⟨i, h⟩)] else 0
  let st (i : ℕ) (p : α × α) : Bool :=
      decide (∀ j : Fin a.size, (j : ℕ) < i → a.enc p.1 (e j) = a.enc p.2 (e j))
  refine (Fast.automaton_last (g := Code.word q (Fin 2)) (s := Code.bool) (st := st) (rd := rd) (by simp) ha
    (fun i hi => ?_) true (fun p => by simp [st]) (fun _ p => decide (p.1 0 = p.1 1) && p.2)
    fun i hi p => ?_).congr fun p => ?_
  · obtain ⟨p, hp⟩ := Fast.exists_pair (a := a.prod a) (.inl (e ⟨i, hi⟩)) (.inr (e ⟨i, hi⟩)) (by simp)
    refine ⟨p, fun x j => ?_⟩
    rw [← hp]
    simp only [rd, dif_pos hi]
    rfl
  · simp only [st, rd, dif_pos hi]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true, cons_val_zero, cons_val_one]
    constructor
    · exact fun h => ⟨h ⟨i, hi⟩ (Nat.lt_succ_self i), fun j hj => h j (by omega)⟩
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact h2 j h
      · obtain rfl : j = ⟨i, hi⟩ := Fin.ext h
        exact h1
  · simp only [st]
    refine decide_eq_decide.mpr ⟨fun h => by simp [h], fun h => a.inj (funext fun j => ?_)⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    exact h j j.2

/-! ### Numbers in base `q` -/

omit hq in
theorem Code.num_enc (x : Fin (q ^ m)) (i : Fin m) :
    ((Code.num q m).enc x i : ℕ) = x / q ^ (i : ℕ) % q := rfl

/-- The letters number `i` of two numbers. -/
def numLetters (q : ℕ) [NeZero q] (m i : ℕ) (p : Fin (q ^ m) × Fin (q ^ m)) : Word (Fin 2) q :=
  if h : i < m then ![(Code.num q m).enc p.1 ⟨i, h⟩, (Code.num q m).enc p.2 ⟨i, h⟩] else 0

omit hq in
theorem numLetters_wire {i : ℕ} (hi : i < m) :
    ∃ p : (Code.word q (Fin 2)).Idx ↪ ((Code.num q m).prod (Code.num q m)).Idx,
      ∀ x j, (Code.word q (Fin 2)).enc (numLetters q m i x) j =
        ((Code.num q m).prod (Code.num q m)).enc x (p j) := by
  obtain ⟨p, hp⟩ := Fast.exists_pair (a := (Code.num q m).prod (Code.num q m)) (.inl ⟨i, hi⟩) (.inr ⟨i, hi⟩)
    (by simp)
  refine ⟨p, fun x j => ?_⟩
  rw [← hp]
  simp only [numLetters, dif_pos hi]
  rfl

omit hq in
theorem numLetters_zero {i : ℕ} (hi : i < m) (p : Fin (q ^ m) × Fin (q ^ m)) :
    (numLetters q m i p 0 : ℕ) = p.1 / q ^ i % q := by simp [numLetters, hi]

omit hq in
theorem numLetters_one {i : ℕ} (hi : i < m) (p : Fin (q ^ m) × Fin (q ^ m)) :
    (numLetters q m i p 1 : ℕ) = p.2 / q ^ i % q := by simp [numLetters, hi]

omit [NeZero q] hq in
/-- Comparison of the first `i + 1` letters. -/
theorem mod_pow_succ_le (hq : 0 < q) (x y i : ℕ) : x % q ^ (i + 1) ≤ y % q ^ (i + 1) ↔
    x / q ^ i % q < y / q ^ i % q ∨ x / q ^ i % q = y / q ^ i % q ∧ x % q ^ i ≤ y % q ^ i := by
  have h1 : x % q ^ i < q ^ i := Nat.mod_lt _ (by positivity)
  have h2 : y % q ^ i < q ^ i := Nat.mod_lt _ (by positivity)
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
  generalize x / q ^ i % q = u
  generalize y / q ^ i % q = v
  generalize x % q ^ i = r at *
  generalize y % q ^ i = t at *
  generalize q ^ i = Q at *
  rcases lt_trichotomy u v with h | rfl | h
  · have h3 : Q * (u + 1) ≤ Q * v := Nat.mul_le_mul_left Q h
    rw [mul_add] at h3
    exact iff_of_true (by omega) (.inl h)
  · simp
  · have h3 : Q * (v + 1) ≤ Q * u := Nat.mul_le_mul_left Q h
    rw [mul_add] at h3
    exact iff_of_false (by omega) (by omega)

/-- The comparisons of the first letters of two numbers. -/
theorem Fast.le_mod (hm : m ≤ L ^ k) : Fast L N (k + 5) ((Code.num q m).prod (Code.num q m))
    (Code.bool.pi (Fin (m + 1))) fun p i => decide ((p.1 : ℕ) % q ^ (i : ℕ) ≤ p.2 % q ^ (i : ℕ)) := by
  refine Fast.automaton (g := Code.word q (Fin 2)) (s := Code.bool)
    (st := fun i p => decide ((p.1 : ℕ) % q ^ i ≤ p.2 % q ^ i)) (rd := numLetters q m) (by simp) hm
    (fun i hi => numLetters_wire hi) true (fun p => by simp [Nat.mod_one])
    (fun _ p => decide (p.1 0 < p.1 1) || (decide (p.1 0 = p.1 1) && p.2)) fun i hi p => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true]
  rw [mod_pow_succ_le (NeZero.pos q), Fin.lt_def, Fin.ext_iff, numLetters_zero hi, numLetters_one hi]

/-- Comparison of numbers in base `q`. -/
theorem Fast.le_num (hm : m ≤ L ^ k) :
    Fast L N (k + 5) ((Code.num q m).prod (Code.num q m)) Code.bool fun p => decide (p.1 ≤ p.2) :=
  (Fast.le_mod hm).wire_out ⟨fun j => (Fin.last m, j), fun _ _ h => (Prod.mk.inj h).2⟩ fun x j => by
    have h1 := Nat.mod_eq_of_lt x.1.2
    have h2 := Nat.mod_eq_of_lt x.2.2
    simp only [Fin.val_last, h1, h2, Function.Embedding.coeFn_mk, Fin.le_def]

/-- The carries of an addition. -/
theorem Fast.carries (hm : m ≤ L ^ k) : Fast L N (k + 5) ((Code.num q m).prod (Code.num q m))
    (Code.bool.pi (Fin (m + 1))) fun p i =>
      decide (q ^ (i : ℕ) ≤ (p.1 : ℕ) % q ^ (i : ℕ) + p.2 % q ^ (i : ℕ)) := by
  refine Fast.automaton (g := Code.word q (Fin 2)) (s := Code.bool)
    (st := fun i p => decide (q ^ i ≤ (p.1 : ℕ) % q ^ i + p.2 % q ^ i)) (rd := numLetters q m) (by simp) hm
    (fun i hi => numLetters_wire hi) false (fun p => by simp [Nat.mod_one])
    (fun _ p => decide (q ≤ (p.1 0 : ℕ) + p.1 1 + if p.2 then 1 else 0)) fun i hi p => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  rw [numLetters_zero hi, numLetters_one hi, Nat.mod_pow_succ, Nat.mod_pow_succ, pow_succ]
  have h1 : (p.1 : ℕ) % q ^ i < q ^ i := Nat.mod_lt _ (by have := NeZero.pos q; positivity)
  have h2 : (p.2 : ℕ) % q ^ i < q ^ i := Nat.mod_lt _ (by have := NeZero.pos q; positivity)
  generalize (p.1 : ℕ) / q ^ i % q = u
  generalize (p.2 : ℕ) / q ^ i % q = v
  generalize (p.1 : ℕ) % q ^ i = r at *
  generalize (p.2 : ℕ) % q ^ i = t at *
  generalize q ^ i = Q at *
  have e : r + Q * u + (t + Q * v) = r + t + Q * (u + v) := by ring
  rw [e]
  by_cases hc : Q ≤ r + t
  · rw [if_pos hc]
    constructor
    · intro h
      by_contra h3
      have h4 : Q * (u + v + 2) ≤ Q * q := Nat.mul_le_mul_left Q (by omega)
      rw [mul_add Q (u + v)] at h4
      omega
    · intro h
      have h4 : Q * q ≤ Q * (u + v + 1) := Nat.mul_le_mul_left Q h
      rw [mul_add Q (u + v)] at h4
      omega
  · rw [if_neg hc]
    constructor
    · intro h
      by_contra h3
      have h4 : Q * (u + v + 1) ≤ Q * q := Nat.mul_le_mul_left Q (by omega)
      rw [mul_add Q (u + v)] at h4
      omega
    · intro h
      have h4 : Q * q ≤ Q * (u + v) := Nat.mul_le_mul_left Q (by omega)
      omega

omit [NeZero q] hq in
theorem digit_add (hq : 0 < q) (x y : ℕ) {j : ℕ} (hj : j < m) : (x + y) % q ^ m / q ^ j % q =
    ((x / q ^ j % q + y / q ^ j % q) % q + (if q ^ j ≤ x % q ^ j + y % q ^ j then 1 else 0) % q) % q := by
  have h1 : q ^ m = q ^ j * q ^ (m - j) := by rw [← pow_add]; congr 1; omega
  rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self q (by omega)),
    Nat.add_div (Nat.pow_pos hq)]
  simp only [Nat.add_mod, Nat.mod_mod]

omit hq in
/-- The letters of a sum. -/
theorem num_enc_add (x y : Fin (q ^ m)) (j : Fin m) : (Code.num q m).enc (x + y) j =
    (Code.num q m).enc x j + (Code.num q m).enc y j +
      if q ^ (j : ℕ) ≤ (x : ℕ) % q ^ (j : ℕ) + y % q ^ (j : ℕ) then 1 else 0 := by
  apply Fin.ext
  rw [Code.num_enc, Fin.val_add, Fin.val_add, Fin.val_add, Code.num_enc, Code.num_enc,
    digit_add (NeZero.pos q) _ _ j.2]
  congr 2
  split_ifs
  · exact (Fin.val_one' q).symm
  · simp

/-- Addition modulo `q ^ m`. -/
theorem Fast.add_num (hm : m ≤ L ^ k) :
    Fast L N (k + 8) ((Code.num q m).prod (Code.num q m)) (Code.num q m) fun p => p.1 + p.2 := by
  let G (p : (Fin (q ^ m) × Fin (q ^ m)) × (Fin (m + 1) → Bool)) : Fin (q ^ m) :=
    finFunctionFinEquiv fun j => (Code.num q m).enc p.1.1 j + (Code.num q m).enc p.1.2 j +
      Code.bool.enc (p.2 j.castSucc) ()
  have hN : 1 ≤ N := Records.pos (L := L)
  have h1 : Fast L N (k + 3) (((Code.num q m).prod (Code.num q m)).prod (Code.bool.pi (Fin (m + 1))))
      (Code.num q m) G := by
    refine Fast.digitwise (c := 3) (by norm_num) (fun j =>
        ![.inl (.inl j), .inl (.inr j), .inr (j.castSucc, ())])
      (fun _ u => u 0 + u 1 + u 2) ?_ fun x j => ?_
    · rw [Code.size_num]
      exact hm.trans (Nat.le_mul_of_pos_left _ hN)
    · simp only [G, Equiv.symm_apply_apply]
      rfl
  refine (((Fast.carries hm).bind h1).snd.mono_exp (by omega)).congr fun p => ?_
  refine (Code.num q m).inj (funext fun j => (num_enc_add p.1 p.2 j).trans ?_)
  simp only [G, Equiv.symm_apply_apply, Fin.val_castSucc]
  congr 1
  split_ifs with h <;> simp [h]

omit hq in
/-- The letters of a difference. -/
theorem num_enc_sub (x y : Fin (q ^ m)) (j : Fin m) : (Code.num q m).enc (x - y) j =
    (Code.num q m).enc x j - (Code.num q m).enc y j -
      if (y : ℕ) % q ^ (j : ℕ) ≤ (x : ℕ) % q ^ (j : ℕ) then 0 else 1 := by
  have h0 : 0 < q ^ (j : ℕ) := Nat.pow_pos (NeZero.pos q)
  have h1 := num_enc_add (x - y) y j
  rw [sub_add_cancel] at h1
  have h2 : (x : ℕ) % q ^ (j : ℕ) =
      ((x - y : Fin (q ^ m)) % q ^ (j : ℕ) + (y : ℕ) % q ^ (j : ℕ)) % q ^ (j : ℕ) := by
    have h3 : ((x - y + y : Fin (q ^ m)) : ℕ) = ((x - y : Fin (q ^ m)) + (y : ℕ)) % q ^ m := Fin.val_add _ _
    rw [sub_add_cancel] at h3
    rw [h3, Nat.mod_mod_of_dvd _ (pow_dvd_pow q j.2.le), Nat.add_mod]
  have h3 : (x - y : Fin (q ^ m)) % q ^ (j : ℕ) < q ^ (j : ℕ) := Nat.mod_lt _ h0
  have h4 : (y : ℕ) % q ^ (j : ℕ) < q ^ (j : ℕ) := Nat.mod_lt _ h0
  have h5 : (q ^ (j : ℕ) ≤ (x - y : Fin (q ^ m)) % q ^ (j : ℕ) + (y : ℕ) % q ^ (j : ℕ)) ↔
      ¬ (y : ℕ) % q ^ (j : ℕ) ≤ (x : ℕ) % q ^ (j : ℕ) := by
    rw [h2]
    generalize ((x - y : Fin (q ^ m)) : ℕ) % q ^ (j : ℕ) = u at *
    generalize (y : ℕ) % q ^ (j : ℕ) = v at *
    generalize q ^ (j : ℕ) = Q at *
    by_cases h : Q ≤ u + v
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [h1, if_congr h5 rfl rfl]
  split_ifs <;> abel

/-- Subtraction modulo `q ^ m`. -/
theorem Fast.sub_num (hm : m ≤ L ^ k) :
    Fast L N (k + 8) ((Code.num q m).prod (Code.num q m)) (Code.num q m) fun p => p.1 - p.2 := by
  let G (p : (Fin (q ^ m) × Fin (q ^ m)) × (Fin (m + 1) → Bool)) : Fin (q ^ m) :=
    finFunctionFinEquiv fun j => (Code.num q m).enc p.1.1 j - (Code.num q m).enc p.1.2 j -
      (1 - Code.bool.enc (p.2 j.castSucc) ())
  have hN : 1 ≤ N := Records.pos (L := L)
  have h1 : Fast L N (k + 3) (((Code.num q m).prod (Code.num q m)).prod (Code.bool.pi (Fin (m + 1))))
      (Code.num q m) G := by
    refine Fast.digitwise (c := 3) (by norm_num) (fun j =>
        ![.inl (.inl j), .inl (.inr j), .inr (j.castSucc, ())])
      (fun _ u => u 0 - u 1 - (1 - u 2)) ?_ fun x j => ?_
    · rw [Code.size_num]
      exact hm.trans (Nat.le_mul_of_pos_left _ hN)
    · simp only [G, Equiv.symm_apply_apply]
      rfl
  have h2 := (Fast.le_mod (q := q) (N := N) hm).wire_in (c := (Code.num q m).prod (Code.num q m))
    (g := Prod.swap) (Equiv.sumComm _ _).toEmbedding fun z i => by rcases i with i | i <;> rfl
  refine ((h2.bind h1).snd.mono_exp (by omega)).congr fun p => ?_
  refine (Code.num q m).inj (funext fun j => (num_enc_sub p.1 p.2 j).trans ?_)
  simp only [G, Equiv.symm_apply_apply, Fin.val_castSucc, Prod.fst_swap, Prod.snd_swap]
  congr 1
  split_ifs with h <;> simp [h]

omit hq in
/-- A number and a constant. -/
theorem Fast.with_const (hm : m ≤ L ^ k) (y : Fin (q ^ m)) :
    Fast L N (k + 4) (Code.num q m) ((Code.num q m).prod (Code.num q m)) fun x => (x, y) := by
  have h0 : (Code.num q m).size ≤ N * L ^ k := by
    rw [Code.size_num]; exact hm.trans (Nat.le_mul_of_pos_left _ (Records.pos (L := L)))
  exact ((Fast.read h0 id fun _ _ => rfl).pair (Fast.const h0 y)).mono_exp (by omega)

/-- Addition of a constant modulo `q ^ m`. For the constant one this is the increment. -/
theorem Fast.add_const_num (hm : m ≤ L ^ k) (y : Fin (q ^ m)) :
    Fast L N (k + 9) (Code.num q m) (Code.num q m) fun x => x + y :=
  ((Fast.add_num hm).comp (Fast.with_const hm y)).mono_exp (by omega)

/-- Comparison with a constant. -/
theorem Fast.le_const_num (hm : m ≤ L ^ k) (y : Fin (q ^ m)) :
    Fast L N (k + 6) (Code.num q m) Code.bool fun x => decide (x ≤ y) :=
  ((Fast.le_num hm).comp (Fast.with_const hm y)).mono_exp (by omega)

/-! ### Orders -/

/-- A Boolean function of two tests. -/
theorem Fast.bool₂ (op : Bool → Bool → Bool) {p₁ p₂ : α → Bool} (h₁ : Fast L N k a Code.bool p₁)
    (h₂ : Fast L N k a Code.bool p₂) : Fast L N (k + 2) a Code.bool fun x => op (p₁ x) (p₂ x) :=
  ((Fast.small (a := (Code.bool (q := q)).prod Code.bool) (b := Code.bool) (fun p => op p.1 p.2)
    (by simp)).comp (h₁.pair h₂)).mono_exp (by omega)

theorem Fast.not {p : α → Bool} (h : Fast L N k a Code.bool p) : Fast L N (k + 2) a Code.bool fun x => !p x :=
  Fast.bool₂ (fun x _ => !x) h h

omit [Records L N] hq in
/-- A function of the keys of two records. -/
theorem Fast.on_pair {key : α → κ} {op : κ × κ → β} (hkey : Fast L N k a κc key)
    (h : Fast L N k (κc.prod κc) b op) : Fast L N (k + 3) (a.prod a) b fun p => op (key p.1, key p.2) := by
  have h1 : Fast L N k (a.prod a) κc fun p => key p.1 :=
    hkey.wire_in (c := a.prod a) Function.Embedding.inl fun _ _ => rfl
  have h2 : Fast L N k (a.prod a) κc fun p => key p.2 :=
    hkey.wire_in (c := a.prod a) Function.Embedding.inr fun _ _ => rfl
  exact (h.comp (h1.pair h2)).mono_exp (by omega)

omit [LogScale q L] [Records L N] hq in
theorem Fast.swap {op : κ × κ → β} (h : Fast L N k (κc.prod κc) b op) :
    Fast L N k (κc.prod κc) b fun p => op (p.2, p.1) :=
  h.wire_in (c := κc.prod κc) (g := Prod.swap) (Equiv.sumComm _ _).toEmbedding
    fun z i => by rcases i with i | i <;> rfl

theorem Fast.lt_of_le [LinearOrder κ] (h : Fast L N k (κc.prod κc) Code.bool fun p => decide (p.1 ≤ p.2)) :
    Fast L N (k + 2) (κc.prod κc) Code.bool fun p => decide (p.1 < p.2) :=
  (Fast.swap h).not.congr fun p => by rw [← decide_not]; exact decide_eq_decide.mpr not_le.symm

omit [Records L N] in
/-- The order of the keys of two records. -/
theorem Fast.le_key [LinearOrder κ] {key : α → κ} (hkey : Fast L N k a κc key)
    (h : Fast L N k (κc.prod κc) Code.bool fun p => decide (p.1 ≤ p.2)) :
    Fast L N (k + 3) (a.prod a) Code.bool fun p => decide (key p.1 ≤ key p.2) :=
  Fast.on_pair hkey h

/-- The lexicographic order of two keys. -/
theorem Fast.le_pair_key [LinearOrder κ] [LinearOrder κ'] {key : α → κ} {key' : β → κ'}
    (h : Fast L N k (a.prod a) Code.bool fun p => decide (key p.1 ≤ key p.2))
    (h' : Fast L N k (b.prod b) Code.bool fun p => decide (key' p.1 ≤ key' p.2)) :
    Fast L N (k + 4) ((a.prod b).prod (a.prod b)) Code.bool fun p =>
      decide (toLex (key p.1.1, key' p.1.2) ≤ toLex (key p.2.1, key' p.2.2)) := by
  let c := (a.prod b).prod (a.prod b)
  have h1 : Fast L N k c Code.bool fun p => decide (key p.1.1 ≤ key p.2.1) :=
    h.wire_in (c := c) (g := fun p => (p.1.1, p.2.1)) (Function.Embedding.inl.sumMap Function.Embedding.inl)
      fun z i => by rcases i with i | i <;> rfl
  have h2 : Fast L N k c Code.bool fun p => decide (key p.2.1 ≤ key p.1.1) :=
    (Fast.swap h).wire_in (c := c) (g := fun p => (p.1.1, p.2.1))
      (Function.Embedding.inl.sumMap Function.Embedding.inl) fun z i => by rcases i with i | i <;> rfl
  have h3 : Fast L N k c Code.bool fun p => decide (key' p.1.2 ≤ key' p.2.2) :=
    h'.wire_in (c := c) (g := fun p => (p.1.2, p.2.2)) (Function.Embedding.inr.sumMap Function.Embedding.inr)
      fun z i => by rcases i with i | i <;> rfl
  have h4 : Fast L N 1 (Code.bool.prod (Code.bool.prod Code.bool)) (Code.bool (q := q))
      fun p => p.1 && (!p.2.1 || p.2.2) := Fast.small _ (by simp)
  refine ((h4.comp (h1.pair (h2.pair h3))).mono_exp (by omega)).congr fun p => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Prod.Lex.toLex_le_toLex, not_le]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact ⟨h.le, .inl h⟩
    · exact ⟨h.le, .inr h'⟩
  · rintro ⟨h, h' | h'⟩
    · exact .inl h'
    · rcases h.lt_or_eq with h | h
      · exact .inl h
      · exact .inr ⟨h, h'⟩

/-- The lexicographic order of pairs. -/
theorem Fast.le_pair [LinearOrder κ] [LinearOrder κ']
    (h : Fast L N k (κc.prod κc) Code.bool fun p => decide (p.1 ≤ p.2))
    (h' : Fast L N k (κc'.prod κc') Code.bool fun p => decide (p.1 ≤ p.2)) :
    Fast L N (k + 4) ((κc.prod κc').prod (κc.prod κc')) Code.bool
      fun p => decide (toLex p.1 ≤ toLex p.2) :=
  Fast.le_pair_key (key := id) (key' := id) h h'

omit [NeZero q] [LogScale q L] in
theorem clog_le_pow {n : ℕ} (hn : n ≤ 2 ^ L ^ k) : Nat.clog q n ≤ L ^ k :=
  Nat.clog_le_of_le_pow (hn.trans (Nat.pow_le_pow_left hq.out _))

/-- Comparison of numbers below `n`. -/
theorem Fast.le_fin (hn : n ≤ 2 ^ L ^ k) :
    Fast L N (k + 5) ((Code.fin n).prod (Code.fin n)) (Code.bool (q := q)) fun p => decide (p.1 ≤ p.2) :=
  ((Fast.le_num (clog_le_pow hn)).wire_in (c := (Code.fin n).prod (Code.fin n))
    (g := fun p => (Fin.castLE (Nat.le_pow_clog hq.out n) p.1, Fin.castLE (Nat.le_pow_clog hq.out n) p.2))
    (Function.Embedding.refl _) fun z i => by rcases i with i | i <;> rfl).congr fun p => rfl

omit hq in
/-- The number with given letters in base `q`. The first letter is the most significant one. -/
def lexNum (q m : ℕ) [NeZero q] : Word (Fin m) q ≃ Fin (q ^ m) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

omit hq in
theorem lexNum_val (w : Word (Fin m) q) : (lexNum q m w : ℕ) = ∑ i, (w i : ℕ) * q ^ (m - 1 - (i : ℕ)) := by
  rw [lexNum, Equiv.trans_apply, finFunctionFinEquiv_apply, ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.revPerm_apply, Fin.val_rev]
  congr 2
  · simp [Equiv.arrowCongr]
  · omega

omit hq in
theorem lexNum_lt_iff {m : ℕ} (x y : Word (Fin m) q) : lexNum q m x < lexNum q m y ↔ toLex x < toLex y := by
  induction m with
  | zero =>
    refine iff_of_false (fun h => ?_) fun ⟨i, _⟩ => i.elim0
    have h1 := (lexNum q 0 x).2
    have h2 := (lexNum q 0 y).2
    have h3 := Fin.lt_def.mp h
    have h4 := pow_zero q
    omega
  | succ m ih =>
    have e (w : Word (Fin (m + 1)) q) :
        (lexNum q (m + 1) w : ℕ) = w 0 * q ^ m + lexNum q m (Fin.tail w) := by
      rw [lexNum_val, lexNum_val, Fin.sum_univ_succ]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, show m + 1 - 1 - (i + 1) = m - 1 - (i : ℕ) by omega]
      rfl
    have h1 : toLex x < toLex y ↔ x 0 < y 0 ∨ x 0 = y 0 ∧ toLex (Fin.tail x) < toLex (Fin.tail y) := by
      have := Fin.pi_lex_lt_cons_cons (α := fun _ => Fin q) (x₀ := x 0) (y₀ := y 0) (x := Fin.tail x)
        (y := Fin.tail y) (s := fun {_} => (· < ·))
      rwa [Fin.cons_self_tail, Fin.cons_self_tail] at this
    rw [h1, ← ih, Fin.lt_def, Fin.lt_def, Fin.lt_def, e, e, Fin.ext_iff]
    have h2 := (lexNum q m (Fin.tail x)).2
    have h3 := (lexNum q m (Fin.tail y)).2
    clear ih e h1
    generalize (lexNum q m (Fin.tail x) : ℕ) = r at *
    generalize (lexNum q m (Fin.tail y) : ℕ) = t at *
    generalize (x 0 : ℕ) = u
    generalize (y 0 : ℕ) = v
    generalize q ^ m = Q at *
    rcases lt_trichotomy u v with h | rfl | h
    · have h4 : (u + 1) * Q ≤ v * Q := Nat.mul_le_mul_right Q h
      rw [add_mul] at h4
      exact iff_of_true (by omega) (.inl h)
    · simp
    · have h4 : (v + 1) * Q ≤ u * Q := Nat.mul_le_mul_right Q h
      rw [add_mul] at h4
      exact iff_of_false (by omega) (by omega)

omit hq in
theorem lexNum_le_iff {m : ℕ} (x y : Word (Fin m) q) : lexNum q m x ≤ lexNum q m y ↔ toLex x ≤ toLex y := by
  rw [← not_lt, ← not_lt, lexNum_lt_iff]
  exact Iff.rfl

omit [LogScale q L] [Records L N] hq in
/-- A function of the numbers with given letters. -/
theorem Fast.of_lexNum {op : Fin (q ^ m) × Fin (q ^ m) → β}
    (h : Fast L N k ((Code.num q m).prod (Code.num q m)) b op) :
    Fast L N k ((Code.word q (Fin m)).prod (Code.word q (Fin m))) b fun p =>
        op (lexNum q m p.1, lexNum q m p.2) :=
  h.wire_in (c := (Code.word q (Fin m)).prod (Code.word q (Fin m)))
    (Fin.revPerm.toEmbedding.sumMap Fin.revPerm.toEmbedding) fun z i => by
      rcases i with i | i <;> simp [lexNum]

/-- The lexicographic order of words, with the most significant letter first. -/
theorem Fast.le_word (hm : m ≤ L ^ k) :
    Fast L N (k + 5) ((Code.word q (Fin m)).prod (Code.word q (Fin m))) Code.bool
      fun p => decide (toLex p.1 ≤ toLex p.2) :=
  (Fast.of_lexNum (Fast.le_num hm)).congr fun _ => decide_eq_decide.mpr (lexNum_le_iff _ _).symm

theorem Fast.lt_num (hm : m ≤ L ^ k) :
    Fast L N (k + 7) ((Code.num q m).prod (Code.num q m)) Code.bool fun p => decide (p.1 < p.2) :=
  Fast.lt_of_le (Fast.le_num hm)

theorem Fast.lt_word [DecidablePred fun p : Word (Fin m) q × Word (Fin m) q => toLex p.1 < toLex p.2]
    (hm : m ≤ L ^ k) : Fast L N (k + 7) ((Code.word q (Fin m)).prod (Code.word q (Fin m))) Code.bool
      fun p => decide (toLex p.1 < toLex p.2) :=
  (Fast.of_lexNum (Fast.lt_num hm)).congr fun _ => decide_eq_decide.mpr (lexNum_lt_iff _ _).symm

/-- The second number is the successor of the first number. -/
theorem Fast.succ_num (hm : m ≤ L ^ k) :
    Fast L N (k + 13) ((Code.num q m).prod (Code.num q m)) Code.bool fun p =>
        decide ((p.2 : ℕ) = p.1 + 1) := by
  let c := (Code.num q m).prod (Code.num q m)
  have hN : 1 ≤ N := Records.pos (L := L)
  have h0 : (Code.num q m).size ≤ N * L ^ k := by
    rw [Code.size_num]; exact hm.trans (Nat.le_mul_of_pos_left _ hN)
  have h1 : Fast L N (k + 2) c (Code.num q m) Prod.fst := Fast.read h0 Sum.inl fun _ _ => rfl
  have h2 : Fast L N (k + 2) c (Code.num q m) Prod.snd := Fast.read h0 Sum.inr fun _ _ => rfl
  have h3 : Fast L N (k + 9) c (Code.num q m) fun p => p.1 + 1 :=
    ((Fast.add_num hm).comp (h1.pair (Fast.const h0 1))).mono_exp (by omega)
  have h4 : Fast L N (k + 11) c Code.bool fun p => decide (p.1 + 1 = p.2) :=
    ((Fast.eq_test (a := Code.num q m) (by rwa [Code.size_num])).comp (h3.pair h2)).mono_exp (by omega)
  have h5 : Fast L N (k + 11) c Code.bool fun p => decide (p.1 < p.2) := (Fast.lt_num hm).mono_exp (by omega)
  refine (Fast.bool₂ (· && ·) h4 h5).congr fun p => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  have h6 := p.2.2
  have h7 (h : p.1 < p.2) : ((p.1 + 1 : Fin (q ^ m)) : ℕ) = p.1 + 1 := by
    have h8 := Fin.lt_def.mp h
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h
    have h8 : p.1 < p.2 := by rw [Fin.lt_def]; omega
    exact ⟨Fin.ext (by rw [h7 h8, h]), h8⟩
  · rintro ⟨h, h8⟩
    rw [← h, h7 h8]

/-- The second word is the successor of the first word, as numbers. -/
theorem Fast.succ_word (hm : m ≤ L ^ k) :
    Fast L N (k + 13) ((Code.word q (Fin m)).prod (Code.word q (Fin m))) Code.bool
      fun p => decide ((lexNum q m p.2 : ℕ) = lexNum q m p.1 + 1) :=
  Fast.of_lexNum (Fast.succ_num hm)

end Numbers

end GibbsDepth
