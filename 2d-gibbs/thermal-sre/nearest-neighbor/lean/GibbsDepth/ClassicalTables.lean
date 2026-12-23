import GibbsDepth.ClassicalScans

/-!
# Tables in classical circuits

Operations on tables of records in polylogarithmic depth (`Fast`), for many requests at the same time.

**Specifications.** `entries key x k` is the list of the entries of the table `x` with the key `k`, in the
given order. `matchList rk key r x` is the list of all pairs of a request and an entry with the requested
key.

**Results.** The number `N` is a bound for the number of table entries plus the number of requests.
* `Fast.count`, `Fast.nth`, `Fast.lookup`: the number of entries with a given key, the `t`-th entry, and
  the first entry. No order of the keys is needed. To get the `t`-th entry in another order, sort the table
  first (`Fast.sort`), because `entries` keeps the order of the table.
* `Fast.rom`: a constant table. Random access to a computed table is `Fast.access`.
* `Fast.compact`: the entries that are not blank are moved to the front.
* `Fast.card_filter`, `Fast.find`: the number of the entries with a property, and the first one.
* `Fast.add_nat`, `Fast.sub_nat`, `Fast.lt_nat`, `Fast.le_nat`, `Fast.clamp`: natural numbers with bounds.
-/

noncomputable section
open Matrix Finset

namespace GibbsDepth
open WordPhase (synthDepth synthDepth_mono one_ne_zero_letter)
open Scan

/-! ### Specifications in terms of lists -/

section Spec
variable {α κ ρ : Type*} {n n' : ℕ} [DecidableEq κ]

/-- The entries of a table with the key `k`, in the given order. -/
def entries (key : α → κ) (x : Fin n → α) (k : κ) : List α := (List.ofFn x).filter fun y => key y = k

theorem entries_length_lt (key : α → κ) (x : Fin n → α) (k : κ) : (entries key x k).length < n + 1 :=
  Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by simp))

/-- All pairs of a request and an entry with the requested key: first the pairs of the first request, then the
pairs of the second request, and so on. Requests and entries with the key `none` do not count. -/
def matchList (rk : ρ → Option κ) (key : α → Option κ) (r : Fin n' → ρ) (x : Fin n → α) : List (ρ × α) :=
  (List.ofFn r).flatMap fun s => if (rk s).isSome then (entries key x (rk s)).map (Prod.mk s) else []

end Spec

section Bounded
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α β γ δ : Type*} {a : Code q α} {b : Code q β} {c : Code q γ}
  {d : Code q δ} {L N k m n l : ℕ} [LogScale q L] [Records L N]

/-- The number `y` if it is smaller than `n`, and zero otherwise. -/
def clampFin (hn : 0 < n) (y : ℕ) : Fin n := if h : y < n then ⟨y, h⟩ else ⟨0, hn⟩

theorem clampFin_of_lt (hn : 0 < n) {y : ℕ} (h : y < n) : clampFin hn y = ⟨y, h⟩ := dif_pos h

theorem clampFin_val (hn : 0 < n) (y : ℕ) : (clampFin hn y : ℕ) = if y < n then y else 0 := by
  rw [clampFin]; split_ifs <;> rfl

/-- Comparison of numbers with different bounds. -/
theorem Fast.lt_nat (hm : m ≤ 2 ^ L ^ k) (hn : n ≤ 2 ^ L ^ k) :
    Fast L N (k + 10) ((Code.fin m).prod (Code.fin n)) (Code.bool (q := q))
      fun p => decide ((p.1 : ℕ) < p.2) := by
  have hL := LogScale.le q L
  let M := max m n
  have hM : M ≤ 2 ^ L ^ k := max_le hm hn
  have h1 : Fast L N (k + 5) ((Code.fin m).prod (Code.fin n)) (Code.fin M : Code q (Fin M))
      fun p => Fin.castLE (le_max_left m n) p.1 :=
    (Fast.fin_cast (k' := k + 2) (k := k) (Fast.read (b := (Code.fin m : Code q (Fin m))) (by
      rw [Code.size_fin]
      exact (clog_le_pow hm).trans (Nat.le_mul_of_pos_left _ (Records.pos (L := L)))) Sum.inl
        fun _ _ => rfl) hM fun _ => rfl).mono_exp (by omega)
  have h2 : Fast L N (k + 5) ((Code.fin m).prod (Code.fin n)) (Code.fin M : Code q (Fin M))
      fun p => Fin.castLE (le_max_right m n) p.2 :=
    (Fast.fin_cast (k' := k + 2) (k := k) (Fast.read (b := (Code.fin n : Code q (Fin n))) (by
      rw [Code.size_fin]
      exact (clog_le_pow hn).trans (Nat.le_mul_of_pos_left _ (Records.pos (L := L)))) Sum.inr
        fun _ _ => rfl) hM fun _ => rfl).mono_exp (by omega)
  exact ((Fast.lt_of_le (Fast.le_fin hM)).comp (h1.pair h2)).mono_exp (by omega)

omit [NeZero q] hq in
theorem digit_mod (z : ℕ) {j : ℕ} (hj : j < m) : z % q ^ m / q ^ j % q = z / q ^ j % q := by
  have h1 : q ^ m = q ^ j * q ^ (m - j) := by rw [← pow_add]; congr 1; omega
  rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self q (by omega))]

omit hq in
/-- The last letters of a number. -/
theorem Fast.num_mod (hn : n ≤ L ^ k) : Fast L N (k + 3) (Code.num q m) (Code.num q n)
    fun y => ⟨y % q ^ n, Nat.mod_lt _ (Nat.pow_pos (NeZero.pos q))⟩ := by
  have hN : 1 ≤ N := Records.pos (L := L)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · refine (Fast.const ?_ 0).congr fun y => Fin.ext ?_
    · rw [Code.size_num]; exact hn.trans (Nat.le_mul_of_pos_left _ hN)
    · have h1 := y.2
      have h2 := pow_zero q
      have h3 : (y : ℕ) = 0 := by omega
      change (y : ℕ) % q ^ n = 0
      rw [h3, Nat.zero_mod]
  · refine Fast.digitwise (c := 1) (by norm_num)
      (fun j _ => if hj : (j : ℕ) < m then ⟨j, hj⟩ else ⟨0, hm0⟩) (fun j u =>
          if (j : ℕ) < m then u 0 else 0) ?_
      fun y j => ?_
    · rw [Code.size_num]; exact hn.trans (Nat.le_mul_of_pos_left _ hN)
    · apply Fin.ext
      rw [Code.num_enc, digit_mod _ j.2]
      dsimp only
      by_cases hj : (j : ℕ) < m
      · rw [if_pos hj, dif_pos hj]; rfl
      · rw [if_neg hj, Nat.div_eq_of_lt (y.2.trans_le (Nat.pow_le_pow_right (NeZero.pos q) (by omega)))]
        simp

omit [LogScale q L] [Records L N] in
/-- Numbers with bounds as numbers in base `q`. -/
theorem Fast.to_num {f : α → Fin n} (h : Fast L N k a (Code.fin n : Code q (Fin n)) f) :
    Fast L N k a (Code.num q (Nat.clog q n)) fun x => Fin.castLE (Nat.le_pow_clog hq.out n) (f x) :=
  h.wire_out (Function.Embedding.refl _) fun _ _ => rfl

omit [LogScale q L] [Records L N] in
theorem Fast.of_num {f : α → Fin n} {g : α → Fin (q ^ Nat.clog q n)}
    (h : Fast L N k a (Code.num q (Nat.clog q n)) g)
    (hf : ∀ x, (f x : ℕ) = g x) : Fast L N k a (Code.fin n : Code q (Fin n)) f :=
  h.wire_out (Function.Embedding.refl _) fun x s => by
    change (Code.num q (Nat.clog q n)).enc (Fin.castLE _ (f x)) s = _
    congr 1
    exact Fin.ext (hf x)

/-- The two parts of a pair of numbers, with larger bounds. -/
theorem Fast.fst_nat (hm : m ≤ 2 ^ L ^ k) (hl : l ≤ 2 ^ L ^ k) (h : m ≤ l) :
    Fast L N (k + 5) ((Code.fin m).prod b) (Code.fin l : Code q (Fin l)) fun p => Fin.castLE h p.1 :=
  (Fast.fin_cast (k' := k + 2) (k := k) (Fast.read (b := (Code.fin m : Code q (Fin m))) (by
    rw [Code.size_fin]
    exact (clog_le_pow hm).trans (Nat.le_mul_of_pos_left _ (Records.pos (L := L)))) Sum.inl
      fun _ _ => rfl) hl fun _ => rfl).mono_exp (by omega)

theorem Fast.snd_nat (hm : m ≤ 2 ^ L ^ k) (hl : l ≤ 2 ^ L ^ k) (h : m ≤ l) :
    Fast L N (k + 5) (b.prod (Code.fin m)) (Code.fin l : Code q (Fin l)) fun p => Fin.castLE h p.2 :=
  (Fast.fin_cast (k' := k + 2) (k := k) (Fast.read (b := (Code.fin m : Code q (Fin m))) (by
    rw [Code.size_fin]
    exact (clog_le_pow hm).trans (Nat.le_mul_of_pos_left _ (Records.pos (L := L)))) Sum.inr
      fun _ _ => rfl) hl fun _ => rfl).mono_exp (by omega)

/-- Addition of numbers with bounds. -/
theorem Fast.add_nat (h : m + n ≤ 2 ^ L ^ k) :
    Fast L N (k + 12) ((Code.fin m).prod (Code.fin n)) (Code.fin (m + n) : Code q (Fin (m + n)))
      fun p => ⟨p.1 + p.2, by have := p.1.2; have := p.2.2; omega⟩ := by
  have h1 := (Fast.fst_nat (q := q) (N := N) (b := (Code.fin n : Code q (Fin n))) (by omega) h
    (Nat.le_add_right m n)).to_num
  have h2 := (Fast.snd_nat (q := q) (N := N) (b := (Code.fin m : Code q (Fin m))) (by omega) h
    (Nat.le_add_left n m)).to_num
  refine Fast.of_num (((Fast.add_num (clog_le_pow h)).comp (h1.pair h2)).mono_exp (by omega)) fun p => ?_
  rw [Fin.val_add]
  have h3 := p.1.2
  have h4 := p.2.2
  have h5 := Nat.le_pow_clog (b := q) hq.out (m + n)
  simp only [Fin.val_castLE]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- Comparison of numbers with different bounds. -/
theorem Fast.le_nat (hm : m ≤ 2 ^ L ^ k) (hn : n ≤ 2 ^ L ^ k) :
    Fast L N (k + 12) ((Code.fin m).prod (Code.fin n)) (Code.bool (q := q))
      fun p => decide ((p.1 : ℕ) ≤ p.2) := by
  have h1 := ((Fast.lt_nat (q := q) (N := N) hn hm).wire_in (c := (Code.fin m).prod (Code.fin n))
      (g := Prod.swap)
    (Equiv.sumComm _ _).toEmbedding fun z i => by rcases i with i | i <;> rfl).not
  exact h1.congr fun p => by rw [← decide_not]; exact decide_eq_decide.mpr not_lt.symm

/-- Truncated subtraction. -/
theorem Fast.sub_nat (hm : m ≤ 2 ^ L ^ k) (hn : n ≤ 2 ^ L ^ k) :
    Fast L N (k + 20) ((Code.fin m).prod (Code.fin n)) (Code.fin m : Code q (Fin m))
      fun p => ⟨p.1 - p.2, (Nat.sub_le _ _).trans_lt p.1.2⟩ := by
  have hL := LogScale.le q L
  have hN : 1 ≤ N := Records.pos (L := L)
  have hM : max m n ≤ 2 ^ L ^ k := max_le hm hn
  let w := Nat.clog q (max m n)
  have hw : w ≤ L ^ k := clog_le_pow hM
  have hw' : max m n ≤ q ^ w := Nat.le_pow_clog hq.out _
  have h1 := (Fast.fst_nat (q := q) (N := N) (b := (Code.fin n : Code q (Fin n))) hm hM
      (le_max_left m n)).to_num
  have h2 := (Fast.snd_nat (q := q) (N := N) (b := (Code.fin m : Code q (Fin m))) hn hM
      (le_max_right m n)).to_num
  have h3 := (Fast.sub_num hw).comp (h1.pair h2)
  have hs : (Code.num q w).size ≤ N * L ^ k := by
    rw [Code.size_num]; exact hw.trans (Nat.le_mul_of_pos_left _ hN)
  have h4 : Fast L N (k + 14) ((Code.fin m).prod (Code.fin n)) (Code.bool (q := q))
      fun p => decide ((p.2 : ℕ) ≤ p.1) :=
    ((Fast.le_nat (q := q) (N := N) hn hm).wire_in (c := (Code.fin m).prod (Code.fin n)) (g := Prod.swap)
      (Equiv.sumComm _ _).toEmbedding fun z i => by rcases i with i | i <;> rfl).mono_exp (by omega)
  have h5 := Fast.ite (k := k + 14) (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    (by omega)))) h4 (h3.mono_exp (by omega)) ((Fast.const hs 0).mono_exp (by omega))
  refine Fast.of_num ((Fast.num_cast (k := k) h5 (clog_le_pow hm)
    (g := fun p => Fin.castLE (Nat.le_pow_clog hq.out m) ⟨(p.1 : ℕ) - p.2, (Nat.sub_le _ _).trans_lt p.1.2⟩)
    fun p => ?_).mono_exp (by omega)) fun p => rfl
  simp only [Fin.val_castLE, decide_eq_true_eq]
  split_ifs with h
  · rw [Fin.sub_val_of_le (by rw [Fin.le_def]; exact h)]; rfl
  · simp only [Fin.val_zero]; omega

theorem Fast.clamp (hn : 0 < n) (hm : m ≤ 2 ^ L ^ k) (hn' : n ≤ 2 ^ L ^ k) :
    Fast L N (k + 20) (Code.fin m) (Code.fin n : Code q (Fin n)) fun y => clampFin hn y := by
  have hL := LogScale.le q L
  have hN : 1 ≤ N := Records.pos (L := L)
  have hw : Nat.clog q n ≤ L ^ k := clog_le_pow hn'
  have hs : (Code.num q (Nat.clog q n)).size ≤ N * L ^ k := by
    rw [Code.size_num]; exact hw.trans (Nat.le_mul_of_pos_left _ hN)
  have h1 : Fast L N (k + 2) (Code.fin m) (Code.fin m : Code q (Fin m)) fun y => y := by
    refine Fast.read ?_ id fun _ _ => rfl
    rw [Code.size_fin]; exact (clog_le_pow hm).trans (Nat.le_mul_of_pos_left _ hN)
  have h2 : Fast L N (k + 14) (Code.fin m) (Code.bool (q := q)) fun y : Fin m => decide ((y : ℕ) ≤ n - 1) :=
    ((Fast.le_nat (q := q) (N := N) hm hn').comp (h1.pair (Fast.const (b := (Code.fin n : Code q (Fin n)))
      hs (⟨n - 1, by omega⟩ : Fin n)))).mono_exp (by omega)
  have h3 := (Fast.num_mod (q := q) (N := N) (m := Nat.clog q m) hw).comp h1.to_num
  have h4 := Fast.ite (k := k + 14) (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    (by omega)))) h2 (h3.mono_exp (by omega)) ((Fast.const hs 0).mono_exp (by omega))
  refine Fast.of_num (h4.mono_exp (by omega)) fun y => ?_
  rw [clampFin_val]
  simp only [decide_eq_true_eq]
  have h5 := Nat.le_pow_clog (b := q) hq.out n
  by_cases h : (y : ℕ) < n
  · rw [if_pos h, if_pos (by omega)]
    simp only [Fin.val_castLE]
    rw [Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h, if_neg (by omega)]; rfl

end Bounded

/-! ### Lists of entries with a given key -/

section Lists
variable {α κ : Type*} {n : ℕ}

theorem entries_eq_map [DecidableEq κ] (key : α → κ) (x : Fin n → α) (k : κ) :
    entries key x k = ((List.finRange n).filter fun i => key (x i) = k).map x := by
  rw [entries, List.ofFn_eq_map, List.filter_map]
  rfl

variable [LinearOrder κ]

/-- The stable sort does not change the lists of entries with a given key. -/
theorem entries_sort [DecidableEq κ] (key : α → κ) (x : Fin n → α) (k : κ) :
    entries key (x ∘ Tuple.sort fun i => key (x i)) k = entries key x k := by
  set σ := Tuple.sort fun i => key (x i) with hσ
  have h1 := (Tuple.eq_sort_iff.mp hσ).2
  rw [entries_eq_map, entries_eq_map, ← List.map_map]
  congr 1
  refine List.SortedLT.eq_of_mem_iff (List.Pairwise.sortedLT ?_) (List.Pairwise.sortedLT ?_) fun i => ?_
  · rw [List.pairwise_map]
    refine ((List.sortedLT_finRange n).pairwise.filter _).imp_of_mem fun {i j} hi hj hij => ?_
    have h2 := of_decide_eq_true (List.mem_filter.mp hi).2
    have h3 := of_decide_eq_true (List.mem_filter.mp hj).2
    exact h1 i j hij (h2.trans h3.symm)
  · exact (List.sortedLT_finRange n).pairwise.filter _
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Function.comp]
    exact ⟨fun ⟨j, h2, h3⟩ => h3 ▸ h2, fun h => ⟨σ.symm i, by rwa [Equiv.apply_symm_apply],
      Equiv.apply_symm_apply _ _⟩⟩

/-- In a sorted array the entries with a given key are consecutive. -/
theorem entries_sorted [DecidableEq κ] (key : α → κ) (s : Fin n → α) (hs : Monotone fun i => key (s i))
    (k : κ) :
    entries key s k = ((List.ofFn s).take #{i | key (s i) ≤ k}).drop #{i | key (s i) < k} := by
  rw [entries_eq_map, List.ofFn_eq_map, ← List.map_take, ← List.map_drop]
  congr 1
  refine List.SortedLT.eq_of_mem_iff ((List.sortedLT_finRange n).pairwise.filter _).sortedLT
    (((List.sortedLT_finRange n).pairwise.take).drop).sortedLT fun i => ?_
  have h1 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := k) hs
  have h2 := Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := i) (a := k) hs
  have h3 : i ∈ ((List.finRange n).take #{i | key (s i) ≤ k}).drop #{i | key (s i) < k} ↔
      #{i | key (s i) < k} ≤ (i : ℕ) ∧ (i : ℕ) < #{i | key (s i) ≤ k} := by
    rw [List.mem_iff_getElem?]
    constructor
    · rintro ⟨t, ht⟩
      rw [List.getElem?_drop, List.getElem?_take] at ht
      split_ifs at ht with h4
      obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.mp ht
      rw [List.getElem_finRange] at h6
      have h7 := congrArg Fin.val h6
      simp only [Fin.val_cast] at h7
      omega
    · rintro ⟨h4, h5⟩
      refine ⟨i - #{i | key (s i) < k}, ?_⟩
      rw [List.getElem?_drop, List.getElem?_take, if_pos (by omega), List.getElem?_eq_some_iff]
      refine ⟨by rw [List.length_finRange]; omega, ?_⟩
      rw [List.getElem_finRange]
      exact Fin.ext (by simp only [Fin.val_cast]; omega)
  rw [h3, List.mem_filter, decide_eq_true_eq, h1, ← not_lt, h2]
  simp only [List.mem_finRange, true_and]
  constructor
  · rintro h; exact ⟨by rw [h]; exact lt_irrefl _, le_of_eq h⟩
  · rintro ⟨h4, h5⟩; exact le_antisymm h5 (not_lt.mp h4)

theorem card_perm {p : α → Prop} [DecidablePred p] (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    #{i | p ((x ∘ σ) i)} = #{i | p (x i)} := by
  refine card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ j _ h => σ.injective h) fun i hi => ?_
  · simpa using hi
  · exact ⟨σ.symm i, by simpa using hi, by simp⟩

/-- The `t`-th entry with a given key is found in the sorted array. -/
theorem entries_getElem? [DecidableEq κ] (key : α → κ) (x : Fin n → α) (k : κ) (t : ℕ) :
    (entries key x k)[t]? = if #{i | key (x i) < k} + t < #{i | key (x i) ≤ k} then
      (List.ofFn (x ∘ Tuple.sort fun i => key (x i)))[#{i | key (x i) < k} + t]? else none := by
  rw [← entries_sort, entries_sorted key (x ∘ Tuple.sort fun i => key (x i))
    (Tuple.monotone_sort fun i => key (x i)), List.getElem?_drop,
    List.getElem?_take, card_perm (p := fun y => key y < k), card_perm (p := fun y => key y ≤ k)]

theorem entries_length [DecidableEq κ] (key : α → κ) (x : Fin n → α) (k : κ) :
    (entries key x k).length = #{i | key (x i) ≤ k} - #{i | key (x i) < k} := by
  have h1 : #{i | key (x i) ≤ k} ≤ n := (card_le_univ _).trans (by rw [Fintype.card_fin])
  rw [← entries_sort, entries_sorted key (x ∘ Tuple.sort fun i => key (x i))
    (Tuple.monotone_sort fun i => key (x i)), List.length_drop,
    List.length_take, card_perm (p := fun y => key y < k), card_perm (p := fun y => key y ≤ k),
        List.length_ofFn,
    min_eq_left h1]

end Lists

/-! ### Tables -/

section Tables
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α β κ : Type*} {a : Code q α} {b : Code q β} {κc : Code q κ}
  {L N k n m : ℕ} [LogScale q L] [Records L N] {J : Type} [Fintype J] [DecidableEq J] {key : α → κ}

omit hq in
/-- The word of an element as a number. -/
def Code.toNum (c : Code q κ) (x : κ) : Fin (q ^ c.size) :=
  finFunctionFinEquiv fun i => c.enc x ((Fintype.equivFin c.Idx).symm i)

omit [NeZero q] hq in
theorem Code.toNum_injective (c : Code q κ) : Function.Injective c.toNum := fun x y h =>
  c.inj (funext fun s => by
    obtain ⟨i, rfl⟩ := (Fintype.equivFin c.Idx).symm.surjective s
    exact congrFun (finFunctionFinEquiv.injective h) i)

omit hq in
/-- A linear order of a type with a code: the order of the words. -/
@[reducible] def Code.order (c : Code q κ) : LinearOrder κ := LinearOrder.lift' c.toNum c.toNum_injective

omit [NeZero q] hq in
theorem Code.order_le (c : Code q κ) (x y : κ) : (letI := c.order; x ≤ y) ↔ c.toNum x ≤ c.toNum y := Iff.rfl

theorem Fast.le_code (hc : κc.size ≤ L ^ k) : letI := κc.order
    Fast L N (k + 5) (κc.prod κc) Code.bool fun p => decide (p.1 ≤ p.2) := by
  letI := κc.order
  let e : Fin κc.size ↪ κc.Idx := (Fintype.equivFin κc.Idx).symm.toEmbedding
  refine ((Fast.le_num (q := q) (N := N) hc).wire_in (c := κc.prod κc)
    (g := fun p => (κc.toNum p.1, κc.toNum p.2)) (e.sumMap e) fun z i => ?_).congr fun p =>
      decide_eq_decide.mpr Iff.rfl
  rcases i with i | i
  · exact congrFun (Equiv.symm_apply_apply finFunctionFinEquiv _) i
  · exact congrFun (Equiv.symm_apply_apply finFunctionFinEquiv _) i

/-- The number of entries with a given key, for many requests at the same time. -/
theorem Fast.count [DecidableEq κ] (hκ : κc.size ≤ L ^ k) (hkey : Fast L 1 k a κc key)
    (hn : n + Fintype.card J ≤ N) :
    Fast L N (k + 120) ((a.pi (Fin n)).prod (κc.pi J)) ((Code.fin (n + 1)).pi J)
      fun p j => ⟨(entries key p.1 (p.2 j)).length, entries_length_lt key p.1 (p.2 j)⟩ := by
  have hL := LogScale.le q L
  have hN : N ≤ 2 ^ L := Records.le
  rename_i inst
  letI := κc.order
  have h0 : κc.size ≤ L ^ (k + 5) := hκ.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 := Fast.rank_le (N := N) (J := J) (n := n) h0 (Fast.le_code hκ) (hkey.mono_exp (by omega)) hn
  have h2 := Fast.rank_lt (N := N) (J := J) (n := n) h0 (Fast.le_code hκ) (hkey.mono_exp (by omega)) hn
  have h3 : n + 1 ≤ 2 ^ L ^ 2 := by
    calc n + 1 ≤ 2 ^ L * 2 := by have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
      _ = 2 ^ (L + 1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  refine (((h1.zip h2).map_comp (fun _ => (Fast.sub_nat h3 h3).mono_exp (by omega)) (by omega)).mono_exp
    (by omega)).congr fun p => funext fun j => Fin.ext ?_
  exact @entries_length α κ n _ inst key p.1 (p.2 j)

omit [Records L N] in
theorem two_pow_bound (hL : 144 ≤ L) {x : ℕ} (h : x ≤ 2 ^ L * 4) : x ≤ 2 ^ L ^ 2 := by
  calc x ≤ 2 ^ L * 2 ^ 2 := h
    _ = 2 ^ (L + 2) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- The `t`-th entry with a given key, for many requests `(key, t)` at the same time. The answer is blank if
there are at most `t` such entries. -/
theorem Fast.nth [DecidableEq κ] (ha : a.size ≤ L ^ k) (hκ : κc.size ≤ L ^ k) (hkey : Fast L 1 k a κc key)
    (hn : n + Fintype.card J ≤ N) (hm : m ≤ 2 ^ L) :
    Fast L N (k + 120) ((a.pi (Fin n)).prod ((κc.prod (Code.fin m)).pi J)) (a.option.pi J)
      fun p j => (entries key p.1 (p.2 j).1)[((p.2 j).2 : ℕ)]? := by
  have hL := LogScale.le q L
  have hN : N ≤ 2 ^ L := Records.le
  have hso := Code.size_option_le ha
  rename_i inst
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ((Fast.const_array hso (by omega) fun _ => none).mono_exp (by omega)).congr fun p =>
        funext fun j => by
      simp [entries]
  letI := κc.order
  let src := (a.pi (Fin n)).prod ((κc.prod (Code.fin m)).pi J)
  let lo (p : (Fin n → α) × (J → κ × Fin m)) (j : J) : ℕ := #{i | key (p.1 i) < (p.2 j).1}
  let hi (p : (Fin n → α) × (J → κ × Fin m)) (j : J) : ℕ := #{i | key (p.1 i) ≤ (p.2 j).1}
  have hlo (p) (j) : lo p j < n + 1 := card_lt _ _
  have hhi (p) (j) : hi p j < n + 1 := card_lt _ _
  have h0 : κc.size ≤ L ^ (k + 5) := hκ.trans (Nat.pow_le_pow_right (by omega) (by omega))
  let wr : ((a.pi (Fin n)).prod (κc.pi J)).Idx ↪ src.Idx := (Function.Embedding.refl _).sumMap
    ⟨fun s => (s.1, .inl s.2), fun s s' h => Prod.ext (Prod.mk.inj h).1 (Sum.inl_injective (Prod.mk.inj h).2)⟩
  have h1 : Fast L N (k + 80) src ((Code.fin (n + 1)).pi J) fun p j => ⟨lo p j, hlo p j⟩ :=
    ((Fast.rank_lt (N := N) (J := J) (n := n) h0 (Fast.le_code hκ) (hkey.mono_exp (by omega)) hn).wire_in
      (c := src) (g := fun p => (p.1, fun j => (p.2 j).1)) wr fun z i => by
        rcases i with i | i <;> rfl).mono_exp (by omega)
  have h2 : Fast L N (k + 80) src ((Code.fin (n + 1)).pi J) fun p j => ⟨hi p j, hhi p j⟩ :=
    ((Fast.rank_le (N := N) (J := J) (n := n) h0 (Fast.le_code hκ) (hkey.mono_exp (by omega)) hn).wire_in
      (c := src) (g := fun p => (p.1, fun j => (p.2 j).1)) wr fun z i => by
        rcases i with i | i <;> rfl).mono_exp (by omega)
  have h3 : Fast L N (k + 80) src ((Code.fin m).pi J) fun p j => (p.2 j).2 := by
    refine (Fast.read (b := (Code.fin m).pi J) (k := 1) ?_ (fun s => (Sum.inr (s.1, Sum.inr s.2) : src.Idx))
      fun _ _ => rfl).mono_exp (by omega)
    rw [Code.size_pi, Code.size_fin, pow_one]
    refine Nat.mul_le_mul (by omega) (Nat.clog_le_of_le_pow (hm.trans (Nat.pow_le_pow_left hq.out _)))
  have b1 : n + 1 ≤ 2 ^ L ^ 2 := two_pow_bound hL (by omega)
  have b2 : n + 1 + m ≤ 2 ^ L ^ 2 := two_pow_bound hL (by omega)
  -- the address in the sorted table
  have h4 := (h1.zip h3).map_comp (fun _ => (Fast.add_nat b2).mono_exp (by omega : _ ≤ k + 80 + 1)) (by omega)
  have h5 := (h4.zip (h2.mono_exp (by omega))).map_comp
    (fun _ => (Fast.lt_nat b2 b1).mono_exp (by omega : _ ≤ k + 80 + 1 + 1 + 1)) (by omega)
  have h6 := h4.map_comp (fun _ => (Fast.clamp hn0 b2 (by omega : n ≤ 2 ^ L ^ 2)).mono_exp
    (by omega : _ ≤ k + 80 + 1 + 1)) (by omega)
  -- the sorted table
  have h7 : Fast L N (k + 80) src (a.pi (Fin n)) fun p => p.1 ∘ Tuple.sort fun i => key (p.1 i) :=
    ((Fast.sort (k := k + 8) (N := N) (n := n) (ha.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      ((Fast.le_key (hkey.mono_exp (by omega : k ≤ k + 5)) (Fast.le_code hκ)).mono_exp (by omega))
      (by omega)).wire_in (c := src) Function.Embedding.inl fun _ _ => rfl).mono_exp (by omega)
  have h8 := (Fast.access (N := N) (J := J) ha hn).comp
    ((h7.mono_exp (by omega : _ ≤ k + 80 + 1 + 1 + 1)).pair h6)
  have h9 : Fast L 1 (k + 8) ((Code.bool (q := q)).prod a) a.option fun y =>
      if y.1 then some y.2 else none := by
    have e1 : Fast L 1 (k + 2) ((Code.bool (q := q)).prod a) a Prod.snd :=
      Fast.read (by rwa [one_mul]) Sum.inr fun _ _ => rfl
    have e2 : Fast L 1 (k + 2) ((Code.bool (q := q)).prod a) (Code.bool (q := q)) Prod.fst :=
      (Fast.read (by
        rw [Code.size_bool, one_mul]; exact Nat.one_le_pow _ _ (by omega)) Sum.inl fun _ _ => rfl)
    exact (Fast.ite (k := k + 4)
        (by rw [one_mul]; exact hso.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      (e2.mono_exp (by omega)) (e1.mk_some.mono_exp (by omega))
      ((Fast.const (k := k + 1) (by rwa [one_mul]) none).mono_exp (by omega))).mono_exp (by omega)
  refine ((((h5.mono_exp (by omega : _ ≤ k + 90)).zip (h8.mono_exp (by omega : _ ≤ k + 90))).map_comp
    (fun _ => h9.mono_exp (by omega)) (by omega)).mono_exp (by omega)).congr fun p => funext fun j => ?_
  refine (@entries_getElem? α κ n _ inst key p.1 (p.2 j).1 (p.2 j).2).trans ?_
  simp only [decide_eq_true_eq]
  change (if lo p j + ((p.2 j).2 : ℕ) < hi p j then _ else _) = if lo p j + ((p.2 j).2 : ℕ) < hi p j then _
      else _
  split_ifs with h
  · have h10 : lo p j + ((p.2 j).2 : ℕ) < n := by have := hhi p j; omega
    rw [clampFin_of_lt hn0 h10, List.getElem?_ofFn, dif_pos h10]
  · rfl

/-- **Lookup.** The first entry with a given key, for many requests at the same time, or a blank. -/
theorem Fast.lookup [DecidableEq κ] (ha : a.size ≤ L ^ k) (hκ : κc.size ≤ L ^ k) (hkey : Fast L 1 k a κc key)
    (hn : n + Fintype.card J ≤ N) :
    Fast L N (k + 120) ((a.pi (Fin n)).prod (κc.pi J)) (a.option.pi J)
      fun p j => (entries key p.1 (p.2 j)).head? := by
  have h1 := Fast.nth (N := N) (J := J) (m := 1) ha hκ hkey hn Nat.one_le_two_pow
  have h0 : Nat.clog q 1 = 0 := by simp
  refine (h1.wire_in (c := (a.pi (Fin n)).prod (κc.pi J)) (g := fun p => (p.1, fun j => (p.2 j, 0)))
    ⟨Sum.map id fun s => (s.1, s.2.elim id fun t => (Fin.cast h0 t).elim0), ?_⟩ fun z i => ?_).congr
    fun p => funext fun j => ?_
  · rintro (s | ⟨j, s | t⟩) (s' | ⟨j', s' | t'⟩) h
    · exact congrArg Sum.inl (Sum.inl_injective h)
    · cases h
    · exact (Fin.cast h0 t').elim0
    · cases h
    · cases h; rfl
    · exact (Fin.cast h0 t').elim0
    · exact (Fin.cast h0 t).elim0
    · exact (Fin.cast h0 t).elim0
    · exact (Fin.cast h0 t).elim0
  · rcases i with s | ⟨j, s | t⟩
    · rfl
    · rfl
    · exact (Fin.cast h0 t).elim0
  · exact List.head?_eq_getElem?

/-- **Hard-wired tables.** The entries of a constant table at many addresses at the same time. -/
theorem Fast.rom (hb : b.size ≤ L ^ k) (hn : n + Fintype.card J ≤ N) (T : Fin n → β) :
    Fast L N (k + 85) ((Code.fin n).pi J) (b.pi J) fun i j => T (i j) := by
  have hL := LogScale.le q L
  have h1 : Fast L N (k + 3) ((Code.fin n).pi J) (b.pi (Fin n)) fun _ => T :=
    Fast.const_array hb (by rw [Fintype.card_fin]; omega) T
  have h2 : Fast L N 3 ((Code.fin n).pi J) ((Code.fin n : Code q (Fin n)).pi J) fun i => i := by
    refine Fast.read (k := 1) ?_ id fun _ _ => rfl
    rw [Code.size_pi, Code.size_fin, pow_one]
    exact Nat.mul_le_mul (by omega) (clog_le (N := N) (by omega))
  exact ((Fast.access hb hn).comp (h1.pair h2)).mono_exp (by omega)

/-- The entries that are not blank are moved to the front, in the same order. -/
theorem Fast.compact (ha : a.size ≤ L ^ k) (hn : n + m ≤ N) :
    Fast L N (k + 125) (a.option.pi (Fin n)) (a.option.pi (Fin m))
      fun x i => (List.ofFn x).reduceOption[(i : ℕ)]? := by
  have hL := LogScale.le q L
  have hN : N ≤ 2 ^ L := Records.le
  have hso := Code.size_option_le ha
  have h0 : Fast L 1 (k + 1) a.option (Code.bool (q := q)) Option.isSome :=
    ((Fast.small (a := (Code.bool (q := q))) (b := Code.bool) (fun s => s) (by simp)).wire_in (c := a.option)
      (g := Option.isSome) ⟨fun _ => .inl (), fun _ _ _ => rfl⟩ fun z i => by
        rcases z with _ | z <;> simp).mono_exp (by omega)
  have h1 := Fast.nth (N := N) (J := Fin m) (n := n) (m := m) (k := k + 1) hso
    (by rw [Code.size_bool]; exact Nat.one_le_pow _ _ (by omega)) h0 (by rwa [Fintype.card_fin]) (by omega)
  have h2 : Fast L N (k + 3) (a.option.pi (Fin n)) (a.option.pi (Fin n)) fun x => x := by
    refine Fast.read (k := k + 1) ?_ id fun _ _ => rfl
    rw [Code.size_pi, Fintype.card_fin]; exact Nat.mul_le_mul (by omega) hso
  have h3 : Fast L N (2 + 3) (a.option.pi (Fin n)) (((Code.bool (q := q)).prod (Code.fin m)).pi (Fin m))
      fun _ j => (true, j) := by
    refine Fast.const_array ?_ (by rw [Fintype.card_fin]; omega) _
    rw [Code.size_prod, Code.size_bool, Code.size_fin]
    have h4 : Nat.clog q m ≤ L := clog_le (N := N) (by omega)
    nlinarith
  refine ((h1.comp (h2.pair h3)).mono_exp (by omega)).wire_out (c := a.option.pi (Fin m))
    ⟨fun s => (s.1, .inr s.2), fun s s' h => Prod.ext (Prod.mk.inj h).1 (Sum.inr_injective (Prod.mk.inj h).2)⟩
    fun x s => ?_
  have h4 (l : List (Option α)) (i : ℕ) : l.reduceOption[i]? =
      ((l.filter fun y => y.isSome = true)[i]?).join := by
    induction l generalizing i with
    | nil => rfl
    | cons y l ih =>
      rcases y with _ | y
      · simpa using ih i
      · rcases i with _ | i
        · rfl
        · simpa using ih i
  have h5 (v : Option (Option α)) (t : a.option.Idx) : a.option.enc v.join t =
      a.option.option.enc v (.inr t) := by
    rcases v with _ | v <;> rfl
  obtain ⟨i, t⟩ := s
  change a.option.enc ((List.ofFn x).reduceOption[(i : ℕ)]?) t = _
  rw [h4, h5]
  rfl

theorem entries_length_eq_card [DecidableEq κ] (key : α → κ) (x : Fin n → α) (k : κ) :
    (entries key x k).length = #{i | key (x i) = k} := by
  rw [entries_eq_map, List.length_map]
  rfl

/-- The number of entries with a property. -/
theorem Fast.card_filter {p : Fin n → α → Bool} (h : ∀ i, Fast L 1 k a Code.bool (p i)) (hn : n + 1 ≤ N) :
    Fast L N (k + 125) (a.pi (Fin n)) (Code.fin (n + 1) : Code q (Fin (n + 1)))
      fun x => ⟨#{i | p i (x i) = true}, card_lt _ _⟩ := by
  have hL := LogScale.le q L
  have h1 : Fast L N k (a.pi (Fin n)) ((Code.bool (q := q)).pi (Fin n)) fun x i => p i (x i) :=
    Fast.map h (by rw [Fintype.card_fin]; omega)
  have h2 := Fast.count (L := L) (N := N) (J := Unit) (n := n) (k := 1) (a := (Code.bool (q := q)))
    (κc := (Code.bool (q := q))) (key := fun s => s) (by rw [Code.size_bool, pow_one]; omega)
    (Fast.small _ (by simp)) (by simpa using hn)
  have h3 : Fast L N 3 (a.pi (Fin n)) ((Code.bool (q := q)).pi Unit) fun _ _ => true :=
    Fast.const_array (k := 0) (by simp) (by rw [Fintype.card_unit]; omega) _
  refine ((h2.comp (h1.pair h3)).mono_exp (by omega)).wire_out
      (c := (Code.fin (n + 1) : Code q (Fin (n + 1))))
    ⟨fun t => ((), t), fun t t' h => (Prod.mk.inj h).2⟩ fun x t => ?_
  refine congrFun (congrArg (Code.fin (n + 1) : Code q (Fin (n + 1))).enc (Fin.ext ?_)) t
  exact (entries_length_eq_card (fun s : Bool => s) (fun i => p i (x i)) true).symm

/-- The first place with a property. -/
theorem Fast.find {p : Fin n → α → Bool} (h : ∀ i, Fast L 1 k a Code.bool (p i)) (hn : n + 1 ≤ N) :
    Fast L N (k + 125) (a.pi (Fin n)) (Code.fin n : Code q (Fin n)).option
      fun x => (List.finRange n).find? fun i => p i (x i) := by
  have hL := LogScale.le q L
  let ι : Code q (Fin n) := Code.fin n
  have hι : ι.size ≤ L := by rw [Code.size_fin]; exact clog_le (N := N) (by omega)
  have h1 : Fast L N (k + 5) (a.pi (Fin n)) ((ι.prod (Code.bool (q := q))).pi (Fin n))
      fun x i => (i, p i (x i)) := by
    have h2 (i : Fin n) : Fast L 1 (k + 5) a (ι.prod (Code.bool (q := q))) fun v => (i, p i v) := by
      have h3 : Fast L 1 (1 + 3) a ι fun _ => i := Fast.const (by rwa [one_mul, pow_one]) i
      exact (h3.pair (h i)).mono_exp (by omega)
    exact Fast.map h2 (by rw [Fintype.card_fin]; omega)
  have h0 : Fast L 1 2 (ι.prod (Code.bool (q := q))) (Code.bool (q := q)) Prod.snd :=
    Fast.read (k := 0) (by simp) Sum.inr fun _ _ => rfl
  have h2 := Fast.lookup (L := L) (N := N) (J := Unit) (n := n) (k := 2) (a := ι.prod (Code.bool (q := q)))
    (κc := (Code.bool (q := q))) (key := Prod.snd) (by rw [Code.size_prod, Code.size_bool]; nlinarith)
    (by rw [Code.size_bool]; exact Nat.one_le_pow _ _ (by omega)) h0 (by simpa using hn)
  have h3 : Fast L N 3 (a.pi (Fin n)) ((Code.bool (q := q)).pi Unit) fun _ _ => true :=
    Fast.const_array (k := 0) (by simp) (by rw [Fintype.card_unit]; omega) _
  refine ((h2.comp (h1.pair h3)).mono_exp (by omega)).wire_out (c := ι.option)
    ⟨fun t => ((), t.elim .inl fun s => .inr (.inl s)), fun t t' h => ?_⟩ fun x t => ?_
  · have h4 := (Prod.mk.inj h).2
    rcases t with t | t <;> rcases t' with t' | t' <;> cases h4 <;> rfl
  · have h4 : (List.finRange n).find? (fun i => p i (x i)) =
        (entries Prod.snd (fun i => (i, p i (x i))) true).head?.map Prod.fst := by
      rw [entries_eq_map, List.head?_map, Option.map_map, List.head?_filter]
      have : (Prod.fst ∘ fun i => (i, p i (x i))) = id := rfl
      rw [this, Option.map_id]
      simp
    change ι.option.enc ((List.finRange n).find? fun i => p i (x i)) t = (ι.prod Code.bool).option.enc
      (entries Prod.snd (fun i => (i, p i (x i))) true).head? _
    rw [h4]
    rcases (entries Prod.snd (fun i => (i, p i (x i))) true).head? with _ | v <;> rcases t with t | t <;> rfl

end Tables

end GibbsDepth
