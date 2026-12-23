import GibbsDepth.SortingNetwork

/-!
# Prefix products, ranks and random access

Parallel algorithms on arrays of records, in polylogarithmic depth (`Fast`).

* `Fast.scan`, `Fast.prod`: prefix products and products in any monoid whose multiplication is given by a
  circuit. `Fast.scan_sum` is the version for sums, and `Fast.scan_count` counts flags.
* `Fast.via_sort`: a function is applied to the sorted array, and the results are sent back to the entries.
* `Fast.rank_lt`, `Fast.rank_le`: for many requests at the same time, the number of table entries with a
  smaller key.
* `Fast.access`: random access to a table, for many addresses at the same time.
* `Fast.fin_cast`: the same number with another bound.
-/

noncomputable section
open Matrix Finset

namespace GibbsDepth
open WordPhase (synthDepth synthDepth_mono one_ne_zero_letter)

namespace Scan

/-! ### Products over intervals -/

section Seg
variable {M : Type*} [Monoid M] {n : ℕ}

/-- The ordered product of the entries `i` with `i₀ ≤ i < i₁`. -/
def seg (x : Fin n → M) (i₀ i₁ : ℕ) : M := (((List.ofFn x).drop i₀).take (i₁ - i₀)).prod

theorem seg_mul (x : Fin n → M) {i₀ i₁ i₂ : ℕ} (h : i₀ ≤ i₁) (h' : i₁ ≤ i₂) :
    seg x i₀ i₁ * seg x i₁ i₂ = seg x i₀ i₂ := by
  rw [seg, seg, seg, ← List.prod_append, show i₂ - i₀ = (i₁ - i₀) + (i₂ - i₁) by omega, List.take_add,
    List.drop_drop, show i₀ + (i₁ - i₀) = i₁ by omega]

theorem seg_single (x : Fin n → M) (i : Fin n) : seg x i (i + 1) = x i := by
  rw [seg, show (i : ℕ) + 1 - i = 1 by omega, List.drop_eq_getElem_cons (by simp)]
  simp

theorem seg_zero (x : Fin n → M) (i : ℕ) : seg x 0 i = ((List.ofFn x).take i).prod := by
  rw [seg, List.drop_zero, Nat.sub_zero]

/-- The place that is read by the place `i` in the layer `k`: the last place of the block of length `2 ^ k`
before the block of `i`, if the number of the block is odd. -/
def source (k : ℕ) (i : Fin n) : Fin n :=
  if (i : ℕ) / 2 ^ k % 2 = 1 then ⟨(i : ℕ) / 2 ^ k * 2 ^ k - 1, by
    have := Nat.div_mul_le_self (i : ℕ) (2 ^ k); have := i.2; omega⟩ else i

/-- One layer of the scan. -/
def layer (k : ℕ) (y : Fin n → M) (i : Fin n) : M :=
  if (i : ℕ) / 2 ^ k % 2 = 1 then y (source k i) * y i else y i

/-- The array after `k` layers. -/
def state : ℕ → (Fin n → M) → Fin n → M
  | 0, x => x
  | k + 1, x => layer k (state k x)

theorem state_eq (k : ℕ) (x : Fin n → M) (i : Fin n) : state k x i = seg x ((i : ℕ) / 2 ^ k * 2 ^ k)
    (i + 1) := by
  induction k generalizing i with
  | zero => rw [state, pow_zero, Nat.div_one, mul_one, seg_single]
  | succ k ih =>
    have h0 : 0 < 2 ^ k := by positivity
    have h1 : (i : ℕ) / 2 ^ (k + 1) = (i : ℕ) / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have h3 := Nat.div_mul_le_self (i : ℕ) (2 ^ k)
    rw [state, layer, h1, h2]
    by_cases h : (i : ℕ) / 2 ^ k % 2 = 1
    · have h4 : ((source k i : Fin n) : ℕ) = (i : ℕ) / 2 ^ k * 2 ^ k - 1 := by
        rw [source, if_pos h]
      rw [if_pos h, ih, ih]
      obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) / 2 ^ k = 2 * m + 1 := ⟨(i : ℕ) / 2 ^ k / 2, by omega⟩
      rw [hm] at h3 h4 ⊢
      have h5 : (2 * m + 1) * 2 ^ k = 2 * m * 2 ^ k + 2 ^ k := by ring
      have h6 : ((source k i : Fin n) : ℕ) / 2 ^ k = 2 * m := by
        rw [h4, Nat.div_eq_iff h0]; omega
      rw [h6, h4, Nat.sub_add_cancel (by omega), seg_mul x (by omega) (by omega),
        show (2 * m + 1) / 2 = m by omega, show m * (2 * 2 ^ k) = 2 * m * 2 ^ k by ring]
    · rw [if_neg h, ih]
      obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) / 2 ^ k = 2 * m := ⟨(i : ℕ) / 2 ^ k / 2, by omega⟩
      rw [hm, show 2 * m / 2 = m by omega, show m * (2 * 2 ^ k) = 2 * m * 2 ^ k by ring]

theorem state_last {k : ℕ} (hk : n ≤ 2 ^ k) (x : Fin n → M) (i : Fin n) :
    state k x i = Fin.partialProd x i.succ := by
  rw [state_eq, Nat.div_eq_of_lt (i.2.trans_le hk), zero_mul, seg_zero]
  rfl

end Seg

section Circuits
variable {q : ℕ} [NeZero q] {M : Type*} [Monoid M] {c : Code q M} {L N k n : ℕ} [LogScale q L] [Records L N]

/-- **Prefix products** in a monoid whose multiplication is given by a circuit: the entry `i` of the result is
the ordered product of the entries `0, ..., i`. -/
theorem _root_.GibbsDepth.Fast.scan (hc : c.size ≤ L ^ k) (h : Fast L 1 k (c.prod c) c fun p => p.1 * p.2)
    (hn : n ≤ N) : Fast L N (k + 8) (c.pi (Fin n)) (c.pi (Fin n)) fun x i => Fin.partialProd x i.succ := by
  have h1 := LogScale.le q L
  have hN : N ≤ 2 ^ L := Records.le
  have hsize : (c.pi (Fin n)).size ≤ N * L ^ k := by
    rw [Code.size_pi, Fintype.card_fin]; exact Nat.mul_le_mul hn hc
  let T := Nat.clog 2 n
  have hT : n ≤ 2 ^ T := Nat.le_pow_clog (by norm_num) n
  have hTL : T ≤ L ^ 1 := by rw [pow_one]; exact Nat.clog_le_of_le_pow (hn.trans hN)
  have h2 (t : ℕ) (i : Fin n) : Fast L 1 (k + 2) (c.prod c) c
      fun u => if (i : ℕ) / 2 ^ t % 2 = 1 then u.2 * u.1 else u.1 := by
    split_ifs
    · exact (Fast.swap h).mono_exp (by omega)
    · exact Fast.read (by rwa [one_mul]) Sum.inl fun _ _ => rfl
  have h3 (t : ℕ) : Fast L N (k + 6) (c.pi (Fin n)) (c.pi (Fin n)) (layer t) :=
    Fast.layer (source t) (h2 t) (hc.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      (by rwa [Fintype.card_fin])
  have h4 : Fast L N (k + 2) (c.pi (Fin n)) (c.pi (Fin n)) (state 0) :=
    Fast.read hsize id fun _ _ => rfl
  have h5 := Fast.loop (g := state) (step := fun t p => layer t p.2) hTL h4 (fun t _ =>
    (h3 t).wire_in (c := (c.pi (Fin n)).prod (c.pi (Fin n))) Function.Embedding.inr fun _ _ => rfl)
    fun t _ x => rfl
  exact (h5.mono_exp (by omega)).congr fun x => funext fun i => (state_last hT x i).symm

/-- The product of all entries. -/
theorem _root_.GibbsDepth.Fast.prod (hc : c.size ≤ L ^ k) (h : Fast L 1 k (c.prod c) c fun p => p.1 * p.2)
    (hn : n ≤ N) : Fast L N (k + 8) (c.pi (Fin n)) c fun x => (List.ofFn x).prod := by
  have hN : 1 ≤ N := Records.pos (L := L)
  rcases n with _ | n
  · exact ((Fast.const (hc.trans (Nat.le_mul_of_pos_left _ hN)) 1).mono_exp (by omega)).congr fun x => by simp
  · refine (Fast.scan hc h hn).wire_out ⟨fun j => (Fin.last n, j), fun _ _ h => (Prod.mk.inj h).2⟩
        fun x j => ?_
    change c.enc _ j = c.enc (Fin.partialProd x (Fin.last n).succ) j
    congr 2
    exact (List.take_of_length_le (by simp)).symm

end Circuits

/-! ### Work on the sorted array -/

section ViaSort
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α β γ κ : Type*} {a : Code q α} {b : Code q β} {c : Code q γ}
  {L N k n : ℕ} [LogScale q L] [Records L N]

omit [NeZero q] [LogScale q L] in
theorem clog_le (hn : n ≤ N) : Nat.clog q n ≤ L :=
  Nat.clog_le_of_le_pow ((hn.trans (Records.le (L := L))).trans (Nat.pow_le_pow_left hq.out _))

/-- **Computation on the sorted array.** The array is sorted, `F` is applied, and the results are sent back
to the places of the entries. -/
theorem _root_.GibbsDepth.Fast.via_sort [LinearOrder κ] {key : α → κ} (ha : a.size ≤ L ^ k)
    (hb : b.size ≤ L ^ k)
    (h : Fast L 1 k (a.prod a) Code.bool fun p => decide (key p.1 ≤ key p.2)) (hn : n ≤ N)
    {F : (Fin n → α) → Fin n → β} (hF : Fast L N k (a.pi (Fin n)) (b.pi (Fin n)) F) :
    Fast L N (k + 45) (a.pi (Fin n)) (b.pi (Fin n)) fun x i =>
      F (x ∘ Tuple.sort fun i => key (x i)) ((Tuple.sort fun i => key (x i))⁻¹ i) := by
  have h1 := LogScale.le q L
  have hN : N ≤ 2 ^ L := Records.le
  have hcard : Fintype.card (Fin n) ≤ N := by rwa [Fintype.card_fin]
  let ι : Code q (Fin n) := Code.fin n
  have hι : ι.size ≤ L := by rw [Code.size_fin]; exact clog_le hn
  have hsize (r : ℕ) (hr : r ≤ L ^ k) : r + ι.size ≤ L ^ (k + 2) := by
    have h2 : L ^ k ≤ L ^ k * L := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : L ≤ L ^ k * L := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    calc r + ι.size ≤ L ^ k * L * 2 := by omega
      _ ≤ L ^ k * L * L := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [pow_succ, pow_succ]
  -- attach the places
  have s1 (i : Fin n) : Fast L 1 (k + 5) a (a.prod ι) fun v => (v, i) := by
    have h2 : Fast L 1 (k + 2) a a fun v => v := Fast.read (by rwa [one_mul]) id fun _ _ => rfl
    have h3 : Fast L 1 (1 + 3) a ι fun _ => i := Fast.const (by rwa [one_mul, pow_one]) i
    exact (h2.pair h3).mono_exp (by omega)
  have s2 : Fast L N (k + 5) (a.pi (Fin n)) ((a.prod ι).pi (Fin n)) fun x i => (x i, i) := Fast.map s1 hcard
  -- sort
  have s3 := Fast.sort (a := a.prod ι) (key := fun y => key y.1) (k := k + 2) (N := N) (n := n)
    (by rw [Code.size_prod]; exact hsize _ ha)
    ((h.wire_in (c := (a.prod ι).prod (a.prod ι)) (g := fun p => (p.1.1, p.2.1))
      (Function.Embedding.inl.sumMap Function.Embedding.inl)
      fun z i => by rcases i with i | i <;> rfl).mono_exp (by omega)) hn
  -- apply the function
  have s4 : Fast L N (k + 5) ((a.prod ι).pi (Fin n)) ((b.prod ι).pi (Fin n))
      fun z p => (F (fun p => (z p).1) p, (z p).2) := by
    have h2 := hF.wire_in (c := (a.prod ι).pi (Fin n)) (g := fun z p => (z p).1)
      ⟨fun s => (s.1, .inl s.2), fun s s' h =>
          Prod.ext (Prod.mk.inj h).1 (Sum.inl_injective (Prod.mk.inj h).2)⟩
      fun _ _ => rfl
    have h3 : Fast L N (1 + 2) ((a.prod ι).pi (Fin n)) (ι.pi (Fin n)) fun z p => (z p).2 := by
      refine Fast.read ?_ (fun s => (s.1, .inr s.2)) fun _ _ => rfl
      rw [Code.size_pi, pow_one]; exact Nat.mul_le_mul hcard hι
    refine ((h2.pair h3).wire_out (c := (b.prod ι).pi (Fin n)) ⟨fun s => s.2.elim (fun t => .inl (s.1, t))
      fun t => .inr (s.1, t), fun s s' h => ?_⟩ fun x s => ?_).mono_exp (by omega)
    · obtain ⟨i, t | t⟩ := s <;> obtain ⟨i', t' | t'⟩ := s' <;> cases h <;> rfl
    · obtain ⟨i, t | t⟩ := s <;> rfl
  -- sort back
  have s5 := Fast.sort (a := b.prod ι) (key := Prod.snd) (k := k + 6) (N := N) (n := n)
    (by rw [Code.size_prod]; exact (hsize _ hb).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (((Fast.le_fin (n := n) (k := 1) (by rw [pow_one]; exact hn.trans hN)).wire_in
      (c := (b.prod ι).prod (b.prod ι)) (g := fun p => (p.1.2, p.2.2))
      (Function.Embedding.inr.sumMap Function.Embedding.inr)
      fun z i => by rcases i with i | i <;> rfl).mono_exp (by omega)) hn
  have s6 := ((s5.comp (s4.comp (s3.comp s2))).mono_exp (by omega : _ ≤ k + 45)).wire_out (c := b.pi (Fin n))
    (g := fun x i => F (x ∘ Tuple.sort fun i => key (x i)) ((Tuple.sort fun i => key (x i))⁻¹ i))
    ⟨fun s => (s.1, .inl s.2), fun s s' h => Prod.ext (Prod.mk.inj h).1 (Sum.inl_injective (Prod.mk.inj h).2)⟩
    fun x s => ?_
  · exact s6
  · obtain ⟨i, t⟩ := s
    have h2 := Tuple.sort_perm (Tuple.sort fun i => key (x i))
    change b.enc _ t = b.enc (F (x ∘ Tuple.sort fun i => key (x i))
      ((Tuple.sort fun p => (Tuple.sort fun i => key (x i)) p) i)) t
    rw [h2]

end ViaSort

/-! ### Sums and counting -/

section Sums
variable {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M] {c : Code q M} {L N k k' n m m' : ℕ} [LogScale q L]
  [Records L N] {α : Type*} {a : Code q α}

omit [NeZero q] [LogScale q L] [Records L N] in
theorem partialProd_ofAdd (x : Fin n → M) (i : Fin (n + 1)) :
    (Fin.partialProd (fun j => Multiplicative.ofAdd (x j)) i).toAdd = ∑ j with Fin.castSucc j < i, x j := by
  induction i using Fin.induction with
  | zero =>
    rw [Fin.partialProd_zero, sum_eq_zero fun j hj => ?_]
    · rfl
    · exact absurd (mem_filter.mp hj).2 (Fin.not_lt_zero _)
  | succ i ih =>
    rw [Fin.partialProd_succ, toAdd_mul, ih, toAdd_ofAdd]
    have : (univ.filter fun j : Fin n => Fin.castSucc j < i.succ) =
        insert i (univ.filter fun j : Fin n => Fin.castSucc j < Fin.castSucc i) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
        Fin.ext_iff]
      omega
    rw [this, sum_insert (by simp), add_comm]

/-- **Prefix sums.** -/
theorem _root_.GibbsDepth.Fast.scan_sum (hc : c.size ≤ L ^ k) (h : Fast L 1 k (c.prod c) c fun p => p.1 + p.2)
    (hn : n ≤ N) : Fast L N (k + 8) (c.pi (Fin n)) (c.pi (Fin n)) fun x i => ∑ j ∈ Iic i, x j := by
  let c' : Code q (Multiplicative M) := c.ofInj Multiplicative.toAdd Multiplicative.toAdd.injective
  have h1 : Fast L N (k + 8) (c'.pi (Fin n)) (c'.pi (Fin n)) fun x i => Fin.partialProd x i.succ :=
    Fast.scan (c := c') hc h hn
  refine (h1.wire_in (c := c.pi (Fin n)) (g := fun x i => Multiplicative.ofAdd (x i))
    (Function.Embedding.refl _) fun _ _ => rfl).wire_out (c := c.pi (Fin n)) (Function.Embedding.refl _)
    fun x s => ?_
  change c.enc (∑ j ∈ Iic s.1, x j) s.2 = c.enc (Multiplicative.toAdd (Fin.partialProd _ s.1.succ)) s.2
  rw [partialProd_ofAdd]
  congr 2
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ,
    Nat.lt_succ_iff]

/-- The same number with another number of letters. -/
theorem _root_.GibbsDepth.Fast.num_cast {f : α → Fin (q ^ m)} {g : α → Fin (q ^ m')}
    (h : Fast L N k' a (Code.num q m) f) (hm : m' ≤ L ^ k) (hf : ∀ x, (g x : ℕ) = f x) :
    Fast L N (max k' (k + 3) + 1) a (Code.num q m') g := by
  have hN : 1 ≤ N := Records.pos (L := L)
  let G (y : Fin (q ^ m)) : Fin (q ^ m') := finFunctionFinEquiv fun j =>
    if hj : (j : ℕ) < m then (Code.num q m).enc y ⟨j, hj⟩ else 0
  have h1 : Fast L N (k + 3) (Code.num q m) (Code.num q m') G := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · refine (Fast.const ?_ 0).congr fun y => (Code.num q m').inj (funext fun j => ?_)
      · rw [Code.size_num]; exact hm.trans (Nat.le_mul_of_pos_left _ hN)
      · simp only [G, Equiv.symm_apply_apply]
        rw [dif_neg (by omega)]
        exact Fin.ext (by rw [Code.num_enc]; simp)
    · refine Fast.digitwise (c := 1) (by norm_num)
        (fun j _ => if hj : (j : ℕ) < m then ⟨j, hj⟩ else ⟨0, hm0⟩) (fun j u =>
            if (j : ℕ) < m then u 0 else 0) ?_
        fun y j => ?_
      · rw [Code.size_num]; exact hm.trans (Nat.le_mul_of_pos_left _ hN)
      · simp only [G, Equiv.symm_apply_apply]
        by_cases hj : (j : ℕ) < m
        · rw [dif_pos hj, if_pos hj, dif_pos hj]
        · rw [dif_neg hj, if_neg hj]
  refine (h1.comp h).congr fun x => (Code.num q m').inj (funext fun j => ?_)
  simp only [G, Equiv.symm_apply_apply]
  apply Fin.ext
  rw [Code.num_enc, hf]
  split_ifs with hj
  · rfl
  · rw [Nat.div_eq_of_lt ((f x).2.trans_le (Nat.pow_le_pow_right (NeZero.pos q) (by omega)))]
    simp

end Sums

section Count
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α β γ κ : Type*} {a : Code q α} {b : Code q β} {c : Code q γ}
  {κc : Code q κ} {L N k k' n m m' : ℕ} [LogScale q L] [Records L N]

/-- The same number with another bound. -/
theorem _root_.GibbsDepth.Fast.fin_cast {f : α → Fin m} {g : α → Fin m'} (h : Fast L N k' a (Code.fin m) f)
    (hm : m' ≤ 2 ^ L ^ k) (hf : ∀ x, (g x : ℕ) = f x) : Fast L N (max k' (k + 3) + 1) a (Code.fin m') g :=
  (Fast.num_cast (m := Nat.clog q m) (m' := Nat.clog q m')
    (f := fun x => Fin.castLE (Nat.le_pow_clog hq.out m) (f x))
    (g := fun x => Fin.castLE (Nat.le_pow_clog hq.out m') (g x))
    (h.wire_out (Function.Embedding.refl _) fun _ _ => rfl) (clog_le_pow hm) hf).wire_out
    (Function.Embedding.refl _) fun _ _ => rfl

omit [NeZero q] hq in
/-- A sum of zeros and ones. -/
theorem val_sum_flags {Q : ℕ} [NeZero Q] {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → Bool) :
    ((∑ j ∈ s, (if x j then 1 else 0 : Fin Q) : Fin Q) : ℕ) = #{j ∈ s | x j = true} % Q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, Fin.val_add, ih, filter_insert]
    by_cases h : x i = true
    · rw [if_pos h, if_pos h, card_insert_of_notMem fun h' => hi (mem_filter.mp h').1, Fin.val_one',
        ← Nat.add_mod, add_comm]
    · rw [if_neg h, if_neg h, Fin.val_zero, zero_add, Nat.mod_mod]

theorem card_lt (s : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] : #{j ∈ s | p j} < n + 1 :=
  Nat.lt_succ_of_le ((card_le_univ _).trans (by rw [Fintype.card_fin]))

/-- The number of flags at the places `0, ..., i`. -/
theorem _root_.GibbsDepth.Fast.scan_count (hn : n ≤ N) :
    Fast L N 20 ((Code.bool (q := q)).pi (Fin n)) ((Code.fin (n + 1)).pi (Fin n)) fun x i =>
      ⟨#{j ∈ Iic i | x j = true}, card_lt _ _⟩ := by
  have h1 := LogScale.le q L
  have hN : N ≤ 2 ^ L := Records.le
  let m := Nat.clog q (n + 1)
  have hm : n + 1 ≤ q ^ m := Nat.le_pow_clog hq.out _
  have hmL : m ≤ L ^ 2 := by
    have h2 : m ≤ L + 1 := by
      refine Nat.clog_le_of_le_pow (le_trans ?_ (Nat.pow_le_pow_left hq.out _))
      have h3 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      rw [pow_succ]; omega
    nlinarith
  have hsize : (Code.num q m).size ≤ 1 * L ^ 2 := by rwa [Code.size_num, one_mul]
  have h2 : Fast L 1 9 (Code.bool (q := q)) (Code.num q m) fun x => if x then 1 else 0 :=
    Fast.ite (k := 5) (p := fun x => x)
      (hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
      ((Fast.small (a := (Code.bool (q := q))) (b := Code.bool) (fun x => x) (by simp)).mono_exp (by omega))
      (Fast.const hsize 1) (Fast.const hsize 0)
  have h3 : Fast L N 9 ((Code.bool (q := q)).pi (Fin n)) ((Code.num q m).pi (Fin n))
      fun x i => if x i then 1 else 0 := Fast.map (fun _ => h2) (by rwa [Fintype.card_fin])
  have h4 := Fast.scan_sum (c := Code.num q m) (N := N) (n := n) (k := 10)
    (by rw [Code.size_num]; exact hmL.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (Fast.add_num hmL) hn
  refine (((h4.comp h3).mono_exp (by omega)).wire_out (c := (Code.fin (n + 1)).pi (Fin n))
    (Function.Embedding.refl _) fun x s => ?_)
  change (Code.num q m).enc (Fin.castLE hm ⟨#{j ∈ Iic s.1 | x j = true}, _⟩) s.2 =
    (Code.num q m).enc (∑ j ∈ Iic s.1, if x j then 1 else 0) s.2
  congr 1
  apply Fin.ext
  rw [val_sum_flags, Nat.mod_eq_of_lt ((card_lt _ _).trans_le hm)]
  rfl

end Count

/-! ### A table and requests in one array -/

section Position
variable {ν : Type*} [LinearOrder ν] {n : ℕ} (f : Fin n → ν)

theorem le_of_pos_le {i j : Fin n} (h : (Tuple.sort f)⁻¹ i ≤ (Tuple.sort f)⁻¹ j) : f i ≤ f j := by
  have := Tuple.monotone_sort f h
  simpa [Function.comp] using this

theorem pos_le_of_lt {i j : Fin n} (h : f i < f j) : (Tuple.sort f)⁻¹ i ≤ (Tuple.sort f)⁻¹ j := by
  by_contra h'
  exact absurd (le_of_pos_le f (not_le.mp h').le) (not_le.mpr h)

end Position

section Rank
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α κ ν : Type*} [LinearOrder ν] {a : Code q α} {κc : Code q κ}
  {L N k n : ℕ} [LogScale q L] [Records L N] {J : Type} [Fintype J] [DecidableEq J] {key : α → κ}

/-- The places of a table and of the requests. -/
def places (n : ℕ) (J : Type) [Fintype J] : Fin (n + Fintype.card J) ≃ Fin n ⊕ J :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin J).symm)

/-- **Ranks.** For every request `r` the number of the table entries `x` with `P (key x) r`, if this
property is the order of the pairs `(key x, true)` and `(r, false)`. -/
theorem rank_aux {K : κ × Bool → ν} (hK : Fast L 1 k ((κc.prod Code.bool).prod (κc.prod Code.bool)) Code.bool
      fun p => decide (K p.1 ≤ K p.2)) {P : κ → κ → Prop} [∀ u v, Decidable (P u v)]
    (h₁ : ∀ u v, K (u, true) ≤ K (v, false) → P u v) (h₂ : ∀ u v, P u v → K (u, true) < K (v, false))
    (hκ : κc.size ≤ L ^ k) (hkey : Fast L 1 k a κc key) (hn : n + Fintype.card J ≤ N) :
    Fast L N (k + 70) ((a.pi (Fin n)).prod (κc.pi J)) ((Code.fin (n + 1)).pi J)
      fun p j => ⟨#{i | P (key (p.1 i)) (p.2 j)}, card_lt _ _⟩ := by
  have hL := LogScale.le q L
  have hN : N ≤ 2 ^ L := Records.le
  let n' := n + Fintype.card J
  let e : Fin n' ≃ Fin n ⊕ J := places n J
  let w (p : (Fin n → α) × (J → κ)) (i : Fin n') : κ × Bool :=
    Sum.elim (fun i => (key (p.1 i), true)) (fun j => (p.2 j, false)) (e i)
  have hw₁ : Fast L N (k + 5) ((a.pi (Fin n)).prod (κc.pi J)) ((κc.prod Code.bool).pi (Fin n))
      fun p i => (key (p.1 i), true) := by
    have h1 : Fast L 1 (k + 5) a (κc.prod Code.bool) fun v => (key v, true) :=
      ((hkey.pair (Fast.const (k := 0) (by simp) true)).mono_exp (by omega))
    exact (Fast.map (N := N) (fun _ : Fin n => h1) (by rw [Fintype.card_fin]; omega)).wire_in
      (c := (a.pi (Fin n)).prod (κc.pi J)) Function.Embedding.inl fun _ _ => rfl
  have hw₂ : Fast L N (k + 5) ((a.pi (Fin n)).prod (κc.pi J)) ((κc.prod Code.bool).pi J)
      fun p j => (p.2 j, false) := by
    have h1 : Fast L 1 (k + 2) κc κc fun v => v := Fast.read (by rwa [one_mul]) id fun _ _ => rfl
    have h2 : Fast L 1 (k + 5) κc (κc.prod Code.bool) fun v => (v, false) :=
      ((h1.pair (Fast.const (k := 0) (by simp) false)).mono_exp (by omega))
    exact (Fast.map (N := N) (fun _ : J => h2) (by omega)).wire_in
      (c := (a.pi (Fin n)).prod (κc.pi J)) Function.Embedding.inr fun _ _ => rfl
  have hw : Fast L N (k + 6) ((a.pi (Fin n)).prod (κc.pi J)) ((κc.prod Code.bool).pi (Fin n')) w :=
    (Fast.union hw₁ hw₂ e).mono_exp (by omega)
  let F (z : Fin n' → κ × Bool) (i : Fin n') : Fin (n' + 1) := ⟨#{j ∈ Iic i | (z j).2 = true}, card_lt _ _⟩
  have hF : Fast L N (k + 20) ((κc.prod Code.bool).pi (Fin n')) ((Code.fin (n' + 1)).pi (Fin n')) F :=
    ((Fast.scan_count (n := n') hn).wire_in (c := (κc.prod Code.bool).pi (Fin n')) (g := fun z i => (z i).2)
      ⟨fun s => (s.1, .inr s.2), fun s s' h =>
          Prod.ext (Prod.mk.inj h).1 (Sum.inr_injective (Prod.mk.inj h).2)⟩
      fun _ _ => rfl).mono_exp (by omega)
  have hs₁ : (κc.prod (Code.bool (q := q))).size ≤ L ^ (k + 20) := by
    rw [Code.size_prod, Code.size_bool]
    have h1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    calc κc.size + 1 ≤ L ^ k * L := by nlinarith
      _ = L ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hs₂ : (Code.fin (n' + 1) : Code q (Fin (n' + 1))).size ≤ L ^ (k + 20) := by
    rw [Code.size_fin]
    have h1 : Nat.clog q (n' + 1) ≤ L + 1 := by
      refine Nat.clog_le_of_le_pow (le_trans ?_ (Nat.pow_le_pow_left hq.out _))
      have h3 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      rw [pow_succ]; omega
    calc Nat.clog q (n' + 1) ≤ L ^ 2 := by nlinarith
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 := (Fast.via_sort (N := N) hs₁ hs₂ (hK.mono_exp (by omega)) hn hF).comp hw
  have hc : Nat.clog q (n + 1) ≤ Nat.clog q (n' + 1) := Nat.clog_mono_right _ (by omega)
  refine (h1.mono_exp (by omega)).wire_out (c := (Code.fin (n + 1)).pi J)
    ⟨fun s => (e.symm (.inr s.1), Fin.castLE hc s.2), fun s s' h => ?_⟩ fun p s => ?_
  · obtain ⟨h3, h4⟩ := Prod.mk.inj h
    exact Prod.ext (Sum.inr_injective (e.symm.injective h3)) (Fin.castLE_injective _ h4)
  · obtain ⟨j, t⟩ := s
    let σ := Tuple.sort fun i => K (w p i)
    let i₀ : Fin n' := e.symm (.inr j)
    have hi₀ : w p i₀ = (p.2 j, false) := by simp [w, i₀]
    have hwe (i : Fin n) : w p (e.symm (.inl i)) = (key (p.1 i), true) := by simp [w]
    have h3 : #{i | P (key (p.1 i)) (p.2 j)} = #{j' ∈ Iic (σ⁻¹ i₀) | (w p (σ j')).2 = true} := by
      let φ : Fin n → Fin n' := fun i => σ⁻¹ (e.symm (.inl i))
      have hφ : Function.Injective φ := fun i i' h =>
        Sum.inl_injective (e.symm.injective (σ⁻¹.injective h))
      rw [← card_image_of_injective _ hφ]
      congr 1
      ext j'
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_Iic]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨pos_le_of_lt (fun i => K (w p i)) ?_, ?_⟩
        · dsimp only
          rw [hi₀, hwe]; exact h₂ _ _ hi
        · change (w p (σ (σ.symm (e.symm (.inl i))))).2 = true
          rw [Equiv.apply_symm_apply, hwe]
      · rintro ⟨hj, hf⟩
        obtain ⟨i, hi⟩ : ∃ i, e (σ j') = .inl i := by
          rcases h4 : e (σ j') with i | i
          · exact ⟨i, rfl⟩
          · exfalso; simp [w, h4] at hf
        have h4 : σ j' = e.symm (.inl i) := by rw [← hi, Equiv.symm_apply_apply]
        have h5 : φ i = j' := by simp only [φ]; rw [← h4]; simp
        refine ⟨i, h₁ _ _ ?_, h5⟩
        have h6 := le_of_pos_le (fun i => K (w p i)) (i := σ j') (j := i₀) (by simpa [σ] using hj)
        dsimp only at h6
        rwa [hi₀, h4, hwe] at h6
    apply Fin.ext
    change #{i | P (key (p.1 i)) (p.2 j)} / q ^ (t : ℕ) % q =
      #{j' ∈ Iic (σ⁻¹ i₀) | (w p (σ j')).2 = true} / q ^ (t : ℕ) % q
    rw [h3]

end Rank

section RankOrder
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α κ : Type*} [LinearOrder κ] {a : Code q α} {κc : Code q κ}
  {L N k n : ℕ} [LogScale q L] [Records L N] {J : Type} [Fintype J] [DecidableEq J] {key : α → κ}

/-- For every request the number of table entries with a smaller key. -/
theorem _root_.GibbsDepth.Fast.rank_lt (hκ : κc.size ≤ L ^ k)
    (h : Fast L 1 k (κc.prod κc) Code.bool fun p => decide (p.1 ≤ p.2)) (hkey : Fast L 1 k a κc key)
    (hn : n + Fintype.card J ≤ N) :
    Fast L N (k + 75) ((a.pi (Fin n)).prod (κc.pi J)) ((Code.fin (n + 1)).pi J)
      fun p j => ⟨#{i | key (p.1 i) < p.2 j}, card_lt _ _⟩ := by
  have hL := LogScale.le q L
  have h1 : Fast L 1 1 (Code.bool.prod Code.bool) (Code.bool (q := q)) fun p => decide (id p.1 ≤ id p.2) :=
    Fast.small _ (by simp)
  have h2 := Fast.le_pair_key (key := id) (h.mono_exp (by omega : k ≤ k + 1)) (h1.mono_exp (by omega))
  exact (rank_aux (k := k + 5) (K := fun y : κ × Bool => toLex (id y.1, id y.2)) (P := fun u v => u < v) h2
    (fun u v h => by
      rcases Prod.Lex.toLex_le_toLex.mp h with h | ⟨_, h⟩
      · exact h
      · exact absurd h (by simp))
    (fun u v h => Prod.Lex.toLex_lt_toLex.mpr (.inl h))
    (hκ.trans (Nat.pow_le_pow_right (by omega) (by omega))) (hkey.mono_exp (by omega)) hn).mono_exp (by omega)

/-- For every request the number of table entries with a key that is not larger. -/
theorem _root_.GibbsDepth.Fast.rank_le (hκ : κc.size ≤ L ^ k)
    (h : Fast L 1 k (κc.prod κc) Code.bool fun p => decide (p.1 ≤ p.2)) (hkey : Fast L 1 k a κc key)
    (hn : n + Fintype.card J ≤ N) :
    Fast L N (k + 75) ((a.pi (Fin n)).prod (κc.pi J)) ((Code.fin (n + 1)).pi J)
      fun p j => ⟨#{i | key (p.1 i) ≤ p.2 j}, card_lt _ _⟩ := by
  have hL := LogScale.le q L
  have h1 : Fast L 1 1 (Code.bool.prod Code.bool) (Code.bool (q := q)) fun p =>
      decide (Bool.not p.1 ≤ Bool.not p.2) :=
    Fast.small _ (by simp)
  have h2 := Fast.le_pair_key (key := id) (key' := Bool.not) (h.mono_exp (by omega : k ≤ k + 1))
    (h1.mono_exp (by omega))
  exact (rank_aux (k := k + 5) (K := fun y : κ × Bool => toLex (id y.1, Bool.not y.2)) (P := fun u v =>
      u ≤ v) h2
    (fun u v h => by
      rcases Prod.Lex.toLex_le_toLex.mp h with h | ⟨h, _⟩
      · exact le_of_lt h
      · exact le_of_eq h)
    (fun u v h => by
      rcases h.lt_or_eq with h | h
      · exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)
      · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨h, by change false < true; decide⟩))
    (hκ.trans (Nat.pow_le_pow_right (by omega) (by omega))) (hkey.mono_exp (by omega)) hn).mono_exp (by omega)

end RankOrder

/-! ### Random access -/

/-- Optional values. The product of two values is the second one, unless it is blank. -/
def LastSome (α : Type*) := Option α

instance (α : Type*) : Monoid (LastSome α) where
  mul u v := Option.orElse (α := α) v fun _ => u
  one := (none : Option α)
  mul_assoc u v w := by
    rcases w with _ | w
    · rfl
    · rfl
  one_mul u := by rcases u with _ | u <;> rfl
  mul_one u := rfl

theorem lastSome_mul_some {α : Type*} (u v : LastSome α) {y : α} (h : v = (some y : Option α)) :
    u * v = v := by
  subst h; rfl

theorem lastSome_mul_none {α : Type*} (u v : LastSome α) (h : v = (none : Option α)) : u * v = u := by
  subst h; rfl

theorem lastSome_prod {α : Type*} {n : ℕ} (x : Fin n → LastSome α) {i j : Fin n} (hij : j ≤ i) {v : α}
    (hj : x j = (some v : Option α)) (h : ∀ j', j < j' → j' ≤ i → x j' = (none : Option α)) :
    Fin.partialProd x i.succ = (some v : Option α) := by
  obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m := ⟨_, rfl⟩
  induction m generalizing i with
  | zero =>
    obtain rfl : j = i := Fin.ext (by have := Fin.le_def.mp hij; omega)
    rw [Fin.partialProd_succ, lastSome_mul_some _ _ hj, hj]
  | succ m ih =>
    rw [Fin.partialProd_succ]
    rcases hij.eq_or_lt with rfl | hlt
    · rw [lastSome_mul_some _ _ hj, hj]
    · have hi := i.2
      let i' : Fin n := ⟨m, by omega⟩
      have e : i.castSucc = i'.succ := Fin.ext (by simp [i', hm])
      have hlt' := Fin.lt_def.mp hlt
      rw [lastSome_mul_none _ _ (h i hlt le_rfl), e]
      refine ih (i := i') (Fin.le_def.mpr (by simp only [i']; omega)) (fun j' h1 h2 => h j' h1 ?_) rfl
      have := Fin.le_def.mp h2
      simp only [i'] at this
      rw [Fin.le_def]; omega

section Access
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α β : Type*} {a : Code q α} {b : Code q β}
  {L N k n : ℕ} [LogScale q L] [Records L N] {J : Type} [Fintype J] [DecidableEq J]

theorem lastSome_mul_fast (ha : a.size ≤ L ^ k) : Fast L 1 (k + 7) (a.option.prod a.option) a.option
    fun p => (Option.orElse p.2 fun _ => p.1) := by
  have hL := LogScale.le q L
  have hs : a.option.size ≤ 1 * L ^ (k + 1) := by rw [one_mul]; exact Code.size_option_le ha
  have h1 : Fast L 1 (k + 3) (a.option.prod a.option) a.option Prod.fst := Fast.read hs Sum.inl fun _ _ => rfl
  have h2 : Fast L 1 (k + 3) (a.option.prod a.option) a.option Prod.snd := Fast.read hs Sum.inr fun _ _ => rfl
  exact (Fast.ite (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))) h2.is_some
    h2 h1).congr fun p => by rcases p.2 with _ | v <;> rfl

/-- **Random access** to a table, for many addresses at the same time. -/
theorem _root_.GibbsDepth.Fast.access (ha : a.size ≤ L ^ k) (hn : n + Fintype.card J ≤ N) :
    Fast L N (k + 80) ((a.pi (Fin n)).prod ((Code.fin n).pi J)) (a.pi J) fun p j => p.1 (p.2 j) := by
  have hL := LogScale.le q L
  have hN : N ≤ 2 ^ L := Records.le
  let n' := n + Fintype.card J
  let e : Fin n' ≃ Fin n ⊕ J := places n J
  let ι : Code q (Fin n) := Code.fin n
  have hι : ι.size ≤ L := by rw [Code.size_fin]; exact clog_le (N := N) (by omega)
  let c := ι.prod a.option
  let w (p : (Fin n → α) × (J → Fin n)) (i : Fin n') : Fin n × Option α :=
    Sum.elim (fun i => (i, some (p.1 i))) (fun j => (p.2 j, none)) (e i)
  have hso := Code.size_option_le ha
  -- the array of the entries and the requests
  have hw₁ : Fast L N (k + 6) ((a.pi (Fin n)).prod (ι.pi J)) (c.pi (Fin n)) fun p i => (i, some (p.1 i)) := by
    have h1 (i : Fin n) : Fast L 1 (k + 6) a c fun v => (i, some v) := by
      have h2 : Fast L 1 (1 + 3) a ι fun _ => i := Fast.const (by rwa [one_mul, pow_one]) i
      have h3 : Fast L 1 (k + 2) a a fun v => v := Fast.read (by rwa [one_mul]) id fun _ _ => rfl
      exact (h2.pair h3.mk_some).mono_exp (by omega)
    exact (Fast.map (N := N) h1 (by rw [Fintype.card_fin]; omega)).wire_in
      (c := (a.pi (Fin n)).prod (ι.pi J)) Function.Embedding.inl fun _ _ => rfl
  have hw₂ : Fast L N (k + 6) ((a.pi (Fin n)).prod (ι.pi J)) (c.pi J) fun p j => (p.2 j, none) := by
    have h1 : Fast L 1 (k + 6) ι c fun v => (v, none) := by
      have h2 : Fast L 1 (1 + 2) ι ι fun v => v := Fast.read (by rwa [one_mul, pow_one]) id fun _ _ => rfl
      exact (h2.pair (Fast.const (by rwa [one_mul]) none)).mono_exp (by omega)
    exact (Fast.map (N := N) (fun _ : J => h1) (by omega)).wire_in
      (c := (a.pi (Fin n)).prod (ι.pi J)) Function.Embedding.inr fun _ _ => rfl
  have hw : Fast L N (k + 7) ((a.pi (Fin n)).prod (ι.pi J)) (c.pi (Fin n')) w :=
    (Fast.union hw₁ hw₂ e).mono_exp (by omega)
  -- the order: the entry of an address comes before the requests of this address
  let K (y : Fin n × Option α) : Fin n ×ₗ Bool := toLex (id y.1, y.2.isNone)
  have hK : Fast L 1 (k + 11) (c.prod c) Code.bool fun p => decide (K p.1 ≤ K p.2) := by
    have h1 : Fast L 1 (1 + 5) (ι.prod ι) (Code.bool (q := q)) fun p => decide (id p.1 ≤ id p.2) :=
      Fast.le_fin (by rw [pow_one]; omega)
    have h2 : Fast L 1 1 (a.option.prod a.option) (Code.bool (q := q)) fun p =>
        decide (p.1.isNone ≤ p.2.isNone) :=
      ((Fast.small (a := (Code.bool (q := q)).prod Code.bool) (b := Code.bool) (fun p =>
        decide (Bool.not p.1 ≤ Bool.not p.2)) (by simp)).wire_in (c := a.option.prod a.option)
        (g := fun p => (p.1.isSome, p.2.isSome)) ⟨Sum.map (fun _ => .inl ()) fun _ => .inl (), by
          rintro (s | s) (s' | s') h <;> cases h <;> rfl⟩ fun z i => by
          rcases i with i | i
          · rcases h : z.1 with _ | v <;> simp [h]
          · rcases h : z.2 with _ | v <;> simp [h]).congr fun p => by
        rcases p.1 with _ | v <;> rcases p.2 with _ | v' <;> rfl
    exact (Fast.le_pair_key (h1.mono_exp (by omega : _ ≤ k + 7)) (h2.mono_exp (by omega))).mono_exp (by omega)
  let F (z : Fin n' → Fin n × Option α) (i : Fin n') : Option α :=
    Fin.partialProd (M := LastSome α) (fun j => (z j).2) i.succ
  have hF : Fast L N (k + 15) (c.pi (Fin n')) (a.option.pi (Fin n')) F := by
    let c' : Code q (LastSome α) := a.option
    have h1 : Fast L N (k + 7 + 8) (c'.pi (Fin n')) (c'.pi (Fin n')) fun x i => Fin.partialProd x i.succ :=
      Fast.scan (c := c') (hso.trans (Nat.pow_le_pow_right (by omega) (by omega))) (lastSome_mul_fast ha) hn
    exact h1.wire_in (c := c.pi (Fin n')) (g := fun z i => (z i).2)
      ⟨fun s => (s.1, .inr s.2), fun s s' h =>
          Prod.ext (Prod.mk.inj h).1 (Sum.inr_injective (Prod.mk.inj h).2)⟩
      fun _ _ => rfl
  have hc : c.size ≤ L ^ (k + 15) := by
    rw [Code.size_prod]
    calc ι.size + a.option.size ≤ L ^ (k + 1) * 2 := by
          have h1 : L ≤ L ^ (k + 1) := by
            rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
          omega
      _ ≤ L ^ (k + 1) * L := Nat.mul_le_mul_left _ (by omega)
      _ = L ^ (k + 2) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 := (Fast.via_sort (N := N) hc (hso.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (hK.mono_exp (by omega : _ ≤ k + 15)) hn hF).comp hw
  refine (h1.mono_exp (by omega)).wire_out (c := a.pi J) ⟨fun s =>
      (e.symm (.inr s.1), .inr s.2), fun s s' h => ?_⟩
    fun p s => ?_
  · obtain ⟨h3, h4⟩ := Prod.mk.inj h
    exact Prod.ext (Sum.inr_injective (e.symm.injective h3)) (Sum.inr_injective h4)
  · obtain ⟨j, t⟩ := s
    let σ := Tuple.sort fun i => K (w p i)
    let i₀ : Fin n' := e.symm (.inr j)
    let i₁ : Fin n' := e.symm (.inl (p.2 j))
    have hi₀ : w p i₀ = (p.2 j, none) := by simp [w, i₀]
    have hwe (i : Fin n) : w p (e.symm (.inl i)) = (i, some (p.1 i)) := by simp [w]
    have hK₀ : K (w p i₀) = toLex (p.2 j, true) := by rw [hi₀]; rfl
    have hKe (i : Fin n) : K (w p (e.symm (.inl i))) = toLex (i, false) := by rw [hwe]; rfl
    have hF₀ : F (w p ∘ σ) (σ⁻¹ i₀) = some (p.1 (p.2 j)) := by
      refine lastSome_prod (α := α) (fun j' => ((w p ∘ σ) j').2) (j := σ⁻¹ i₁) ?_ ?_ fun j' h2 h3 => ?_
      · refine pos_le_of_lt (fun i => K (w p i)) ?_
        dsimp only
        rw [hK₀, hKe]
        exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, by change false < true; decide⟩)
      · change (w p (σ (σ.symm i₁))).2 = _
        rw [Equiv.apply_symm_apply, hwe]
      · change (w p (σ j')).2 = none
        rcases h4 : e (σ j') with i | j''
        · exfalso
          have h5 : σ j' = e.symm (.inl i) := by rw [← h4, Equiv.symm_apply_apply]
          have h6 := le_of_pos_le (fun i => K (w p i)) (i := σ j') (j := i₀) (by simpa [σ] using h3)
          have h7 := le_of_pos_le (fun i => K (w p i)) (i := i₁) (j := σ j') (by simpa [σ] using h2.le)
          dsimp only at h6 h7
          rw [h5, hK₀, hKe] at h6
          rw [h5, hKe, hKe] at h7
          have h8 : i ≤ p.2 j := by
            rcases Prod.Lex.toLex_le_toLex.mp h6 with h | ⟨h, _⟩
            · exact le_of_lt h
            · exact le_of_eq h
          have h9 : p.2 j ≤ i := by
            rcases Prod.Lex.toLex_le_toLex.mp h7 with h | ⟨h, _⟩
            · exact le_of_lt h
            · exact le_of_eq h
          obtain rfl : i = p.2 j := le_antisymm h8 h9
          refine absurd h2 (not_lt.mpr (le_of_eq ?_))
          change j' = σ.symm i₁
          rw [Equiv.eq_symm_apply]; exact h5
        · have h5 : σ j' = e.symm (.inr j'') := by rw [← h4, Equiv.symm_apply_apply]
          rw [h5]; simp [w]
    change a.enc (p.1 (p.2 j)) t = a.option.enc (F (w p ∘ σ) (σ⁻¹ i₀)) (.inr t)
    rw [hF₀]; rfl

end Access

end Scan

end GibbsDepth
