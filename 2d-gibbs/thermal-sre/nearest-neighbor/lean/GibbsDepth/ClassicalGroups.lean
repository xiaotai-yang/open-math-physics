import GibbsDepth.ClassicalTables

/-!
# Groups of records with the same key

* `Fast.group_scan`: for every record, the ordered product of the values of the records with the same key
  up to this record, in any monoid whose multiplication is given by a circuit. The array need not be
  sorted.
* `Fast.group_index`, `Fast.group_size`: the number of a record in its group, and the size of the group.
-/

noncomputable section
open Matrix Finset

namespace GibbsDepth
open WordPhase (synthDepth synthDepth_mono one_ne_zero_letter)
open Scan

namespace Group

/-- Values with a flag that starts a new product. -/
def Reset (M : Type*) := Bool × M

variable {M : Type*} [Monoid M]

instance : Monoid (Reset M) where
  mul x y := (x.1 || y.1, if y.1 then y.2 else x.2 * y.2)
  one := (false, 1)
  mul_assoc x y z := by
    obtain ⟨s, x⟩ := x
    obtain ⟨t, y⟩ := y
    obtain ⟨u, z⟩ := z
    change ((s || t) || u, if u then z else (if t then y else x * y) * z) =
      (s || (t || u), if (t || u) then (if u then z else y * z) else x * (if u then z else y * z))
    cases s <;> cases t <;> cases u <;> simp [mul_assoc]
  one_mul x := by
    obtain ⟨s, x⟩ := x
    change (false || s, if s then x else 1 * x) = (s, x)
    cases s <;> simp
  mul_one x := by
    obtain ⟨s, x⟩ := x
    change (s || false, if false then (1 : M) else x * 1) = (s, x)
    simp

theorem reset_mul_snd (x y : Reset M) : (x * y).2 = if y.1 then y.2 else x.2 * y.2 := rfl

variable {α κ : Type*} {n : ℕ}

/-- The place before. -/
def before (p : Fin n) : Fin n := ⟨p - 1, by omega⟩

/-- The places of the records with the same key up to a given place. -/
def upTo [DecidableEq κ] (key : Fin n → κ) (p : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun j => j ≤ p ∧ key j = key p

theorem mem_upTo [DecidableEq κ] {key : Fin n → κ} {p j : Fin n} : j ∈ upTo key p ↔ j ≤ p ∧ key j =
    key p := by
  simp [upTo]

theorem upTo_sorted [DecidableEq κ] (key : Fin n → κ) (p : Fin n) : (upTo key p).SortedLT :=
  ((List.sortedLT_finRange n).pairwise.filter _).sortedLT

/-- The scan of a sorted array. -/
theorem partialProd_reset [DecidableEq κ] [LinearOrder κ] {key : Fin n → κ} (hs : Monotone key)
    (v : Fin n → M) (p : Fin n) :
    (Fin.partialProd (M := Reset M) (fun p => (decide ((p : ℕ) = 0 ∨ key (before p) ≠ key p), v p))
      p.succ).2 = ((upTo key p).map v).prod := by
  obtain ⟨m, hm⟩ : ∃ m, (p : ℕ) = m := ⟨_, rfl⟩
  induction m generalizing p with
  | zero =>
    have h1 : upTo key p = [p] := by
      refine (upTo_sorted key p).eq_of_mem_iff (List.pairwise_singleton _ _).sortedLT fun j => ?_
      rw [mem_upTo, List.mem_singleton]
      constructor
      · rintro ⟨h, -⟩; exact Fin.ext (by have := Fin.le_def.mp h; omega)
      · rintro rfl; exact ⟨le_rfl, rfl⟩
    rw [Fin.partialProd_succ, reset_mul_snd, h1]
    simp [hm]
  | succ m ih =>
    have hp := p.2
    let p' : Fin n := ⟨m, by omega⟩
    have e1 : p.castSucc = p'.succ := Fin.ext (by simp [p', hm])
    have e2 : before p = p' := Fin.ext (by simp [before, p', hm])
    have hlt : p' < p := by rw [Fin.lt_def]; simp only [p']; omega
    rw [Fin.partialProd_succ, reset_mul_snd, e1, ih p' rfl, e2]
    by_cases h : key p' = key p
    · have h1 : upTo key p = upTo key p' ++ [p] := by
        refine (upTo_sorted key p).eq_of_mem_iff (List.pairwise_append.mpr ⟨(upTo_sorted key p').pairwise,
          List.pairwise_singleton _ _, fun j hj j' hj' => ?_⟩).sortedLT fun j => ?_
        · rw [List.mem_singleton] at hj'
          subst hj'
          exact (mem_upTo.mp hj).1.trans_lt hlt
        · rw [List.mem_append, mem_upTo, mem_upTo, List.mem_singleton, h]
          constructor
          · rintro ⟨h2, h3⟩
            rcases h2.eq_or_lt with rfl | h2
            · exact .inr rfl
            · refine .inl ⟨?_, h3⟩
              rw [Fin.le_def]; have := Fin.lt_def.mp h2; simp only [p']; omega
          · rintro (⟨h2, h3⟩ | rfl)
            · exact ⟨h2.trans hlt.le, h3⟩
            · exact ⟨le_rfl, rfl⟩
      rw [if_neg (by simp [hm, h]), h1]
      simp
    · have h1 : upTo key p = [p] := by
        refine (upTo_sorted key p).eq_of_mem_iff (List.pairwise_singleton _ _).sortedLT fun j => ?_
        rw [mem_upTo, List.mem_singleton]
        constructor
        · rintro ⟨h2, h3⟩
          by_contra h4
          have h5 : j ≤ p' := by
            rw [Fin.le_def]
            have := Fin.le_def.mp h2
            have h6 : (j : ℕ) ≠ p := fun h => h4 (Fin.ext h)
            simp only [p']; omega
          exact h (le_antisymm (hs hlt.le) (h3 ▸ hs h5))
        · rintro rfl; exact ⟨le_rfl, rfl⟩
      rw [if_pos (by simp [h]), h1]
      simp

/-- The records with the same key keep their order in the sorted array. -/
theorem upTo_sort [DecidableEq κ] [LinearOrder κ] (key : Fin n → κ) (i : Fin n) :
    (upTo (key ∘ Tuple.sort key) ((Tuple.sort key)⁻¹ i)).map (Tuple.sort key) = upTo key i := by
  set σ := Tuple.sort key with hσ
  have h1 := (Tuple.eq_sort_iff.mp hσ).2
  have hi : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
  refine List.SortedLT.eq_of_mem_iff (List.Pairwise.sortedLT ?_) (upTo_sorted key i) fun j => ?_
  · rw [List.pairwise_map]
    refine (upTo_sorted _ _).pairwise.imp_of_mem fun {j j'} hj hj' hlt => ?_
    exact h1 j j' hlt ((mem_upTo.mp hj).2.trans (mem_upTo.mp hj').2.symm)
  · rw [List.mem_map, mem_upTo]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨h2, h3⟩ := mem_upTo.mp hp
      simp only [Function.comp, hi] at h3
      refine ⟨?_, h3⟩
      rcases h2.eq_or_lt with rfl | h2
      · rw [hi]
      · have := h1 p _ h2 (by rw [hi]; exact h3)
        rw [hi] at this
        exact this.le
    · rintro ⟨h2, h3⟩
      refine ⟨σ⁻¹ j, mem_upTo.mpr ⟨?_, ?_⟩, σ.apply_symm_apply j⟩
      · by_contra h4
        have h5 := h1 _ _ (not_le.mp h4) (by
          rw [hi, show σ (σ⁻¹ j) = j from σ.apply_symm_apply j]; exact h3.symm)
        rw [hi, show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at h5
        exact absurd h2 (not_le.mpr h5)
      · simp only [Function.comp, hi]
        rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j]; exact h3

end Group

section Circuits
open Group
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α κ M : Type*} [Monoid M] {a : Code q α} {κc : Code q κ}
  {c : Code q M} {L N k n : ℕ} [LogScale q L] [Records L N] {key : α → κ} {val : α → M}

/-- **Scans within groups.** For every record the ordered product of the values of the records with the
same key, up to this record. -/
theorem Fast.group_scan [DecidableEq κ] (ha : a.size ≤ L ^ k) (hκ : κc.size ≤ L ^ k) (hc : c.size ≤ L ^ k)
    (hkey : Fast L 1 k a κc key) (hval : Fast L 1 k a c val) (hmul : Fast L 1 k (c.prod c) c fun p =>
        p.1 * p.2)
    (hn : n ≤ N) : Fast L N (k + 70) (a.pi (Fin n)) (c.pi (Fin n)) fun x i =>
      ((upTo (fun j => key (x j)) i).map fun j => val (x j)).prod := by
  have hL := LogScale.le q L
  rename_i inst
  letI := κc.order
  have hcard : Fintype.card (Fin n) ≤ N := by rwa [Fintype.card_fin]
  -- the flags
  have g1 (p : Fin n) : Fast L 1 (k + 12) (a.prod a) ((Code.bool (q := q)).prod c) fun u =>
      (decide ((p : ℕ) = 0) || !(@decide (key u.2 = key u.1) (inst _ _)), val u.1) := by
    have h1 : Fast L 1 (k + 8) (a.prod a) (Code.bool (q := q)) fun u =>
        @decide (key u.2 = key u.1) (inst _ _) :=
      ((Fast.on_pair (hkey.mono_exp (by omega : k ≤ k + 5))
          (Fast.swap (@Fast.eq_test q _ κ κc L 1 k _ _ _ inst
        hκ))).mono_exp (by omega))
    have h2 : Fast L 1 (k + 8) (a.prod a) (Code.bool (q := q)) fun _ => decide ((p : ℕ) = 0) :=
      (Fast.const (k := 0) (by simp) _).mono_exp (by omega)
    have h3 : Fast L 1 k (a.prod a) c fun u => val u.1 :=
      hval.wire_in (c := a.prod a) Function.Embedding.inl fun _ _ => rfl
    exact ((Fast.bool₂ (fun s t => s || !t) h2 h1).pair h3).mono_exp (by omega)
  have g2 := Fast.layer (N := N) before g1 (ha.trans (Nat.pow_le_pow_right (by omega) (by omega))) hcard
  -- the product with flags
  let c' : Code q (Reset M) := (Code.bool (q := q)).prod c
  have hc1 : c.size ≤ 1 * L ^ (k + 1) := by
    rw [one_mul]; exact hc.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hc' : c'.size ≤ L ^ (k + 12) := by
    change ((Code.bool (q := q)).prod c).size ≤ _
    rw [Code.size_prod, Code.size_bool]
    have h1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    calc 1 + c.size ≤ L ^ k * L := by nlinarith
      _ = L ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have g3 : Fast L 1 (k + 12) (c'.prod c') c' fun p => p.1 * p.2 := by
    have h1 : Fast L 1 (k + 3) (c'.prod c') c fun p => p.1.2 :=
      Fast.read hc1 (fun s => .inl (.inr s)) fun _ _ => rfl
    have h2 : Fast L 1 (k + 3) (c'.prod c') c fun p => p.2.2 :=
      Fast.read hc1 (fun s => .inr (.inr s)) fun _ _ => rfl
    have h3 : Fast L 1 (k + 3) (c'.prod c') (Code.bool (q := q)) fun p => p.1.1 :=
      Fast.read (k := k + 1) (by simpa using Nat.one_le_pow _ _ (by omega)) (fun s => .inl (.inl s))
          fun _ _ => rfl
    have h4 : Fast L 1 (k + 3) (c'.prod c') (Code.bool (q := q)) fun p => p.2.1 :=
      Fast.read (k := k + 1) (by simpa using Nat.one_le_pow _ _ (by omega)) (fun s => .inr (.inl s))
          fun _ _ => rfl
    have h5 := (hmul.mono_exp (by omega : k ≤ k + 3)).comp (h1.pair h2)
    have h6 := Fast.ite (k := k + 5) (hc1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (by omega)))) (h4.mono_exp (by omega)) (h2.mono_exp (by omega)) (h5.mono_exp (by omega))
    exact ((Fast.bool₂ (fun s t => s || t) h3 h4).pair h6).mono_exp (by omega)
  have g4 := (Fast.arr_snd (b := (Code.bool (q := q))) (c := c) (Fast.scan (c := c') hc' g3 hn)).comp g2
  have g5 := Fast.via_sort (N := N) (key := key) (k := k + 22)
      (ha.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (hc.trans (Nat.pow_le_pow_right (by omega) (by omega)))
        ((Fast.le_key (hkey.mono_exp (by omega : k ≤ k + 5))
      (Fast.le_code hκ)).mono_exp (by omega)) hn (g4.mono_exp (by omega))
  refine (g5.mono_exp (by omega)).congr fun x => funext fun i => ?_
  let σ := Tuple.sort fun j => key (x j)
  have h1 := @partialProd_reset M _ κ n inst _ ((fun j => key (x j)) ∘ σ) (Tuple.monotone_sort fun j =>
      key (x j))
    (fun p => val (x (σ p))) (σ⁻¹ i)
  have h2 := @upTo_sort κ n inst _ (fun j => key (x j)) i
  refine Eq.trans ?_ (Eq.trans h1.symm ?_)
  · conv_lhs => rw [← h2]
    rw [List.map_map]
    rfl
  · refine congrArg Prod.snd (congrFun (congrArg (Fin.partialProd (M := Reset M)) (funext fun p => ?_)) _)
    refine Prod.ext ?_ rfl
    rw [Bool.eq_iff_iff]
    simp [Function.comp, σ]

/-- The number of records with the same key. -/
theorem Fast.group_size [DecidableEq κ] (hκ : κc.size ≤ L ^ k) (hkey : Fast L 1 k a κc key)
    (hs : a.size ≤ L ^ k)
    (hn : n + n ≤ N) : Fast L N (k + 125) (a.pi (Fin n)) ((Code.fin (n + 1)).pi (Fin n))
      fun x i => ⟨#{j | key (x j) = key (x i)}, card_lt _ _⟩ := by
  have hcard : Fintype.card (Fin n) ≤ N := by rw [Fintype.card_fin]; omega
  have h1 : Fast L N (k + 2) (a.pi (Fin n)) (a.pi (Fin n)) fun x => x := by
    refine Fast.read ?_ id fun _ _ => rfl
    rw [Code.size_pi]; exact Nat.mul_le_mul hcard hs
  have h2 : Fast L N k (a.pi (Fin n)) (κc.pi (Fin n)) fun x i => key (x i) := Fast.map (fun _ => hkey) hcard
  refine (((Fast.count (N := N) (J := Fin n) (n := n) hκ hkey (by rwa [Fintype.card_fin])).comp
    (h1.pair h2)).mono_exp (by omega)).congr fun x => funext fun i => Fin.ext ?_
  exact (entries_length_eq_card key x (key (x i))).symm

omit [NeZero q] hq in
theorem val_pow_one {Q : ℕ} [NeZero Q] (m : ℕ) :
    ((Multiplicative.ofAdd (1 : Fin Q) ^ m).toAdd : ℕ) = m % Q := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, toAdd_mul, Fin.val_add, ih, toAdd_ofAdd, Fin.val_one', ← Nat.add_mod]

/-- The number of a record in its group: the number of the records with the same key before it. -/
theorem Fast.group_index [DecidableEq κ] (ha : a.size ≤ L ^ k) (hκ : κc.size ≤ L ^ k)
    (hkey : Fast L 1 k a κc key)
    (hn : n ≤ N) : Fast L N (k + 125) (a.pi (Fin n)) ((Code.fin (n + 1)).pi (Fin n))
      fun x i => ⟨#{j | j < i ∧ key (x j) = key (x i)}, card_lt _ _⟩ := by
  have hL := LogScale.le q L
  have hN : N ≤ 2 ^ L := Records.le
  have hcard : Fintype.card (Fin n) ≤ N := by rwa [Fintype.card_fin]
  have h2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hn2 : n + 1 ≤ 2 ^ L ^ 2 := two_pow_bound hL (by omega)
  let w := Nat.clog q (n + 1)
  have hw : n + 1 ≤ q ^ w := Nat.le_pow_clog hq.out _
  have hwL : w ≤ L ^ 2 := clog_le_pow hn2
  let c : Code q (Multiplicative (Fin (q ^ w))) :=
    (Code.num q w).ofInj Multiplicative.toAdd Multiplicative.toAdd.injective
  have hc : c.size ≤ 1 * L ^ 2 := by rw [one_mul]; change (Code.num q w).size ≤ _; rwa [Code.size_num]
  have hp (i j : ℕ) (h : i ≤ j) : L ^ i ≤ L ^ j := Nat.pow_le_pow_right (by omega) h
  have h1 : Fast L 1 5 a c fun _ => Multiplicative.ofAdd 1 := Fast.const hc _
  have h2 : Fast L 1 (2 + 8) (c.prod c) c fun p => p.1 * p.2 := Fast.add_num hwL
  have h3 := Fast.group_scan (N := N) (k := k + 10) (ha.trans (hp _ _ (by omega)))
      (hκ.trans (hp _ _ (by omega)))
    (hc.trans (by rw [one_mul]; exact hp _ _ (by omega))) (hkey.mono_exp (by omega)) (h1.mono_exp (by omega))
    (h2.mono_exp (by omega)) hn
  have hle (x : Fin n → α) (i : Fin n) : (upTo (fun j => key (x j)) i).length =
      #{j | j ≤ i ∧ key (x j) = key (x i)} := rfl
  have hcount (x : Fin n → α) (i : Fin n) : (upTo (fun j => key (x j)) i).length =
      #{j | j < i ∧ key (x j) = key (x i)} + 1 := by
    rw [hle, ← card_insert_of_notMem (a := i) (by simp)]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_eq_or_lt]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · exact .inl rfl
      · exact .inr ⟨h, h'⟩
    · rintro (rfl | ⟨h, h'⟩)
      · exact ⟨.inl rfl, rfl⟩
      · exact ⟨.inr h, h'⟩
  have hlt (x : Fin n → α) (i : Fin n) : (upTo (fun j => key (x j)) i).length < n + 1 :=
    (hle x i).trans_lt (card_lt _ _)
  have h4 : Fast L N (k + 80) (a.pi (Fin n)) ((Code.fin (n + 1)).pi (Fin n))
      fun x i => ⟨(upTo (fun j => key (x j)) i).length, hlt x i⟩ := by
    refine (h3.mono_exp (by omega)).wire_out (c := (Code.fin (n + 1)).pi (Fin n)) (Function.Embedding.refl _)
      fun x s => ?_
    refine congrFun (congrArg (Code.num q w).enc (Fin.ext ?_)) s.2
    change (upTo (fun j => key (x j)) s.1).length =
      ((((upTo (fun j => key (x j)) s.1).map fun _ => Multiplicative.ofAdd (1 : Fin (q ^ w))).prod).toAdd : ℕ)
    rw [List.map_const', List.prod_replicate, val_pow_one, Nat.mod_eq_of_lt ((hlt x s.1).trans_le hw)]
  have h5 : Fast L 1 (k + 81) (Code.fin (n + 1)) (Code.fin (n + 1) : Code q (Fin (n + 1)))
      fun y => ⟨(y : ℕ) - 1, by omega⟩ := by
    have e : (Code.fin (n + 1) : Code q (Fin (n + 1))).size ≤ 1 * L ^ 2 := by
      rw [Code.size_fin, one_mul]; exact hwL
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact ((Fast.const (k := 2) e 0).mono_exp (by omega)).congr fun y => Fin.ext (by
        have := y.2; simp only [Fin.val_zero]; omega)
    · exact ((Fast.sub_nat hn2 hn2).comp ((Fast.read (k := 2) e id fun _ _ => rfl).pair
        (Fast.const (k := 2) e (⟨1, by omega⟩ : Fin (n + 1))))).mono_exp (by omega)
  refine (((h4.mono_exp (by omega : _ ≤ k + 81)).map_comp (fun _ => h5) hcard).mono_exp (by omega)).congr
    fun x => funext fun i => Fin.ext ?_
  simp only [hcount, Nat.add_sub_cancel]

end Circuits

end GibbsDepth
