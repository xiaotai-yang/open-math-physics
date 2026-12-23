import GibbsDepth.ClassicalTables

/-!
# Joins of tables in classical circuits

* `Fast.expand`: for an array of requests and a table with several entries per key, the list `matchList` of
  all pairs of a request and an entry with the requested key is computed in polylogarithmic depth. The list
  is padded with blanks to a given length `m`, and a flag says whether it has at most `m` elements.

The lengths of the blocks of the list are counted, and their prefix sums are formed. The slot `i` of the
output finds its block as the number of the prefix sums that are at most `i` (`Join.getElem?_flatten`).
Then it reads the request of this block, and looks up the entry with the right number in the group of the
requested key.
-/

noncomputable section
open Matrix Finset

namespace GibbsDepth
open WordPhase (synthDepth synthDepth_mono one_ne_zero_letter)
open Scan

namespace Join

/-- The number of elements of the blocks `0, ..., j`. -/
def total {β : Type*} {n : ℕ} (B : Fin n → List β) (j : Fin n) : ℕ := ∑ j' ∈ Iic j, (B j').length

theorem total_eq {β : Type*} {n : ℕ} (B : Fin n → List β) (j : Fin n) :
    total B j = ∑ j' : Fin n, if j' ≤ j then (B j').length else 0 := by
  rw [total, ← sum_filter]
  congr 1
  ext; simp

theorem length_le_total {β : Type*} {n : ℕ} (B : Fin n → List β) (j : Fin n) : (B j).length ≤ total B j :=
  single_le_sum (f := fun j' => (B j').length) (fun _ _ => Nat.zero_le _) (mem_Iic.mpr le_rfl)

/-- The element number `i` of a concatenation of lists. -/
theorem getElem?_flatten {β : Type*} {n : ℕ} (B : Fin n → List β) (i : ℕ) :
    (List.ofFn B).flatten[i]? = if h : #{j | total B j ≤ i} < n then
      (B ⟨_, h⟩)[i - (total B ⟨_, h⟩ - (B ⟨_, h⟩).length)]? else none := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have h0 : total B 0 = (B 0).length := by
      rw [total, show Iic (0 : Fin (n + 1)) = {0} by ext j; simp, sum_singleton]
    have hs (j : Fin n) : total B j.succ = (B 0).length + total (fun j => B j.succ) j := by
      rw [total_eq, total_eq, Fin.sum_univ_succ, if_pos (Fin.zero_le _)]
      simp only [Fin.succ_le_succ_iff]
    rw [List.ofFn_succ, List.flatten_cons]
    by_cases hi : i < (B 0).length
    · have h1 : #{j | total B j ≤ i} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro j _
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · rw [h0]; omega
        · rw [hs]; omega
      have h2 : #{j | total B j ≤ i} < n + 1 := by omega
      have h3 : (⟨#{j | total B j ≤ i}, h2⟩ : Fin (n + 1)) = 0 := Fin.ext h1
      rw [dif_pos h2, h3, h0, Nat.sub_self, Nat.sub_zero, List.getElem?_append_left hi]
    · have h1 : #{j | total B j ≤ i} = #{j | total (fun j => B j.succ) j ≤ i - (B 0).length} + 1 := by
        rw [Fin.card_filter_univ_succ, if_pos (by rw [h0]; omega)]
        congr 2
        ext j
        simp only [mem_filter, mem_univ, true_and, hs]
        omega
      rw [List.getElem?_append_right (by omega), ih]
      by_cases h2 : #{j | total (fun j => B j.succ) j ≤ i - (B 0).length} < n
      · have h3 : #{j | total B j ≤ i} < n + 1 := by omega
        have h4 : (⟨#{j | total B j ≤ i}, h3⟩ : Fin (n + 1)) =
            Fin.succ ⟨#{j | total (fun j => B j.succ) j ≤ i - (B 0).length}, h2⟩ := Fin.ext h1
        rw [dif_pos h2, dif_pos h3, h4, hs]
        congr 1
        have h5 := length_le_total (fun j => B j.succ)
          ⟨#{j | total (fun j => B j.succ) j ≤ i - (B 0).length}, h2⟩
        omega
      · rw [dif_neg h2, dif_neg (by omega)]

theorem val_sum {Q : ℕ} [NeZero Q] {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → Fin Q) :
    ((∑ j ∈ s, x j : Fin Q) : ℕ) = (∑ j ∈ s, (x j : ℕ)) % Q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, Fin.val_add, ih, Nat.add_mod_mod]

end Join

section Circuits
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α β γ κ ρ : Type*} {a : Code q α} {b : Code q β}
    {c : Code q γ}
  {κc : Code q κ} {rc : Code q ρ} {L N k n n' m : ℕ} [LogScale q L] [Records L N] {I : Type} [Fintype I]
  [DecidableEq I]

/-- **Join.** The list of all pairs of a request and an entry with the requested key, padded with blanks,
and a flag that says whether the list has at most `m` elements. -/
theorem Fast.expand [DecidableEq κ] {rk : ρ → Option κ} {key : α → Option κ} (ha : a.size ≤ L ^ k)
    (hr : rc.size ≤ L ^ k) (hκ : κc.size ≤ L ^ k) (hkey : Fast L 1 k a κc.option key)
    (hrk : Fast L 1 k rc κc.option rk) (hn : n + n' + m + 1 ≤ N) :
    Fast L N (k + 200) ((rc.pi (Fin n')).prod (a.pi (Fin n))) (Code.bool.prod ((rc.prod a).option.pi (Fin m)))
      fun p => (decide ((matchList rk key p.1 p.2).length ≤ m), fun i =>
          (matchList rk key p.1 p.2)[(i : ℕ)]?) := by
  have hL := LogScale.le q L
  have hN : N ≤ 2 ^ L := Records.le
  have hκo := Code.size_option_le hκ
  let src := (rc.pi (Fin n')).prod (a.pi (Fin n))
  have hout : (rc.prod a).option.size ≤ L ^ (k + 2) := by
    refine Code.size_option_le (k := k + 1) ?_
    rw [Code.size_prod]
    calc rc.size + a.size ≤ L ^ k * 2 := by omega
      _ ≤ L ^ k * L := Nat.mul_le_mul_left _ (by omega)
      _ = _ := (pow_succ _ _).symm
  rcases Nat.eq_zero_or_pos n' with rfl | hn'
  · have h1 : Fast L N 3 src (Code.bool (q := q)) fun _ => true := Fast.const (k := 0) (by simp; omega) _
    have h2 : Fast L N (k + 2 + 3) src ((rc.prod a).option.pi (Fin m)) fun _ _ => none :=
      Fast.const_array hout (by rw [Fintype.card_fin]; omega) _
    exact ((h1.pair h2).mono_exp (by omega)).congr fun p => by simp [matchList]
  -- the blocks of the list
  let block (p : (Fin n' → ρ) × (Fin n → α)) (j : Fin n') : List (ρ × α) :=
    if (rk (p.1 j)).isSome then (entries key p.2 (rk (p.1 j))).map (Prod.mk (p.1 j)) else []
  have hlist (p) : matchList rk key p.1 p.2 = (List.ofFn (block p)).flatten := by
    rw [matchList, List.flatMap_def, List.map_ofFn]; rfl
  have hcnt (p) (j) : (block p j).length < n + 1 := by
    simp only [block]
    split_ifs
    · rw [List.length_map]; exact entries_length_lt _ _ _
    · simp
  have hle (p) (j) : Join.total (block p) j ≤ n' * n := by
    refine (sum_le_card_nsmul _ _ n fun j _ => Nat.lt_succ_iff.mp (hcnt p j)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by rw [Fintype.card_fin]))
  let B := n' * n + 1
  have hnB : n + 1 ≤ B := Nat.succ_le_succ (Nat.le_mul_of_pos_left _ hn')
  have hB2 : B + m ≤ 2 ^ L ^ 2 := by
    have h1 : n' * n ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have h3 : 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.le_mul_of_pos_left _ h2
    calc B + m ≤ 2 ^ L * 2 ^ L * 2 ^ 2 := by simp only [B]; omega
      _ = 2 ^ (L + L + 2) := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  -- requested keys and lengths of the blocks
  have f0 : Fast L N (k + 2) src (a.pi (Fin n)) Prod.snd := by
    refine Fast.read ?_ Sum.inr fun _ _ => rfl
    rw [Code.size_pi, Fintype.card_fin]; exact Nat.mul_le_mul (by omega) ha
  have f0' : Fast L N (k + 2) src (rc.pi (Fin n')) Prod.fst := by
    refine Fast.read ?_ Sum.inl fun _ _ => rfl
    rw [Code.size_pi, Fintype.card_fin]; exact Nat.mul_le_mul (by omega) hr
  have f1 : Fast L N k src (κc.option.pi (Fin n')) fun p j => rk (p.1 j) :=
    (Fast.map (fun _ => hrk) (by rw [Fintype.card_fin]; omega)).wire_in (c := src) Function.Embedding.inl
      fun _ _ => rfl
  have f2 := (Fast.count (N := N) (J := Fin n') (n := n) (k := k + 1) hκo (hkey.mono_exp (by omega))
    (by rw [Fintype.card_fin]; omega)).comp (f0.pair f1)
  have hfin (n₀ : ℕ) (h : n₀ ≤ 2 ^ L ^ 2) : (Code.fin n₀ : Code q (Fin n₀)).size ≤ 1 * L ^ 2 := by
    rw [Code.size_fin, one_mul]; exact clog_le_pow h
  have g3 : Fast L 1 (k + 10) (κc.option.prod (Code.fin (n + 1))) (Code.fin (n + 1) : Code q (Fin (n + 1)))
      fun y => if y.1.isSome then y.2 else ⟨0, by omega⟩ := by
    have h1 : Fast L 1 (k + 3) (κc.option.prod (Code.fin (n + 1) : Code q (Fin (n + 1)))) κc.option
        Prod.fst :=
      Fast.read (by rwa [one_mul]) Sum.inl fun _ _ => rfl
    have h2 : Fast L 1 (2 + 2) (κc.option.prod (Code.fin (n + 1) : Code q (Fin (n + 1))))
        (Code.fin (n + 1) : Code q (Fin (n + 1))) Prod.snd :=
      Fast.read (hfin _ (by omega)) Sum.inr fun _ _ => rfl
    exact (Fast.ite (k := k + 5) ((hfin _ (by omega)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by omega)))) (h1.is_some.mono_exp (by omega)) (h2.mono_exp (by omega))
      ((Fast.const (hfin _ (by omega)) _).mono_exp (by omega))).mono_exp (by omega)
  have f3 : Fast L N (k + 130) src ((Code.fin (n + 1)).pi (Fin n')) fun p j =>
      ⟨(block p j).length, hcnt p j⟩ := by
    refine ((((f1.mono_exp (by omega : _ ≤ k + 125)).zip (f2.mono_exp (by omega))).map_comp
      (fun _ => g3.mono_exp (by omega)) (by rw [Fintype.card_fin]; omega)).mono_exp (by omega)).congr
      fun p => funext fun j => Fin.ext ?_
    simp only [block]
    split_ifs <;> simp
  -- the number of pairs up to the end of a block
  let w := Nat.clog q B
  have hBw : B ≤ q ^ w := Nat.le_pow_clog hq.out _
  have hwL : w ≤ L ^ 2 := clog_le_pow (by omega)
  have id_fin (n₀ : ℕ) (h : n₀ ≤ 2 ^ L ^ 2) :
      Fast L 1 (2 + 2) (Code.fin n₀) (Code.fin n₀ : Code q (Fin n₀)) fun y => y :=
    Fast.read (hfin _ h) id fun _ _ => rfl
  have g4 : Fast L 1 8 (Code.fin (n + 1)) (Code.num q w) fun y => Fin.castLE hBw (Fin.castLE hnB y) :=
    ((Fast.fin_cast (k := 2) (id_fin (n + 1) (by omega)) (by omega : B ≤ 2 ^ L ^ 2)
      fun _ => rfl).to_num).mono_exp (by omega)
  have f4 := f3.map_comp (fun _ => g4.mono_exp (by omega)) (by rw [Fintype.card_fin]; omega)
  have f5 := (Fast.scan_sum (N := N) (n := n') (c := Code.num q w) (k := 10)
    (by rw [Code.size_num]; exact hwL.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (Fast.add_num hwL) (by omega)).comp f4
  have f6 : Fast L N (k + 140) src ((Code.fin B).pi (Fin n'))
      fun p j => ⟨Join.total (block p) j, Nat.lt_succ_of_le (hle p j)⟩ := by
    refine (f5.mono_exp (by omega)).wire_out (c := (Code.fin B).pi (Fin n')) (Function.Embedding.refl _)
      fun p s => ?_
    refine congrFun (congrArg (Code.num q w).enc (Fin.ext ?_)) s.2
    rw [Join.val_sum, Nat.mod_eq_of_lt]
    · rfl
    · exact (Nat.lt_succ_of_le (hle p s.1)).trans_le hBw
  -- the number of the block of a slot
  have g7 : Fast L 1 8 (Code.fin B) (Code.fin (B + m) : Code q (Fin (B + m)))
      fun y => Fin.castLE (Nat.le_add_right B m) y :=
    (Fast.fin_cast (k := 2) (id_fin B (by omega)) hB2 fun _ => rfl).mono_exp (by omega)
  have f7 : Fast L N (k + 145) src ((Code.fin (n' + 1)).pi (Fin m))
      fun p i => ⟨#{j | Join.total (block p) j ≤ (i : ℕ)}, card_lt _ _⟩ := by
    have h1 : Fast L N 5 src ((Code.fin (B + m)).pi (Fin m)) fun _ i =>
        (⟨i, by have := i.2; omega⟩ : Fin (B + m)) :=
      Fast.const_array (k := 2) (by have := hfin _ hB2; rwa [one_mul] at this)
          (by rw [Fintype.card_fin]; omega) _
    exact ((Fast.rank_le (N := N) (J := Fin m) (n := n') (k := 8) (κc := (Code.fin (B + m) : Code q _))
      (((hfin _ hB2).trans (by rw [one_mul])).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      ((Fast.le_fin hB2).mono_exp (by omega)) g7 (by rw [Fintype.card_fin]; omega)).comp
      (f6.pair h1)).mono_exp (by omega)
  have hn'2 : n' + 1 ≤ 2 ^ L ^ 2 := two_pow_bound hL (by omega)
  have f8 := f7.map_comp (fun _ => (Fast.clamp hn' hn'2 (by omega : n' ≤ 2 ^ L ^ 2)).mono_exp (by omega))
    (by rw [Fintype.card_fin]; omega)
  -- the request, the prefix sum and the length of this block
  have f9 := (f0'.mono_exp (by omega : _ ≤ k + 141)).zip (f6.zip (f3.mono_exp (by omega)))
  have hQ : (rc.prod ((Code.fin B).prod (Code.fin (n + 1)))).size ≤ L ^ (k + 3) := by
    rw [Code.size_prod, Code.size_prod]
    have h1 := hfin B (by omega)
    have h2 := hfin (n + 1) (by omega)
    rw [one_mul] at h1 h2
    have h3 : L ^ k ≤ L ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : L ^ 2 ≤ L ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc rc.size + ((Code.fin B : Code q (Fin B)).size + (Code.fin (n + 1) : Code q (Fin (n + 1))).size)
        ≤ L ^ (k + 2) * 3 := by omega
      _ ≤ L ^ (k + 2) * L := Nat.mul_le_mul_left _ (by omega)
      _ = _ := (pow_succ _ _).symm
  have f10 := ((Fast.access (N := N) (J := Fin m) (n := n') hQ (by rw [Fintype.card_fin]; omega)).comp
    ((f9.mono_exp (by omega : _ ≤ k + 146)).pair f8)).mono_exp (by omega : _ ≤ k + 150)
  have hm : Fintype.card (Fin m) ≤ N := by rw [Fintype.card_fin]; omega
  -- the place in the block
  have f13 := (f10.arr_snd).map_comp (fun _ => (Fast.sub_nat (by omega : B ≤ 2 ^ L ^ 2)
    (by omega : n + 1 ≤ 2 ^ L ^ 2)).mono_exp (by omega)) hm
  have h14 : Fast L N 5 src ((Code.fin m : Code q (Fin m)).pi (Fin m)) fun _ i => i :=
    Fast.const_array (k := 2) (by have := hfin m (by omega); rwa [one_mul] at this) hm _
  have f14 := (((h14.mono_exp (by omega)).zip f13).map_comp (fun _ => (Fast.sub_nat
    (by omega : m ≤ 2 ^ L ^ 2) (by omega : B ≤ 2 ^ L ^ 2)).mono_exp (by omega)) hm).mono_exp
    (by omega : _ ≤ k + 155)
  -- the entry
  have f15 := (f10.arr_fst).map_comp (fun _ => hrk.mono_exp (by omega)) hm
  have f16 := ((Fast.nth (N := N) (J := Fin m) (n := n) (m := m) (k := k + 1)
    (ha.trans (Nat.pow_le_pow_right (by omega) (by omega))) hκo (hkey.mono_exp (by omega))
    (by rw [Fintype.card_fin]; omega) (by omega)).comp
    (f0.pair ((f15.mono_exp (by omega : _ ≤ k + 155)).zip f14))).mono_exp (by omega : _ ≤ k + 160)
  have f17 := ((f10.arr_fst).mono_exp (by omega : _ ≤ k + 160)).zip f16 |>.map_comp
    (fun _ => (Fast.map_mk ha hr).mono_exp (by omega)) hm
  -- blank slots
  have g18 : Fast L 1 13 (Code.fin (n' + 1)) (Code.bool (q := q)) fun y : Fin (n' + 1) =>
      decide ((y : ℕ) < n') :=
    ((Fast.lt_nat hn'2 hn'2).comp ((id_fin _ hn'2).pair (Fast.const (hfin _ hn'2)
      (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1))))).mono_exp (by omega)
  have f18 := f7.map_comp (fun _ => g18.mono_exp (by omega)) hm
  have g19 : Fast L 1 (k + 4) κc.option (Code.bool (q := q)) Option.isSome := by
    have h1 : Fast L 1 (k + 3) κc.option κc.option fun y => y := Fast.read (by rwa [one_mul]) id fun _ _ =>
        rfl
    exact h1.is_some.mono_exp (by omega)
  have f19 := f15.map_comp (fun _ => g19.mono_exp (by omega)) hm
  have g20 : Fast L 1 (k + 9) (((Code.bool (q := q)).prod Code.bool).prod (rc.prod a).option)
      (rc.prod a).option
      fun y => if y.1.1 && y.1.2 then y.2 else none := by
    have h1 : Fast L 1 (k + 5) (((Code.bool (q := q)).prod Code.bool).prod (rc.prod a).option)
        (Code.bool (q := q)) fun y => y.1.1 && y.1.2 :=
      ((Fast.small (a := (Code.bool (q := q)).prod Code.bool) (b := (Code.bool (q := q))) (fun y =>
          y.1 && y.2)
        (by simp)).wire_in (c := ((Code.bool (q := q)).prod Code.bool).prod (rc.prod a).option)
        Function.Embedding.inl fun _ _ => rfl).mono_exp (by omega)
    have h2 : Fast L 1 (k + 2 + 2) (((Code.bool (q := q)).prod Code.bool).prod (rc.prod a).option)
        (rc.prod a).option Prod.snd := Fast.read (by rwa [one_mul]) Sum.inr fun _ _ => rfl
    exact Fast.ite (k := k + 5) (by
      rw [one_mul]; exact hout.trans (Nat.pow_le_pow_right (by omega) (by omega))) h1 (h2.mono_exp (by omega))
      (Fast.const (k := k + 2) (by rwa [one_mul]) none)
  have f20 := (((f18.mono_exp (by omega : _ ≤ k + 160)).zip (f19.mono_exp (by omega))).mono_exp
    (by omega : _ ≤ k + 170)).zip (f17.mono_exp (by omega)) |>.map_comp (fun _ => g20.mono_exp (by omega)) hm
  -- the flag
  have f21 : Fast L N (k + 140) src (Code.fin B : Code q (Fin B)) fun p =>
      ⟨Join.total (block p) ⟨n' - 1, by omega⟩, Nat.lt_succ_of_le (hle p _)⟩ :=
    f6.wire_out ⟨fun t => (⟨n' - 1, by omega⟩, t), fun _ _ h => (Prod.mk.inj h).2⟩ fun _ _ => rfl
  have hm2 : m + 1 ≤ 2 ^ L ^ 2 := two_pow_bound hL (by omega)
  have hN1 : 1 ≤ N := by omega
  have f22 := (Fast.le_nat (N := N) (by omega : B ≤ 2 ^ L ^ 2) hm2).comp (f21.pair
    (Fast.const (k := 2) ((hfin _ hm2).trans (Nat.mul_le_mul_right _ hN1))
        (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))))
  refine ((f22.pair f20).mono_exp (by omega)).congr fun p => Prod.ext ?_ (funext fun i => ?_)
  · -- the number of pairs
    refine decide_eq_decide.mpr ?_
    have h1 : (matchList rk key p.1 p.2).length = Join.total (block p) ⟨n' - 1, by omega⟩ := by
      rw [hlist, List.length_flatten, List.map_ofFn, List.sum_ofFn, Join.total,
        show Iic (⟨n' - 1, by omega⟩ : Fin n') = univ by
          ext j; simp only [mem_Iic, Fin.le_def, mem_univ, iff_true]; have := j.2; omega]
      rfl
    rw [h1]
  · -- the pairs
    have h1 (j₀ : Fin n') (hj : clampFin hn' #{j | Join.total (block p) j ≤ (i : ℕ)} = j₀) :
        (matchList rk key p.1 p.2)[(i : ℕ)]? =
          if (decide (#{j | Join.total (block p) j ≤ (i : ℕ)} < n') && (rk (p.1 j₀)).isSome) = true then
            ((entries key p.2 (rk (p.1 j₀)))[(i : ℕ) - (Join.total (block p) j₀ - (block p j₀).length)]?).map
              (Prod.mk (p.1 j₀)) else none := by
      rw [hlist, Join.getElem?_flatten]
      by_cases h : #{j | Join.total (block p) j ≤ (i : ℕ)} < n'
      · rw [clampFin_of_lt hn' h] at hj
        rw [dif_pos h, hj, decide_eq_true h, Bool.true_and]
        by_cases h2 : (rk (p.1 j₀)).isSome = true
        · rw [if_pos h2]
          have h3 : block p j₀ = (entries key p.2 (rk (p.1 j₀))).map (Prod.mk (p.1 j₀)) := if_pos h2
          rw [h3, List.getElem?_map]
        · rw [if_neg h2]
          have h3 : block p j₀ = [] := if_neg h2
          rw [h3]; rfl
      · rw [dif_neg h, decide_eq_false h, Bool.false_and, if_neg Bool.false_ne_true]
    exact h1 _ rfl

end Circuits

end GibbsDepth
