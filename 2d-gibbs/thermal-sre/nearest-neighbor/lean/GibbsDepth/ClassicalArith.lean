import GibbsDepth.ClassicalJoin
import GibbsDepth.ClassicalGroups
import Mathlib.Data.List.ReduceOption

/-!
# Arithmetic with constants, optional values and sorted lists in classical circuits

* `Fast.absorb`: a small number of records is absorbed in the exponent.
* `Fast.sum_all`: the sum of all entries of an array. `Fast.digit_sum`: a sum of functions of the single
  letters of a number.
* `Fast.mul_const`, `Fast.divMod_const`, `Fast.div_const`, `Fast.mod_const`: products with a constant,
  quotients and remainders for a constant divisor (not necessarily a power of `q`).
* `Fast.option_getD`, `Fast.option_elim`, `Fast.option_bind`, `Fast.option_map`, `Fast.option_join`:
  functions of optional values.
* `ListSort.eq_of_pairwise_of_filter`: a list that is sorted by a key is determined by its sublists for the
  values of the key. `ListSort.getElem?_reduceOption`: an array with the blanks at the end contains the
  list of its entries.
-/

noncomputable section
open Matrix Finset

namespace GibbsDepth
open WordPhase (synthDepth synthDepth_mono one_ne_zero_letter)
open Scan

section Division
variable {q : ℕ} [NeZero q] {α β M : Type*} {a : Code q α} {b : Code q β} {L N k j m n W : ℕ}
    [hL : LogScale q L]

include hL in
/-- A small number of records is absorbed in the exponent. -/
theorem Fast.absorb {f : α → β} (h : Fast L N k a b f) (hN : N ≤ L ^ j) : Fast L 1 (k + j) a b f := by
  have h1 := LogScale.le q L
  refine Runs.mono h (Nat.pow_le_pow_right (by omega) (by omega)) ?_
  rw [one_mul, pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ hN

omit hL in
theorem LogScale.letters_le [LogScale q L] : q ≤ L := by
  refine le_trans ?_ (LogScale.synth_le (q := q) (L := L))
  have hq := NeZero.pos q
  have h1 : 1 ≤ 144 * q ^ 2 := by have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq; omega
  calc q ≤ 144 * q ^ 2 := by nlinarith
    _ = (144 * q ^ 2) ^ 1 := (pow_one _).symm
    _ ≤ (144 * q ^ 2) ^ 16 := Nat.pow_le_pow_right h1 (by norm_num)

/-- The sum of all entries. -/
theorem Fast.sum_all [Records L N] [AddCommMonoid M] {c : Code q M} (hc : c.size ≤ L ^ k)
    (h : Fast L 1 k (c.prod c) c fun p => p.1 + p.2) (hn : n ≤ N) :
    Fast L N (k + 8) (c.pi (Fin n)) c fun x => ∑ i, x i := by
  have hN : 1 ≤ N := Records.pos (L := L)
  rcases n with _ | n
  · exact ((Fast.const (hc.trans (Nat.le_mul_of_pos_left _ hN)) 0).mono_exp (by omega)).congr fun x => by simp
  · refine (Fast.scan_sum hc h hn).wire_out ⟨fun j => (Fin.last n, j), fun _ _ h => (Prod.mk.inj h).2⟩
      fun x j => ?_
    change c.enc _ j = c.enc (∑ i ∈ Iic (Fin.last n), x i) j
    congr 2
    ext i
    simp [Fin.le_last]

variable [hq : Fact (2 ≤ q)]

/-- A sum of functions of the single letters of a number. -/
theorem Fast.digit_sum (hm : m ≤ L) (hW : W ≤ L) (f : Fin m → Fin q → Fin (q ^ W)) :
    Fast L 1 20 (Code.num q m) (Code.num q W) fun x => ∑ i, f i ((Code.num q m).enc x i) := by
  have h1 := LogScale.le q L
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact ((Fast.const (k := 1) (by simpa using hW) 0).mono_exp (by omega)).congr fun x => by simp
  haveI : Records L m := ⟨hm0, hm.trans Nat.lt_two_pow_self.le⟩
  have h2 : Fast L m (1 + 3) (Code.num q m) ((Code.num q W).pi (Fin m))
      fun x i => f i ((Code.num q m).enc x i) := by
    refine Fast.digitwise (c := 1) (by norm_num) (fun s _ => s.1)
      (fun s u => (Code.num q W).enc (f s.1 (u 0)) s.2) ?_ fun _ _ => rfl
    rw [Code.size_pi, Code.size_num, Fintype.card_fin, pow_one]
    exact Nat.mul_le_mul_left _ hW
  have h3 := (Fast.sum_all (N := m) (n := m) (k := 9) (c := Code.num q W)
    (by rw [Code.size_num]; calc W ≤ L ^ 1 := by simpa using hW
          _ ≤ L ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num))
    (Fast.add_num (k := 1) (by simpa using hW)) le_rfl).comp h2
  exact (h3.absorb (j := 1) (by simpa using hm)).mono_exp (by omega)

omit hq in
/-- The value of a number is the sum over its letters. -/
theorem num_sum (x : Fin (q ^ m)) : (x : ℕ) = ∑ i : Fin m, ((Code.num q m).enc x i : ℕ) * q ^ (i : ℕ) := by
  have h := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm x)
  rwa [Equiv.apply_symm_apply] at h

/-- Multiplication with a constant, modulo `q ^ W`. -/
theorem Fast.mul_const (hm : m ≤ L) (hW : W ≤ L) (c : ℕ) :
    Fast L 1 20 (Code.num q m) (Code.num q W) fun x =>
      ⟨(x : ℕ) * c % q ^ W, Nat.mod_lt _ (Nat.pow_pos (NeZero.pos q))⟩ := by
  refine (Fast.digit_sum hm hW fun i u => ⟨(u : ℕ) * q ^ (i : ℕ) * c % q ^ W,
    Nat.mod_lt _ (Nat.pow_pos (NeZero.pos q))⟩).congr fun x => Fin.ext ?_
  rw [Join.val_sum]
  simp only
  rw [← Finset.sum_nat_mod, ← sum_mul, ← num_sum]

/-- One step of a division: subtract the divisor once, if possible, and count. -/
def divStep (D : ℕ) {Q : ℕ} [NeZero Q] (p : Fin Q × Fin Q) : Fin Q × Fin Q :=
  if D ≤ (p.2 : ℕ) then (p.1 + 1, p.2 + -Fin.ofNat Q D) else p

omit [NeZero q] hq in
/-- The state after `t` steps of a division of `y`, with the counter `c` at the beginning. -/
theorem divStep_iterate {D Q : ℕ} [NeZero Q] (hD : 0 < D) (hQ : D < Q) {c y : ℕ} (h : c + y / D < Q)
    (t : ℕ) (p : Fin Q × Fin Q) (h1 : (p.1 : ℕ) = c) (h2 : (p.2 : ℕ) = y) :
    ((((divStep D)^[t] p).1 : Fin Q) : ℕ) = c + min t (y / D) ∧
      ((((divStep D)^[t] p).2 : Fin Q) : ℕ) = y - min t (y / D) * D := by
  induction t with
  | zero => simp [h1, h2]
  | succ t ih =>
    obtain ⟨i1, i2⟩ := ih
    rw [Function.iterate_succ_apply']
    set r := (divStep D)^[t] p
    have h3 : y / D * D ≤ y := Nat.div_mul_le_self y D
    have h4 : y < (y / D + 1) * D := by
      have := Nat.lt_div_mul_add (a := y) hD
      rw [add_mul, one_mul]; exact this
    by_cases ht : t < y / D
    · have e1 : min t (y / D) = t := min_eq_left ht.le
      have e2 : min (t + 1) (y / D) = t + 1 := min_eq_left ht
      rw [e1] at i1 i2
      have h5 : (t + 1) * D ≤ y / D * D := Nat.mul_le_mul_right D ht
      rw [add_mul, one_mul] at h5
      have h6 : D ≤ (r.2 : ℕ) := by rw [i2]; omega
      rw [divStep, if_pos h6, e2]
      dsimp only
      constructor
      · rw [Fin.val_add, i1, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [← sub_eq_add_neg, Fin.sub_val_of_le, i2, Fin.val_ofNat, Nat.mod_eq_of_lt hQ, add_mul, one_mul]
        · omega
        · rw [Fin.le_def, Fin.val_ofNat, Nat.mod_eq_of_lt hQ]; exact h6
    · have e1 : min t (y / D) = y / D := min_eq_right (by omega)
      have e2 : min (t + 1) (y / D) = y / D := min_eq_right (by omega)
      rw [e1] at i1 i2
      have h6 : ¬ D ≤ (r.2 : ℕ) := by
        rw [i2]; rw [add_mul, one_mul] at h4; omega
      rw [divStep, if_neg h6, e2]
      exact ⟨i1, i2⟩

/-- **Division by a constant**, with remainder. -/
theorem Fast.divMod_const (hm : m ≤ L) {D : ℕ} (hD : 0 < D) :
    Fast L 1 30 (Code.num q m) ((Code.num q m).prod (Code.num q m)) fun x =>
      (⟨x / D, (Nat.div_le_self _ _).trans_lt x.2⟩, ⟨x % D, (Nat.mod_le _ _).trans_lt x.2⟩) := by
  have h1 := LogScale.le q L
  have hm1 : m ≤ L ^ 1 := by simpa using hm
  have hs : (Code.num q m).size ≤ 1 * L ^ 1 := by simpa using hm
  have hid : Fast L 1 3 (Code.num q m) (Code.num q m) fun x => x := Fast.read hs id fun _ _ => rfl
  by_cases hDQ : q ^ m ≤ D
  · refine (((Fast.const hs 0).pair hid).mono_exp (by omega)).congr fun x => ?_
    have h2 := x.2.trans_le hDQ
    exact Prod.ext (Fin.ext (by simp [Nat.div_eq_of_lt h2])) (Fin.ext (Nat.mod_eq_of_lt h2))
  push Not at hDQ
  have hq0 := NeZero.pos q
  have hlt (i : Fin m) (u : Fin q) (r : ℕ) (hr : r ≤ q ^ (i : ℕ)) : (u : ℕ) * r < q ^ m := by
    calc (u : ℕ) * r ≤ u * q ^ (i : ℕ) := Nat.mul_le_mul_left _ hr
      _ < q * q ^ (i : ℕ) := Nat.mul_lt_mul_of_pos_right u.2 (Nat.pow_pos hq0)
      _ = q ^ ((i : ℕ) + 1) := (pow_succ' _ _).symm
      _ ≤ q ^ m := Nat.pow_le_pow_right hq0 i.2
  -- the quotients and the remainders of the powers of `q`
  let A (x : Fin (q ^ m)) : Fin (q ^ m) := ∑ i : Fin m, ⟨((Code.num q m).enc x i : ℕ) * (q ^ (i : ℕ) / D),
    hlt i _ _ (Nat.div_le_self _ _)⟩
  let Y (x : Fin (q ^ m)) : Fin (q ^ m) := ∑ i : Fin m, ⟨((Code.num q m).enc x i : ℕ) * (q ^ (i : ℕ) % D),
    hlt i _ _ (Nat.mod_le _ _)⟩
  have hA : Fast L 1 20 (Code.num q m) (Code.num q m) A :=
    Fast.digit_sum hm hm fun i u => ⟨(u : ℕ) * (q ^ (i : ℕ) / D), hlt i _ _ (Nat.div_le_self _ _)⟩
  have hY : Fast L 1 20 (Code.num q m) (Code.num q m) Y :=
    Fast.digit_sum hm hm fun i u => ⟨(u : ℕ) * (q ^ (i : ℕ) % D), hlt i _ _ (Nat.mod_le _ _)⟩
  -- one step
  have hstep : Fast L 1 16 ((Code.num q m).prod (Code.num q m)) ((Code.num q m).prod (Code.num q m))
      (divStep D) := by
    have f1 : Fast L 1 3 ((Code.num q m).prod (Code.num q m)) (Code.num q m) Prod.fst :=
      Fast.read hs Sum.inl fun _ _ => rfl
    have f2 : Fast L 1 3 ((Code.num q m).prod (Code.num q m)) (Code.num q m) Prod.snd :=
      Fast.read hs Sum.inr fun _ _ => rfl
    have t1 := ((Fast.le_const_num (N := 1) hm1 (⟨D - 1, by omega⟩ : Fin (q ^ m))).comp f2).not
    have t2 := (Fast.add_const_num (N := 1) hm1 1).comp f1
    have t3 := (Fast.add_const_num (N := 1) hm1 (-Fin.ofNat (q ^ m) D)).comp f2
    have hs2 : ((Code.num q m).prod (Code.num q m)).size ≤ 1 * L ^ 12 := by
      rw [Code.size_prod, Code.size_num, one_mul]
      calc m + m ≤ L * L := by nlinarith
        _ = L ^ 2 := (sq L).symm
        _ ≤ L ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have t4 : Fast L 1 12 ((Code.num q m).prod (Code.num q m)) ((Code.num q m).prod (Code.num q m)) fun p =>
        p :=
      (Fast.read (k := 2) (by
        rw [Code.size_prod, Code.size_num, one_mul, sq]; nlinarith) id fun _ _ => rfl).mono_exp (by omega)
    refine (Fast.ite (k := 12) hs2 (t1.mono_exp (by omega)) ((t2.pair t3).mono_exp (by omega)) t4).congr
      fun p => ?_
    rw [divStep]
    refine if_congr ?_ rfl rfl
    simp only [Fin.le_def, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have hloop := Fast.loop (g := fun t x => (divStep D)^[t] (A x, Y x)) (step := fun _ p => divStep D p.2)
    (n := m * q) (k' := 2) (by rw [sq]; exact Nat.mul_le_mul hm (LogScale.letters_le (q := q)))
    (hA.pair hY) (fun _ _ => hstep.wire_in (c := (Code.num q m).prod ((Code.num q m).prod (Code.num q m)))
      Function.Embedding.inr fun _ _ => rfl) fun t _ x => Function.iterate_succ_apply' _ _ _
  refine (hloop.mono_exp (by omega)).congr fun x => ?_
  -- the values
  have e : (x : ℕ) = D * (∑ i : Fin m, ((Code.num q m).enc x i : ℕ) * (q ^ (i : ℕ) / D)) +
      ∑ i : Fin m, ((Code.num q m).enc x i : ℕ) * (q ^ (i : ℕ) % D) := by
    conv_lhs => rw [num_sum x]
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Nat.div_add_mod (q ^ (i : ℕ)) D]
    ring
  set a' := ∑ i : Fin m, ((Code.num q m).enc x i : ℕ) * (q ^ (i : ℕ) / D) with ha'
  set y := ∑ i : Fin m, ((Code.num q m).enc x i : ℕ) * (q ^ (i : ℕ) % D) with hy'
  have hx := x.2
  have hyx : y ≤ x := by rw [e]; exact Nat.le_add_left _ _
  have hax : a' ≤ x := by
    rw [e]; exact (Nat.le_mul_of_pos_left _ hD).trans (Nat.le_add_right _ _)
  have hAv : (A x : ℕ) = a' := by
    rw [Join.val_sum]; exact Nat.mod_eq_of_lt (hax.trans_lt hx)
  have hYv : (Y x : ℕ) = y := by
    rw [Join.val_sum]; exact Nat.mod_eq_of_lt (hyx.trans_lt hx)
  have hdiv : (x : ℕ) / D = a' + y / D := by rw [e, Nat.mul_add_div hD]
  have hmod : (x : ℕ) % D = y % D := by rw [e, Nat.mul_add_mod]
  have hT : y / D ≤ m * q := by
    refine Nat.div_le_of_le_mul ?_
    calc y ≤ ∑ _i : Fin m, q * D := sum_le_sum fun i _ =>
          Nat.mul_le_mul (Fin.is_lt _).le (Nat.mod_lt _ hD).le
      _ = D * (m * q) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  obtain ⟨r1, r2⟩ := divStep_iterate hD hDQ (c := a') (y := y)
    (by rw [← hdiv]; exact (Nat.div_le_self _ _).trans_lt hx) (m * q) (A x, Y x) hAv hYv
  rw [min_eq_right hT] at r1 r2
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · rw [r1]; exact hdiv
  · rw [r2]; change (x : ℕ) % D = _
    rw [hmod, Nat.mod_def, mul_comm]

theorem Fast.div_const (hm : m ≤ L) {D : ℕ} (hD : 0 < D) : Fast L 1 30 (Code.num q m) (Code.num q m)
    fun x => ⟨x / D, (Nat.div_le_self _ _).trans_lt x.2⟩ := (Fast.divMod_const hm hD).fst

theorem Fast.mod_const (hm : m ≤ L) {D : ℕ} (hD : 0 < D) : Fast L 1 30 (Code.num q m) (Code.num q m)
    fun x => ⟨x % D, (Nat.mod_le _ _).trans_lt x.2⟩ := (Fast.divMod_const hm hD).snd

end Division


section Options
variable {q : ℕ} [NeZero q] [hq : Fact (2 ≤ q)] {α β γ : Type*} {a : Code q α} {b : Code q β} {c : Code q γ}
  {L N k n : ℕ} [LogScale q L] [Records L N]

omit [Records L N] in
/-- An optional value with a default. -/
theorem Fast.option_getD (hb : b.size ≤ L ^ k) (y₀ : β) : Fast L 1 (k + 3) b.option b fun o => o.getD y₀ := by
  have h := one_ne_zero_letter hq.out
  refine Fast.digitwise (c := 2) (by norm_num) (fun j => ![.inl (), .inr j])
    (fun j u => if u 0 = 1 then u 1 else b.enc y₀ j) (by rwa [one_mul]) fun o j => ?_
  rcases o with _ | y <;> simp [h.symm]

omit [Records L N] in
/-- A function of an optional value. The value on `none` is given separately. -/
theorem Fast.option_elim {g : β → γ} (hb : b.size ≤ L ^ k) (hc : c.size ≤ L ^ k) (hg : Fast L 1 k b c g)
    (z : γ) :
    Fast L 1 (k + 9) b.option c fun o => o.elim z g := by
  have hL := LogScale.le q L
  have hc' : c.size ≤ 1 * L ^ k := by rwa [one_mul]
  rcases isEmpty_or_nonempty β with he | ⟨⟨y₀⟩⟩
  · exact ((Fast.const hc' z).mono_exp (by omega)).congr fun o => by
      rcases o with _ | y
      · rfl
      · exact he.elim y
  · have h1 : Fast L 1 (k + 3) b.option b.option fun o => o := by
      refine Fast.read (k := k + 1) ?_ id fun _ _ => rfl
      rw [one_mul]; exact Code.size_option_le hb
    have h2 := hg.comp (Fast.option_getD hb y₀)
    refine ((Fast.ite (k := k + 5) (hc'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (by omega)))) (h1.is_some.mono_exp (by omega)) (h2.mono_exp (by omega))
      ((Fast.const hc' z).mono_exp (by omega))).mono_exp (by omega)).congr fun o => ?_
    rcases o with _ | y <;> rfl

omit [Records L N] in
theorem Fast.option_bind {g : β → Option γ} (hb : b.size ≤ L ^ k) (hc : c.size ≤ L ^ k)
    (hg : Fast L 1 k b c.option g) : Fast L 1 (k + 10) b.option c.option fun o => o.bind g := by
  have hL := LogScale.le q L
  refine ((Fast.option_elim (k := k + 1) (hb.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (Code.size_option_le hc) (hg.mono_exp (by omega)) none).mono_exp (by omega)).congr fun o => ?_
  rcases o with _ | y <;> rfl

omit [Records L N] in
theorem Fast.option_map {g : β → γ} (hb : b.size ≤ L ^ k) (hc : c.size ≤ L ^ k) (hg : Fast L 1 k b c g) :
    Fast L 1 (k + 14) b.option c.option fun o => o.map g := by
  have hL := LogScale.le q L
  refine ((Fast.option_bind (k := k + 4) (hb.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (hc.trans (Nat.pow_le_pow_right (by omega) (by omega))) (hg.mk_some.mono_exp (by omega))).mono_exp
      (by omega)).congr fun o => ?_
  rcases o with _ | y <;> rfl

omit [LogScale q L] [Records L N] in
/-- An optional optional value. -/
theorem Fast.option_join {f : α → Option (Option β)} (h : Fast L N k a b.option.option f) :
    Fast L N k a b.option fun x => (f x).join :=
  h.wire_out Function.Embedding.inr fun x j => by rcases f x with _ | v <;> rfl

end Options

/-! ### Sorted lists -/

namespace ListSort
variable {α κ : Type*} {key : α → κ}

/-- **Uniqueness of stable sorting.** A list that is sorted by a key is determined by its sublists for the
values of the key. -/
theorem eq_of_pairwise_of_filter [LinearOrder κ] {l₁ l₂ : List α} (h₁ : l₁.Pairwise fun x y => key x ≤ key y)
    (h₂ : l₂.Pairwise fun x y => key x ≤ key y)
    (h : ∀ k, (l₁.filter fun x => key x = k) = l₂.filter fun x => key x = k) : l₁ = l₂ := by
  have hmem {l l' : List α} (h : ∀ k, (l.filter fun x => key x = k) = l'.filter fun x => key x = k) (z : α)
      (hz : z ∈ l) : z ∈ l' := by
    have : z ∈ l.filter fun x => key x = key z := List.mem_filter.mpr ⟨hz, by simp⟩
    rw [h] at this
    exact (List.mem_filter.mp this).1
  induction l₁ generalizing l₂ with
  | nil =>
    rcases l₂ with _ | ⟨y, l₂⟩
    · rfl
    · exact absurd (hmem (fun k => (h k).symm) y (by simp)) (by simp)
  | cons x l₁ ih =>
    rcases l₂ with _ | ⟨y, l₂⟩
    · exact absurd (hmem h x (by simp)) (by simp)
    · obtain ⟨a1, a2⟩ := List.pairwise_cons.mp h₁
      obtain ⟨b1, b2⟩ := List.pairwise_cons.mp h₂
      have hxy : key x ≤ key y := by
        rcases List.mem_cons.mp (hmem (fun k => (h k).symm) y (by simp)) with e | e
        · rw [e]
        · exact a1 y e
      have hyx : key y ≤ key x := by
        rcases List.mem_cons.mp (hmem h x (by simp)) with e | e
        · rw [e]
        · exact b1 x e
      have hk := le_antisymm hxy hyx
      have h3 := h (key x)
      rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp [hk])] at h3
      obtain ⟨rfl, h4⟩ := List.cons.inj h3
      refine congrArg _ (ih a2 b2 fun k => ?_)
      by_cases hkx : key x = k
      · rw [← hkx]; exact h4
      · have h5 := h k
        rwa [List.filter_cons_of_neg (by simpa using hkx), List.filter_cons_of_neg (by simpa using hkx)] at h5

theorem reduceOption_filter [DecidableEq κ] (l : List (Option α)) (k : κ) :
    (l.reduceOption.filter fun x => key x = k) =
      (l.filter fun o => o.map key = some k).reduceOption := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rcases o with _ | x
    · rw [List.reduceOption_cons_of_none, List.filter_cons_of_neg (by simp), ih]
    · rw [List.reduceOption_cons_of_some, List.filter_cons, List.filter_cons]
      by_cases hx : key x = k
      · simp only [hx, decide_true, Option.map_some, if_true, List.reduceOption_cons_of_some, ih]
      · simp only [hx, decide_false, Option.map_some, Option.some.injEq, Bool.false_eq_true, if_false, ih]

/-- If the blanks are at the end, the array contains the list of the other entries. -/
theorem getElem?_reduceOption {l : List (Option α)} (h : l.Pairwise fun x y =>
    y.isSome = true → x.isSome = true)
    (i : ℕ) : l.reduceOption[i]? = l[i]?.join := by
  induction l generalizing i with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rcases o with _ | x
    · have h3 : ∀ y ∈ l, y = none := fun y hy => by
        rcases y with _ | y
        · rfl
        · exact absurd (h1 _ hy rfl) (by simp)
      have h4 : l.reduceOption = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro y hy
        have := h3 _ (List.reduceOption_mem_iff.mp hy)
        cases this
      rw [List.reduceOption_cons_of_none, h4]
      rcases hi : (none :: l)[i]? with _ | y
      · simp
      · have h5 := List.mem_of_getElem? hi
        rcases List.mem_cons.mp h5 with rfl | h5
        · simp
        · rw [h3 y h5]; simp
    · rcases i with _ | i
      · rfl
      · simpa using ih h2 i

end ListSort

end GibbsDepth
