import GibbsDepth.ExecCells
import GibbsDepth.ClassicalArith

/-!
# The classical data of the regions

The circuits of the regions (`Exec.RegionCircuitsPoly`) need classical data of the key: the used slots, the
translate `tr`, the items of the cells with their numbers, and the exponents. They are computed here by the
classical circuits of `ClassicalFast`, as functions of the key `κ : Word (KeyDigits m b S) q`; the slots
are `usedSlots κ`.

**Small numbers.** All numbers are written with `W` letters (`Code.num q W`, see `Setup.NumBound`). The
cell of a coordinate is computed without the large numbers `L` and `D` (`Setup.cellAt`,
`Setup.cellIdx_eq_cellAt`).

**Items.** `Setup.itemList W τ h ρ s` lists the items of all cells of the region `ρ`: the cells in the
order of `cellList h ρ` (lexicographic), and in every cell its items in their order (`Setup.items`). An
entry (`Item`) has the slot, the cell, its number `pos` in the cell, the number `len` of items of the cell,
the separator flag of `Setup.step`, the crossing flag and the coordinates of the site.

Main results, all `Fast` (see `ClassicalFast`) on the input `Code.word q (KeyDigits m b S)`:
* `Setup.fast_tr`: the translate `tr (usedSlots κ)`.
* `Setup.fast_regionItems`: the array `j ↦ (itemList …)[j]?` of length `4 m`.
* `Setup.fast_cellItem`, `Setup.fast_cellLen`: for cells given by an array of constants, the item with the
  number `nCut * chunk D + t` and the number of items.
* `Setup.fast_valid`, `Setup.fast_padExp`, `Setup.fast_crossSlots`, `Setup.fast_slotPos`.
-/

noncomputable section
open Finset

namespace GibbsDepth

/-- A natural number as a number with `W` letters (modulo `q ^ W`). -/
def numOf (q W n : ℕ) [NeZero q] : Fin (q ^ W) := ⟨n % q ^ W, Nat.mod_lt _ (Nat.pow_pos (NeZero.pos q))⟩

theorem val_numOf {q W n : ℕ} [NeZero q] (h : n < q ^ W) : (numOf q W n : ℕ) = n := Nat.mod_eq_of_lt h

/-- The code of the numbers. -/
abbrev numCode (q W : ℕ) [NeZero q] : Code q (Fin (q ^ W)) := Code.num q W

namespace Exec

/-! ### Geometry in small numbers -/

namespace Setup
variable {L q a b S e : ℕ} [NeZero L] [NeZero q] (𝒟 : Setup L q a b S e)

/-- The cell of the coordinate `u' - S` on the cycle, for the translate with `t' = τ * stride S + S`. Only
small numbers are compared with `u'` and `t'`. -/
def cellAt (u' t' : ℕ) : ℕ :=
  if L ≤ 𝒟.D + S then 0 else
    min (if t' ≤ u' ∧ L - 𝒟.D ≤ u' - t' then (u' - t' - (L - 𝒟.D)) / 𝒟.D
      else u' / 𝒟.D + if t' ≤ u' % 𝒟.D then 1 else 0) (L / 𝒟.D - 1)

theorem two_S_lt_D (hD : shifts S * stride S ≤ 𝒟.D) : 2 * S + 2 ≤ 𝒟.D := by
  have h1 : 1 ≤ shifts S := by
    unfold shifts winCard; have := Nat.one_le_pow 2 (2 * S + 1) (by omega); omega
  have : stride S ≤ 𝒟.D := le_trans (Nat.le_mul_of_pos_left _ h1) hD
  unfold stride at this; omega

theorem tau_stride_le {τ : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S) :
    τ * stride S + stride S ≤ 𝒟.D := by
  have : (τ + 1) * stride S ≤ shifts S * stride S := Nat.mul_le_mul_right _ hτ
  rw [add_mul, one_mul] at this; omega

/-- The quotient of `u' + D - t'` by `D`. -/
theorem add_sub_div {u' t' D : ℕ} (hD : 0 < D) (ht : t' ≤ D) :
    (u' + D - t') / D = u' / D + if t' ≤ u' % D then 1 else 0 := by
  have h1 := Nat.div_add_mod u' D
  have h2 := Nat.mod_lt u' hD
  have e : u' + D - t' = (u' % D + D - t') + D * (u' / D) := by omega
  rw [e, Nat.add_mul_div_left _ _ hD, add_comm]
  congr 1
  split_ifs with h
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

/-- The common computation of the cells. -/
theorem cellIdx_aux {u' t' x : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (ht : S ≤ t') (ht' : t' ≤ 𝒟.D)
    (hu : u' < L + 2 * S) (hx : S + 𝒟.D < L → x % L = (u' + 𝒟.D - t') % L) :
    min (x % L / 𝒟.D) (𝒟.nCells - 1) = 𝒟.cellAt u' t' := by
  have h2 := 𝒟.two_S_lt_D hD
  have hD0 : 0 < 𝒟.D := by omega
  unfold cellAt nCells
  by_cases h0 : L ≤ 𝒟.D + S
  · rw [if_pos h0]
    have : L / 𝒟.D ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hD0]; omega
    rw [max_eq_left this, Nat.sub_self, Nat.min_zero]
  rw [if_neg h0]
  have hLD : 1 ≤ L / 𝒟.D := (Nat.one_le_div_iff hD0).mpr (by omega)
  rw [max_eq_right hLD, hx (by omega)]
  congr 1
  by_cases h1 : t' ≤ u' ∧ L - 𝒟.D ≤ u' - t'
  · rw [if_pos h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    congr 1; omega
  · rw [if_neg h1, Nat.mod_eq_of_lt (by omega), add_sub_div hD0 ht']

theorem cellIdx_lowEnd {τ u : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S) (hu : u < L) :
    𝒟.cellIdx τ (𝒟.lowEnd u) = 𝒟.cellAt u (τ * stride S + S) := by
  have h1 := 𝒟.tau_stride_le hD hτ
  have h3 : stride S = 2 * S + 2 := rfl
  refine 𝒟.cellIdx_aux hD (by omega) (by omega) (by omega) fun hSL => ?_
  unfold lowEnd
  rw [Nat.mod_eq_of_lt (show S < L by omega)]
  rw [show (u + (L - S)) % L + 𝒟.D - τ * stride S = (u + (L - S)) % L + (𝒟.D - τ * stride S) by omega,
    Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show u + (L - S) + (𝒟.D - τ * stride S) =
      (u + 𝒟.D - (τ * stride S + S)) + L by omega, Nat.add_mod_right]

theorem cellIdx_eq_cellAt {τ u : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S) (hu : u < L) :
    𝒟.cellIdx τ u = 𝒟.cellAt (u + S) (τ * stride S + S) := by
  have h1 := 𝒟.tau_stride_le hD hτ
  have h3 : stride S = 2 * S + 2 := rfl
  exact 𝒟.cellIdx_aux hD (by omega) (by omega) (by omega) fun _ => by congr 1; omega

theorem cellIdx_highEnd {τ u : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S) (hu : u < L) :
    𝒟.cellIdx τ (𝒟.highEnd u) = 𝒟.cellAt (u + 2 * S) (τ * stride S + S) := by
  have h1 := 𝒟.tau_stride_le hD hτ
  have h3 : stride S = 2 * S + 2 := rfl
  refine 𝒟.cellIdx_aux hD (by omega) (by omega) (by omega) fun hSL => ?_
  unfold highEnd
  rw [show (u + S) % L + 𝒟.D - τ * stride S = (u + S) % L + (𝒟.D - τ * stride S) by omega,
    Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

/-- The coordinates of the site of a slot, from the digits of its record. -/
theorem pos_eq (x : Slot b S q) : 𝒟.pos x =
    (digitNum (fun i => x (.inl (𝒟.px i))) % L, digitNum (fun i => x (.inl (𝒟.py i))) % L) := by
  simp [pos, coord, site, readSite, digitSite, ZMod.val_natCast]

/-- The cells of the low ends of the window about a position. -/
def lowCell (τ : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (𝒟.cellIdx τ (𝒟.lowEnd p.1), 𝒟.cellIdx τ (𝒟.lowEnd p.2))

/-- The cells of the high ends of the window about a position. -/
def highCell (τ : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (𝒟.cellIdx τ (𝒟.highEnd p.1), 𝒟.cellIdx τ (𝒟.highEnd p.2))

/-- The cells that the window about a position meets, without repetitions. -/
def corner (τ : ℕ) (p : ℕ × ℕ) : Fin 4 → Option (ℕ × ℕ) :=
  let l := 𝒟.lowCell τ p
  let u := 𝒟.highCell τ p
  ![some l, if u.1 ≠ l.1 then some (u.1, l.2) else none, if u.2 ≠ l.2 then some (l.1, u.2) else none,
    if u.1 ≠ l.1 ∧ u.2 ≠ l.2 then some u else none]

theorem mem_touched_iff {τ : ℕ} {p c : ℕ × ℕ} : c ∈ 𝒟.touched τ p ↔ ∃ k, 𝒟.corner τ p k = some c := by
  obtain ⟨c1, c2⟩ := c
  simp only [touched, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, corner, lowCell, highCell]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact ⟨0, by simp [h1, h2]⟩
    · by_cases e2 : 𝒟.cellIdx τ (𝒟.highEnd p.2) = 𝒟.cellIdx τ (𝒟.lowEnd p.2)
      · exact ⟨0, by simp [h1, h2, e2]⟩
      · exact ⟨2, by simp [h1, h2, e2]⟩
    · by_cases e1 : 𝒟.cellIdx τ (𝒟.highEnd p.1) = 𝒟.cellIdx τ (𝒟.lowEnd p.1)
      · exact ⟨0, by simp [h1, h2, e1]⟩
      · exact ⟨1, by simp [h1, h2, e1]⟩
    · by_cases e1 : 𝒟.cellIdx τ (𝒟.highEnd p.1) = 𝒟.cellIdx τ (𝒟.lowEnd p.1) <;>
      by_cases e2 : 𝒟.cellIdx τ (𝒟.highEnd p.2) = 𝒟.cellIdx τ (𝒟.lowEnd p.2)
      · exact ⟨0, by simp [h1, h2, e1, e2]⟩
      · exact ⟨2, by simp [h1, h2, e1, e2]⟩
      · exact ⟨1, by simp [h1, h2, e1, e2]⟩
      · exact ⟨3, by simp [h1, h2, e1, e2]⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Option.some.injEq, Prod.mk.injEq] at hk
      exact ⟨.inl hk.1.symm, .inl hk.2.symm⟩
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hk
      split_ifs at hk with h
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      exact ⟨.inr hk.1.symm, .inl hk.2.symm⟩
    · simp only [Fin.reduceFinMk, Matrix.cons_val] at hk
      split_ifs at hk with h
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      exact ⟨.inl hk.1.symm, .inr hk.2.symm⟩
    · simp only [Fin.reduceFinMk, Matrix.cons_val] at hk
      split_ifs at hk with h
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      exact ⟨.inr hk.1.symm, .inr hk.2.symm⟩

theorem corner_inj {τ : ℕ} {p c : ℕ × ℕ} {k k' : Fin 4} (h : 𝒟.corner τ p k = some c)
    (h' : 𝒟.corner τ p k' = some c) : k = k' := by
  simp only [corner, lowCell, highCell] at h h'
  fin_cases k <;> fin_cases k' <;> simp at h h' ⊢ <;> grind

theorem crosses_iff {τ : ℕ} {p : ℕ × ℕ} : 𝒟.Crosses τ p ↔ 𝒟.lowCell τ p ≠ 𝒟.highCell τ p := by
  simp only [Crosses, lowCell, highCell, ne_eq, Prod.mk.injEq, not_and_or]

/-- The numbers of the classical data have at most `W` letters. -/
def NumBound (W m : ℕ) : Prop := 8 * m + 2 * q ^ a + 𝒟.D + 4 * S + 4 ≤ q ^ W

end Setup

/-! ### Items -/

/-- An entry of the list of items of a region: the slot, its cell, its number in the list of the items of
the cell, the number of items of the cell, whether a letter projection follows it (`Setup.step`), whether
the slot crosses walls, and the coordinates of its site. -/
structure Item (b S q W : ℕ) where
  slot : Slot b S q
  cell : Fin (q ^ W) × Fin (q ^ W)
  pos : Fin (q ^ W)
  len : Fin (q ^ W)
  sep : Bool
  cross : Bool
  site : Fin (q ^ W) × Fin (q ^ W)

namespace Item
variable {b S q W : ℕ}

/-- The fields of an item. -/
def toTuple (x : Item b S q W) :
    Slot b S q × (Fin (q ^ W) × Fin (q ^ W)) × Fin (q ^ W) × Fin (q ^ W) × Bool × Bool ×
        (Fin (q ^ W) × Fin (q ^ W)) :=
  (x.slot, x.cell, x.pos, x.len, x.sep, x.cross, x.site)

theorem toTuple_injective : Function.Injective (toTuple (b := b) (S := S) (q := q) (W := W)) := by
  rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h
  simp only [toTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

end Item

/-- The code of an item. -/
abbrev itemCode (b S q W : ℕ) [NeZero q] [Fact (2 ≤ q)] : Code q (Item b S q W) :=
  ((Code.word q (SlotDigits b S)).prod (((numCode q W).prod (numCode q W)).prod ((numCode q W).prod
    ((numCode q W).prod (Code.bool.prod (Code.bool.prod ((numCode q W).prod (numCode q W)))))))).ofInj
    Item.toTuple Item.toTuple_injective

section Keys
variable {m b S q : ℕ} [NeZero q]

/-- The slots of a key: the used slots, and blanks for the others. -/
def slotOpt (κ : Word (KeyDigits m b S) q) (i : Fin m) : Option (Slot b S q) :=
  if κ (i, none) = 1 then some (slotRecord κ i) else none

theorem reduceOption_map_ite {ι α : Type*} (l : List ι) (p : ι → Prop) [DecidablePred p] (f : ι → α) :
    (l.map fun i => if p i then some (f i) else none).reduceOption = (l.filter fun i => decide (p i)).map
        f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : p i
    · simp [h, List.reduceOption_cons_of_some, ih]
    · simp [h, List.reduceOption_cons_of_none, ih]

theorem reduceOption_slotOpt (κ : Word (KeyDigits m b S) q) :
    (List.ofFn (slotOpt κ)).reduceOption = List.ofFn (usedSlots κ) := by
  rw [List.ofFn_eq_map]
  have e : slotOpt κ = fun i => if κ (i, none) = 1 then some (slotRecord κ i) else none := rfl
  rw [e, reduceOption_map_ite]
  change _ = List.ofFn (fun j : Fin (usedList κ).length => slotRecord κ ((usedList κ).get j))
  rw [List.ofFn_comp', List.ofFn_get]
  rfl

theorem card_filter_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    #{i | p (f i) = true} = ((List.ofFn f).filter p).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter,
      ih (fun i => f i.succ)]
    split_ifs with h <;> simp [add_comm]

/-- Counting the used slots with a property. -/
theorem card_usedSlots (κ : Word (KeyDigits m b S) q) (p : Slot b S q → Bool) :
    #{j | p (usedSlots κ j) = true} = #{i | ((slotOpt κ i).map p).getD false = true} := by
  rw [card_filter_ofFn (usedSlots κ) p,
    card_filter_ofFn (slotOpt κ) fun o => (o.map p).getD false, ← reduceOption_slotOpt]
  generalize List.ofFn (slotOpt κ) = l
  induction l with
  | nil => rfl
  | cons o l ih =>
    rcases o with _ | x
    · simpa using ih
    · by_cases h : p x <;> simp [h, List.reduceOption_cons_of_some, ih]

theorem nUsed_eq_card (κ : Word (KeyDigits m b S) q) : nUsed κ = #{i | (slotOpt κ i).isSome = true} := by
  have h := card_usedSlots κ fun _ => true
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases slotOpt κ i <;> simp

end Keys

theorem card_slotDigits {b S : ℕ} : Fintype.card (SlotDigits b S) = b + 2 * winCard S := by
  simp [SlotDigits, Win, winCard, sq, two_mul]

section
variable {m b S q Λ N : ℕ} [NeZero q] [Fact (2 ≤ q)] [LogScale q Λ] [Records Λ N]

/-- The slots of the key, as an array. -/
theorem fast_slotOpt (hΛ : 1 + b + 2 * winCard S ≤ Λ) (hN : m ≤ N) :
    Fast Λ N 4 (Code.word q (KeyDigits m b S)) ((Code.word q (SlotDigits b S)).option.pi (Fin m))
      (slotOpt (m := m)) := by
  refine Fast.digitwise (c := 2) (k := 1) (by norm_num)
    (fun j => Sum.elim (fun _ => ![(j.1, none), (j.1, none)]) (fun d => ![(j.1, none), (j.1, some d)]) j.2)
    (fun j u => Sum.elim (fun _ => if u 0 = 1 then 1 else 0) (fun _ => if u 0 = 1 then u 1 else 0) j.2) ?_ ?_
  · rw [Code.size_pi, Code.size_option, Code.size_word, card_slotDigits, Fintype.card_fin, pow_one]
    exact Nat.mul_le_mul hN (by omega)
  · rintro κ ⟨i, t | d⟩
    · by_cases h : κ (i, none) = 1 <;> simp [slotOpt, h]
    · by_cases h : κ (i, none) = 1 <;> simp [slotOpt, h, slotRecord]

end

section
variable {m b S q : ℕ} [NeZero q] [Fact (2 ≤ q)]

/-- The local test of the flags of a key. -/
def flagTest (κ : Word (KeyDigits m b S) q) (i : Fin m) : Bool :=
  decide ((κ (i, none) = 0 ∨ κ (i, none) = 1) ∧
    ∀ h : (i : ℕ) + 1 < m, κ (⟨i + 1, h⟩, none) = 1 → κ (i, none) = 1)

theorem usesFirst_iff (κ : Word (KeyDigits m b S) q) :
    UsesFirst (nUsed κ) κ ↔ ∀ i, flagTest κ i = true := by
  have h01 := WordPhase.one_ne_zero_letter (Fact.out : 2 ≤ q)
  have hn : nUsed κ = #{i | κ (i, none) = 1} := by
    unfold nUsed usedList
    rw [show (List.finRange m).filter (fun i => decide (κ (i, none) = 1)) =
      (List.ofFn fun i : Fin m => i).filter (fun i => decide (κ (i, none) = 1)) by rfl,
      ← card_filter_ofFn (fun i : Fin m => i) (fun i => decide (κ (i, none) = 1))]
    simp
  simp only [flagTest, decide_eq_true_eq]
  constructor
  · intro h i
    have hi := h i
    refine ⟨by rw [hi]; split_ifs <;> simp, fun h1 h2 => ?_⟩
    have h3 := h ⟨i + 1, h1⟩
    rw [h2] at h3
    rw [hi, if_pos]
    by_contra h4
    rw [if_neg (by simp only; omega)] at h3
    exact h01 h3
  · intro h i
    -- the used slots form an initial segment
    have down : ∀ j k : Fin m, j ≤ k → κ (k, none) = 1 → κ (j, none) = 1 := by
      intro j k hjk hk
      obtain ⟨d, hd⟩ : ∃ d, (k : ℕ) = j + d := ⟨k - j, by rw [Fin.le_def] at hjk; omega⟩
      induction d generalizing k with
      | zero => rwa [show k = j from Fin.ext (by omega)] at hk
      | succ d ih =>
        have hk' : (j : ℕ) + d < m := by omega
        refine ih ⟨j + d, hk'⟩ (by rw [Fin.le_def]; simp) ?_ rfl
        have := (h ⟨j + d, hk'⟩).2 (by simp only; omega)
        exact this (by rwa [show (⟨(j : ℕ) + d + 1, _⟩ : Fin m) = k from Fin.ext (by simp only; omega)])
    rw [hn]
    by_cases hi : κ (i, none) = 1
    · rw [if_pos, hi]
      have : (Finset.univ.filter fun j : Fin m => j ≤ i) ⊆ filter (fun j => κ (j, none) = 1) univ :=
        fun j hj => by simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact down j i hj hi
      have h2 := card_le_card this
      have h3 : #(Finset.univ.filter fun j : Fin m => j ≤ i) = i + 1 := by
        rw [Finset.filter_ge_eq_Iic, Fin.card_Iic]
      omega
    · rw [if_neg]
      · rcases (h i).1 with h1 | h1
        · exact h1
        · exact absurd h1 hi
      · have : filter (fun j => κ (j, none) = 1) univ ⊆ (Finset.univ.filter fun j : Fin m => j < i) :=
          fun j hj => by
            simp only [mem_filter, mem_univ, true_and] at hj ⊢
            by_contra hji
            exact hi (down i j (not_lt.mp hji) hj)
        have h2 := card_le_card this
        have h3 : #(Finset.univ.filter fun j : Fin m => j < i) = i := by
          rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
        omega

variable {Λ N : ℕ} [LogScale q Λ] [Records Λ N]

theorem fast_flagTest (hN : m ≤ N) :
    Fast Λ N 4 (Code.word q (KeyDigits m b S)) (Code.bool.pi (Fin m)) fun κ i => flagTest κ i := by
  have hL := LogScale.le q Λ
  have h01 := WordPhase.one_ne_zero_letter (Fact.out : 2 ≤ q)
  refine Fast.digitwise (c := 2) (k := 1) (by norm_num)
    (fun j => ![(j.1, none), (if h : (j.1 : ℕ) + 1 < m then ⟨j.1 + 1, h⟩ else j.1, none)])
    (fun j u => if (u 0 = 0 ∨ u 0 = 1) ∧ ((j.1 : ℕ) + 1 < m → u 1 = 1 → u 0 = 1) then 1 else 0) ?_ ?_
  · rw [Code.size_pi, Code.size_bool, Fintype.card_fin, pow_one]; nlinarith
  · rintro κ ⟨i, ⟨⟩⟩
    simp only [flagTest, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h : (i : ℕ) + 1 < m
    · simp only [h, dite_true, forall_true_left]
      by_cases h2 : (κ (i, none) = 0 ∨ κ (i, none) = 1) ∧ (κ (⟨i + 1, h⟩, none) = 1 → κ (i, none) = 1)
      · simp only [id]
        rw [decide_eq_true h2, if_pos h2]; rfl
      · simp only [h2, decide_false]
        rw [if_neg (by simpa using h2)]
        rfl
    · simp only [h, dite_false, false_imp_iff, and_true]
      rw [Bool.cond_decide]
      split_ifs with h3 h4 h4
      · rfl
      · exact absurd h3.1 h4
      · exact absurd ⟨h4, fun h5 => h5.elim⟩ h3
      · rfl

theorem fast_valid' (hN : m + 1 ≤ N) :
    Fast Λ N 140 (Code.word q (KeyDigits m b S)) Code.bool fun κ => decide (UsesFirst (nUsed κ) κ) := by
  have h1 := (Fast.find (N := N) (n := m) (p := fun _ c => !c)
    (fun _ => Fast.small (a := (Code.bool (q := q))) (b := Code.bool) (L := Λ) (fun s => !s) (by simp))
    hN).comp (fast_flagTest (b := b) (S := S) (by omega))
  refine ((h1.is_some.not).mono_exp (by omega)).congr fun κ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, usesFirst_iff]
  simp only [Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, List.find?_eq_none,
    List.mem_finRange, true_implies, Bool.not_eq_false]

end


namespace Setup
variable {L q a b S e : ℕ} [NeZero L] [NeZero q] (𝒟 : Setup L q a b S e) {n : ℕ}

/-- The items of a cell as entries. -/
def cellItems (W τ : ℕ) (c : ℕ × ℕ) (s : Fin n → Slot b S q) : List (Item b S q W) :=
  let l := 𝒟.items τ c s
  (List.finRange l.length).map fun p =>
    { slot := l.get p
      cell := (numOf q W c.1, numOf q W c.2)
      pos := numOf q W p
      len := numOf q W l.length
      sep := !decide ((l[(p : ℕ) + 1]?).map 𝒟.epoch = some (𝒟.epoch (l.get p)))
      cross := decide (𝒟.Crosses τ (𝒟.pos (l.get p)))
      site := (numOf q W (𝒟.pos (l.get p)).1, numOf q W (𝒟.pos (l.get p)).2) }

/-- **The items of a region**: the items of its cells, cell after cell. -/
def itemList (W τ h : ℕ) (ρ : ℕ × ℕ) (s : Fin n → Slot b S q) : List (Item b S q W) :=
  (cellList h ρ).flatMap fun c => 𝒟.cellItems W τ c s

/-! ### Classical circuits -/

section Cells
/-- A constant as a number with `W` letters, at most `q ^ W - 1`. -/
def capNum (q W n : ℕ) [NeZero q] : Fin (q ^ W) := numOf q W (min n (q ^ W - 1))

theorem val_capNum {W n : ℕ} : (capNum q W n : ℕ) = min n (q ^ W - 1) := by
  have hQ := Nat.pow_pos (n := W) (NeZero.pos q)
  exact val_numOf (by omega)

/-- The cell of a coordinate before the cut at the last cell, as the circuit computes it. -/
def cellRaw (W : ℕ) (p : Fin (q ^ W) × Fin (q ^ W)) : Fin (q ^ W) :=
  if (decide (p.2 ≤ p.1) && !decide (p.1 - p.2 ≤ capNum q W (L - 𝒟.D - 1))) = true then
    ⟨((p.1 - p.2 + -numOf q W (L - 𝒟.D) : Fin (q ^ W)) : ℕ) / 𝒟.D,
      (Nat.div_le_self _ _).trans_lt (Fin.is_lt _)⟩
  else if decide (p.2 ≤ ⟨(p.1 : ℕ) % 𝒟.D, (Nat.mod_le _ _).trans_lt p.1.2⟩) = true then
    ⟨(p.1 : ℕ) / 𝒟.D, (Nat.div_le_self _ _).trans_lt p.1.2⟩ + 1
  else ⟨(p.1 : ℕ) / 𝒟.D, (Nat.div_le_self _ _).trans_lt p.1.2⟩

/-- The cell of a coordinate in numbers with `W` letters, as the circuit computes it. -/
def cellNum (W : ℕ) (p : Fin (q ^ W) × Fin (q ^ W)) : Fin (q ^ W) :=
  if L ≤ 𝒟.D + S then 0 else
    if decide (𝒟.cellRaw W p ≤ capNum q W (L / 𝒟.D - 1)) = true then 𝒟.cellRaw W p
    else capNum q W (L / 𝒟.D - 1)

theorem val_cellRaw {W : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (h0 : ¬ L ≤ 𝒟.D + S)
    (p : Fin (q ^ W) × Fin (q ^ W)) (hp : (p.1 : ℕ) + 1 < q ^ W) :
    (𝒟.cellRaw W p : ℕ) = if (p.2 : ℕ) ≤ p.1 ∧ L - 𝒟.D ≤ p.1 - p.2 then
      (p.1 - p.2 - (L - 𝒟.D)) / 𝒟.D else p.1 / 𝒟.D + if (p.2 : ℕ) ≤ p.1 % 𝒟.D then 1 else 0 := by
  have h2 := 𝒟.two_S_lt_D hD
  have hD0 : 0 < 𝒟.D := by omega
  have hQ := Nat.pow_pos (n := W) (NeZero.pos q)
  have hc := val_capNum (q := q) (W := W) (n := L - 𝒟.D - 1)
  unfold cellRaw
  by_cases h1 : (p.2 : ℕ) ≤ p.1 ∧ L - 𝒟.D ≤ p.1 - p.2
  · have e1 : (decide (p.2 ≤ p.1) && !decide (p.1 - p.2 ≤ capNum q W (L - 𝒟.D - 1))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Fin.le_def,
        Fin.sub_val_of_le (Fin.le_def.mpr h1.1)]
      omega
    rw [if_pos e1, if_pos h1]
    simp only
    have hLD : L - 𝒟.D < q ^ W := by omega
    rw [← sub_eq_add_neg, Fin.sub_val_of_le, Fin.sub_val_of_le (Fin.le_def.mpr h1.1), val_numOf hLD]
    rw [Fin.le_def, Fin.sub_val_of_le (Fin.le_def.mpr h1.1), val_numOf hLD]; exact h1.2
  · have e1 : (decide (p.2 ≤ p.1) && !decide (p.1 - p.2 ≤ capNum q W (L - 𝒟.D - 1))) = false := by
      by_cases h3 : p.2 ≤ p.1
      · simp only [h3, decide_true, Bool.true_and, Bool.not_eq_false', decide_eq_true_eq, Fin.le_def,
          Fin.sub_val_of_le h3]
        rw [Fin.le_def] at h3
        omega
      · simp [h3]
    rw [if_neg (by simp [e1]), if_neg h1]
    have hm : (p.1 : ℕ) / 𝒟.D + 1 < q ^ W := by
      have := Nat.div_le_self (p.1 : ℕ) 𝒟.D; omega
    by_cases h3 : (p.2 : ℕ) ≤ p.1 % 𝒟.D
    · rw [if_pos (by simpa [Fin.le_def] using h3), if_pos h3, Fin.val_add_one_of_lt' hm]
    · rw [if_neg (by simpa [Fin.le_def] using h3), if_neg h3, add_zero]

theorem val_cellNum {W : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (p : Fin (q ^ W) × Fin (q ^ W))
    (hp : (p.1 : ℕ) + 1 < q ^ W) : (𝒟.cellNum W p : ℕ) = 𝒟.cellAt p.1 p.2 := by
  have hQ := Nat.pow_pos (n := W) (NeZero.pos q)
  have hc := val_capNum (q := q) (W := W) (n := L / 𝒟.D - 1)
  unfold cellNum cellAt
  by_cases h0 : L ≤ 𝒟.D + S
  · simp [h0]
  simp only [if_neg h0]
  rw [← 𝒟.val_cellRaw hD h0 p hp]
  have hr := (𝒟.cellRaw W p).2
  by_cases hc' : 𝒟.cellRaw W p ≤ capNum q W (L / 𝒟.D - 1)
  · rw [if_pos (decide_eq_true hc')]
    rw [Fin.le_def, hc] at hc'
    exact (min_eq_left (by omega)).symm
  · rw [if_neg (by simpa using hc'), hc]
    rw [Fin.le_def, hc] at hc'
    omega

variable {Λ W : ℕ} [Fact (2 ≤ q)] [LogScale q Λ]

theorem fast_cellNum (hD : shifts S * stride S ≤ 𝒟.D) (hW : W ≤ Λ) :
    Fast Λ 1 60 ((numCode q W).prod (numCode q W)) (numCode q W) (𝒟.cellNum W) := by
  have h2 := 𝒟.two_S_lt_D hD
  have hD0 : 0 < 𝒟.D := by omega
  have hL := LogScale.le q Λ
  have hW1 : W ≤ Λ ^ 1 := by rwa [pow_one]
  have hs : (numCode q W).size ≤ 1 * Λ ^ 1 := by rw [Code.size_num, one_mul, pow_one]; exact hW
  by_cases h0 : L ≤ 𝒟.D + S
  · exact ((Fast.const hs (0 : Fin (q ^ W))).mono_exp (by omega)).congr fun p => by simp [cellNum, h0]
  let P := (numCode q W).prod (numCode q W)
  have f1 : Fast Λ 1 3 P (numCode q W) Prod.fst := Fast.read hs Sum.inl fun _ _ => rfl
  have f2 : Fast Λ 1 3 P (numCode q W) Prod.snd := Fast.read hs Sum.inr fun _ _ => rfl
  have c1 := (Fast.le_num (N := 1) hW1).comp (f2.pair f1)
  have dd := (Fast.sub_num (N := 1) hW1).comp (f1.pair f2)
  have c2 := ((Fast.le_const_num (N := 1) hW1 (capNum q W (L - 𝒟.D - 1))).comp dd).not
  have r1 := (Fast.div_const hW hD0).comp ((Fast.add_const_num (N := 1) hW1 (-numOf q W (L - 𝒟.D))).comp dd)
  have qd := (Fast.div_const hW hD0).comp f1
  have md := (Fast.mod_const hW hD0).comp f1
  have c3 := (Fast.le_num (N := 1) hW1).comp (f2.pair md)
  have r2 := Fast.ite (k := 40)
      (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    (c3.mono_exp (by omega)) (((Fast.add_const_num (N := 1) hW1 1).comp qd).mono_exp (by omega))
    (qd.mono_exp (by omega))
  have raw := Fast.ite (k := 44)
      (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((Fast.bool₂ (· && ·) (c1.mono_exp (k' := 20) (by omega)) (c2.mono_exp (k' := 20) (by omega))).mono_exp
        (by omega)) (r1.mono_exp (by omega)) r2
  have res := Fast.ite (k := 50)
      (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    (((Fast.le_const_num (N := 1) hW1 (capNum q W (L / 𝒟.D - 1))).comp raw).mono_exp (by omega))
    (raw.mono_exp (by omega)) ((Fast.const hs (capNum q W (L / 𝒟.D - 1))).mono_exp (by omega))
  refine (res.mono_exp (by omega)).congr fun p => ?_
  simp only [cellNum, if_neg h0, cellRaw]
  rfl


omit [Fact (2 ≤ q)] in
/-- The number of a coordinate, from the digits of a record. -/
theorem lexNum_eq_digitNum {m : ℕ} (w : Word (Fin m) q) : (lexNum q m w : ℕ) = digitNum w := lexNum_val w

/-- A coordinate of a slot from its digits `px`. -/
theorem fast_coord (pc : Fin a → Fin b) (haW : a ≤ W) (hW : W ≤ Λ) :
    Fast Λ 1 50 (Code.word q (SlotDigits b S)) (numCode q W)
      fun x => numOf q W (digitNum (fun i => x (.inl (pc i))) % L) := by
  have hL := LogScale.le q Λ
  have hq2 : 2 ≤ q := Fact.out
  have h1 : Fast Λ 1 3 (Code.word q (SlotDigits b S)) (Code.num q a)
      fun x => lexNum q a fun i => x (.inl (pc i)) := by
    refine Fast.read (k := 1) (by rw [Code.size_num, one_mul, pow_one]; omega) (fun j =>
        .inl (pc (Fin.rev j)))
      fun x j => ?_
    simp [lexNum, Equiv.arrowCongr_apply, Fin.revPerm]
  have h2 := Fast.num_cast (m' := W) (k := 1) (g := fun x => numOf q W (digitNum (fun i => x (.inl (pc i)))))
    h1 (by rwa [pow_one]) fun x => by
      rw [val_numOf, lexNum_eq_digitNum]
      calc digitNum (fun i => x (.inl (pc i))) = (lexNum q a fun i => x (.inl (pc i)) : ℕ) :=
            (lexNum_eq_digitNum _).symm
        _ < q ^ a := Fin.is_lt _
        _ ≤ q ^ W := Nat.pow_le_pow_right (by omega) haW
  by_cases hLa : q ^ a ≤ L
  · refine (h2.mono_exp (by omega)).congr fun x => Fin.ext ?_
    have : digitNum (fun i => x (.inl (pc i))) < q ^ a := by
      rw [← lexNum_eq_digitNum]; exact Fin.is_lt _
    rw [Nat.mod_eq_of_lt (by omega)]
  · refine (((Fast.mod_const hW (NeZero.pos L)).comp h2).mono_exp (by omega)).congr fun x => Fin.ext ?_
    have h3 : digitNum (fun i => x (.inl (pc i))) < q ^ W := by
      calc digitNum (fun i => x (.inl (pc i))) = (lexNum q a fun i => x (.inl (pc i)) : ℕ) :=
            (lexNum_eq_digitNum _).symm
        _ < q ^ a := Fin.is_lt _
        _ ≤ q ^ W := Nat.pow_le_pow_right (by omega) haW
    have h4 : digitNum (fun i => x (.inl (pc i))) % L < q ^ W :=
      (Nat.mod_le _ _).trans_lt h3
    simp only [val_numOf h4, val_numOf h3]

omit [Fact (2 ≤ q)] [LogScale q Λ] in
theorem cellAt_le (u' t' : ℕ) : 𝒟.cellAt u' t' ≤ u' + 1 := by
  unfold cellAt
  split_ifs
  · omega
  · exact (min_le_left _ _).trans ((Nat.div_le_self _ _).trans (by omega))
  · exact (min_le_left _ _).trans (by have := Nat.div_le_self u' 𝒟.D; omega)
  · exact (min_le_left _ _).trans (by have := Nat.div_le_self u' 𝒟.D; omega)

/-- A pair of natural numbers as numbers with `W` letters. -/
def pairNum (q W : ℕ) [NeZero q] (c : ℕ × ℕ) : Fin (q ^ W) × Fin (q ^ W) := (numOf q W c.1, numOf q W c.2)

/-- `τ * stride S + S`, as the circuit computes it. -/
def tNum (W : ℕ) (τ : Fin (q ^ W)) : Fin (q ^ W) :=
  ⟨(τ : ℕ) * stride S % q ^ W, Nat.mod_lt _ (Nat.pow_pos (NeZero.pos q))⟩ + numOf q W S

/-- The cells of the ends of the window of a slot and its home cell, as the circuit computes them. -/
def geoNum (W : ℕ) (p : Fin (q ^ W) × Slot b S q) :
    (Fin (q ^ W) × Fin (q ^ W)) × (Fin (q ^ W) × Fin (q ^ W)) × (Fin (q ^ W) × Fin (q ^ W)) :=
  let t := tNum (S := S) W p.1
  let u := numOf q W (digitNum (fun i => p.2 (.inl (𝒟.px i))) % L)
  let v := numOf q W (digitNum (fun i => p.2 (.inl (𝒟.py i))) % L)
  ((𝒟.cellNum W (u, t), 𝒟.cellNum W (v, t)),
    (𝒟.cellNum W (u + numOf q W (2 * S), t), 𝒟.cellNum W (v + numOf q W (2 * S), t)),
    (𝒟.cellNum W (u + numOf q W S, t), 𝒟.cellNum W (v + numOf q W S, t)))

/-- The code of the cells of a slot. -/
abbrev geoCode (q W : ℕ) [NeZero q] [Fact (2 ≤ q)] :
    Code q ((Fin (q ^ W) × Fin (q ^ W)) × (Fin (q ^ W) × Fin (q ^ W)) × (Fin (q ^ W) × Fin (q ^ W))) :=
  ((numCode q W).prod (numCode q W)).prod (((numCode q W).prod (numCode q W)).prod
    ((numCode q W).prod (numCode q W)))

theorem fast_geo (hD : shifts S * stride S ≤ 𝒟.D) (haW : a ≤ W) (hW : W ≤ Λ) (hb : b + 2 * winCard S ≤ Λ) :
    Fast Λ 1 200 ((numCode q W).prod (Code.word q (SlotDigits b S))) (geoCode q W) (𝒟.geoNum W) := by
  have hL := LogScale.le q Λ
  have hW1 : W ≤ Λ ^ 1 := by rwa [pow_one]
  have hs : (numCode q W).size ≤ 1 * Λ ^ 1 := by rw [Code.size_num, one_mul, pow_one]; exact hW
  let P := (numCode q W).prod (Code.word q (SlotDigits b S))
  have fτ : Fast Λ 1 3 P (numCode q W) Prod.fst := Fast.read hs Sum.inl fun _ _ => rfl
  have ft := (Fast.add_const_num (N := 1) hW1 (numOf q W S)).comp
    ((Fast.mul_const (m := W) hW hW (stride S)).comp fτ)
  have fx : Fast Λ 1 3 P (Code.word q (SlotDigits b S)) Prod.snd :=
    Fast.read (k := 1) (by
      rw [Code.size_word, one_mul, pow_one, card_slotDigits]; exact hb) Sum.inr fun _ _ => rfl
  have fu := (fast_coord (L := L) 𝒟.px haW hW).comp fx
  have fv := (fast_coord (L := L) 𝒟.py haW hW).comp fx
  have fc := 𝒟.fast_cellNum hD hW
  have c0 := fc.comp (fu.pair ft)
  have c1 := fc.comp (fv.pair ft)
  have c2 := fc.comp (((Fast.add_const_num (N := 1) hW1 (numOf q W (2 * S))).comp fu).pair ft)
  have c3 := fc.comp (((Fast.add_const_num (N := 1) hW1 (numOf q W (2 * S))).comp fv).pair ft)
  have c4 := fc.comp (((Fast.add_const_num (N := 1) hW1 (numOf q W S)).comp fu).pair ft)
  have c5 := fc.comp (((Fast.add_const_num (N := 1) hW1 (numOf q W S)).comp fv).pair ft)
  exact (((c0.pair c1).pair ((c2.pair c3).pair (c4.pair c5))).mono_exp (by omega)).congr fun p => rfl

omit [LogScale q Λ] in
theorem geoNum_val {m : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (hW : 𝒟.NumBound W m) {τ : ℕ} (hτ : τ < shifts S)
    (x : Slot b S q) :
    𝒟.geoNum W (numOf q W τ, x) = (pairNum q W (𝒟.lowCell τ (𝒟.pos x)),
      pairNum q W (𝒟.highCell τ (𝒟.pos x)), pairNum q W (𝒟.home τ (𝒟.pos x))) := by
  have hq2 : 2 ≤ q := Fact.out
  have hst := 𝒟.tau_stride_le hD hτ
  unfold NumBound at hW
  have hQ := Nat.pow_pos (n := W) (NeZero.pos q)
  -- the coordinates
  have hcoord (pc : Fin a → Fin b) : digitNum (fun i => x (.inl (pc i))) % L < L ∧
      digitNum (fun i => x (.inl (pc i))) % L < q ^ a := by
    refine ⟨Nat.mod_lt _ (NeZero.pos L), (Nat.mod_le _ _).trans_lt ?_⟩
    rw [← lexNum_eq_digitNum]; exact Fin.is_lt _
  obtain ⟨hu1, hu2⟩ := hcoord 𝒟.px
  obtain ⟨hv1, hv2⟩ := hcoord 𝒟.py
  set u₀ := digitNum (fun i => x (.inl (𝒟.px i))) % L with hu₀
  set v₀ := digitNum (fun i => x (.inl (𝒟.py i))) % L with hv₀
  have hpos : 𝒟.pos x = (u₀, v₀) := 𝒟.pos_eq x
  have hτs : τ ≤ τ * stride S := Nat.le_mul_of_pos_right _ (by unfold stride; omega)
  have hτW : (numOf q W τ : ℕ) = τ := val_numOf (by omega)
  have hSW : (numOf q W S : ℕ) = S := val_numOf (by omega)
  have ht : (tNum (S := S) W (numOf q W τ) : ℕ) = τ * stride S + S := by
    simp only [tNum, Fin.val_add, hτW, hSW]
    rw [Nat.mod_eq_of_lt (by omega : τ * stride S < q ^ W), Nat.mod_eq_of_lt (by omega)]
  have hadd (y : ℕ) (hy : y < q ^ a) (c : ℕ) (hc : c ≤ 2 * S) :
      ((numOf q W y + numOf q W c : Fin (q ^ W)) : ℕ) = y + c := by
    rw [Fin.val_add, val_numOf (by omega), val_numOf (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcell (y : ℕ) (hy : y < q ^ a) (c : ℕ) (hc : c ≤ 2 * S) :
      (𝒟.cellNum W (numOf q W y + numOf q W c, tNum (S := S) W (numOf q W τ)) : ℕ) =
        𝒟.cellAt (y + c) (τ * stride S + S) := by
    rw [𝒟.val_cellNum hD _ (by rw [hadd y hy c hc]; omega), hadd y hy c hc, ht]
  have hcell0 (y : ℕ) (hy : y < q ^ a) :
      (𝒟.cellNum W (numOf q W y, tNum (S := S) W (numOf q W τ)) : ℕ) = 𝒟.cellAt y (τ * stride S + S) := by
    have := hcell y hy 0 (Nat.zero_le _)
    rwa [show numOf q W 0 = (0 : Fin (q ^ W)) from Fin.ext (val_numOf hQ), add_zero, add_zero] at this
  have hsmall (y : ℕ) (hy : y < q ^ a) (c : ℕ) (hc : c ≤ 2 * S) :
      𝒟.cellAt (y + c) (τ * stride S + S) < q ^ W :=
    (𝒟.cellAt_le _ _).trans_lt (by omega)
  simp only [geoNum, pairNum, lowCell, highCell, home, hpos, Prod.mk.injEq]
  refine ⟨⟨Fin.ext ?_, Fin.ext ?_⟩, ⟨Fin.ext ?_, Fin.ext ?_⟩, Fin.ext ?_, Fin.ext ?_⟩
  · rw [hcell0 u₀ hu2, 𝒟.cellIdx_lowEnd hD hτ hu1, val_numOf]
    simpa using hsmall u₀ hu2 0 (Nat.zero_le _)
  · rw [hcell0 v₀ hv2, 𝒟.cellIdx_lowEnd hD hτ hv1, val_numOf]
    simpa using hsmall v₀ hv2 0 (Nat.zero_le _)
  · rw [hcell u₀ hu2 _ le_rfl, 𝒟.cellIdx_highEnd hD hτ hu1, val_numOf (hsmall u₀ hu2 _ le_rfl)]
  · rw [hcell v₀ hv2 _ le_rfl, 𝒟.cellIdx_highEnd hD hτ hv1, val_numOf (hsmall v₀ hv2 _ le_rfl)]
  · rw [hcell u₀ hu2 S (by omega), 𝒟.cellIdx_eq_cellAt hD hτ hu1, val_numOf (hsmall u₀ hu2 S (by omega))]
  · rw [hcell v₀ hv2 S (by omega), 𝒟.cellIdx_eq_cellAt hD hτ hv1, val_numOf (hsmall v₀ hv2 S (by omega))]

end Cells

section Translate
variable {Λ N W m : ℕ} [Fact (2 ≤ q)] [LogScale q Λ] [Records Λ N]

/-- Whether an optional slot crosses walls, as the circuit computes it. -/
def crossOpt (W τ : ℕ) (o : Option (Slot b S q)) : Bool :=
  (o.map fun x => decide ((𝒟.geoNum W (numOf q W τ, x)).1 ≠ (𝒟.geoNum W (numOf q W τ, x)).2.1)).getD false

theorem pairNum_inj {W : ℕ} {c c' : ℕ × ℕ} (h : c.1 < q ^ W ∧ c.2 < q ^ W)
    (h' : c'.1 < q ^ W ∧ c'.2 < q ^ W) :
    pairNum q W c = pairNum q W c' ↔ c = c' := by
  constructor
  · intro e
    simp only [pairNum, Prod.mk.injEq, Fin.ext_iff, val_numOf h.1, val_numOf h.2, val_numOf h'.1,
      val_numOf h'.2] at e
    exact Prod.ext e.1 e.2
  · rintro rfl; rfl

theorem cell_lt {τ : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (hW : 𝒟.NumBound W m) (hτ : τ < shifts S)
    (x : Slot b S q) : (𝒟.lowCell τ (𝒟.pos x)).1 < q ^ W ∧ (𝒟.lowCell τ (𝒟.pos x)).2 < q ^ W ∧
      (𝒟.highCell τ (𝒟.pos x)).1 < q ^ W ∧ (𝒟.highCell τ (𝒟.pos x)).2 < q ^ W ∧
      (𝒟.home τ (𝒟.pos x)).1 < q ^ W ∧ (𝒟.home τ (𝒟.pos x)).2 < q ^ W := by
  unfold NumBound at hW
  have hcoord (pc : Fin a → Fin b) : digitNum (fun i => x (.inl (pc i))) % L < L ∧
      digitNum (fun i => x (.inl (pc i))) % L < q ^ a := by
    refine ⟨Nat.mod_lt _ (NeZero.pos L), (Nat.mod_le _ _).trans_lt ?_⟩
    rw [← lexNum_eq_digitNum]; exact Fin.is_lt _
  obtain ⟨hu1, hu2⟩ := hcoord 𝒟.px
  obtain ⟨hv1, hv2⟩ := hcoord 𝒟.py
  rw [𝒟.pos_eq x]
  simp only [lowCell, highCell, home, 𝒟.cellIdx_lowEnd hD hτ hu1, 𝒟.cellIdx_lowEnd hD hτ hv1,
    𝒟.cellIdx_highEnd hD hτ hu1, 𝒟.cellIdx_highEnd hD hτ hv1, 𝒟.cellIdx_eq_cellAt hD hτ hu1,
    𝒟.cellIdx_eq_cellAt hD hτ hv1]
  have := 𝒟.cellAt_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact (this _ _).trans_lt (by omega)

theorem crossOpt_some {τ : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (hW : 𝒟.NumBound W m) (hτ : τ < shifts S)
    (x : Slot b S q) : 𝒟.crossOpt W τ (some x) = decide (𝒟.Crosses τ (𝒟.pos x)) := by
  have h := 𝒟.cell_lt hD hW hτ x
  simp only [crossOpt, Option.map_some, Option.getD_some, 𝒟.geoNum_val hD hW hτ x, ne_eq,
    pairNum_inj ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2.1⟩, 𝒟.crosses_iff]

theorem fast_crossOpt (τ : ℕ) (hD : shifts S * stride S ≤ 𝒟.D) (haW : a ≤ W) (hW : W ≤ Λ)
    (hb : b + 2 * winCard S ≤ Λ) :
    Fast Λ 1 320 (Code.word q (SlotDigits b S)).option Code.bool (𝒟.crossOpt W τ) := by
  have hL := LogScale.le q Λ
  have hs : (Code.word q (SlotDigits b S)).size ≤ 1 * Λ ^ 1 := by
    rw [Code.size_word, one_mul, pow_one, card_slotDigits]; exact hb
  have hW1 : (numCode q W).size ≤ 1 * Λ ^ 1 := by rw [Code.size_num, one_mul, pow_one]; exact hW
  have h1 : Fast Λ 1 5 (Code.word q (SlotDigits b S)) ((numCode q W).prod (Code.word q (SlotDigits b S)))
      fun x => (numOf q W τ, x) :=
    (Fast.const hW1 (numOf q W τ)).pair (Fast.read hs id fun _ _ => rfl)
  have h2 := (𝒟.fast_geo hD haW hW hb).comp h1
  have hP : ((numCode q W).prod (numCode q W)).size ≤ 1 * Λ ^ 2 := by
    rw [Code.size_prod, Code.size_num, one_mul, pow_two]; nlinarith
  have hr : Fast Λ 1 4 (geoCode q W)
      (((numCode q W).prod (numCode q W)).prod ((numCode q W).prod (numCode q W)))
      fun g => (g.1, g.2.1) := by
    refine Fast.read (k := 2) ?_ (Sum.elim Sum.inl fun j => Sum.inr (Sum.inl j)) ?_
    · simp only [Code.size_prod, Code.size_num, one_mul, pow_two]
      nlinarith
    · rintro g (j | j) <;> rfl
  have h3 := ((Fast.eq_test (N := 1) (a := (numCode q W).prod (numCode q W)) (k := 2)
    (by simpa using hP)).comp (hr.comp h2)).not
  have h5 := Fast.option_map (b := Code.word q (SlotDigits b S)) (c := Code.bool (q := q)) (k := 300)
    (hs.trans (by rw [one_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)))
    (by rw [Code.size_bool]; exact Nat.one_le_pow _ _ (by omega)) (h3.mono_exp (by omega))
  have h4 := Fast.option_getD (b := Code.bool (q := q)) (L := Λ) (k := 1)
      (by rw [Code.size_bool, pow_one]; omega) false
  refine ((h4.comp h5).mono_exp (by omega)).congr fun o => ?_
  rcases o with _ | x <;> simp [crossOpt]

/-- The flag of a translate: few slots cross walls. -/
def trFlag (W τ : ℕ) (x : Fin m → Option (Slot b S q)) : Bool :=
  decide (#{i | 𝒟.crossOpt W τ (x i) = true} ≤ (#{i | (x i).isSome = true} + #{i | (x i).isSome = true}) /
      shifts S)

/-- The translate, as the circuit computes it. -/
def trNum (W : ℕ) (x : Fin m → Option (Slot b S q)) : Fin (q ^ W) :=
  numOf q W ((((List.finRange (shifts S)).find? fun τ : Fin (shifts S) => 𝒟.trFlag W τ x).map Fin.val).getD 0)

theorem shifts_pos : 0 < shifts S := by
  unfold shifts winCard; have := Nat.one_le_pow 2 (2 * S + 1) (by omega); omega

theorem trNum_slotOpt (hD : shifts S * stride S ≤ 𝒟.D) (hW : 𝒟.NumBound W m) (κ : Word (KeyDigits m b S) q) :
    𝒟.trNum W (slotOpt κ) = numOf q W (𝒟.tr (usedSlots κ)) := by
  unfold trNum tr
  congr 1
  rw [← List.map_coe_finRange, List.find?_map]
  congr 2
  refine congrArg (fun P => List.find? P (List.finRange (shifts S))) (funext fun τ => ?_)
  simp only [Function.comp_apply, trFlag]
  rw [decide_eq_decide, Nat.le_div_iff_mul_le shifts_pos, ← nUsed_eq_card, nCross]
  have h1 := card_usedSlots κ fun x => decide (𝒟.Crosses τ (𝒟.pos x))
  simp only [decide_eq_true_eq] at h1
  rw [h1]
  have h2 : (filter (fun i => (Option.map (fun x => decide (𝒟.Crosses (↑τ) (𝒟.pos x))) (slotOpt κ i)).getD
      false
      = true) univ) = filter (fun i => 𝒟.crossOpt W τ (slotOpt κ i) = true) univ := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rcases slotOpt κ i with _ | x
    · simp [crossOpt]
    · rw [𝒟.crossOpt_some hD hW τ.2 x]; simp
  rw [h2]
  constructor <;> intro h <;> linarith

/-- A bounded natural number as a number with `W` letters. -/
theorem fast_finNum {α : Type} {c : Code q α} {M n k : ℕ} [Records Λ M] {f : α → Fin n}
    (h : Fast Λ M k c (Code.fin n) f)
    (hW : W ≤ Λ) (hn : n ≤ q ^ W) : Fast Λ M (max k 4 + 1) c (numCode q W) fun x => numOf q W (f x) := by
  have hq2 : 2 ≤ q := Fact.out
  have h1 : Fast Λ M k c (Code.num q (Nat.clog q n)) fun x => Fin.castLE (Nat.le_pow_clog hq2 n) (f x) :=
    h.wire_out (Function.Embedding.refl _) fun _ _ => rfl
  exact Fast.num_cast (k := 1) h1 (by rwa [pow_one]) fun x => by
    rw [val_numOf ((f x).2.trans_le hn)]; rfl

/-- The flag of a translate. -/
theorem fast_trFlag (τ : ℕ) (hD : shifts S * stride S ≤ 𝒟.D) (hW : 𝒟.NumBound W m) (haW : a ≤ W)
    (hWΛ : W ≤ Λ) (hb : b + 2 * winCard S ≤ Λ) {M : ℕ} [Records Λ M] (hM : m + 1 ≤ M) :
    Fast Λ M 500 ((Code.word q (SlotDigits b S)).option.pi (Fin m)) Code.bool (𝒟.trFlag W τ) := by
  have hL := LogScale.le q Λ
  have hq2 : 2 ≤ q := Fact.out
  unfold NumBound at hW
  have hmW : m + 1 ≤ q ^ W := by omega
  have hW1 : W ≤ Λ ^ 1 := by rwa [pow_one]
  have c1 := fast_finNum (Fast.card_filter (N := M) (fun _ => 𝒟.fast_crossOpt τ hD haW hWΛ hb) hM) hWΛ hmW
  have isS : Fast Λ 1 1 (Code.word q (SlotDigits b S)).option Code.bool Option.isSome :=
    ((Fast.small (a := (Code.bool (q := q))) (b := Code.bool) (fun s => s) (by simp)).wire_in
      (c := (Code.word q (SlotDigits b S)).option) (g := Option.isSome) ⟨fun _ => .inl (), fun _ _ _ => rfl⟩
      fun o _ => by rcases o <;> rfl)
  have c2 := fast_finNum (Fast.card_filter (N := M) (fun _ => isS) hM) hWΛ hmW
  have c3 := (((Fast.div_const (L := Λ) hWΛ (shifts_pos (S := S))).mono le_rfl (Records.pos (L := Λ)))).comp
    ((Fast.add_num (N := M) hW1).comp (c2.pair c2))
  have c4 := (Fast.le_num (N := M) hW1).comp (c1.pair (c3.mono_exp (k' := 300) (by omega)))
  refine (c4.mono_exp (by omega)).congr fun x => ?_
  have hc : ∀ s : Finset (Fin m), #s < q ^ W := fun s =>
    (card_le_univ s).trans_lt (by rw [Fintype.card_fin]; omega)
  have hc2 : ∀ s : Finset (Fin m), #s + #s < q ^ W := fun s => by
    have := (card_le_univ s).trans (by rw [Fintype.card_fin]); omega
  simp only [trFlag, decide_eq_decide, Fin.le_def, val_numOf (hc _), Fin.val_add,
    Nat.mod_eq_of_lt (hc2 _)]

theorem a_le_W (hW : 𝒟.NumBound W m) : a ≤ W := by
  have hq2 : 2 ≤ q := Fact.out
  unfold NumBound at hW
  have : q ^ a < q ^ W := by have := Nat.one_le_pow a q (by omega); omega
  exact ((Nat.pow_lt_pow_iff_right (by omega)).mp this).le

/-- The translate, as a circuit on the array of slots. -/
theorem fast_trNum (hD : shifts S * stride S ≤ 𝒟.D) (hW : 𝒟.NumBound W m) (hWΛ : W ≤ Λ)
    (hb : 1 + b + 2 * winCard S ≤ Λ) (hN : shifts S * (m + 1) + shifts S + 1 ≤ N) :
    Fast Λ N 520 ((Code.word q (SlotDigits b S)).option.pi (Fin m)) (numCode q W) (𝒟.trNum W) := by
  have hL := LogScale.le q Λ
  have hq2 : 2 ≤ q := Fact.out
  have haW := 𝒟.a_le_W hW
  have hNN : N ≤ 2 ^ Λ := Records.le
  haveI : Records Λ (m + 1) := ⟨by omega, by
    have : shifts S * (m + 1) ≥ m + 1 := Nat.le_mul_of_pos_left _ shifts_pos
    omega⟩
  let A := (Code.word q (SlotDigits b S)).option.pi (Fin m)
  have h1 : Fast Λ N 3 A (A.pi (Fin (shifts S))) fun x _ => x := by
    refine Fast.read (k := 1) ?_ Prod.snd fun _ _ => rfl
    rw [Code.size_pi, Code.size_pi, Code.size_option, Code.size_word, card_slotDigits, Fintype.card_fin,
      Fintype.card_fin, pow_one]
    calc shifts S * (m * (b + 2 * winCard S + 1)) = (shifts S * m) * (b + 2 * winCard S + 1) := by ring
      _ ≤ N * Λ := Nat.mul_le_mul (by nlinarith) (by omega)
  have h2 := Fast.map' (I := Fin (shifts S)) (N := m + 1) (N' := N)
    (fun τ => 𝒟.fast_trFlag τ hD hW haW hWΛ (by omega) (M := m + 1) le_rfl)
    (by rw [Fintype.card_fin]; omega)
  have h3 := Fast.find (N := N) (n := shifts S) (p := fun _ b => b)
    (fun _ => Fast.small (a := (Code.bool (q := q))) (b := Code.bool) (L := Λ) (fun s => s) (by simp))
        (by omega)
  have hsW : shifts S ≤ q ^ W := by
    have : shifts S ≤ shifts S * stride S := Nat.le_mul_of_pos_right _ (by unfold stride; omega)
    unfold NumBound at hW; omega
  have hcl : Nat.clog q (shifts S) ≤ Λ := Scan.clog_le (q := q) (L := Λ) (N := N) (by omega)
  have hfin : Fast Λ 1 5 (Code.fin (q := q) (shifts S)) (numCode q W) fun i => numOf q W (i : ℕ) := by
    have : Fast Λ 1 3 (Code.fin (q := q) (shifts S)) (Code.fin (q := q) (shifts S)) fun i => i :=
      Fast.read (k := 1) (by rw [Code.size_fin, one_mul, pow_one]; exact hcl) id fun _ _ => rfl
    exact fast_finNum this hWΛ hsW
  have h4 := Fast.option_elim (b := Code.fin (q := q) (shifts S)) (c := numCode q W) (k := 5)
    (by rw [Code.size_fin]; exact hcl.trans (Nat.le_self_pow (by norm_num) _))
    (by rw [Code.size_num]; exact hWΛ.trans (Nat.le_self_pow (by norm_num) _)) hfin (numOf q W 0)
  refine (((h4.mono le_rfl (Records.pos (L := Λ))).comp (h3.comp (h2.comp h1))).mono_exp (by omega)).congr
    fun x => ?_
  simp only [trNum]
  rcases ((List.finRange (shifts S)).find? fun τ : Fin (shifts S) => 𝒟.trFlag W τ x) with _ | τ <;> rfl

end Translate

variable {Λ N W m k : ℕ} [Fact (2 ≤ q)] [LogScale q Λ] [Records Λ N]

/-- The coordinates of the site of a slot. -/
theorem fast_slotPos (hW : 𝒟.NumBound W m) (hΛ : b + 2 * winCard S + 8 * W + 8 ≤ Λ) :
    Fast Λ 1 100 (Code.word q (SlotDigits b S)) ((numCode q W).prod (numCode q W))
      fun x => (numOf q W (𝒟.pos x).1, numOf q W (𝒟.pos x).2) := by
  have haW := 𝒟.a_le_W hW
  exact (((fast_coord (L := L) 𝒟.px haW (by omega)).pair (fast_coord (L := L) 𝒟.py haW (by omega))).mono_exp
    (by omega)).congr fun x => by rw [𝒟.pos_eq x]

/-- **The translate.** -/
theorem fast_tr (hD : shifts S * stride S ≤ 𝒟.D) (hW : 𝒟.NumBound W m)
    (hΛ : b + 2 * winCard S + 8 * W + 8 ≤ Λ) (hN : shifts S * (8 * m + 8) ≤ N) :
    Fast Λ N 600 (Code.word q (KeyDigits m b S)) (numCode q W)
      fun κ => numOf q W (𝒟.tr (usedSlots κ)) := by
  have hs := shifts_pos (S := S)
  have h1 := fast_slotOpt (b := b) (S := S) (m := m) (q := q) (Λ := Λ) (N := N) (by omega)
    (le_trans (by nlinarith) hN)
  have h2 := 𝒟.fast_trNum (Λ := Λ) (N := N) (W := W) (m := m) hD hW (by omega) (by omega)
    (le_trans (by nlinarith) hN)
  exact ((h2.comp h1).mono_exp (by omega)).congr fun κ => (𝒟.trNum_slotOpt hD hW κ).symm

/-- The validity of a key with flags `0` and `1`: the used slots are the first ones. -/
theorem fast_valid (hΛ : b + 2 * winCard S + 8 * W + 8 ≤ Λ) (hN : 8 * m + 8 ≤ N) :
    Fast Λ N 400 (Code.word q (KeyDigits m b S)) Code.bool fun κ => decide (UsesFirst (nUsed κ) κ) :=
  (fast_valid' (by omega)).mono_exp (by omega)

/-- **The items of a region**, as an array of `4 m` entries. -/
theorem fast_regionItems (h : ℕ) (ρ : ℕ × ℕ) (hh : 1 ≤ h) (hD : shifts S * stride S ≤ 𝒟.D)
    (hW : 𝒟.NumBound W m) (hΛ : b + 2 * winCard S + 8 * W + 8 ≤ Λ) (hN : shifts S * (8 * m + 8) ≤ N) :
    Fast Λ N 800 (Code.word q (KeyDigits m b S)) ((itemCode b S q W).option.pi (Fin (4 * m)))
      fun κ j => (𝒟.itemList W (𝒟.tr (usedSlots κ)) h ρ (usedSlots κ))[(j : ℕ)]? := by
  sorry

/-- **The number of items of given cells.** -/
theorem fast_cellLen {J : Type} [Fintype J] [DecidableEq J] (cs : J → ℕ × ℕ) (hD : shifts S * stride S ≤ 𝒟.D)
    (hW : 𝒟.NumBound W m) (hΛ : b + 2 * winCard S + 8 * W + 8 ≤ Λ)
    (hN : shifts S * (8 * m + 8) + Fintype.card J ≤ N) :
    Fast Λ N 800 (Code.word q (KeyDigits m b S)) ((numCode q W).pi J) fun κ j =>
      numOf q W (𝒟.items (𝒟.tr (usedSlots κ)) (cs j) (usedSlots κ)).length := by
  sorry

/-- **The item of given cells with the number `nCut * chunk D + t`** (the `t`-th item of the last chunk). -/
theorem fast_cellItem {J : Type} [Fintype J] [DecidableEq J] (cs : J → ℕ × ℕ) (t : ℕ)
    (hD : shifts S * stride S ≤ 𝒟.D) (hW : 𝒟.NumBound W m) (hΛ : b + 2 * winCard S + 8 * W + 8 ≤ Λ)
    (hN : shifts S * (8 * m + 8) + Fintype.card J ≤ N) :
    Fast Λ N 900 (Code.word q (KeyDigits m b S)) ((itemCode b S q W).option.pi J) fun κ j =>
      let s := usedSlots κ
      (𝒟.cellItems W (𝒟.tr s) (cs j) s)[𝒟.nCut (𝒟.tr s) (cs j) s * chunk 𝒟.D + t]? := by
  sorry

/-- **The exponent of the padding.** -/
theorem fast_padExp (hD : shifts S * stride S ≤ 𝒟.D) (hW : 𝒟.NumBound W m)
    (hΛ : b + 2 * winCard S + 8 * W + 8 ≤ Λ) (hN : shifts S * (8 * m + 8) ≤ N) :
    Fast Λ N 800 (Code.word q (KeyDigits m b S)) (numCode q W)
      fun κ => numOf q W (𝒟.padExp (𝒟.tr (usedSlots κ)) (usedSlots κ)) := by
  sorry

/-- **The crossing slots of a region**: used, crossing walls, and the home cell in the region. -/
theorem fast_crossSlots (h : ℕ) (ρ : ℕ × ℕ) (hD : shifts S * stride S ≤ 𝒟.D) (hW : 𝒟.NumBound W m)
    (hΛ : b + 2 * winCard S + 8 * W + 8 ≤ Λ) (hN : shifts S * (8 * m + 8) ≤ N) :
    Fast Λ N 500 (Code.word q (KeyDigits m b S)) (Code.bool.pi (Fin m)) fun κ i =>
      decide (κ (i, none) = 1 ∧ 𝒟.Crosses (𝒟.tr (usedSlots κ)) (𝒟.pos (slotRecord κ i)) ∧
        owner h (𝒟.home (𝒟.tr (usedSlots κ)) (𝒟.pos (slotRecord κ i))) = ρ) := by
  sorry

end Setup

end Exec
end GibbsDepth
