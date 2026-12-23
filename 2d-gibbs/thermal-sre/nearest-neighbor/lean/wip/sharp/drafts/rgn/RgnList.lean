import GibbsDepth.ClassicalArith

/-!
# Lists of entries grouped by cells  (DRAFT of RGN, written at the pause, NOT YET COMPILED)

`groupItems P`: every entry of a list of pairs (cell, content) with its number among the entries of its cell,
the number of entries of its cell and the content of the next entry if it has the same cell. If the cells
come one after the other, this is the list of the items of the cells (`flatMap_cellGroup`), and on a sorted
array it is computed by counting (`groupItems_ofFn`).
-/

open Finset

namespace GibbsDepth
namespace ItemLists

variable {α γ δ : Type*}

/-- `#{i | i < j ∧ p (f i)}` is the length of a filtered prefix. -/
theorem card_lt_filter_ofFn {n : ℕ} (f : Fin n → α) (p : α → Bool) (j : ℕ) :
    #{i : Fin n | (i : ℕ) < j ∧ p (f i) = true} = (((List.ofFn f).take j).filter p).length := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rcases j with _ | j
    · simp
    rw [List.ofFn_succ, List.take_succ_cons, List.filter_cons, Finset.card_filter, Fin.sum_univ_succ,
      ← Finset.card_filter]
    have e : (filter (fun i : Fin n => ((Fin.succ i : Fin (n + 1)) : ℕ) < j + 1 ∧ p (f i.succ) = true) univ) =
        filter (fun i : Fin n => (i : ℕ) < j ∧ p (f i.succ) = true) univ := by
      ext i; simp [Fin.val_succ]
    rw [e, ih (fun i => f i.succ) j]
    by_cases h : p (f 0) = true <;> simp [h, add_comm]

variable [DecidableEq γ]

/-- The number of entries of a list with the cell `c`. -/
def cnt (P : List (γ × α)) (c : γ) : ℕ := (P.filter fun z => z.1 = c).length

/-- The content of the next entry of a list if it has the cell `c`. -/
def nextIn (P : List (γ × α)) (j : ℕ) (c : γ) : Option α :=
  (P[j + 1]?).bind fun z => if z.1 = c then some z.2 else none

/-- The entries of a list of pairs (cell, content), with their number among the entries of the cell, the
number of entries of the cell, and the content of the next entry of the cell. -/
def groupItems (P : List (γ × α)) : List (γ × α × ℕ × ℕ × Option α) :=
  (List.finRange P.length).map fun j =>
    ((P.get j).1, (P.get j).2, cnt (P.take j) (P.get j).1, cnt P (P.get j).1, nextIn P j (P.get j).1)

/-- The entries of one cell. -/
def cellGroup (c : γ) (l : List α) : List (γ × α × ℕ × ℕ × Option α) :=
  (List.finRange l.length).map fun p => (c, l.get p, (p : ℕ), l.length, l[(p : ℕ) + 1]?)

theorem getElem?_groupItems (P : List (γ × α)) (j : ℕ) : (groupItems P)[j]? =
    (P[j]?).map fun z => (z.1, z.2, cnt (P.take j) z.1, cnt P z.1, nextIn P j z.1) := by
  unfold groupItems
  rw [List.getElem?_map]
  by_cases hj : j < P.length
  · rw [List.getElem?_finRange, dif_pos hj, List.getElem?_eq_getElem hj]
    rfl
  · rw [List.getElem?_finRange, dif_neg hj, List.getElem?_eq_none (by omega)]
    rfl

theorem getElem?_cellGroup (c : γ) (l : List α) (p : ℕ) : (cellGroup c l)[p]? =
    (l[p]?).map fun x => (c, x, p, l.length, l[p + 1]?) := by
  unfold cellGroup
  rw [List.getElem?_map]
  by_cases hp : p < l.length
  · rw [List.getElem?_finRange, dif_pos hp, List.getElem?_eq_getElem hp]
    rfl
  · rw [List.getElem?_finRange, dif_neg hp, List.getElem?_eq_none (by omega)]
    rfl

theorem length_cellGroup (c : γ) (l : List α) : (cellGroup c l).length = l.length := by
  simp [cellGroup]

theorem cnt_append (A B : List (γ × α)) (c : γ) : cnt (A ++ B) c = cnt A c + cnt B c := by
  simp [cnt, List.filter_append]

theorem cnt_map_self (c : γ) (l : List α) : cnt (l.map (c, ·)) c = l.length := by
  simp [cnt, List.filter_map, Function.comp_def]

theorem cnt_map_of_ne {c c' : γ} (h : c ≠ c') (l : List α) : cnt (l.map (c, ·)) c' = 0 := by
  simp [cnt, List.filter_map, Function.comp_def, h]

theorem cnt_eq_zero {P : List (γ × α)} {c : γ} (h : ∀ z ∈ P, z.1 ≠ c) : cnt P c = 0 := by
  simp only [cnt, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  exact h

/-- **The entries of a first cell** and of the rest. -/
theorem groupItems_append (c : γ) (l : List α) (P : List (γ × α)) (hP : l ≠ [] → ∀ z ∈ P, z.1 ≠ c) :
    groupItems (l.map (c, ·) ++ P) = cellGroup c l ++ groupItems P := by
  apply List.ext_getElem?
  intro j
  rw [getElem?_groupItems]
  by_cases hj : j < l.length
  · have hl : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getElem?_append_left (by simpa using hj), List.getElem?_append_left (by
      rw [length_cellGroup]; exact hj), getElem?_cellGroup, List.getElem?_map]
    rcases hx : l[j]? with _ | x
    · simp
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.take_append_of_le_length (by simp; omega), ← List.map_take, cnt_map_self, List.length_take]
        omega
      · rw [cnt_append, cnt_map_self, cnt_eq_zero (hP hl)]
        rfl
      · unfold nextIn
        by_cases hj1 : j + 1 < l.length
        · rw [List.getElem?_append_left (by simpa using hj1), List.getElem?_map,
            List.getElem?_eq_getElem hj1]
          simp
        · rw [List.getElem?_append_right (by simp; omega), List.getElem?_eq_none (l := l) (by omega)]
          rcases hz : P[j + 1 - (l.map (c, ·)).length]? with _ | z
          · rfl
          · have := hP hl z (List.mem_of_getElem? hz)
            simp [this]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by
      rw [length_cellGroup]; omega), getElem?_groupItems, length_cellGroup, List.length_map]
    rcases hz : P[j - l.length]? with _ | z
    · rfl
    · have hzP := List.mem_of_getElem? hz
      have hne : c ≠ z.1 := fun e => by
        rcases l with _ | ⟨x, l⟩
        · simp at hj
        · exact hP (by simp) z hzP e.symm
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.take_append_eq_append_take, List.take_of_length_le (by simp; omega), cnt_append,
          cnt_map_of_ne hne, zero_add, List.length_map]
      · rw [cnt_append, cnt_map_of_ne hne, zero_add]
      · unfold nextIn
        rw [List.getElem?_append_right (by simp; omega), List.length_map,
          show j + 1 - l.length = j - l.length + 1 by omega]

/-- **The items of cells that come one after the other.** -/
theorem flatMap_cellGroup (cs : List δ) (cell : δ → γ) (ls : δ → List α)
    (hcs : cs.Pairwise fun c c' => ls c ≠ [] → ls c' ≠ [] → cell c ≠ cell c') :
    cs.flatMap (fun c => cellGroup (cell c) (ls c)) =
      groupItems (cs.flatMap fun c => (ls c).map (cell c, ·)) := by
  induction cs with
  | nil => simp [groupItems]
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hcs
    rw [List.flatMap_cons, List.flatMap_cons, groupItems_append, ih h2]
    intro hl z hz
    obtain ⟨c', hc', hz'⟩ := List.mem_flatMap.mp hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz'
    exact fun e => h1 c' hc' hl (List.ne_nil_of_mem hx) e.symm

/-- **Grouped entries of a sorted array**, by counting. -/
theorem groupItems_ofFn {n : ℕ} (y : Fin n → Option (γ × α))
    (hy : (List.ofFn y).Pairwise fun x x' => x'.isSome = true → x.isSome = true) (j : Fin n) :
    (groupItems (List.ofFn y).reduceOption)[(j : ℕ)]? = (y j).map fun z =>
      (z.1, z.2, #{j' | j' < j ∧ (y j').map Prod.fst = some z.1}, #{j' | (y j').map Prod.fst = some z.1},
        if h : (j : ℕ) + 1 < n then (y ⟨j + 1, h⟩).bind (fun z' => if z'.1 = z.1 then some z'.2 else none)
        else none) := by
  set P := (List.ofFn y).reduceOption with hPdef
  have hP (i : ℕ) : P[i]? = (List.ofFn y)[i]?.join := ListSort.getElem?_reduceOption hy i
  have hPy (i : Fin n) : P[(i : ℕ)]? = y i := by rw [hP, List.getElem?_ofFn]; simp
  have hlen : P.length ≤ n := by
    have := List.length_reduceOption_le (List.ofFn y)
    simpa using this
  rw [getElem?_groupItems, hPy]
  rcases hz : y j with _ | z
  · rfl
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
  have hjP : (j : ℕ) < P.length := by
    by_contra h
    have := hPy j
    rw [List.getElem?_eq_none (by omega), hz] at this
    cases this
  -- the entries before `j` are not blank
  have htake : (List.ofFn y).take j = (P.take j).map some := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_map, List.getElem?_take]
    by_cases hi : i < j
    · rw [if_pos hi, if_pos hi, List.getElem?_ofFn, dif_pos (by omega)]
      have h1 := hPy ⟨i, by omega⟩
      rw [List.getElem?_eq_getElem (by omega)] at h1 ⊢
      rw [← h1]
      rfl
    · rw [if_neg hi, if_neg hi]
      rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [card_lt_filter_ofFn y (fun o => decide (o.map Prod.fst = some z.1)) j, htake, List.filter_map,
      List.length_map]
    unfold cnt
    congr 2
    funext z'
    simp [Function.comp_def]
  · have e : #{j' : Fin n | (y j').map Prod.fst = some z.1} =
        #{j' : Fin n | (j' : ℕ) < n ∧ decide ((y j').map Prod.fst = some z.1) = true} := by
      congr 1; ext j'; simp [j'.2]
    rw [e, card_lt_filter_ofFn y (fun o => decide (o.map Prod.fst = some z.1)) n,
      List.take_of_length_le (by simp)]
    unfold cnt
    rw [hPdef, ListSort.reduceOption_filter (key := Prod.fst)]
    have h1 : ∀ o ∈ (List.ofFn y).filter (fun o => decide (o.map Prod.fst = some z.1)), o.isSome = true := by
      intro o ho
      rcases o with _ | o
      · simp at ho
      · rfl
    generalize (List.ofFn y).filter (fun o => decide (o.map Prod.fst = some z.1)) = l at h1 ⊢
    induction l with
    | nil => rfl
    | cons o l ih =>
      rcases o with _ | o
      · simp at h1
      · rw [List.reduceOption_cons_of_some, List.length_cons, List.length_cons,
          ih fun o ho => h1 o (by simp [ho])]
  · unfold nextIn
    by_cases hj1 : (j : ℕ) + 1 < n
    · rw [dif_pos hj1, hPy ⟨j + 1, hj1⟩]
    · rw [dif_neg hj1, List.getElem?_eq_none (by omega)]
      rfl

end ItemLists
end GibbsDepth
