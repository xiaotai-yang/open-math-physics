import GibbsDepth.ExecCount
import GibbsDepth.ExecAlgebra
import GibbsDepth.ClassicalDigits

/-!
# The executor: the identity for one path

For the slots `s` of a path, the product of the operators of all regions, summed over the labels of the slots, is
a multiple of the coefficient of the path times the word with separators (`Setup.sum_labels_prod_regionOp`).

The proof: the word with separators is a product over the epochs (`sepWord_eq_rangeForm`). The operator of a cell is
the same product with the parts of the operations in the cell (`cellSeq_eq_rangeForm`), and the products of the
cells combine to the product of the whole operations (`rangeForm_parts`). For a crossing slot the parts are the parts
of a Weyl operator, and the sum over the labels with the coefficients gives back the operation.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

namespace Exec

/-! ### Digits -/

section Digits
variable {q : ℕ} [NeZero q]

theorem digitNum_eq_lexNum' {m : ℕ} (w : Word (Fin m) q) : digitNum w = (lexNum q m w : ℕ) :=
  (lexNum_val w).symm

theorem digitNum_lt' {m : ℕ} (w : Word (Fin m) q) : digitNum w < q ^ m := by
  rw [digitNum_eq_lexNum']
  exact (lexNum q m w).isLt

theorem digitNum_mono {m : ℕ} {x y : Word (Fin m) q} (h : toLex x ≤ toLex y) : digitNum x ≤ digitNum y := by
  rw [digitNum_eq_lexNum', digitNum_eq_lexNum']
  exact (lexNum_le_iff x y).mpr h

/-- The first digits of records are monotone in the records. -/
theorem lead_mono {b g : ℕ} (hg : g ≤ b) {r r' : Rec b q} (h : r ≤ r') : lead hg r ≤ lead hg r' := by
  rcases h.lt_or_eq with h | h
  · obtain ⟨i, hi, hlt⟩ := h
    by_cases hig : (i : ℕ) < g
    · refine le_of_lt ⟨⟨i, hig⟩, fun j hj => hi (Fin.castLE hg j) hj, hlt⟩
    · refine le_of_eq (congrArg toLex (funext fun j => hi (Fin.castLE hg j) ?_))
      show (j : ℕ) < i
      have := j.2
      omega
  · rw [h]

end Digits

/-! ### Products with a factor at one place -/

theorem list_prod_map_ite_eq {ι M : Type*} [DecidableEq ι] [Monoid M] {l : List ι} (hl : l.Nodup) {a : ι}
    (ha : a ∈ l) (A : M) : (l.map fun c => if c = a then A else 1).prod = A := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons]
    by_cases hc : c = a
    · subst hc
      rw [if_pos rfl, List.prod_eq_one fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        refine if_neg fun h => h1 ?_
        rw [← h]
        exact hd, mul_one]
    · rw [if_neg hc, one_mul, ih h2 ((List.mem_cons.mp ha).resolve_left (Ne.symm hc))]

namespace Setup
variable {L q a b S e : ℕ} [NeZero L] [NeZero q] (𝒟 : Setup L q a b S e) {n : ℕ}

/-! ### Records and epochs -/

/-- The position of a record. -/
def posR (r : Rec b q) : ℕ × ℕ := coord 𝒟.o (readSite 𝒟.o 𝒟.px 𝒟.py (ofLex r))

/-- The epoch of a record. -/
def ep (r : Rec b q) : ℕ := digitNum (lead 𝒟.he r)

theorem pos_eq (x : Slot b S q) : 𝒟.pos x = 𝒟.posR (recOf x) := rfl

theorem epoch_eq (x : Slot b S q) : 𝒟.epoch x = 𝒟.ep (recOf x) := rfl

theorem ep_mono {r r' : Rec b q} (h : r ≤ r') : 𝒟.ep r ≤ 𝒟.ep r' :=
  digitNum_mono (lead_mono 𝒟.he h)

theorem ep_lt (r : Rec b q) : 𝒟.ep r < q ^ e := digitNum_lt' _

/-- The sorted slots are sorted by their records. -/
theorem pairwise_srt (s : Fin n → Slot b S q) :
    (List.ofFn (srt s)).Pairwise fun x y => recOf x ≤ recOf y := by
  have h : (List.ofFn fun i => recOf (srt s i)).Pairwise (· ≤ ·) :=
    (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort fun i => recOf (s i))).pairwise
  have e1 : (List.ofFn fun i => recOf (srt s i)) = (List.ofFn (srt s)).map recOf := by rw [List.map_ofFn]; rfl
  rw [e1] at h
  exact List.pairwise_map.mp h

theorem pairwise_epoch (s : Fin n → Slot b S q) :
    (List.ofFn (srt s)).Pairwise fun x y => 𝒟.epoch x ≤ 𝒟.epoch y :=
  (pairwise_srt s).imp fun h => 𝒟.ep_mono h

/-- **The word with separators** is the product over the epochs of the sorted slots. -/
theorem sepWord_eq_rangeForm (s : Fin n → Slot b S q) :
    𝒟.X.sepWord 𝒟.ep (q ^ e) (letterProj 𝒟.J 𝒟.w) (List.ofFn fun i => recOf (s i)) =
      rangeForm (letterProj 𝒟.J 𝒟.w) 𝒟.epoch (fun x => 𝒟.X.op (recOf x)) (List.ofFn (srt s))
        (List.range (q ^ e)) := by
  unfold PathSum.sepWord rangeForm
  congr 2
  refine List.map_congr_left fun A _ => ?_
  congr 1
  unfold PathSum.word
  have hperm : (List.ofFn fun i => recOf (s i)).Perm ((List.ofFn (srt s)).map recOf) := by
    rw [List.map_ofFn]
    exact (Equiv.Perm.ofFn_comp_perm _ _).symm
  have hsort : ((List.ofFn fun i => recOf (s i)).filter fun r => decide (𝒟.ep r = A)).insertionSort (· ≤ ·) =
      ((List.ofFn (srt s)).map recOf).filter fun r => decide (𝒟.ep r = A) := by
    refine List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 => le_antisymm h1 h2)
      (List.pairwise_insertionSort _ _) ?_ ((List.perm_insertionSort _ _).trans (hperm.filter _))
    exact ((List.pairwise_map.mpr (pairwise_srt s)).sublist List.filter_sublist)
  rw [hsort, List.filter_map, List.map_map]
  rfl

/-- The part of the operation of a slot in a cell. -/
def part (τ : ℕ) (c : ℕ × ℕ) (x : Slot b S q) : Op (Site L) q :=
  if c ∈ 𝒟.touched τ (𝒟.pos x) then 𝒟.itemOp τ c x else 1

theorem supportedOn_part {T τ : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S) (c : ℕ × ℕ) (x : Slot b S q) :
    SupportedOn (𝒟.cellSites τ c) (𝒟.part τ c x) := by
  unfold part
  split_ifs with h
  · exact 𝒟.supportedOn_itemOp hX hD hτ h
  · exact SupportedOn.one _

theorem cellProj_idem (τ : ℕ) (c : ℕ × ℕ) : 𝒟.cellProj τ c * 𝒟.cellProj τ c = 𝒟.cellProj τ c :=
  (letterProj_isProj _ _).sq

/-- **The operator of a cell** is the product over the epochs of the parts of the operations in the cell. -/
theorem cellSeq_eq_rangeForm (τ : ℕ) (c : ℕ × ℕ) (s : Fin n → Slot b S q) :
    𝒟.cellSeq τ c s = rangeForm (𝒟.cellProj τ c) 𝒟.epoch (𝒟.part τ c) (List.ofFn (srt s)) (List.range (q ^ e)) := by
  have hpair : (𝒟.items τ c s).Pairwise fun x y => 𝒟.epoch x ≤ 𝒟.epoch y :=
    (𝒟.pairwise_epoch s).sublist List.filter_sublist
  have h1 : (List.ofFn (𝒟.step τ c (𝒟.items τ c s))).prod =
      sepTail (𝒟.cellProj τ c) 𝒟.epoch (𝒟.itemOp τ c) (𝒟.items τ c s) :=
    ofFn_steps _ _ _ _
  rw [cellSeq, h1, ← rangeForm_eq_sepTail (𝒟.cellProj_idem τ c) (q ^ e) 0 _ hpair
    (fun x _ => ⟨Nat.zero_le _, by rw [zero_add]; exact 𝒟.ep_lt _⟩), ← List.range_eq_range',
    ← rangeForm_congr fun x hx => if_pos (𝒟.mem_touched_of_mem_items hx), items,
    rangeForm_filter fun x _ hx => if_neg (by simpa using hx)]
  rfl

theorem letterProj_mul_letterProj {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V) (w : Word V q) :
    letterProj A w * letterProj B w = letterProj (A ∪ B) w := by
  rw [letterProj, letterProj, letterProj, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [ite_zero_mul_ite_zero, one_mul]
  refine WordPhase.ite_congr' ⟨fun h x hx => (mem_union.mp hx).elim (h.1 x) (h.2 x), fun h =>
    ⟨fun x hx => h x (mem_union_left _ hx), fun x hx => h x (mem_union_right _ hx)⟩⟩ rfl rfl

theorem letterProj_empty' {V : Type*} [Fintype V] [DecidableEq V] (w : Word V q) :
    letterProj (∅ : Finset V) w = 1 := by
  rw [letterProj, ← diagonal_one]
  congr 1
  funext i
  have h : AgreeOn ∅ i w := fun x hx => absurd hx (notMem_empty x)
  simp only [h, if_true]

theorem prod_letterProj_inter {ι V : Type*} [DecidableEq ι] [Fintype V] [DecidableEq V] (J : Finset V)
    (Z : ι → Finset V) (w : Word V q) (l : List ι) :
    (l.map fun c => letterProj (J ∩ Z c) w).prod = letterProj (J ∩ l.toFinset.biUnion Z) w := by
  induction l with
  | nil => simp [letterProj_empty']
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, ih, letterProj_mul_letterProj, List.toFinset_cons, biUnion_insert,
      inter_union_distrib_left]

/-- The letter projections of the cells combine to the letter projection on `J`. -/
theorem prod_cellProj (hJ : 𝒟.J ⊆ digitBox q a 𝒟.o) (τ : ℕ) :
    (𝒟.cells.map fun c => 𝒟.cellProj τ c).prod = letterProj 𝒟.J 𝒟.w := by
  unfold cellProj
  rw [prod_letterProj_inter, inter_eq_left.mpr]
  intro y hy
  exact mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr (𝒟.home_mem_cells τ (coord 𝒟.o y)),
    𝒟.mem_cellSites_home (hJ hy)⟩

/-- **The product of all cells** is the product over the epochs of the products of the parts. -/
theorem prod_cellSeq {T τ : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S) (hJ : 𝒟.J ⊆ digitBox q a 𝒟.o) (s : Fin n → Slot b S q) :
    (𝒟.cells.map fun c => 𝒟.cellSeq τ c s).prod = rangeForm (letterProj 𝒟.J 𝒟.w) 𝒟.epoch
      (fun x => (𝒟.cells.map fun c => 𝒟.part τ c x).prod) (List.ofFn (srt s)) (List.range (q ^ e)) := by
  simp only [𝒟.cellSeq_eq_rangeForm τ _ s]
  rw [← 𝒟.prod_cellProj hJ τ]
  exact (rangeForm_parts (𝒟.pairwise_disjoint_cells τ) (𝒟.cellProj τ) (fun x c => 𝒟.part τ c x) _ _
    (fun c _ => 𝒟.supportedOn_cellProj τ c) fun x _ c _ => 𝒟.supportedOn_part hX hD hτ c x).symm

/-! ### The parts of one operation -/

/-- An operation that does not cross a wall is the part in its cell. -/
theorem prod_part_of_not_crosses {τ : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S) {x : Slot b S q}
    (hc : ¬ 𝒟.Crosses τ (𝒟.pos x)) : (𝒟.cells.map fun c => 𝒟.part τ c x).prod = 𝒟.X.op (recOf x) := by
  have h : ∀ c, 𝒟.part τ c x = if c = 𝒟.home τ (𝒟.pos x) then 𝒟.X.op (recOf x) else 1 := fun c => by
    have ht := 𝒟.touched_of_not_crosses (mul_stride_le hD hτ) (two_mul_lt_of_le hD) hc
    unfold part
    by_cases hc' : c = 𝒟.home τ (𝒟.pos x)
    · rw [if_pos (by rw [ht, hc']; exact mem_singleton_self _), if_pos hc', itemOp, if_neg hc]
    · rw [if_neg (by rw [ht, mem_singleton]; exact hc'), if_neg hc']
  simp only [h]
  exact list_prod_map_ite_eq 𝒟.nodup_cells (𝒟.home_mem_cells _ _) _

theorem winSite_injective (hL : 2 * S + 1 ≤ L) (x : Slot b S q) : Function.Injective (𝒟.winSite x) := by
  intro i j h
  simp only [winSite, Prod.mk.injEq] at h
  have h1 : ((i.1 : ℕ) : ZMod L) = ((j.1 : ℕ) : ZMod L) := by linear_combination h.1
  have h2 : ((i.2 : ℕ) : ZMod L) = ((j.2 : ℕ) : ZMod L) := by linear_combination h.2
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1 h2
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- The window of a slot as an embedding. -/
def winEmb (hL : 2 * S + 1 ≤ L) (x : Slot b S q) : Win S ↪ Site L := ⟨𝒟.winSite x, 𝒟.winSite_injective hL x⟩

theorem nbhd_subset_win (hL : 2 * S + 1 ≤ L) (x : Slot b S q) : nbhd {𝒟.site x} S ⊆ univ.map (𝒟.winEmb hL x) := by
  intro y hy
  obtain ⟨⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ := 𝒟.winPt_of_dist x (mem_nbhd_singleton.mp hy)
  refine mem_map.mpr ⟨(⟨d₁, by have := h₁.1; omega⟩, ⟨d₂, by have := h₂.1; omega⟩), mem_univ _, ?_⟩
  have e₁ := h₁.2
  have e₂ := h₂.2
  rw [𝒟.cast_coord_fst, pos, 𝒟.cast_coord_fst] at e₁
  rw [𝒟.cast_coord_snd, pos, 𝒟.cast_coord_snd] at e₂
  show 𝒟.winSite x _ = y
  refine Prod.ext ?_ ?_
  · simp only [winSite]; linear_combination -e₁
  · simp only [winSite]; linear_combination -e₂

theorem supportedOn_op_win {T : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hL : 2 * S + 1 ≤ L) (x : Slot b S q) : SupportedOn (univ.map (𝒟.winEmb hL x)) (𝒟.X.op (recOf x)) :=
  (𝒟.supportedOn_op hX x).mono (inter_subset_left.trans (𝒟.nbhd_subset_win hL x))

/-- The number of a crossing slot is the coefficient of its label extended to the torus. -/
theorem labelCoeff_winOp {T : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hL : 2 * S + 1 ≤ L) (x : Slot b S q) (w : Label (Win S) q) :
    labelCoeff (𝒟.winOp x) w = labelCoeff (𝒟.X.op (recOf x)) (Function.extend (𝒟.winSite x) w 0) :=
  labelCoeff_extend (𝒟.winEmb hL x) (𝒟.supportedOn_op_win hX hL x) w

/-- **A crossing operation with a nonzero number** is the product of the parts of the Weyl operator of its
label. -/
theorem prod_part_of_crosses {T τ : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S) (hL : 2 * S + 1 ≤ L) {x : Slot b S q}
    (hc : 𝒟.Crosses τ (𝒟.pos x)) (hne : labelCoeff (𝒟.winOp x) (labOf x) ≠ 0) :
    (𝒟.cells.map fun c => 𝒟.part τ c x).prod = weylAll (Function.extend (𝒟.winSite x) (labOf x) 0) := by
  set Λ := Function.extend (𝒟.winSite x) (labOf x) 0 with hΛ
  have hvan : ∀ y, Λ y ≠ 0 → y ∈ nbhd {𝒟.site x} S ∩ digitBox q a 𝒟.o := fun y hy => by
    by_contra hy'
    exact hne (by rw [𝒟.labelCoeff_winOp hX hL]; exact labelCoeff_eq_zero (𝒟.supportedOn_op hX x) hy' hy)
  have hjunk : (𝒟.nCells, 𝒟.nCells) ∉ 𝒟.cells := fun h => by have := (𝒟.mem_cells.mp h).1; omega
  set junk : ℕ × ℕ := (𝒟.nCells, 𝒟.nCells)
  let cellFn : Site L → ℕ × ℕ := fun y => if y ∈ digitBox q a 𝒟.o then 𝒟.home τ (coord 𝒟.o y) else junk
  have hcov : ∀ y, cellFn y ∈ 𝒟.cells ++ [junk] := fun y => by
    simp only [cellFn]
    split_ifs
    · exact List.mem_append_left _ (𝒟.home_mem_cells _ _)
    · exact List.mem_append_right _ (List.mem_singleton_self _)
  have hnd : (𝒟.cells ++ [junk]).Nodup :=
    List.nodup_append.mpr ⟨𝒟.nodup_cells, List.nodup_singleton _, fun c hc c' hc' => by
      rw [List.mem_singleton.mp hc']; exact fun h => hjunk (h ▸ hc)⟩
  have hcell : ∀ c ∈ 𝒟.cells, ∀ y, cellFn y = c ↔ y ∈ 𝒟.cellSites τ c := fun c hc y => by
    simp only [cellFn, cellSites, mem_filter]
    split_ifs with hy
    · exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    · exact ⟨fun h => absurd (h ▸ hc) hjunk, fun h => absurd h.1 hy⟩
  rw [weylAll_eq_prod_cells cellFn _ hnd hcov Λ, List.map_append, List.prod_append]
  have h1 : weylAll (fun y => if cellFn y = junk then Λ y else 0) = 1 := by
    have h0 : (fun y => if cellFn y = junk then Λ y else 0) = 0 := funext fun y => by
      rw [Pi.zero_apply]
      split_ifs with h
      · by_contra hy
        have := (mem_inter.mp (hvan y hy)).2
        simp only [cellFn, if_pos this] at h
        exact hjunk (h ▸ 𝒟.home_mem_cells _ _)
      · rfl
    rw [h0, weylAll_zero]
  rw [List.map_singleton, List.prod_singleton, h1, mul_one]
  refine congrArg List.prod (List.map_congr_left fun c hcc => ?_)
  unfold part
  split_ifs with hct
  · rw [itemOp, if_pos hc]
    congr 1
    funext y
    exact if_congr (hcell c hcc y).symm rfl rfl
  · have h0 : (fun y => if cellFn y = c then Λ y else 0) = 0 := funext fun y => by
      rw [Pi.zero_apply]
      split_ifs with h
      · by_contra hy
        obtain ⟨hy₁, hy₂⟩ := mem_inter.mp (hvan y hy)
        obtain ⟨⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ := 𝒟.winPt_of_dist x (mem_nbhd_singleton.mp hy₁)
        have h3 := 𝒟.home_mem_touched (τ := τ) (mul_stride_le hD hτ) (two_mul_lt_of_le hD) h₁ h₂
        simp only [cellFn, if_pos hy₂] at h
        exact hct (h ▸ h3)
      · rfl
    rw [h0, weylAll_zero]

/-! ### Slots with labels -/

/-- The slot with the record `r` and the label digits `l`. -/
def mkSlot (r : Word (Fin b) q) (l : Word (Win S ⊕ Win S) q) : Slot b S q := Sum.elim r l

theorem recOf_mkSlot (r : Word (Fin b) q) (l : Word (Win S ⊕ Win S) q) : recOf (mkSlot r l) = toLex r := rfl

theorem labOf_mkSlot (r : Word (Fin b) q) (l : Word (Win S ⊕ Win S) q) : labOf (mkSlot r l) = toLabel l := rfl

theorem site_mkSlot (r : Word (Fin b) q) (l : Word (Win S ⊕ Win S) q) :
    𝒟.site (mkSlot r l) = readSite 𝒟.o 𝒟.px 𝒟.py r := rfl

theorem pos_mkSlot (r : Word (Fin b) q) (l l' : Word (Win S ⊕ Win S) q) : 𝒟.pos (mkSlot r l) = 𝒟.pos (mkSlot r l') :=
  rfl

theorem winSite_mkSlot (r : Word (Fin b) q) (l l' : Word (Win S ⊕ Win S) q) :
    𝒟.winSite (mkSlot r l) = 𝒟.winSite (mkSlot r l') := by
  unfold winSite
  rw [𝒟.site_mkSlot, 𝒟.site_mkSlot]

theorem winOp_mkSlot (r : Word (Fin b) q) (l l' : Word (Win S ⊕ Win S) q) :
    𝒟.winOp (mkSlot r l) = 𝒟.winOp (mkSlot r l') := by
  unfold winOp
  rw [recOf_mkSlot, recOf_mkSlot, 𝒟.winSite_mkSlot r l l']

/-- **The sum over the labels of a crossing slot** gives back its operation. -/
theorem sum_labels_of_crosses {T τ : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S) (hL : 2 * S + 1 ≤ L) (r : Word (Fin b) q)
    (hc : 𝒟.Crosses τ (𝒟.pos (mkSlot r 0))) :
    ∑ l : Word (Win S ⊕ Win S) q, labelCoeff (𝒟.winOp (mkSlot r l)) (labOf (mkSlot r l)) •
      (𝒟.cells.map fun c => 𝒟.part τ c (mkSlot r l)).prod = 𝒟.X.op (toLex r) := by
  have h1 : ∀ l : Word (Win S ⊕ Win S) q, labelCoeff (𝒟.winOp (mkSlot r l)) (labOf (mkSlot r l)) •
      (𝒟.cells.map fun c => 𝒟.part τ c (mkSlot r l)).prod = labelCoeff (𝒟.winOp (mkSlot r 0)) (toLabel l) •
        weylAll (Function.extend (𝒟.winSite (mkSlot r 0)) (toLabel l) 0) := fun l => by
    have hc' : 𝒟.Crosses τ (𝒟.pos (mkSlot r l)) := by rw [𝒟.pos_mkSlot r l 0]; exact hc
    by_cases hne : labelCoeff (𝒟.winOp (mkSlot r 0)) (toLabel l) = 0
    · rw [𝒟.winOp_mkSlot r l 0, labOf_mkSlot, hne, zero_smul, zero_smul]
    · have hne' : labelCoeff (𝒟.winOp (mkSlot r l)) (labOf (mkSlot r l)) ≠ 0 := by
        rw [𝒟.winOp_mkSlot r l 0, labOf_mkSlot]; exact hne
      rw [𝒟.prod_part_of_crosses hX hD hτ hL hc' hne', 𝒟.winOp_mkSlot r l 0, labOf_mkSlot,
        𝒟.winSite_mkSlot r l 0]
  rw [sum_congr rfl fun l _ => h1 l, sum_toLabel (fun w => labelCoeff (𝒟.winOp (mkSlot r 0)) w •
    weylAll (Function.extend (𝒟.winSite (mkSlot r 0)) w 0))]
  exact sum_labelCoeff_extend (𝒟.winEmb hL (mkSlot r 0)) (𝒟.supportedOn_op_win hX hL (mkSlot r 0))

/-- The sum over the labels of a slot that does not cross. -/
theorem sum_labels_of_not_crosses {τ : ℕ} (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S)
    (r : Word (Fin b) q) (hc : ¬ 𝒟.Crosses τ (𝒟.pos (mkSlot r 0))) :
    ∑ l : Word (Win S ⊕ Win S) q, (𝒟.cells.map fun c => 𝒟.part τ c (mkSlot r l)).prod =
      ((q : ℂ) ^ (2 * winCard S)) • 𝒟.X.op (toLex r) := by
  rw [sum_congr rfl fun l _ => 𝒟.prod_part_of_not_crosses hD hτ (x := mkSlot r l) hc]
  simp only [recOf_mkSlot]
  rw [sum_const, card_univ,
    Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  push_cast
  unfold winCard
  ring

/-! ### Products over the regions -/

theorem mem_cellList {h : ℕ} (hh : 1 ≤ h) {ρ c : ℕ × ℕ} : c ∈ cellList h ρ ↔ owner h c = ρ := by
  rw [cellList, show (List.range h).product (List.range h) = List.range h ×ˢ List.range h from rfl, List.mem_map]
  constructor
  · rintro ⟨⟨k₁, k₂⟩, hk, rfl⟩
    rw [List.mem_product, List.mem_range, List.mem_range] at hk
    refine Prod.ext ?_ ?_
    · show (ρ.1 * h + k₁) / h = ρ.1
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk.1, zero_add]
    · show (ρ.2 * h + k₂) / h = ρ.2
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk.2, zero_add]
  · rintro rfl
    refine ⟨(c.1 % h, c.2 % h), ?_, Prod.ext (Nat.div_add_mod' c.1 h) (Nat.div_add_mod' c.2 h)⟩
    rw [List.mem_product, List.mem_range, List.mem_range]
    exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

theorem nodup_cellList (h : ℕ) (ρ : ℕ × ℕ) : (cellList h ρ).Nodup := by
  refine (List.nodup_range.product List.nodup_range).map fun k k' hk => ?_
  simp only [Prod.mk.injEq, add_right_inj] at hk
  exact Prod.ext hk.1 hk.2

/-- **A list of regions that covers the cells**: every used cell belongs to exactly one region of the list, and
the region `(0, 0)` is in the list. -/
structure Covers (h : ℕ) (Rs : List (ℕ × ℕ)) : Prop where
  one_le : 1 ≤ h
  nodup : Rs.Nodup
  root : (0, 0) ∈ Rs
  cover : ∀ c, 𝒟.Used c → owner h c ∈ Rs

variable {𝒟} in
theorem Covers.nodup_flatMap {h : ℕ} {Rs : List (ℕ × ℕ)} (hR : 𝒟.Covers h Rs) :
    (Rs.flatMap (cellList h)).Nodup :=
  List.nodup_flatMap.mpr ⟨fun ρ _ => nodup_cellList h ρ, hR.nodup.imp fun {ρ ρ'} hne c hc hc' =>
    hne (((mem_cellList hR.one_le).mp hc).symm.trans ((mem_cellList hR.one_le).mp hc'))⟩

variable {𝒟} in
theorem Covers.perm_cells {h : ℕ} {Rs : List (ℕ × ℕ)} (hR : 𝒟.Covers h Rs) :
    ((Rs.flatMap (cellList h)).filter fun c => decide (𝒟.Used c)).Perm
      (𝒟.cells.filter fun c => decide (𝒟.Used c)) := by
  refine (List.perm_ext_iff_of_nodup (hR.nodup_flatMap.filter _) (𝒟.nodup_cells.filter _)).mpr fun c => ?_
  simp only [List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
  exact ⟨fun hc => ⟨hc.2.1, hc.2⟩, fun hc => ⟨⟨owner h c, hR.cover c hc.2, (mem_cellList hR.one_le).mpr rfl⟩,
    hc.2⟩⟩

theorem list_prod_map_filter {α M : Type*} [Monoid M] {l : List α} {f : α → M} {t : α → Bool}
    (h : ∀ x ∈ l, t x = false → f x = 1) : ((l.filter t).map f).prod = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih fun y hy => h y (by simp [hy])
    by_cases hx : t x
    · rw [List.filter_cons_of_pos hx, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih']
    · rw [List.filter_cons_of_neg hx, List.map_cons, List.prod_cons, h x (by simp) (by simpa using hx),
        one_mul, ih']

variable {𝒟} in
/-- **Products over the cells of the regions** are products over all cells. -/
theorem Covers.prod_cells {M : Type*} [Monoid M] {h : ℕ} {Rs : List (ℕ × ℕ)} (hR : 𝒟.Covers h Rs)
    (f : ℕ × ℕ → M) (hf : ∀ c, ¬ 𝒟.Used c → f c = 1)
    (hcomm : ∀ c ∈ 𝒟.cells, ∀ c' ∈ 𝒟.cells, Commute (f c) (f c')) :
    (Rs.map fun ρ => ((cellList h ρ).map f).prod).prod = (𝒟.cells.map f).prod := by
  have e1 : (Rs.map fun ρ => ((cellList h ρ).map f).prod).prod = ((Rs.flatMap (cellList h)).map f).prod := by
    rw [List.flatMap, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
    rfl
  rw [e1, ← list_prod_map_filter (t := fun c => decide (𝒟.Used c)) fun c _ hc => hf c (by simpa using hc),
    ← list_prod_map_filter (l := 𝒟.cells) (t := fun c => decide (𝒟.Used c)) fun c _ hc =>
      hf c (by simpa using hc)]
  refine (hR.perm_cells.map f).prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall_mem_list fun c hc c' hc' =>
    hcomm c (of_decide_eq_true (List.mem_filter.mp hc).2).1 c' (of_decide_eq_true (List.mem_filter.mp hc').2).1))

theorem list_sum_map_filter {α : Type*} {l : List α} {f : α → ℕ} {t : α → Bool}
    (h : ∀ x ∈ l, t x = false → f x = 0) : ((l.filter t).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih fun y hy => h y (by simp [hy])
    by_cases hx : t x
    · rw [List.filter_cons_of_pos hx, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih']
    · rw [List.filter_cons_of_neg hx, List.map_cons, List.sum_cons, h x (by simp) (by simpa using hx),
        zero_add, ih']

variable {𝒟} in
/-- Sums over the cells of the regions are sums over all cells. -/
theorem Covers.sum_cells {h : ℕ} {Rs : List (ℕ × ℕ)} (hR : 𝒟.Covers h Rs) (f : ℕ × ℕ → ℕ)
    (hf : ∀ c, ¬ 𝒟.Used c → f c = 0) :
    (Rs.map fun ρ => ((cellList h ρ).map f).sum).sum = (𝒟.cells.map f).sum := by
  have e1 : (Rs.map fun ρ => ((cellList h ρ).map f).sum).sum = ((Rs.flatMap (cellList h)).map f).sum := by
    rw [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    rfl
  rw [e1, ← list_sum_map_filter (t := fun c => decide (𝒟.Used c)) fun c _ hc => hf c (by simpa using hc),
    ← list_sum_map_filter (l := 𝒟.cells) (t := fun c => decide (𝒟.Used c)) fun c _ hc =>
      hf c (by simpa using hc)]
  exact (hR.perm_cells.map f).sum_eq

theorem cells_toFinset : 𝒟.cells.toFinset = range 𝒟.nCells ×ˢ range 𝒟.nCells := by
  ext c
  rw [List.mem_toFinset, 𝒟.mem_cells, mem_product, mem_range, mem_range]

theorem nCutAll_eq (τ : ℕ) (s : Fin n → Slot b S q) : 𝒟.nCutAll τ s = (𝒟.cells.map fun c => 𝒟.nCut τ c s).sum := by
  rw [nCutAll, ← 𝒟.cells_toFinset, List.sum_toFinset _ 𝒟.nodup_cells]

variable {𝒟} in
/-- Products over the slots of the regions are products over all slots. -/
theorem Covers.prod_slots {M : Type*} [CommMonoid M] {h : ℕ} {Rs : List (ℕ × ℕ)} (hR : 𝒟.Covers h Rs) (τ : ℕ)
    (s : Fin n → Slot b S q) (f : Fin n → M) :
    (Rs.map fun ρ => ∏ i with owner h (𝒟.home τ (𝒟.pos (s i))) = ρ, f i).prod = ∏ i, f i := by
  rw [← List.prod_toFinset _ hR.nodup, prod_fiberwise_of_maps_to fun i _ =>
    List.mem_toFinset.mpr (hR.cover _ (𝒟.home_used (𝒟.pos_lt (s i)).1 (𝒟.pos_lt (s i)).2))]

theorem list_prod_map_smul' {ι : Type*} (l : List ι) (c : ι → ℂ) (A : ι → Op (Site L) q) :
    (l.map fun i => c i • A i).prod = (l.map c).prod • (l.map A).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, smul_mul_smul_comm]

theorem list_prod_map_pow {ι : Type*} (l : List ι) (x : ℂ) (g : ι → ℕ) :
    (l.map fun i => x ^ g i).prod = x ^ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, pow_add]

theorem items_eq_nil_of_not_used (hD : shifts S * stride S ≤ 𝒟.D) {τ : ℕ} (hτ : τ < shifts S) {c : ℕ × ℕ}
    (hc : ¬ 𝒟.Used c) (s : Fin n → Slot b S q) : 𝒟.items τ c s = [] :=
  List.filter_eq_nil_iff.mpr fun x _ => by
    simpa using fun h => hc (𝒟.used_of_mem_touched hD hτ h)

theorem cellSeq_of_not_used (hD : shifts S * stride S ≤ 𝒟.D) {τ : ℕ} (hτ : τ < shifts S) {c : ℕ × ℕ}
    (hc : ¬ 𝒟.Used c) (s : Fin n → Slot b S q) : 𝒟.cellSeq τ c s = 1 := by
  have h1 : 𝒟.cellSites τ c = ∅ := eq_empty_of_forall_notMem fun y hy => hc (𝒟.used_of_mem_cellSites hy)
  have h2 : 𝒟.items τ c s = [] := 𝒟.items_eq_nil_of_not_used hD hτ hc s
  unfold cellSeq cellProj
  rw [h1, inter_empty, letterProj_empty', one_mul]
  have h3 : (List.ofFn (𝒟.step τ c (𝒟.items τ c s))).prod =
      sepTail (𝒟.cellProj τ c) 𝒟.epoch (𝒟.itemOp τ c) (𝒟.items τ c s) := ofFn_steps _ _ _ _
  rw [h3, h2, sepTail_nil]

/-- The number of a slot: the coefficient of its label if it crosses. -/
def crossNum (τ : ℕ) (x : Slot b S q) : ℂ :=
  if 𝒟.Crosses τ (𝒟.pos x) then labelCoeff (𝒟.winOp x) (labOf x) else 1

/-- **The product of the operators of the regions** for the slots `s`: the numbers, and the product over the
epochs of the products of the parts of the operations. -/
theorem prod_regionOp {T : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (hJ : 𝒟.J ⊆ digitBox q a 𝒟.o) {h : ℕ} {Rs : List (ℕ × ℕ)}
    (hR : 𝒟.Covers h Rs) (θ : ℝ) (s : Fin n → Slot b S q) :
    (Rs.map fun ρ => 𝒟.regionOp θ h ρ s).prod =
      ((θ : ℂ) ^ n * (∏ i, 𝒟.crossNum (𝒟.tr s) (s i)) * ((q : ℂ)⁻¹) ^ (cutExp 𝒟.D * 𝒟.nCutAll (𝒟.tr s) s) *
        (𝒟.X.coef (List.ofFn fun i => recOf (s i)) * ((q : ℂ)⁻¹) ^ 𝒟.padExp (𝒟.tr s) s)) •
      rangeForm (letterProj 𝒟.J 𝒟.w) 𝒟.epoch (fun x => (𝒟.cells.map fun c => 𝒟.part (𝒟.tr s) c x).prod)
        (List.ofFn (srt s)) (List.range (q ^ e)) := by
  unfold regionOp
  rw [list_prod_map_smul']
  congr 1
  · unfold regionNum
    rw [List.prod_map_mul, List.prod_map_mul, hR.prod_slots, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, list_prod_map_pow, List.sum_map_mul_left, hR.sum_cells _ fun c hc => by
        rw [nCut, 𝒟.items_eq_nil_of_not_used hD (𝒟.tr_lt s) hc s, List.length_nil, Nat.zero_sub,
          Nat.zero_div], ← 𝒟.nCutAll_eq,
      list_prod_map_ite_eq hR.nodup hR.root]
    rfl
  · rw [hR.prod_cells (fun c => 𝒟.cellSeq (𝒟.tr s) c s) (fun c hc => 𝒟.cellSeq_of_not_used hD (𝒟.tr_lt s) hc s)
      fun c hc c' hc' => ?_]
    · exact 𝒟.prod_cellSeq hX hD (𝒟.tr_lt s) hJ s
    · by_cases hcc : c = c'
      · rw [hcc]
        exact Commute.refl _
      · exact (𝒟.supportedOn_cellSeq hX hD (𝒟.tr_lt s) c s).mul_comm
          (𝒟.supportedOn_cellSeq hX hD (𝒟.tr_lt s) c' s) (𝒟.disjoint_cellSites hcc)

/-! ### The sum over the labels -/

section Congr
variable {s s' : Fin n → Slot b S q} (hpos : ∀ i, 𝒟.pos (s i) = 𝒟.pos (s' i))
include hpos

theorem nCross_congr (τ : ℕ) : 𝒟.nCross τ s = 𝒟.nCross τ s' := by
  unfold nCross
  simp only [hpos]

theorem tr_congr : 𝒟.tr s = 𝒟.tr s' := by
  unfold tr
  simp only [𝒟.nCross_congr hpos]

theorem nCut_congr (τ : ℕ) (c : ℕ × ℕ) : 𝒟.nCut τ c s = 𝒟.nCut τ c s' := by
  unfold nCut
  rw [𝒟.length_items, 𝒟.length_items]
  simp only [hpos]

theorem nCutAll_congr (τ : ℕ) : 𝒟.nCutAll τ s = 𝒟.nCutAll τ s' := by
  unfold nCutAll
  simp only [𝒟.nCut_congr hpos τ]

theorem padExp_congr (τ : ℕ) : 𝒟.padExp τ s = 𝒟.padExp τ s' := by
  unfold padExp
  rw [𝒟.nCross_congr hpos, 𝒟.nCutAll_congr hpos]

end Congr

/-- **The identity for one path.** For the records `r` of a path, the sum over the labels of the product of the
operators of all regions is `θ ^ n q ^ ((2 winCard - 2) n)` times the coefficient of the path times the word
with separators. -/
theorem sum_labels_prod_regionOp {T : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (hJ : 𝒟.J ⊆ digitBox q a 𝒟.o) (hL : 2 * S + 1 ≤ L) {h : ℕ}
    {Rs : List (ℕ × ℕ)} (hR : 𝒟.Covers h Rs) (θ : ℝ) (r : Fin n → Word (Fin b) q) :
    ∑ l : Fin n → Word (Win S ⊕ Win S) q, (Rs.map fun ρ => 𝒟.regionOp θ h ρ fun i => mkSlot (r i) (l i)).prod =
      ((θ : ℂ) ^ n * (q : ℂ) ^ (2 * winCard S * n - 2 * n)) •
        (𝒟.X.coef (List.ofFn fun i => toLex (r i)) •
          𝒟.X.sepWord 𝒟.ep (q ^ e) (letterProj 𝒟.J 𝒟.w) (List.ofFn fun i => toLex (r i))) := by
  set s₀ : Fin n → Slot b S q := fun i => mkSlot (r i) 0 with hs₀
  set τ := 𝒟.tr s₀ with hτ
  set P := letterProj 𝒟.J 𝒟.w with hP
  set σ := Tuple.sort fun i => toLex (r i) with hσ
  have hPP : P * P = P := (letterProj_isProj _ _).sq
  have hτlt : τ < shifts S := 𝒟.tr_lt s₀
  have hpos : ∀ l : Fin n → Word (Win S ⊕ Win S) q, ∀ i, 𝒟.pos (mkSlot (r i) (l i)) = 𝒟.pos (s₀ i) :=
    fun l i => rfl
  -- the separators depend only on the records
  set B : Fin n → Op (Site L) q := sepAfter P (𝒟.epoch ∘ srt s₀) with hB
  -- the numbers that do not depend on the labels
  set K : ℂ := (θ : ℂ) ^ n * ((q : ℂ)⁻¹) ^ (cutExp 𝒟.D * 𝒟.nCutAll τ s₀) *
    (𝒟.X.coef (List.ofFn fun i => toLex (r i)) * ((q : ℂ)⁻¹) ^ 𝒟.padExp τ s₀) with hK
  set c : Fin n → Word (Win S ⊕ Win S) q → ℂ := fun i a => 𝒟.crossNum τ (mkSlot (r i) a) with hc
  set g : Fin n → Word (Win S ⊕ Win S) q → Op (Site L) q :=
    fun i a => (𝒟.cells.map fun c => 𝒟.part τ c (mkSlot (r i) a)).prod with hg
  -- one term of the sum
  have hterm : ∀ l : Fin n → Word (Win S ⊕ Win S) q,
      (Rs.map fun ρ => 𝒟.regionOp θ h ρ fun i => mkSlot (r i) (l i)).prod =
        (K * ∏ i, c i (l i)) • (P * (List.ofFn fun j => g (σ j) (l (σ j)) * B j).prod) := fun l => by
    have e1 : (srt fun i => mkSlot (r i) (l i)) = fun j => mkSlot (r (σ j)) (l (σ j)) := rfl
    have e2 : 𝒟.epoch ∘ (srt fun i => mkSlot (r i) (l i)) = 𝒟.epoch ∘ srt s₀ := rfl
    rw [𝒟.prod_regionOp hX hD hJ hR θ, 𝒟.tr_congr (hpos l), 𝒟.nCutAll_congr (hpos l),
      𝒟.padExp_congr (hpos l), List.range_eq_range', rangeForm_eq_sepTail hPP (q ^ e) 0 _ (𝒟.pairwise_epoch _)
        (fun x _ => ⟨Nat.zero_le _, by rw [zero_add]; exact 𝒟.ep_lt _⟩), sepTail_ofFn, e2, e1]
    congr 1
    rw [hK]
    simp only [recOf_mkSlot]
    ring
  -- the sum over the labels of all slots
  have hsum : ∑ l : Fin n → Word (Win S ⊕ Win S) q,
      (K * ∏ i, c i (l i)) • (P * (List.ofFn fun j => g (σ j) (l (σ j)) * B j).prod) =
        K • (P * (List.ofFn fun j => (∑ a, c (σ j) a • g (σ j) a) * B j).prod) := by
    rw [← sum_ofFn_prod_perm σ c g B, Finset.mul_sum, Finset.smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [SemigroupAction.mul_smul, mul_smul_comm]
  -- the sum over the labels of one slot
  set κ : Fin n → ℂ := fun i => if 𝒟.Crosses τ (𝒟.pos (s₀ i)) then 1 else (q : ℂ) ^ (2 * winCard S) with hκ
  have hslot : ∀ i, ∑ a, c i a • g i a = κ i • 𝒟.X.op (toLex (r i)) := fun i => by
    by_cases hci : 𝒟.Crosses τ (𝒟.pos (s₀ i))
    · have hκi : κ i = 1 := if_pos hci
      rw [hκi, one_smul, ← 𝒟.sum_labels_of_crosses hX hD hτlt hL (r i) hci]
      refine sum_congr rfl fun a _ => ?_
      rw [hc, hg]
      simp only [crossNum]
      rw [if_pos (show 𝒟.Crosses τ (𝒟.pos (mkSlot (r i) a)) from hci)]
    · have hκi : κ i = (q : ℂ) ^ (2 * winCard S) := if_neg hci
      rw [hκi, ← 𝒟.sum_labels_of_not_crosses hD hτlt (r i) hci]
      refine sum_congr rfl fun a _ => ?_
      rw [hc, hg]
      simp only [crossNum]
      rw [if_neg (show ¬ 𝒟.Crosses τ (𝒟.pos (mkSlot (r i) a)) from hci), one_smul]
  have hprod : (List.ofFn fun j => (∑ a, c (σ j) a • g (σ j) a) * B j).prod =
      (∏ i, κ i) • (List.ofFn fun j => 𝒟.X.op (toLex (r (σ j))) * B j).prod := by
    simp only [hslot, smul_mul_assoc]
    rw [LabelCut.list_ofFn_prod_smul, Equiv.prod_comp σ κ]
  have hword : P * (List.ofFn fun j => 𝒟.X.op (toLex (r (σ j))) * B j).prod =
      𝒟.X.sepWord 𝒟.ep (q ^ e) P (List.ofFn fun i => toLex (r i)) := by
    have h1 := 𝒟.sepWord_eq_rangeForm s₀
    rw [List.range_eq_range', rangeForm_eq_sepTail hPP (q ^ e) 0 _ (𝒟.pairwise_epoch s₀)
      (fun x _ => ⟨Nat.zero_le _, by rw [zero_add]; exact 𝒟.ep_lt _⟩), sepTail_ofFn] at h1
    exact h1.symm
  -- the numbers
  have hnc : 𝒟.padExp τ s₀ + 2 * winCard S * 𝒟.nCross τ s₀ + cutExp 𝒟.D * 𝒟.nCutAll τ s₀ = 2 * n :=
    𝒟.padExp_add hD s₀
  have hcard : #{i | ¬ 𝒟.Crosses τ (𝒟.pos (s₀ i))} = n - 𝒟.nCross τ s₀ := by
    have h1 := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n)))
      (fun i => 𝒟.Crosses τ (𝒟.pos (s₀ i)))
    rw [card_univ, Fintype.card_fin] at h1
    unfold nCross
    omega
  have hκprod : ∏ i, κ i = (q : ℂ) ^ (2 * winCard S * (n - 𝒟.nCross τ s₀)) := by
    rw [hκ, prod_ite, prod_const_one, one_mul, prod_const, hcard, ← pow_mul]
  have hw : 1 ≤ winCard S := Nat.one_le_pow _ _ (by omega)
  have hexp : 2 * winCard S * (n - 𝒟.nCross τ s₀) =
      (2 * winCard S * n - 2 * n) + (cutExp 𝒟.D * 𝒟.nCutAll τ s₀ + 𝒟.padExp τ s₀) := by
    rw [Nat.mul_sub]
    have h2 : 2 * n ≤ 2 * winCard S * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hconst : K * ∏ i, κ i = (θ : ℂ) ^ n * (q : ℂ) ^ (2 * winCard S * n - 2 * n) *
      𝒟.X.coef (List.ofFn fun i => toLex (r i)) := by
    rw [hK, hκprod, hexp, pow_add, pow_add]
    have h3 : ((q : ℂ)⁻¹) ^ (cutExp 𝒟.D * 𝒟.nCutAll τ s₀) * ((q : ℂ)⁻¹) ^ 𝒟.padExp τ s₀ *
        ((q : ℂ) ^ (cutExp 𝒟.D * 𝒟.nCutAll τ s₀) * (q : ℂ) ^ 𝒟.padExp τ s₀) = 1 := by
      rw [← pow_add, ← pow_add, ← mul_pow, inv_mul_cancel₀ hq, one_pow]
    linear_combination ((θ : ℂ) ^ n * (q : ℂ) ^ (2 * winCard S * n - 2 * n) *
      𝒟.X.coef (List.ofFn fun i => toLex (r i))) * h3
  rw [sum_congr rfl fun l _ => hterm l, hsum, hprod, mul_smul_comm, smul_smul, hword, hconst, smul_smul]

end Setup
end Exec
end GibbsDepth
