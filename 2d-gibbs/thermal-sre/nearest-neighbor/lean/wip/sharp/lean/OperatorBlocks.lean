import GibbsDepth.ThermalList

/-!
# Products of local operators grouped by cones and blocks

The versions of the tools of `GateCalculus.lean` and `Restoration.lean` for ordered products of local
operators that need not be invertible, such as the main parts of the restoration steps of Section 7. The
first factor of a list is the leftmost one.

* **Cones.** `prod_eq_unreached_mul_reached`, `prod_eq_reachedRev_mul_unreachedRev`: the factors outside
  the cone of `Z` commute with the factors in it. `mul_prod_eq`, `prod_mul_eq`: an operator on `Z` is
  moved behind (in front of) a product; only the factors in its cone stay with it,
  `supportedOn_mul_reached`, `supportedOn_reachedRev_mul`.
* **Blocks.** `prod_blockLayers`: if factors whose sets meet belong to one block or to blocks of
  increasing heights, the product is the product over the heights of the products over the blocks of one
  height. These blocks have disjoint sets, `pairwise_disjoint_blocksAt`, and may be taken in any order,
  `prod_perm_blocksAt`. `prod_reverse_blockLayers` is the same for the reversed list, as for a product of
  inverses. `prod_filter_split` and `prod_filter_update_split` split the product of one block at a marked
  factor.
* **Steps of a correction.** `prod_late_blocks`, `prod_reverse_late_blocks`: factors in the zones of
  level `i ≤ j + 1` of the terms of stages after `j`, `256` heights. `reached_subset`,
  `reachedRev_subset`: their cones have radius `768 l_i`, and `supportedOn_mul_reached_late`,
  `supportedOn_reachedRev_mul_late` put an operator and its cone in the `768 l_i`-neighborhood of its
  support. The versions `…_of_sorted` take any positions whose labels are terms in the order of
  restoration, for example the pairs (term, bin) of the binned steps.
-/

noncomputable section
open Matrix Finset

namespace GibbsDepth

namespace OperatorBlocks

/-! ### 1. Lists of factors in a monoid -/

section Monoid
variable {M ι κ : Type*} [Monoid M]

/-- If every unmarked factor commutes with the later marked ones, the marked factors can be moved to
the left. -/
theorem prod_eq_filter_mul_filter (p : ι → Bool) (f : ι → M) (l : List ι)
    (h : l.Pairwise fun i j => p i = false → p j = true → Commute (f i) (f j)) :
    (l.map f).prod = ((l.filter p).map f).prod * ((l.filter fun i => !p i).map f).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.prod_cons, ih h.2]
    cases hi : p i
    · have hc : Commute (f i) ((l.filter p).map f).prod := Commute.list_prod_right _ _ fun A hA => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
        exact h.1 j (List.mem_filter.mp hj).1 hi (List.mem_filter.mp hj).2
      rw [List.filter_cons_of_neg (by simp [hi]), List.filter_cons_of_pos (by simp [hi]), List.map_cons,
        List.prod_cons, ← mul_assoc, hc.eq, mul_assoc]
    · rw [List.filter_cons_of_pos hi, List.filter_cons_of_neg (by simp [hi]), List.map_cons, List.prod_cons,
        mul_assoc]

/-- **Splitting the product of one block at a marked factor.** -/
theorem prod_filter_split (p : ι → Bool) (f : ι → M) (l₁ l₂ : List ι) {y : ι} (hy : p y = true) :
    (((l₁ ++ y :: l₂).filter p).map f).prod =
      ((l₁.filter p).map f).prod * f y * ((l₂.filter p).map f).prod := by
  rw [List.filter_append, List.filter_cons_of_pos hy, List.map_append, List.prod_append, List.map_cons,
    List.prod_cons, mul_assoc]

/-- The same with the marked factor replaced by `X`. -/
theorem prod_filter_update_split [DecidableEq ι] (p : ι → Bool) (f : ι → M) (X : M)
    {l₁ l₂ : List ι} {y : ι} (hy : p y = true) (h₁ : y ∉ l₁) (h₂ : y ∉ l₂) :
    (((l₁ ++ y :: l₂).filter p).map (Function.update f y X)).prod =
      ((l₁.filter p).map f).prod * X * ((l₂.filter p).map f).prod := by
  have e : ∀ m : List ι, y ∉ m → (m.filter p).map (Function.update f y X) = (m.filter p).map f :=
    fun m hm => List.map_congr_left fun x hx =>
      Function.update_of_ne (fun (h : x = y) => hm (h ▸ (List.mem_filter.mp hx).1)) _ _
  rw [prod_filter_split p _ l₁ l₂ hy, e l₁ h₁, e l₂ h₂, Function.update_self]

/-- **Grouping into blocks.** If factors in different blocks commute, the factors of each block can be
collected in their inherited order, and the blocks can be taken in any order. -/
theorem prod_eq_map_blocks [DecidableEq κ] (β : ι → κ) (bs : List κ) (hbs : bs.Nodup) (f : ι → M)
    (l : List ι) (hβ : ∀ i ∈ l, β i ∈ bs)
    (h : l.Pairwise fun i j => β i ≠ β j → Commute (f i) (f j)) :
    (l.map f).prod = (bs.map fun b => ((l.filter fun i => decide (β i = b)).map f).prod).prod := by
  induction bs generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons i l => exact absurd (hβ i List.mem_cons_self) List.not_mem_nil
  | cons b bs ih =>
    rw [List.nodup_cons] at hbs
    have h₁ := ih hbs.2 (l.filter fun i => !decide (β i = b)) (fun i hi => by
      obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hi
      exact (List.mem_cons.mp (hβ i h₁)).resolve_left (by simpa using h₂))
      (h.sublist List.filter_sublist)
    rw [prod_eq_filter_mul_filter (fun i => decide (β i = b)) f l
      (h.imp fun h₂ h₃ h₄ => h₂ fun h₅ =>
        of_decide_eq_false h₃ (h₅.trans (of_decide_eq_true h₄))), h₁, List.map_cons, List.prod_cons]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun b' hb' => ?_)
    have hne : b' ≠ b := fun e => hbs.1 (e ▸ hb')
    rw [List.filter_filter]
    exact congrArg _ (congrArg _ (List.filter_congr fun i _ => by
      by_cases h₂ : β i = b' <;> simp [h₂, hne]))

/-- Sorting by levels does not change the product if factors in the wrong order commute. -/
theorem prod_levelLayers {lev : ι → ℕ} {k : ℕ} (f : ι → M) {l : List ι}
    (h : ∀ i ∈ l, lev i < k)
    (hc : l.Pairwise fun i j => lev j < lev i → Commute (f i) (f j)) :
    ((levelLayers lev k l).flatten.map f).prod = (l.map f).prod := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons i l => exact absurd (h i List.mem_cons_self) (Nat.not_lt_zero _)
  | succ k ih =>
    rw [GateCalculus.levelLayers_succ h, List.map_append, List.prod_append,
      ih (fun i hi => by simpa using (List.mem_filter.mp hi).2) (hc.sublist List.filter_sublist)]
    refine (prod_eq_filter_mul_filter _ f l (hc.imp_of_mem fun {i j} _ _ h₁ h₂ h₃ => h₁ ?_)).symm
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h₂ h₃
    omega

end Monoid

/-! ### 2. Blocks in a monoid -/

section BlocksMonoid
variable {M ι κ V : Type*} [Monoid M] [DecidableEq κ] {l : List ι} {f : ι → M} {β : ι → κ}
  {W : κ → Finset V} {φ : κ → ℕ} {N : ℕ}

omit [Monoid M] in
/-- **The blocks of one height have disjoint sets.** -/
theorem pairwise_disjoint_blocksAt
    (h : l.Pairwise fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ φ (β i) < φ (β j))
    (a : ℕ) :
    (Restoration.blocksAt l β φ a).Pairwise fun b b' => Disjoint (W b) (W b') := by
  have h₁ : (Restoration.blocksAt l β φ a).Nodup := (List.nodup_dedup _).filter _
  refine List.Pairwise.imp_of_mem (fun {b b'} hb hb' hne => ?_) h₁
  obtain ⟨⟨i, hi, rfl⟩, h₂⟩ := Restoration.mem_blocksAt.mp hb
  obtain ⟨⟨j, hj, rfl⟩, h₃⟩ := Restoration.mem_blocksAt.mp hb'
  by_contra hd
  let r (i j : ι) : Prop := ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ φ (β i) < φ (β j)
  have h₄ := List.Pairwise.forall (R := fun i j => r i j ∨ r j i) (fun i j h => h.symm)
    (h.imp fun h => Or.inl h)
  have hij : i ≠ j := fun e => hne (congrArg β e)
  rcases h₄ hi hj hij with h₅ | h₅
  · rcases h₅ hd with h₆ | h₆
    · exact hne h₆
    · omega
  · rcases h₅ (fun h => hd h.symm) with h₆ | h₆
    · exact hne h₆.symm
    · omega

/-- The blocks of one height may be taken in any order, for any operators of the blocks that commute when
the sets of the blocks are disjoint. -/
theorem prod_perm_blocksAt_of_commute
    (h : l.Pairwise fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ φ (β i) < φ (β j))
    {a : ℕ} {bs : List κ} (hbs : bs.Perm (Restoration.blocksAt l β φ a)) (P : κ → M)
    (hP : ∀ b ∈ Restoration.blocksAt l β φ a, ∀ b' ∈ Restoration.blocksAt l β φ a,
      Disjoint (W b) (W b') → Commute (P b) (P b')) :
    (bs.map P).prod = ((Restoration.blocksAt l β φ a).map P).prod := by
  refine (hbs.map P).prod_eq' (List.pairwise_map.mpr ?_)
  exact ((hbs.pairwise_iff fun h => h.symm).mpr (pairwise_disjoint_blocksAt h a)).imp_of_mem
    fun hb hb' hd => hP _ (hbs.subset hb) _ (hbs.subset hb') hd

/-- **The product of the blocks**, taken in the order of their heights, is the original product. -/
theorem prod_blockLayers_of_commute
    (hc : ∀ i ∈ l, ∀ j ∈ l, Disjoint (W (β i)) (W (β j)) → Commute (f i) (f j))
    (hφ : ∀ b, φ b < N)
    (h : l.Pairwise fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ φ (β i) < φ (β j)) :
    (l.map f).prod = ((List.range N).map fun a =>
      ((Restoration.blocksAt l β φ a).map fun b =>
        ((l.filter fun i => decide (β i = b)).map f).prod).prod).prod := by
  have h₁ : ((levelLayers (fun i => φ (β i)) N l).flatten.map f).prod = (l.map f).prod := by
    refine prod_levelLayers f (fun i _ => hφ _) (h.imp_of_mem fun {i j} hi hj hij hlt => ?_)
    refine hc i hi j hj (by_contra fun hd => ?_)
    rcases hij hd with h₂ | h₂
    · rw [h₂] at hlt; exact lt_irrefl _ hlt
    · omega
  rw [← h₁, List.map_flatten, List.prod_flatten, levelLayers, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply]
  rw [prod_eq_map_blocks β (Restoration.blocksAt l β φ a) ((List.nodup_dedup _).filter _) f
    (l.filter fun i => decide (φ (β i) = a)) ?_ ?_]
  · refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
    have h₂ := (Restoration.mem_blocksAt.mp hb).2
    rw [List.filter_filter]
    refine congrArg _ (congrArg _ (List.filter_congr fun i _ => ?_))
    by_cases h₃ : β i = b
    · simp [h₃, h₂]
    · simp [h₃]
  · intro i hi
    obtain ⟨h₂, h₃⟩ := List.mem_filter.mp hi
    exact Restoration.mem_blocksAt.mpr ⟨⟨i, h₂, rfl⟩, of_decide_eq_true h₃⟩
  · refine (h.sublist List.filter_sublist).imp_of_mem fun {i j} hi hj hij hne => ?_
    obtain ⟨h₂, h₃⟩ := List.mem_filter.mp hi
    obtain ⟨h₄, h₅⟩ := List.mem_filter.mp hj
    have h₃ := of_decide_eq_true h₃
    have h₅ := of_decide_eq_true h₅
    refine hc i h₂ j h₄ (by_contra fun hd => ?_)
    rcases hij hd with h₆ | h₆
    · exact hne h₆
    · omega

omit [DecidableEq κ] in
/-- Operators of two blocks with disjoint sets commute. -/
theorem commute_blocks
    (hc : ∀ i ∈ l, ∀ j ∈ l, Disjoint (W (β i)) (W (β j)) → Commute (f i) (f j)) {b b' : κ}
    (hd : Disjoint (W b) (W b')) {m m' : List ι}
    (hm : ∀ i ∈ m, i ∈ l ∧ β i = b) (hm' : ∀ i ∈ m', i ∈ l ∧ β i = b') :
    Commute (m.map f).prod (m'.map f).prod := by
  refine Commute.list_prod_left _ _ fun A hA => Commute.list_prod_right _ _ fun B hB => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
  obtain ⟨h₁, h₂⟩ := hm i hi
  obtain ⟨h₃, h₄⟩ := hm' j hj
  exact hc i h₁ j h₃ (by rw [h₂, h₄]; exact hd)

/-- **The same for the reversed list**: the heights in decreasing order, every block reversed. -/
theorem prod_reverse_blockLayers_of_commute
    (hc : ∀ i ∈ l, ∀ j ∈ l, Disjoint (W (β i)) (W (β j)) → Commute (f i) (f j))
    (hφ : ∀ b, φ b < N)
    (h : l.Pairwise fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ φ (β i) < φ (β j)) :
    (l.reverse.map f).prod = ((List.range N).reverse.map fun a =>
      ((Restoration.blocksAt l β φ a).map fun b =>
        ((l.filter fun i => decide (β i = b)).reverse.map f).prod).prod).prod := by
  have h₁ := prod_blockLayers_of_commute (M := Mᵐᵒᵖ) (f := fun i => MulOpposite.op (f i))
    (fun i hi j hj hd => (hc i hi j hj hd).op) hφ h
  have h₂ := congrArg MulOpposite.unop h₁
  simp only [MulOpposite.unop_list_prod, List.map_map, Function.comp_def, MulOpposite.unop_op] at h₂
  have h₃ : (l.reverse.map f).prod = ((List.range N).reverse.map fun a =>
      ((Restoration.blocksAt l β φ a).reverse.map fun b =>
        ((l.filter fun i => decide (β i = b)).reverse.map f).prod).prod).prod := by
    simp only [List.map_reverse]
    exact h₂
  rw [h₃]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  refine prod_perm_blocksAt_of_commute h (List.reverse_perm _) _ fun b _ b' _ hd => ?_
  refine commute_blocks hc hd (fun i hi => ?_) (fun i hi => ?_)
  · obtain ⟨h₃, h₄⟩ := List.mem_filter.mp (List.mem_reverse.mp hi)
    exact ⟨h₃, of_decide_eq_true h₄⟩
  · obtain ⟨h₃, h₄⟩ := List.mem_filter.mp (List.mem_reverse.mp hi)
    exact ⟨h₃, of_decide_eq_true h₄⟩

end BlocksMonoid

/-! ### 3. Cones -/

section Cones
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {S : ι → Finset V} {f : ι → Op V q}
  {l : List ι}

/-- **Moving the factors outside a cone to the left.** The factors left out by `reached` commute with
the included factors before them. -/
theorem prod_eq_unreached_mul_reached (D : ι → Prop) [DecidablePred D]
    (hf : ∀ i ∈ l, SupportedOn (S i) (f i)) (Z : Finset V) :
    (l.map f).prod = ((unreached S D l Z).map f).prod * ((reached S D l Z).map f).prod := by
  induction l generalizing Z with
  | nil => simp
  | cons i l ih =>
    have ih := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
    have hi := hf i List.mem_cons_self
    by_cases h : D i ∨ ¬ Disjoint (S i) Z
    · have hc : Commute (f i) ((unreached S D l (Z ∪ S i)).map f).prod :=
        Commute.list_prod_right _ _ fun A hA => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
          exact hi.commute (hf j (List.mem_cons_of_mem i ((unreached_sublist S D l _).subset hj)))
            ((of_mem_unreached hj).2.mono_right subset_union_right).symm
      rw [reached_cons_of_pos h, unreached_cons_of_pos h, List.map_cons, List.map_cons, List.prod_cons,
        List.prod_cons, ih (Z ∪ S i), ← mul_assoc, hc.eq, mul_assoc]
    · rw [reached_cons_of_neg h, unreached_cons_of_neg h, List.map_cons, List.map_cons, List.prod_cons,
        List.prod_cons, ih Z, mul_assoc]

/-- **Moving the factors outside a cone to the right**, for a list read from its last factor. -/
theorem prod_eq_reachedRev_mul_unreachedRev (D : ι → Prop) [DecidablePred D]
    (hf : ∀ i ∈ l, SupportedOn (S i) (f i)) (Z : Finset V) :
    (l.map f).prod = ((reachedRev S D l Z).map f).prod * ((unreachedRev S D l Z).map f).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have ih := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
    have hi := hf i List.mem_cons_self
    rw [reachedRev_cons, unreachedRev_cons]
    split_ifs with h
    · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, mul_assoc]
    · have h' : Disjoint (S i) (Z ∪ suppUnion S (reachedRev S D l Z)) := by
        by_contra h''
        exact h (Or.inr h'')
      have hc : Commute (f i) ((reachedRev S D l Z).map f).prod :=
        Commute.list_prod_right _ _ fun A hA => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
          exact hi.commute (hf j (List.mem_cons_of_mem i ((reachedRev_sublist S D l Z).subset hj)))
            (h'.mono_right ((subset_suppUnion hj).trans subset_union_right))
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, ← mul_assoc, hc.eq, mul_assoc]

/-- **An operator on `Z` moved behind a product.** The factors outside its cone go to the left. -/
theorem mul_prod_eq (D : ι → Prop) [DecidablePred D] (hf : ∀ i ∈ l, SupportedOn (S i) (f i))
    {Z : Finset V} {X : Op V q} (hX : SupportedOn Z X) :
    X * (l.map f).prod = ((unreached S D l Z).map f).prod * (X * ((reached S D l Z).map f).prod) := by
  have hc : Commute X ((unreached S D l Z).map f).prod := Commute.list_prod_right _ _ fun A hA => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
    exact hX.commute (hf j ((unreached_sublist S D l Z).subset hj)) (of_mem_unreached hj).2.symm
  rw [prod_eq_unreached_mul_reached D hf Z, ← mul_assoc, hc.eq, mul_assoc]

/-- **An operator on `Z` moved in front of a product.** The factors outside its cone go to the right. -/
theorem prod_mul_eq (D : ι → Prop) [DecidablePred D] (hf : ∀ i ∈ l, SupportedOn (S i) (f i))
    {Z : Finset V} {X : Op V q} (hX : SupportedOn Z X) :
    (l.map f).prod * X =
      ((reachedRev S D l Z).map f).prod * X * ((unreachedRev S D l Z).map f).prod := by
  have hc : Commute X ((unreachedRev S D l Z).map f).prod := Commute.list_prod_right _ _ fun A hA => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
    exact hX.commute (hf j ((unreachedRev_sublist S D l Z).subset hj)) (of_mem_unreachedRev hj).2.symm
  rw [prod_eq_reachedRev_mul_unreachedRev D hf Z, mul_assoc, ← hc.eq, ← mul_assoc]

theorem supportedOn_mul_reached (D : ι → Prop) [DecidablePred D]
    (hf : ∀ i ∈ l, SupportedOn (S i) (f i)) {Z : Finset V} {X : Op V q} (hX : SupportedOn Z X) :
    SupportedOn (Z ∪ suppUnion S (reached S D l Z)) (X * ((reached S D l Z).map f).prod) := by
  refine (hX.mono subset_union_left).mul (SupportedOn.list_prod fun A hA => ?_)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
  exact (hf j ((reached_sublist S D l Z).subset hj)).mono ((subset_suppUnion hj).trans subset_union_right)

theorem supportedOn_reachedRev_mul (D : ι → Prop) [DecidablePred D]
    (hf : ∀ i ∈ l, SupportedOn (S i) (f i)) {Z : Finset V} {X : Op V q} (hX : SupportedOn Z X) :
    SupportedOn (Z ∪ suppUnion S (reachedRev S D l Z)) (((reachedRev S D l Z).map f).prod * X) := by
  refine (SupportedOn.list_prod fun A hA => ?_).mul (hX.mono subset_union_left)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
  exact (hf j ((reachedRev_sublist S D l Z).subset hj)).mono
    ((subset_suppUnion hj).trans subset_union_right)

/-- **A marked operator moved behind the rest of a product.** The factors after it that are outside its cone
join the factors before it; the factors in its cone stay with it. -/
theorem mul_prod_split_eq (D : ι → Prop) [DecidablePred D] {l₁ l₂ : List ι}
    (hf : ∀ i ∈ l₂, SupportedOn (S i) (f i)) {Z : Finset V} {X : Op V q} (hX : SupportedOn Z X) :
    (l₁.map f).prod * X * (l₂.map f).prod =
      ((l₁ ++ unreached S D l₂ Z).map f).prod * (X * ((reached S D l₂ Z).map f).prod) := by
  rw [mul_assoc, mul_prod_eq D hf hX, List.map_append, List.prod_append, mul_assoc]

/-- **The same for a reversed product**, as for a product of inverses: the marked operator is moved in front
of the reversed rest. -/
theorem prod_reverse_mul_eq (D : ι → Prop) [DecidablePred D] (hf : ∀ i ∈ l, SupportedOn (S i) (f i))
    {Z : Finset V} {X : Op V q} (hX : SupportedOn Z X) :
    (l.reverse.map f).prod * X =
      ((reached S D l Z).reverse.map f).prod * X * ((unreached S D l Z).reverse.map f).prod := by
  have h := prod_mul_eq D (l := l.reverse) (fun i hi => hf i (List.mem_reverse.mp hi)) hX
  rwa [reachedRev, unreachedRev, List.reverse_reverse] at h

theorem prod_reverse_split_eq (D : ι → Prop) [DecidablePred D] {l₁ l₂ : List ι}
    (hf : ∀ i ∈ l₂, SupportedOn (S i) (f i)) {Z : Finset V} {X : Op V q} (hX : SupportedOn Z X) :
    (l₂.reverse.map f).prod * X * (l₁.reverse.map f).prod =
      ((reached S D l₂ Z).reverse.map f).prod * X *
        ((l₁ ++ unreached S D l₂ Z).reverse.map f).prod := by
  rw [prod_reverse_mul_eq D hf hX, List.reverse_append, List.map_append, List.prod_append, mul_assoc]

theorem supportedOn_reached_reverse_mul (D : ι → Prop) [DecidablePred D]
    (hf : ∀ i ∈ l, SupportedOn (S i) (f i)) {Z : Finset V} {X : Op V q} (hX : SupportedOn Z X) :
    SupportedOn (Z ∪ suppUnion S (reached S D l Z)) (((reached S D l Z).reverse.map f).prod * X) := by
  refine (SupportedOn.list_prod fun A hA => ?_).mul (hX.mono subset_union_left)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
  have hj := List.mem_reverse.mp hj
  exact (hf j ((reached_sublist S D l Z).subset hj)).mono
    ((subset_suppUnion hj).trans subset_union_right)

omit [Fintype V] in
theorem append_unreached_sublist (D : ι → Prop) [DecidablePred D] (l₁ l₂ : List ι) (Z : Finset V) :
    (l₁ ++ unreached S D l₂ Z).Sublist (l₁ ++ l₂) :=
  (unreached_sublist S D l₂ Z).append_left l₁

end Cones

/-! ### 4. Blocks of local operators -/

section Blocks
variable {V ι κ : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [DecidableEq κ] {l : List ι}
  {f : ι → Op V q} {β : ι → κ} {W : κ → Finset V} {φ : κ → ℕ} {N : ℕ}

omit [DecidableEq κ] in
theorem commute_of_supportedOn (hf : ∀ i ∈ l, SupportedOn (W (β i)) (f i)) :
    ∀ i ∈ l, ∀ j ∈ l, Disjoint (W (β i)) (W (β j)) → Commute (f i) (f j) :=
  fun i hi j hj hd => (hf i hi).commute (hf j hj) hd

/-- **The product of the blocks**, taken in the order of their heights, is the original product. -/
theorem prod_blockLayers (hf : ∀ i ∈ l, SupportedOn (W (β i)) (f i)) (hφ : ∀ b, φ b < N)
    (h : l.Pairwise fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ φ (β i) < φ (β j)) :
    (l.map f).prod = ((List.range N).map fun a =>
      ((Restoration.blocksAt l β φ a).map fun b =>
        ((l.filter fun i => decide (β i = b)).map f).prod).prod).prod :=
  prod_blockLayers_of_commute (commute_of_supportedOn hf) hφ h

/-- **The same for the reversed list**, as for a product of inverses: the heights in decreasing order, the
blocks of one height in the same order as for the list, every block reversed. -/
theorem prod_reverse_blockLayers (hf : ∀ i ∈ l, SupportedOn (W (β i)) (f i)) (hφ : ∀ b, φ b < N)
    (h : l.Pairwise fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ φ (β i) < φ (β j)) :
    (l.reverse.map f).prod = ((List.range N).reverse.map fun a =>
      ((Restoration.blocksAt l β φ a).map fun b =>
        ((l.filter fun i => decide (β i = b)).reverse.map f).prod).prod).prod :=
  prod_reverse_blockLayers_of_commute (commute_of_supportedOn hf) hφ h

omit [Fintype V] [DecidableEq V] in
/-- The blocks of one height may be taken in any order, for any operators on the sets of the blocks. -/
theorem prod_perm_blocksAt [Fintype V] [DecidableEq V]
    (h : l.Pairwise fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ φ (β i) < φ (β j))
    {a : ℕ} {bs : List κ} (hbs : bs.Perm (Restoration.blocksAt l β φ a)) {P : κ → Op V q}
    (hP : ∀ b ∈ Restoration.blocksAt l β φ a, SupportedOn (W b) (P b)) :
    (bs.map P).prod = ((Restoration.blocksAt l β φ a).map P).prod :=
  prod_perm_blocksAt_of_commute h hbs P fun b hb b' hb' hd => (hP b hb).commute (hP b' hb') hd

/-- The product of one block lies on the set of the block. -/
theorem supportedOn_block (hf : ∀ i ∈ l, SupportedOn (W (β i)) (f i)) (b : κ) :
    SupportedOn (W b) ((l.filter fun i => decide (β i = b)).map f).prod :=
  SupportedOn.list_prod fun A hA => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hi
    rw [← of_decide_eq_true h₂]
    exact hf i h₁

end Blocks

/-! ### 5. The steps of a correction -/

section Late
variable {L r₀ q : ℕ} [NeZero L] (G : Scales L r₀)

/-- The heights of the blocks of level `i` increase along every list of positions whose labels are terms of
stages from `i` on, in the order of restoration. -/
theorem pairwise_height_of_sorted {ι : Type*} {i : ℕ} (hi : i ≤ G.p) {l : List ι}
    {π : ι → Finset (Site L)} (hmem : ∀ x ∈ l, π x ∈ G.order ∧ i ≤ G.lev (π x))
    (hsort : l.Pairwise fun x y => G.code (π x) ≤ G.code (π y)) :
    l.Pairwise fun x y => ¬ Disjoint (G.zone i (G.block i (π x)).2) (G.zone i (G.block i (π y)).2) →
      G.block i (π x) = G.block i (π y) ∨
        G.height i i (G.block i (π x)) < G.height i i (G.block i (π y)) := by
  refine hsort.imp_of_mem fun {x y} hx hy hxy hd => ?_
  rw [Scales.height, dif_pos ⟨hi, le_rfl, Nat.le_succ i⟩]
  exact (G.exists_height hi le_rfl (Nat.le_succ i)).choose_spec.2 (π x)
    (G.mem_crossing.mpr (G.mem_order.mp (hmem x hx).1)) (π y)
    (G.mem_crossing.mpr (G.mem_order.mp (hmem y hy).1)) (hmem x hx).2 (hmem y hy).2 hxy hd

/-- **Blocks of the steps of a correction**, for positions whose labels are terms of stages from `i` on in
the order of restoration. -/
theorem prod_blocks_of_sorted {ι : Type*} {i : ℕ} (hi : i ≤ G.p) {l : List ι}
    {π : ι → Finset (Site L)} (hmem : ∀ x ∈ l, π x ∈ G.order ∧ i ≤ G.lev (π x))
    (hsort : l.Pairwise fun x y => G.code (π x) ≤ G.code (π y)) {f : ι → Op (Site L) q}
    (hf : ∀ x ∈ l, SupportedOn (G.zone i (G.block i (π x)).2) (f x)) :
    (l.map f).prod = ((List.range 256).map fun a =>
      ((Restoration.blocksAt l (fun x => G.block i (π x)) (G.height i i) a).map fun b =>
        ((l.filter fun x => decide (G.block i (π x) = b)).map f).prod).prod).prod :=
  prod_blockLayers (β := fun x => G.block i (π x)) (W := fun b => G.zone i b.2) hf (G.height_lt_256 hi)
    (pairwise_height_of_sorted G hi hmem hsort)

/-- The same for the reversed list, as for products of inverses. -/
theorem prod_reverse_blocks_of_sorted {ι : Type*} {i : ℕ} (hi : i ≤ G.p) {l : List ι}
    {π : ι → Finset (Site L)} (hmem : ∀ x ∈ l, π x ∈ G.order ∧ i ≤ G.lev (π x))
    (hsort : l.Pairwise fun x y => G.code (π x) ≤ G.code (π y)) {f : ι → Op (Site L) q}
    (hf : ∀ x ∈ l, SupportedOn (G.zone i (G.block i (π x)).2) (f x)) :
    (l.reverse.map f).prod = ((List.range 256).reverse.map fun a =>
      ((Restoration.blocksAt l (fun x => G.block i (π x)) (G.height i i) a).map fun b =>
        ((l.filter fun x => decide (G.block i (π x) = b)).reverse.map f).prod).prod).prod :=
  prod_reverse_blockLayers (β := fun x => G.block i (π x)) (W := fun b => G.zone i b.2) hf
    (G.height_lt_256 hi) (pairwise_height_of_sorted G hi hmem hsort)

/-- **Cones through the steps of a correction** have radius `768 l_i`, for positions whose labels are
terms of stages from `i` on in the order of restoration. -/
theorem reached_subset_of_sorted {ι : Type*} {i : ℕ} (hi : i ≤ G.p) {l : List ι}
    {π : ι → Finset (Site L)} (hmem : ∀ x ∈ l, π x ∈ G.order ∧ i ≤ G.lev (π x))
    (hsort : l.Pairwise fun x y => G.code (π x) ≤ G.code (π y)) (Z : Finset (Site L)) :
    ∀ x ∈ reached (fun x => G.zone i (G.block i (π x)).2) (fun _ => False) l Z,
      G.zone i (G.block i (π x)).2 ⊆ thicken Z (768 * G.side i) := by
  intro x hx
  have h₁ := Restoration.cone_subset (l := l)
    (g := fun x => (Gate.idle (G.zone i (G.block i (π x)).2) : Gate (Site L) 0))
    (β := fun x => G.block i (π x)) (W := fun b => G.zone i b.2) (f := G.height i i) (N := 256)
    (D := 3 * G.side i) (G.height_lt_256 hi) (fun b => G.zone_diamLE i b.2) (fun x _ => Subset.rfl)
    (pairwise_height_of_sorted G hi hmem hsort) Z
  rw [cone_map] at h₁
  exact (((subset_suppUnion hx).trans subset_union_right).trans h₁).trans
    (thicken_mono Subset.rfl (le_of_eq (by ring)))

theorem reachedRev_subset_of_sorted {ι : Type*} {i : ℕ} (hi : i ≤ G.p) {l : List ι}
    {π : ι → Finset (Site L)} (hmem : ∀ x ∈ l, π x ∈ G.order ∧ i ≤ G.lev (π x))
    (hsort : l.Pairwise fun x y => G.code (π x) ≤ G.code (π y)) (Z : Finset (Site L)) :
    ∀ x ∈ reachedRev (fun x => G.zone i (G.block i (π x)).2) (fun _ => False) l Z,
      G.zone i (G.block i (π x)).2 ⊆ thicken Z (768 * G.side i) := by
  intro x hx
  rw [reachedRev, List.mem_reverse] at hx
  have hp := pairwise_height_of_sorted G hi hmem hsort
  have h₁ := Restoration.cone_subset (l := l.reverse)
    (g := fun x => (Gate.idle (G.zone i (G.block i (π x)).2) : Gate (Site L) 0))
    (β := fun x => G.block i (π x)) (W := fun b => G.zone i b.2)
    (f := fun b => 255 - G.height i i b) (N := 256) (D := 3 * G.side i)
    (fun b => Nat.lt_succ_of_le (Nat.sub_le 255 _))
    (fun b => G.zone_diamLE i b.2) (fun x _ => Subset.rfl) (by
      rw [List.pairwise_reverse]
      refine hp.imp fun {x y} h₂ hd => ?_
      rcases h₂ fun h => hd h.symm with h₃ | h₃
      · exact Or.inl h₃.symm
      · have h₄ := G.height_lt_256 hi (G.block i (π y))
        right
        dsimp only
        omega) Z
  rw [cone_map] at h₁
  exact (((subset_suppUnion hx).trans subset_union_right).trans h₁).trans
    (thicken_mono Subset.rfl (le_of_eq (by ring)))

/-- The labels of a sublist of `late j` are in the order of restoration, with stages from `i ≤ j + 1` on. -/
theorem sorted_of_sublist_late {i j : ℕ} (hij : i ≤ j + 1) {l : List (Finset (Site L))}
    (hl : l.Sublist (G.late j)) :
    (∀ Y ∈ l, Y ∈ G.order ∧ i ≤ G.lev Y) ∧ l.Pairwise fun Y Z => G.code Y ≤ G.code Z := by
  refine ⟨fun Y hY => ?_, G.sorted_order.sublist (hl.trans (G.late_sublist j))⟩
  obtain ⟨h₁, h₂⟩ := G.mem_late.mp (hl.subset hY)
  exact ⟨h₁, by omega⟩

/-- Sorted labels stay sorted in every sublist. -/
theorem sorted_of_sublist {ι : Type*} {i : ℕ} {l m : List ι} {π : ι → Finset (Site L)}
    (hm : m.Sublist l) (h : (∀ x ∈ l, π x ∈ G.order ∧ i ≤ G.lev (π x)) ∧
      l.Pairwise fun x y => G.code (π x) ≤ G.code (π y)) :
    (∀ x ∈ m, π x ∈ G.order ∧ i ≤ G.lev (π x)) ∧
      m.Pairwise fun x y => G.code (π x) ≤ G.code (π y) :=
  ⟨fun x hx => h.1 x (hm.subset hx), h.2.sublist hm⟩

/-- **Positions attached to the terms of a sublist of `late j`**, for example the bins of every step, have
sorted labels. -/
theorem sorted_flatMap_late {ι : Type*} {i j : ℕ} (hij : i ≤ j + 1) {l : List (Finset (Site L))}
    (hl : l.Sublist (G.late j)) {π : ι → Finset (Site L)} (g : Finset (Site L) → List ι)
    (hg : ∀ Y ∈ l, ∀ x ∈ g Y, π x = Y) :
    (∀ x ∈ l.flatMap g, π x ∈ G.order ∧ i ≤ G.lev (π x)) ∧
      (l.flatMap g).Pairwise fun x y => G.code (π x) ≤ G.code (π y) := by
  obtain ⟨h₁, h₂⟩ := sorted_of_sublist_late G hij hl
  refine ⟨fun x hx => ?_, List.pairwise_flatMap.mpr ⟨fun Y hY => ?_, ?_⟩⟩
  · obtain ⟨Y, hY, hx⟩ := List.mem_flatMap.mp hx
    rw [hg Y hY x hx]
    exact h₁ Y hY
  · refine List.pairwise_of_forall_mem_list fun x hx y hy => ?_
    rw [hg Y hY x hx, hg Y hY y hy]
  · refine h₂.imp_of_mem fun {Y Y'} hY hY' h x hx y hy => ?_
    rw [hg Y hY x hx, hg Y' hY' y hy]
    exact h

/-- **Blocks of the steps of a correction.** Operators in the zones of level `i ≤ j + 1` of terms of stages
after `j`, in the order of restoration, are grouped into blocks of `256` heights. -/
theorem prod_late_blocks {i j : ℕ} (hi : i ≤ G.p) (hij : i ≤ j + 1)
    {l : List (Finset (Site L))} (hl : l.Sublist (G.late j)) {f : Finset (Site L) → Op (Site L) q}
    (hf : ∀ Y ∈ l, SupportedOn (G.zone i (G.block i Y).2) (f Y)) :
    (l.map f).prod = ((List.range 256).map fun a =>
      ((Restoration.blocksAt l (G.block i) (G.height i i) a).map fun b =>
        ((l.filter fun Y => decide (G.block i Y = b)).map f).prod).prod).prod :=
  prod_blocks_of_sorted G hi (π := fun Y => Y) (sorted_of_sublist_late G hij hl).1
    (sorted_of_sublist_late G hij hl).2 hf

/-- The same for the reversed list, as for products of inverses. -/
theorem prod_reverse_late_blocks {i j : ℕ} (hi : i ≤ G.p) (hij : i ≤ j + 1)
    {l : List (Finset (Site L))} (hl : l.Sublist (G.late j)) {f : Finset (Site L) → Op (Site L) q}
    (hf : ∀ Y ∈ l, SupportedOn (G.zone i (G.block i Y).2) (f Y)) :
    (l.reverse.map f).prod = ((List.range 256).reverse.map fun a =>
      ((Restoration.blocksAt l (G.block i) (G.height i i) a).map fun b =>
        ((l.filter fun Y => decide (G.block i Y = b)).reverse.map f).prod).prod).prod :=
  prod_reverse_blocks_of_sorted G hi (π := fun Y => Y) (sorted_of_sublist_late G hij hl).1
    (sorted_of_sublist_late G hij hl).2 hf

/-- **Cones through the steps of a correction** have radius `768 l_i`. -/
theorem reached_subset {i j : ℕ} (hi : i ≤ G.p) (hij : i ≤ j + 1) {l : List (Finset (Site L))}
    (hl : l.Sublist (G.late j)) (Z : Finset (Site L)) :
    ∀ Y ∈ reached (fun Y => G.zone i (G.block i Y).2) (fun _ => False) l Z,
      G.zone i (G.block i Y).2 ⊆ thicken Z (768 * G.side i) :=
  reached_subset_of_sorted G hi (π := fun Y => Y) (sorted_of_sublist_late G hij hl).1
    (sorted_of_sublist_late G hij hl).2 Z

theorem reachedRev_subset {i j : ℕ} (hi : i ≤ G.p) (hij : i ≤ j + 1) {l : List (Finset (Site L))}
    (hl : l.Sublist (G.late j)) (Z : Finset (Site L)) :
    ∀ Y ∈ reachedRev (fun Y => G.zone i (G.block i Y).2) (fun _ => False) l Z,
      G.zone i (G.block i Y).2 ⊆ thicken Z (768 * G.side i) :=
  reachedRev_subset_of_sorted G hi (π := fun Y => Y) (sorted_of_sublist_late G hij hl).1
    (sorted_of_sublist_late G hij hl).2 Z

/-- **An operator moved behind the steps of a correction is local**: together with the steps in its cone it
lives within `768 l_i` of its support. The version for positions with sorted labels. -/
theorem supportedOn_mul_reached_of_sorted {ι : Type*} {i : ℕ} (hi : i ≤ G.p) {l : List ι}
    {π : ι → Finset (Site L)} (hmem : ∀ x ∈ l, π x ∈ G.order ∧ i ≤ G.lev (π x))
    (hsort : l.Pairwise fun x y => G.code (π x) ≤ G.code (π y)) {f : ι → Op (Site L) q}
    (hf : ∀ x ∈ l, SupportedOn (G.zone i (G.block i (π x)).2) (f x)) {Z : Finset (Site L)}
    {X : Op (Site L) q} (hX : SupportedOn Z X) :
    SupportedOn (thicken Z (768 * G.side i))
      (X * ((reached (fun x => G.zone i (G.block i (π x)).2) (fun _ => False) l Z).map f).prod) :=
  (supportedOn_mul_reached (fun _ => False) hf hX).mono (union_subset (subset_thicken Z _)
    (suppUnion_subset_iff.mpr (reached_subset_of_sorted G hi hmem hsort Z)))

theorem supportedOn_reachedRev_mul_of_sorted {ι : Type*} {i : ℕ} (hi : i ≤ G.p) {l : List ι}
    {π : ι → Finset (Site L)} (hmem : ∀ x ∈ l, π x ∈ G.order ∧ i ≤ G.lev (π x))
    (hsort : l.Pairwise fun x y => G.code (π x) ≤ G.code (π y)) {f : ι → Op (Site L) q}
    (hf : ∀ x ∈ l, SupportedOn (G.zone i (G.block i (π x)).2) (f x)) {Z : Finset (Site L)}
    {X : Op (Site L) q} (hX : SupportedOn Z X) :
    SupportedOn (thicken Z (768 * G.side i))
      (((reachedRev (fun x => G.zone i (G.block i (π x)).2) (fun _ => False) l Z).map f).prod * X) :=
  (supportedOn_reachedRev_mul (fun _ => False) hf hX).mono (union_subset (subset_thicken Z _)
    (suppUnion_subset_iff.mpr (reachedRev_subset_of_sorted G hi hmem hsort Z)))

/-- **An operator moved behind the steps of a correction is local**: together with the steps in its cone it
lives within `768 l_i` of its support. -/
theorem supportedOn_mul_reached_late {i j : ℕ} (hi : i ≤ G.p) (hij : i ≤ j + 1)
    {l : List (Finset (Site L))} (hl : l.Sublist (G.late j)) {f : Finset (Site L) → Op (Site L) q}
    (hf : ∀ Y ∈ l, SupportedOn (G.zone i (G.block i Y).2) (f Y)) {Z : Finset (Site L)}
    {X : Op (Site L) q} (hX : SupportedOn Z X) :
    SupportedOn (thicken Z (768 * G.side i))
      (X * ((reached (fun Y => G.zone i (G.block i Y).2) (fun _ => False) l Z).map f).prod) :=
  supportedOn_mul_reached_of_sorted G hi (π := fun Y => Y) (sorted_of_sublist_late G hij hl).1
    (sorted_of_sublist_late G hij hl).2 hf hX

theorem supportedOn_reachedRev_mul_late {i j : ℕ} (hi : i ≤ G.p) (hij : i ≤ j + 1)
    {l : List (Finset (Site L))} (hl : l.Sublist (G.late j)) {f : Finset (Site L) → Op (Site L) q}
    (hf : ∀ Y ∈ l, SupportedOn (G.zone i (G.block i Y).2) (f Y)) {Z : Finset (Site L)}
    {X : Op (Site L) q} (hX : SupportedOn Z X) :
    SupportedOn (thicken Z (768 * G.side i))
      (((reachedRev (fun Y => G.zone i (G.block i Y).2) (fun _ => False) l Z).map f).prod * X) :=
  supportedOn_reachedRev_mul_of_sorted G hi (π := fun Y => Y) (sorted_of_sublist_late G hij hl).1
    (sorted_of_sublist_late G hij hl).2 hf hX

theorem supportedOn_reached_reverse_mul_of_sorted {ι : Type*} {i : ℕ} (hi : i ≤ G.p) {l : List ι}
    {π : ι → Finset (Site L)} (hmem : ∀ x ∈ l, π x ∈ G.order ∧ i ≤ G.lev (π x))
    (hsort : l.Pairwise fun x y => G.code (π x) ≤ G.code (π y)) {f : ι → Op (Site L) q}
    (hf : ∀ x ∈ l, SupportedOn (G.zone i (G.block i (π x)).2) (f x)) {Z : Finset (Site L)}
    {X : Op (Site L) q} (hX : SupportedOn Z X) :
    SupportedOn (thicken Z (768 * G.side i))
      (((reached (fun x => G.zone i (G.block i (π x)).2) (fun _ => False) l Z).reverse.map f).prod * X) :=
  (supportedOn_reached_reverse_mul (fun _ => False) hf hX).mono (union_subset (subset_thicken Z _)
    (suppUnion_subset_iff.mpr (reached_subset_of_sorted G hi hmem hsort Z)))

/-- The same for a reversed product, as for products of inverses. -/
theorem supportedOn_reached_reverse_mul_late {i j : ℕ} (hi : i ≤ G.p) (hij : i ≤ j + 1)
    {l : List (Finset (Site L))} (hl : l.Sublist (G.late j)) {f : Finset (Site L) → Op (Site L) q}
    (hf : ∀ Y ∈ l, SupportedOn (G.zone i (G.block i Y).2) (f Y)) {Z : Finset (Site L)}
    {X : Op (Site L) q} (hX : SupportedOn Z X) :
    SupportedOn (thicken Z (768 * G.side i))
      (((reached (fun Y => G.zone i (G.block i Y).2) (fun _ => False) l Z).reverse.map f).prod * X) :=
  supportedOn_reached_reverse_mul_of_sorted G hi (π := fun Y => Y) (sorted_of_sublist_late G hij hl).1
    (sorted_of_sublist_late G hij hl).2 hf hX

end Late

end OperatorBlocks

end GibbsDepth
