import GibbsDepth.SerialExec

/-!
# The serial global update on a small torus

A path sum `M = X.run (fun _ => 0) 1 1 ζ m` on the whole torus, with small local circuits, is applied to the
word of zeros by one global update (`exists_update_approx`). The records are executed one value after the
other, in the operator order. The registers live in one of two far boxes `B₁`, `B₂`, whose data is compressed by
Lemma 40 (`blank_sites_prescribed`), so that no site of the torus has to be free.

This file proves the identity between the steps of the executor (`SerialExec.lean`) and the path sum
(`serialOp_pathSteps`), and the bounds for the steps. The complete update is `SerialPreparationStatement` at the
end of the file. It is a definition: the statement is NOT proved here, and the theorems that use it have it as a
hypothesis.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

namespace SerialPath

/-! ### Words of a path sum as products of powers -/

section Word
variable {R V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [Fintype R] [LinearOrder R]

/-- A product of factors that are `A` or `1`. -/
theorem prod_map_ite_one {ι M : Type*} [Monoid M] (l : List ι) (P : ι → Prop) [DecidablePred P] (A : M) :
    (l.map fun i => if P i then A else 1).prod = A ^ l.countP fun i => P i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.countP_cons]
    by_cases h : P i
    · simp [h, pow_succ']
    · simp [h]

/-- Counts do not depend on the lawful test of equality. -/
theorem count_inst {α : Type*} (i₁ i₂ : BEq α) [@LawfulBEq α i₁] [@LawfulBEq α i₂] (a : α) (l : List α) :
    @List.count α i₁ a l = @List.count α i₂ a l :=
  List.countP_congr fun x _ => by
    rw [@beq_iff_eq α i₁, @beq_iff_eq α i₂]

/-- **The word of a path** is the product of the powers of the operations, in the order of the records. -/
theorem word_eq_prod_pow (X : PathSum R V q) (v : List R) :
    X.word v = (((univ : Finset R).sort (· ≤ ·)).map fun r => X.op r ^ v.count r).prod := by
  set Ls := (univ : Finset R).sort (· ≤ ·) with hLs
  have hsort : v.insertionSort (· ≤ ·) = Ls.flatMap fun r => List.replicate (v.count r) r := by
    refine List.eq_of_perm_of_sorted (le := (· ≤ ·)) (fun a b _ _ h1 h2 => le_antisymm h1 h2)
      (List.pairwise_insertionSort _ v) ?_ ?_
    · rw [List.pairwise_flatMap]
      refine ⟨fun a _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      refine (Finset.pairwise_sort (univ : Finset R) (· ≤ ·)).imp fun h x hx y hy => ?_
      rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
      exact h
    · refine (List.perm_insertionSort _ v).trans (List.perm_iff_count.mpr fun a => ?_)
      rw [List.count_flatMap, List.sum_map_eq_nsmul_single a]
      · rw [List.count_eq_one_of_mem (Finset.sort_nodup _ _) ((Finset.mem_sort _).mpr (mem_univ a)), one_smul]
        simp
      · intro a' ha' _
        simp [List.count_replicate, ha']
  rw [PathSum.word, hsort, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp [List.map_replicate, List.prod_replicate]

end Word

/-! ### The key -/

section Key
variable {q nd m b : ℕ}

/-- The digits of the key: the number of records in base `q` (least significant digit first), and the
records of `m` slots. -/
abbrev Key (nd m b : ℕ) := Fin nd ⊕ (Fin m × Fin b)

/-- The number of records of a key. -/
def numOf (κ : Word (Key nd m b) q) : ℕ := ∑ i, (κ (Sum.inl i) : ℕ) * q ^ (i : ℕ)

/-- The record in the slot `i`. -/
def recOf (κ : Word (Key nd m b) q) (i : Fin m) : Word (Fin b) q := fun j => κ (Sum.inr (i, j))

/-- The digits of the number of records. -/
def numReads : Finset (Key nd m b) := univ.map Function.Embedding.inl

/-- The digits of the slot `i`. -/
def slotEmb (i : Fin m) : Fin b ↪ Key nd m b :=
  ⟨fun j => Sum.inr (i, j), fun j j' h => by simpa using h⟩

def slotReads (i : Fin m) : Finset (Key nd m b) := univ.map (slotEmb i)

theorem numOf_congr {κ κ' : Word (Key nd m b) q} (h : ∀ i ∈ numReads, κ i = κ' i) : numOf κ = numOf κ' := by
  unfold numOf
  refine sum_congr rfl fun i _ => ?_
  have := h (Sum.inl i) (mem_map_of_mem Function.Embedding.inl (mem_univ i))
  rw [this]

theorem recOf_congr {κ κ' : Word (Key nd m b) q} {i : Fin m} (h : ∀ j ∈ slotReads i, κ j = κ' j) :
    recOf κ i = recOf κ' i :=
  funext fun j => h _ (mem_map_of_mem _ (mem_univ j))

/-- **The law of the key.** The number of records has the geometric law with the ratio `lam`, and the records
are uniform. -/
def keyLaw (lam : ℝ) (κ : Word (Key nd m b) q) : ℝ :=
  lam ^ (∑ i, (κ (Sum.inl i) : ℕ) * q ^ (i : ℕ)) * ((1 - lam) / (1 - lam ^ q ^ nd)) *
    ((q : ℝ) ^ Fintype.card (Fin m × Fin b))⁻¹

theorem keyLaw_spec [NeZero q] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    KeyLaw 1 0 (keyLaw (q := q) (nd := nd) (m := m) (b := b) lam) := by
  have h := (KeyLaw.geometric (q := q) h0 h1 nd).prod (KeyLaw.uniform (K := Fin m × Fin b) (q := q))
  rw [add_zero] at h
  exact h

end Key

/-! ### The steps of a path sum -/

section Steps
variable {L q b T S m nd : ℕ} [NeZero L] [NeZero q] {loc : Word (Fin b) q → Site L}
  {X : PathSum (Rec b q) (Site L) q}

/-- The depth of all blocks. -/
abbrev dS (q T : ℕ) : ℕ := T + 2 + synthDepth q 1

/-- The work of all blocks. -/
abbrev wS (b S : ℕ) : ℕ := b + S + 1

/-- The block of the operation of one record, from the processor of its site. -/
theorem exists_proc (hX : X.Small T S univ loc) (r : Word (Fin b) q) :
    ∃ A : Op (↥(nbhd {loc r} S ∩ univ)) q, HasBlock (dS q T) (wS b S) 1 A ∧
      X.op (toLex r) = embed (nbhd {loc r} S ∩ univ) A := by
  obtain ⟨A, hA, hXA⟩ := hX.op (loc r)
  refine ⟨A r, ?_, hXA r rfl⟩
  have h := hA.matrixElement r r
  have e : (of fun i j => choice A (Sum.elim i r) (Sum.elim j r)) = A r := by
    ext i j
    rw [of_apply, choice_elim, if_pos rfl]
  rw [e, Fintype.card_fin] at h
  exact h.mono (by unfold dS; omega) (by unfold wS; omega)

/-- **The step of the slot `i` and the record `r`**: the operation of `r` if the slot `i` is used and holds `r`. -/
def procStep (hX : X.Small T S univ loc) (i : Fin m) (r : Rec b q) :
    SerialStep L q (Key nd m b) (dS q T) (wS b S) where
  X := ↥(nbhd {loc (ofLex r)} S ∩ univ)
  e := Function.Embedding.subtype _
  A := Classical.choose (exists_proc hX (ofLex r))
  block := (Classical.choose_spec (exists_proc hX (ofLex r))).1
  P κ := (i : ℕ) < numOf κ ∧ recOf κ i = ofLex r
  reads := numReads ∪ slotReads i
  reads_iff κ κ' h := by
    rw [numOf_congr fun j hj => h j (mem_union_left _ hj), recOf_congr fun j hj => h j (mem_union_right _ hj)]

theorem procStep_op (hX : X.Small T S univ loc) (i : Fin m) (r : Rec b q) (κ : Word (Key nd m b) q) :
    (procStep hX i r).op κ = if (i : ℕ) < numOf κ ∧ recOf κ i = ofLex r then X.op r else 1 := by
  unfold SerialStep.op
  by_cases h : (i : ℕ) < numOf κ ∧ recOf κ i = ofLex r
  · rw [if_pos (show (procStep hX i r).P κ from h), if_pos h]
    change extendOp (Function.Embedding.subtype _) (Classical.choose (exists_proc hX (ofLex r))) = _
    rw [GateBlocks.extendOp_subtype, ← (Classical.choose_spec (exists_proc hX (ofLex r))).2]
    rfl
  · rw [if_neg (show ¬ (procStep hX i r).P κ from h), if_neg h]

/-- The scalar `c` as an operator on no spins has a block at scale one. -/
theorem hasBlock_scalar (hq : 2 ≤ q) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    HasBlock (dS q T) (wS b S) 1 (c • (1 : Op Empty q)) := by
  have hs : SupportedOn (∅ : Finset Empty) (c • (1 : Op Empty q)) := (SupportedOn.one _).smul c
  have hn : ‖c • (1 : Op Empty q)‖ ≤ 1 := by
    rw [← diagonal_one, ← diagonal_smul, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => ?_
    simpa using hc
  have h := HasBlock.of_norm_le hq hs one_pos hn
  rw [card_empty, zero_add] at h
  exact h.mono (by unfold dS; omega) (by unfold wS; omega)

/-- **A scalar step**: the factor `c` if the digits of `Sg` have the letters of `a`. -/
def scalarStep {K : Type} (hq : 2 ≤ q) (Sg : Finset K) (a : Word Sg q) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    SerialStep L q K (dS q T) (wS b S) where
  X := Empty
  e := ⟨Empty.elim, fun x => x.elim⟩
  A := c • 1
  block := hasBlock_scalar hq hc
  P κ := ∀ i : Sg, κ i = a i
  reads := Sg
  reads_iff κ κ' h := forall_congr' fun i => by rw [h i i.2]

theorem scalarStep_op {K : Type} (hq : 2 ≤ q) (Sg : Finset K) (a : Word Sg q) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (κ : Word K q) : (scalarStep (L := L) (T := T) (b := b) (S := S) hq Sg a c hc).op κ =
      if ∀ i : Sg, κ i = a i then c • 1 else 1 := by
  unfold SerialStep.op
  by_cases h : ∀ i : Sg, κ i = a i
  · rw [if_pos (show (scalarStep (L := L) (T := T) (b := b) (S := S) hq Sg a c hc).P κ from h), if_pos h]
    change extendOp _ (c • (1 : Op Empty q)) = _
    rw [map_smul, map_one]
  · rw [if_neg (show ¬ (scalarStep (L := L) (T := T) (b := b) (S := S) hq Sg a c hc).P κ from h), if_neg h]

end Steps

/-! ### Diagonal factors -/

section Diag
variable {L q b T S : ℕ} [NeZero L] [NeZero q] {K : Type} [DecidableEq K]

/-- The word with the letters of `a` on `Sg` and zero elsewhere. -/
def extendW (Sg : Finset K) (a : Word Sg q) : Word K q := fun i => if h : i ∈ Sg then a ⟨i, h⟩ else 0

/-- **The steps of a diagonal factor** `g` that reads the digits of `Sg`: one scalar step for every word on
`Sg`. -/
def diagSteps (hq : 2 ≤ q) (Sg : Finset K) (g : Word K q → ℂ) (hg : ∀ κ, ‖g κ‖ ≤ 1) :
    List (SerialStep L q K (dS q T) (wS b S)) :=
  (univ : Finset (Word Sg q)).toList.map fun a => scalarStep hq Sg a (g (extendW Sg a)) (hg _)

theorem diagSteps_prod (hq : 2 ≤ q) (Sg : Finset K) (g : Word K q → ℂ) (hg : ∀ κ, ‖g κ‖ ≤ 1)
    (hread : ∀ κ κ' : Word K q, (∀ i ∈ Sg, κ i = κ' i) → g κ = g κ') (κ : Word K q) :
    ((diagSteps (L := L) (T := T) (b := b) (S := S) hq Sg g hg).map fun s => s.op κ).prod = g κ • 1 := by
  set a₀ : Word Sg q := fun i => κ i with ha₀
  rw [diagSteps, List.map_map]
  have hf : (fun s : SerialStep L q K (dS q T) (wS b S) => s.op κ) ∘
      (fun a => scalarStep hq Sg a (g (extendW Sg a)) (hg _)) =
      fun a => if a = a₀ then g (extendW Sg a) • 1 else 1 := by
    funext a
    rw [Function.comp_apply, scalarStep_op]
    refine if_congr ⟨fun h => funext fun i => (h i).symm, fun h i => by rw [h]⟩ rfl rfl
  rw [hf, List.prod_map_eq_pow_single a₀]
  · rw [List.count_eq_one_of_mem (nodup_toList _) (mem_toList.mpr (mem_univ a₀)), pow_one, if_pos rfl]
    congr 1
    refine hread _ _ fun i hi => ?_
    rw [extendW, dif_pos hi]
  · intro a ha _
    exact if_neg ha

end Diag

/-! ### The coefficients -/

section Coef
variable {L q b T S m nd : ℕ} [NeZero L] [NeZero q] {loc : Word (Fin b) q → Site L}
  {X : PathSum (Rec b q) (Site L) q}

theorem norm_ini_le (hX : X.Small T S univ loc) (r : Rec b q) : ‖X.ini r‖ ≤ 1 := by
  have h := hX.ini.norm_le
  rw [l2_opNorm_diagonal] at h
  exact (norm_le_pi_norm (fun w : Word (Fin b) q => X.ini (toLex w)) (ofLex r)).trans h

theorem norm_fin_le (hX : X.Small T S univ loc) (r : Rec b q) : ‖X.fin r‖ ≤ 1 := by
  have h := hX.fin.norm_le
  rw [l2_opNorm_diagonal] at h
  exact (norm_le_pi_norm (fun w : Word (Fin b) q => X.fin (toLex w)) (ofLex r)).trans h

theorem norm_nxt_le (hX : X.Small T S univ loc) (r r' : Rec b q) : ‖X.nxt r r'‖ ≤ 1 := by
  have h := hX.nxt.norm_le
  rw [l2_opNorm_diagonal] at h
  exact (norm_le_pi_norm (fun w : Word (Fin b ⊕ Fin b) q =>
    X.nxt (toLex fun i => w (.inl i)) (toLex fun i => w (.inr i))) (Sum.elim (ofLex r) (ofLex r'))).trans h

/-- The record at the place `j` of a key, and an arbitrary record for `j ≥ m`. -/
def recL (κ : Word (Key nd m b) q) (j : ℕ) : Rec b q :=
  if h : j < m then toLex (recOf κ ⟨j, h⟩) else toLex 0

/-- The path of a key: the records of the first `n` slots, `n` the number of records. -/
def path (κ : Word (Key nd m b) q) : List (Rec b q) := List.ofFn fun j : Fin (numOf κ) => recL κ j

/-- The factor that removes the keys with more than `m` records. -/
def truncG (κ : Word (Key nd m b) q) : ℂ := if m < numOf κ then 0 else 1

/-- The coefficients at the slot `i`: the first factor, the factor of the slots `i` and `i + 1`, and the last
factor. -/
def coefG (X : PathSum (Rec b q) (Site L) q) (i : Fin m) (κ : Word (Key nd m b) q) : ℂ :=
  (if (i : ℕ) = 0 ∧ 1 ≤ numOf κ then X.ini (recL κ i) else 1) *
    (if (i : ℕ) + 1 < numOf κ then X.nxt (recL κ i) (recL κ (i + 1)) else 1) *
    (if (i : ℕ) + 1 = numOf κ then X.fin (recL κ i) else 1)

/-- The digits that the coefficients at the slot `i` read. -/
def coefReads (i : Fin m) : Finset (Key nd m b) :=
  numReads ∪ slotReads i ∪ if h : (i : ℕ) + 1 < m then slotReads ⟨i + 1, h⟩ else ∅

theorem norm_truncG_le (κ : Word (Key nd m b) q) : ‖truncG κ‖ ≤ 1 := by
  unfold truncG; split_ifs <;> simp

theorem norm_coefG_le (hX : X.Small T S univ loc) (i : Fin m) (κ : Word (Key nd m b) q) :
    ‖coefG X i κ‖ ≤ 1 := by
  unfold coefG
  rw [norm_mul, norm_mul]
  refine mul_le_one₀ (mul_le_one₀ ?_ (norm_nonneg _) ?_) (norm_nonneg _) ?_
  · split_ifs
    · exact norm_ini_le hX _
    · simp
  · split_ifs
    · exact norm_nxt_le hX _ _
    · simp
  · split_ifs
    · exact norm_fin_le hX _
    · simp

theorem truncG_reads (κ κ' : Word (Key nd m b) q) (h : ∀ i ∈ numReads, κ i = κ' i) :
    truncG (q := q) κ = truncG κ' := by
  rw [truncG, truncG, numOf_congr h]

theorem recL_congr {κ κ' : Word (Key nd m b) q} {j : ℕ} (h : ∀ (hj : j < m), ∀ i ∈ slotReads ⟨j, hj⟩, κ i = κ' i) :
    recL κ j = recL κ' j := by
  unfold recL
  split_ifs with hj
  · rw [recOf_congr (h hj)]
  · rfl

theorem coefG_reads (i : Fin m) (κ κ' : Word (Key nd m b) q) (h : ∀ j ∈ coefReads i, κ j = κ' j) :
    coefG X i κ = coefG X i κ' := by
  have hN := numOf_congr fun j hj => h j (mem_union_left _ (mem_union_left _ hj))
  have h0 : recL κ i = recL κ' i := recL_congr fun hj j' hj' => h j' (mem_union_left _ (mem_union_right _ hj'))
  have h1 : recL κ (i + 1) = recL κ' (i + 1) := recL_congr fun hj j' hj' => h j' (mem_union_right _ (by
    rw [dif_pos hj]; exact hj'))
  rw [coefG, coefG, hN, h0, h1]

end Coef

/-! ### The product of all steps for one key -/

section Prod
variable {L q b T S m nd : ℕ} [NeZero L] [NeZero q] {loc : Word (Fin b) q → Site L}
  {X : PathSum (Rec b q) (Site L) q}

/-- The steps of all slots and all values of the records, in the operator order of the records. -/
def procSteps (hX : X.Small T S univ loc) : List (SerialStep L q (Key nd m b) (dS q T) (wS b S)) :=
  ((univ : Finset (Rec b q)).sort (· ≤ ·)).flatMap fun r => (List.finRange m).map fun i => procStep hX i r

/-- **All steps of a path sum**: the operations, the truncation at `m` records, and the coefficients. -/
def pathSteps (hq : 2 ≤ q) (hX : X.Small T S univ loc) : List (SerialStep L q (Key nd m b) (dS q T) (wS b S)) :=
  procSteps hX ++ (diagSteps hq numReads truncG norm_truncG_le ++
    (List.finRange m).flatMap fun i => diagSteps hq (coefReads i) (coefG X i) (norm_coefG_le hX i))

omit [NeZero L] [NeZero q] in
theorem tail_ofFn (X : PathSum (Rec b q) (Site L) q) (n : ℕ) (g : ℕ → Rec b q) :
    X.tail (g 0) (List.ofFn fun j : Fin n => g (j + 1)) =
      (∏ j ∈ range n, X.nxt (g j) (g (j + 1))) * X.fin (g n) := by
  induction n generalizing g with
  | zero => simp [PathSum.tail]
  | succ n ih =>
    rw [List.ofFn_succ, PathSum.tail, prod_range_succ', mul_comm _ (X.nxt (g 0) (g (0 + 1))), mul_assoc]
    have := ih fun j => g (j + 1)
    simp only [Fin.val_succ, Fin.val_zero, zero_add] at this ⊢
    rw [this]

omit [NeZero L] [NeZero q] in
theorem coef_ofFn (X : PathSum (Rec b q) (Site L) q) (n : ℕ) (g : ℕ → Rec b q) :
    X.coef (List.ofFn fun j : Fin (n + 1) => g j) =
      X.ini (g 0) * ((∏ j ∈ range n, X.nxt (g j) (g (j + 1))) * X.fin (g n)) := by
  rw [List.ofFn_succ, PathSum.coef]
  simp only [Fin.val_zero, Fin.val_succ]
  rw [tail_ofFn]

theorem prod_smul_one {ι : Type*} (l : List ι) (c : ι → ℂ) :
    (l.map fun i => c i • (1 : Op (Site L) q)).prod = (l.map c).prod • 1 := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm, one_mul, List.map_cons, List.prod_cons]

theorem count_path {κ : Word (Key nd m b) q} (hn : numOf κ ≤ m) (r : Rec b q) :
    (path κ).count r = (List.finRange m).countP fun i : Fin m => (i : ℕ) < numOf κ ∧ recOf κ i = ofLex r := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  -- the left side as a count over `range n`
  have h1 : path κ = (List.range (numOf κ)).map (recL κ) := by
    rw [path, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  -- the right side as a count over `range m`
  have h2 : ((List.finRange m).countP fun i : Fin m => (i : ℕ) < numOf κ ∧ recOf κ i = ofLex r) =
      (List.range m).countP fun j => j < numOf κ ∧ recL κ j = r := by
    rw [← List.map_coe_finRange_eq_range, List.countP_map]
    congr 1
    funext i
    simp only [Function.comp_apply, recL, dif_pos i.2]
    congr 1
  have hr : List.range m = List.range (numOf κ + k) := by rw [← hk]
  rw [h2, h1, List.count, List.countP_map, hr, List.range_add, List.countP_append]
  have h3 : ((List.map (fun x => numOf κ + x) (List.range k)).countP
      fun j => decide (j < numOf κ ∧ recL κ j = r)) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    simp
  rw [h3, add_zero]
  refine List.countP_congr fun j hj => ?_
  have hj' : j < numOf κ := List.mem_range.mp hj
  simp [hj', beq_iff_eq]

theorem prod_coefG (hX : X.Small T S univ loc) {κ : Word (Key nd m b) q} (hn : numOf κ ≤ m) :
    ((List.finRange m).map fun i => coefG X i κ).prod = X.coef (path κ) := by
  rw [← Fin.prod_univ_def]
  simp only [coefG, prod_mul_distrib]
  rw [Fin.prod_univ_eq_prod_range (fun j => if j = 0 ∧ 1 ≤ numOf κ then X.ini (recL κ j) else 1),
    Fin.prod_univ_eq_prod_range (fun j => if j + 1 < numOf κ then X.nxt (recL κ j) (recL κ (j + 1)) else 1),
    Fin.prod_univ_eq_prod_range (fun j => if j + 1 = numOf κ then X.fin (recL κ j) else 1)]
  rcases Nat.eq_zero_or_eq_succ_pred (numOf κ) with h0 | h0
  · have hp : path κ = [] := by
      rw [path, List.ofFn_congr h0]
      rfl
    rw [hp, PathSum.coef]
    simp [h0]
  · set n := (numOf κ).pred with hn'
    have hp : path κ = List.ofFn fun j : Fin (n + 1) => recL κ j := by
      rw [path, List.ofFn_congr h0]
      rfl
    rw [hp, coef_ofFn, h0]
    have hm : n < m := by omega
    have e1 : (∏ j ∈ range m, if j = 0 ∧ 1 ≤ n.succ then X.ini (recL κ j) else 1) = X.ini (recL κ 0) := by
      rw [prod_eq_single 0]
      · rw [if_pos ⟨rfl, by omega⟩]
      · intro j _ hj
        rw [if_neg fun h => hj h.1]
      · intro h
        exact absurd (mem_range.mpr (by omega)) h
    have e2 : (∏ j ∈ range m, if j + 1 < n.succ then X.nxt (recL κ j) (recL κ (j + 1)) else 1) =
        ∏ j ∈ range n, X.nxt (recL κ j) (recL κ (j + 1)) := by
      rw [← prod_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_range, Nat.succ_eq_add_one]
      omega
    have e3 : (∏ j ∈ range m, if j + 1 = n.succ then X.fin (recL κ j) else 1) = X.fin (recL κ n) := by
      rw [prod_eq_single n]
      · rw [if_pos rfl]
      · intro j _ hj
        rw [if_neg fun h => hj (by omega)]
      · intro h
        exact absurd (mem_range.mpr hm) h
    rw [e1, e2, e3, mul_assoc]

theorem pathSteps_prod (hq : 2 ≤ q) (hX : X.Small T S univ loc) (κ : Word (Key nd m b) q) :
    ((pathSteps (L := L) hq hX).map fun s => s.op κ).prod =
      if numOf κ ≤ m then X.coef (path κ) • X.word (path κ) else 0 := by
  have htr := diagSteps_prod (L := L) (T := T) (b := b) (S := S) hq numReads (truncG (m := m) (b := b)) norm_truncG_le
    truncG_reads κ
  have hco : (((List.finRange m).flatMap fun i => diagSteps (L := L) (T := T) (b := b) (S := S) hq (coefReads i)
      (coefG X i) (norm_coefG_le hX i)).map fun s => s.op κ).prod =
      ((List.finRange m).map fun i => coefG X i κ).prod • 1 := by
    rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map, ← prod_smul_one]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    exact diagSteps_prod hq _ _ _ (coefG_reads i) κ
  have hpr : ((procSteps (L := L) (nd := nd) (m := m) hX).map fun s => s.op κ).prod =
      (((univ : Finset (Rec b q)).sort (· ≤ ·)).map fun r =>
        X.op r ^ (List.finRange m).countP fun i : Fin m => (i : ℕ) < numOf κ ∧ recOf κ i = ofLex r).prod := by
    rw [procSteps, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    rw [Function.comp_apply, List.map_map]
    have hf : ((fun s : SerialStep L q (Key nd m b) (dS q T) (wS b S) => s.op κ) ∘ fun i => procStep hX i r) =
        fun i : Fin m => if (i : ℕ) < numOf κ ∧ recOf κ i = ofLex r then X.op r else 1 :=
      funext fun i => procStep_op hX i r κ
    rw [hf]
    exact prod_map_ite_one _ _ _
  rw [pathSteps, List.map_append, List.map_append, List.prod_append, List.prod_append, htr, hco, hpr]
  by_cases hn : numOf κ ≤ m
  · rw [if_pos hn, truncG, if_neg (by omega), one_smul, Matrix.one_mul, prod_coefG hX hn, word_eq_prod_pow,
      Matrix.mul_smul, Matrix.mul_one]
    congr 2
    refine List.map_congr_left fun r _ => ?_
    congr 1
    exact (count_path hn r).symm.trans (count_inst _ _ _ _)
  · rw [if_neg hn, truncG, if_pos (by omega), zero_smul, Matrix.zero_mul, Matrix.mul_zero]

end Prod

/-! ### The average over the key -/

section Sum
variable {q b : ℕ} [NeZero q]

theorem card_rec : Fintype.card (Rec b q) = q ^ b := by
  change Fintype.card (Lex (Fin b → Fin q)) = q ^ b
  rw [show Fintype.card (Lex (Fin b → Fin q)) = Fintype.card (Fin b → Fin q) from rfl, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- The records of the first `t` slots, as a function of the records of all `m` slots. -/
def prefixRec {m : ℕ} (ρ : Word (Fin m × Fin b) q) (j : ℕ) : Rec b q :=
  if h : j < m then toLex fun j' => ρ (⟨j, h⟩, j') else toLex 0

/-- **The records of the unused slots are summed out.** -/
theorem sum_prefix {M : Type*} [AddCommMonoid M] {t m : ℕ} (ht : t ≤ m) (F : List (Rec b q) → M) :
    ∑ ρ : Word (Fin m × Fin b) q, F (List.ofFn fun j : Fin t => prefixRec ρ j) =
      ((q ^ b) ^ (m - t)) • ∑ v : Fin t → Rec b q, F (List.ofFn v) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left]
  -- the records of all slots
  let e₁ : Word (Fin (t + k) × Fin b) q ≃ (Fin (t + k) → Rec b q) :=
    { toFun := fun ρ i => toLex fun j' => ρ (i, j')
      invFun := fun v p => ofLex (v p.1) p.2
      left_inv := fun ρ => rfl
      right_inv := fun v => rfl }
  have h1 : ∀ ρ : Word (Fin (t + k) × Fin b) q, (List.ofFn fun j : Fin t => prefixRec ρ j) =
      List.ofFn fun j : Fin t => e₁ ρ (Fin.castAdd k j) := fun ρ => by
    congr 1
    funext j
    rw [prefixRec, dif_pos (by omega)]
    rfl
  simp only [h1]
  rw [← e₁.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [← (Fin.appendEquiv t k).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv_apply, Fin.append_left]
  rw [sum_comm]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_rec]

end Sum

section KeySum
variable {L q b T S m nd : ℕ} [NeZero L] [NeZero q] {loc : Word (Fin b) q → Site L}
  {X : PathSum (Rec b q) (Site L) q}

/-- Without separators the word of a path is its product. -/
theorem sepPart_eq (n : ℕ) :
    X.sepPart (fun _ => 0) 1 1 n = ∑ v : Fin n → Rec b q, X.coef (List.ofFn v) • X.word (List.ofFn v) := by
  unfold PathSum.sepPart PathSum.sepWord
  refine sum_congr rfl fun v _ => ?_
  congr 1
  simp

/-- **The average over the key is the truncated path sum**, up to the normalization of the geometric law. -/
theorem serialOp_pathSteps (hq : 2 ≤ q) (hX : X.Small T S univ loc) (ζ : ℝ) (hnd : m < q ^ nd) :
    serialOp (keyLaw (q := q) (nd := nd) (m := m) (b := b) (ζ * q ^ b)) (pathSteps (L := L) hq hX) =
      (((1 - ζ * q ^ b) / (1 - (ζ * q ^ b) ^ q ^ nd) : ℝ) : ℂ) • X.run (fun _ => 0) 1 1 ζ m := by
  set lam : ℝ := ζ * (q : ℝ) ^ b with hlam
  set c : ℝ := (1 - lam) / (1 - lam ^ q ^ nd) with hc
  set H : ℕ → Op (Site L) q := fun t => ∑ v : Fin t → Rec b q, X.coef (List.ofFn v) • X.word (List.ofFn v)
    with hH
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  -- the inner sum over the records
  have hinner (a : Word (Fin nd) q) :
      ∑ ρ : Word (Fin m × Fin b) q, (keyLaw (q := q) lam (Sum.elim a ρ : Word (Key nd m b) q) : ℂ) •
        (if numOf (Sum.elim a ρ : Word (Key nd m b) q) ≤ m then
          X.coef (path (Sum.elim a ρ : Word (Key nd m b) q)) • X.word (path (Sum.elim a ρ : Word (Key nd m b) q))
        else 0) =
      if (∑ i, (a i : ℕ) * q ^ (i : ℕ)) ≤ m then
        (((c * ζ ^ (∑ i, (a i : ℕ) * q ^ (i : ℕ))) : ℝ) : ℂ) • H (∑ i, (a i : ℕ) * q ^ (i : ℕ)) else 0 := by
    set t := ∑ i, (a i : ℕ) * q ^ (i : ℕ) with ht
    have hlaw (ρ : Word (Fin m × Fin b) q) : keyLaw (q := q) lam (Sum.elim a ρ : Word (Key nd m b) q) =
        lam ^ t * c * ((q : ℝ) ^ (m * b))⁻¹ := by
      rw [keyLaw, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      rfl
    have hnum (ρ : Word (Fin m × Fin b) q) : numOf (Sum.elim a ρ : Word (Key nd m b) q) = t := rfl
    simp only [hlaw, hnum]
    by_cases htm : t ≤ m
    · simp only [if_pos htm]
      have hpath (ρ : Word (Fin m × Fin b) q) : path (Sum.elim a ρ : Word (Key nd m b) q) =
          List.ofFn fun j : Fin t => prefixRec ρ j := rfl
      simp only [hpath]
      rw [← smul_sum, sum_prefix (F := fun l => X.coef l • X.word l) htm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      -- the numbers
      rw [hlam, mul_pow, ← pow_mul]
      have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
      have h1 : ((q : ℂ) ^ b) ^ (m - t) = (q : ℂ) ^ (b * (m - t)) := by rw [← pow_mul]
      have h2 : (q : ℂ) ^ (m * b) = (q : ℂ) ^ (b * t) * (q : ℂ) ^ (b * (m - t)) := by
        rw [← pow_add]; congr 1
        rw [mul_comm m b, ← Nat.mul_add, Nat.add_sub_cancel' htm]
      push_cast
      rw [h2, h1]
      field_simp
    · simp only [if_neg htm, smul_zero, sum_const_zero]
  unfold serialOp
  simp only [pathSteps_prod]
  rw [KeyPreparation.sum_word]
  simp only [hinner]
  -- the sum over the digits of the number of records
  rw [← (finFunctionFinEquiv (m := q) (n := nd)).symm.sum_comp]
  have hnum (t : Fin (q ^ nd)) : (∑ i, ((finFunctionFinEquiv.symm t : Fin nd → Fin q) i : ℕ) * q ^ (i : ℕ)) = t := by
    rw [← finFunctionFinEquiv_apply, Equiv.apply_symm_apply]
  simp only [hnum]
  rw [Fin.sum_univ_eq_sum_range (fun t => if t ≤ m then ((c * ζ ^ t : ℝ) : ℂ) • H t else 0), ← sum_filter]
  have hr : (range (q ^ nd)).filter (· ≤ m) = range (m + 1) := by
    ext t
    simp only [mem_filter, mem_range]
    omega
  rw [hr, PathSum.run, smul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sepPart_eq, smul_smul]
  push_cast
  rfl

end KeySum

/-! ### Bounds for the steps -/

section Bounds
variable {L q b T S m nd : ℕ} [NeZero L] [NeZero q] {loc : Word (Fin b) q → Site L}
  {X : PathSum (Rec b q) (Site L) q}

theorem card_nbhd_le (x : Site L) (S : ℕ) : #(nbhd {x} S ∩ univ) ≤ (2 * S + 1) ^ 2 := by
  refine le_trans (card_le_card fun y hy => ?_) (Site.card_ball_le x S)
  rw [mem_filter_univ]
  obtain ⟨z, hz, h⟩ := mem_filter.mp (mem_inter.mp hy).1 |>.2
  rw [mem_singleton.mp hz] at h
  exact h

theorem card_numReads : #(numReads : Finset (Key nd m b)) = nd := by
  rw [numReads, card_map, card_univ, Fintype.card_fin]

theorem card_slotReads (i : Fin m) : #(slotReads (nd := nd) (b := b) i) = b := by
  rw [slotReads, card_map, card_univ, Fintype.card_fin]

theorem card_coefReads_le (i : Fin m) : #(coefReads (nd := nd) (b := b) i) ≤ nd + 2 * b := by
  refine (card_union_le _ _).trans ?_
  refine le_trans (add_le_add (card_union_le _ _) le_rfl) ?_
  rw [card_numReads, card_slotReads]
  split_ifs
  · rw [card_slotReads]; omega
  · rw [card_empty]; omega

theorem mem_procSteps {hX : X.Small T S univ loc} {s : SerialStep L q (Key nd m b) (dS q T) (wS b S)}
    (hs : s ∈ procSteps hX) : ∃ i r, s = procStep hX i r := by
  obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hs
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
  exact ⟨i, r, rfl⟩

theorem mem_diagSteps {K : Type} [DecidableEq K] {hq : 2 ≤ q} {Sg : Finset K} {g : Word K q → ℂ}
    {hg : ∀ κ, ‖g κ‖ ≤ 1} {s : SerialStep L q K (dS q T) (wS b S)} (hs : s ∈ diagSteps hq Sg g hg) :
    ∃ a, s = scalarStep hq Sg a (g (extendW Sg a)) (hg _) := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨a, rfl⟩

/-- **The steps are small.** They read at most `nd + 2 b` digits, and their regions are balls of radius `S`. -/
theorem pathSteps_small (hq : 2 ≤ q) (hX : X.Small T S univ loc) :
    ∀ s ∈ pathSteps (L := L) (nd := nd) (m := m) hq hX,
      #s.reads ≤ nd + 2 * b ∧ Fintype.card s.X ≤ (2 * S + 1) ^ 2 ∧ ∃ z, ∀ y, Site.dist z (s.e y) ≤ S := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨i, r, rfl⟩ := mem_procSteps hs
    refine ⟨?_, ?_, loc (ofLex r), fun y => ?_⟩
    · change #(numReads ∪ slotReads i) ≤ _
      refine (card_union_le _ _).trans ?_
      rw [card_numReads, card_slotReads]
      omega
    · change Fintype.card ↥(nbhd {loc (ofLex r)} S ∩ univ) ≤ _
      rw [Fintype.card_coe]
      exact card_nbhd_le _ S
    · obtain ⟨z, hz, h⟩ := mem_filter.mp (mem_inter.mp y.2).1 |>.2
      rw [mem_singleton.mp hz] at h
      exact h
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨a, rfl⟩ := mem_diagSteps hs
      refine ⟨?_, ?_, 0, fun y => y.elim⟩
      · change #numReads ≤ _
        rw [card_numReads]
        omega
      · change Fintype.card Empty ≤ _
        simp
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hs
      obtain ⟨a, rfl⟩ := mem_diagSteps hi
      refine ⟨card_coefReads_le i, ?_, 0, fun y => y.elim⟩
      change Fintype.card Empty ≤ _
      simp

/-- **Few wrong letters.** The steps of a key change at most `m (2 S + 1)²` sites. -/
theorem card_touch_pathSteps (hq : 2 ≤ q) (hX : X.Small T S univ loc) (κ : Word (Key nd m b) q) :
    #(touch (pathSteps (L := L) hq hX) κ) ≤ m * (2 * S + 1) ^ 2 := by
  have hsub : touch (pathSteps (L := L) hq hX) κ ⊆
      (univ : Finset (Fin m)).biUnion fun i => nbhd {loc (recOf κ i)} S ∩ univ := by
    intro x hx
    obtain ⟨s, hs, hP, y, rfl⟩ := mem_touch.mp hx
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨i, r, rfl⟩ := mem_procSteps hs
      obtain ⟨-, hr⟩ := (hP : (i : ℕ) < numOf κ ∧ recOf κ i = ofLex r)
      refine mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩
      rw [hr]
      exact y.2
    · rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨a, rfl⟩ := mem_diagSteps hs
        exact y.elim
      · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hs
        obtain ⟨a, rfl⟩ := mem_diagSteps hi
        exact y.elim
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  refine (sum_le_sum fun i _ => card_nbhd_le _ S).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem length_diagSteps {K : Type} [DecidableEq K] (hq : 2 ≤ q) (Sg : Finset K) (g : Word K q → ℂ)
    (hg : ∀ κ, ‖g κ‖ ≤ 1) : (diagSteps (L := L) (T := T) (b := b) (S := S) hq Sg g hg).length = q ^ #Sg := by
  rw [diagSteps, List.length_map, length_toList, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]

theorem length_pathSteps (hq : 2 ≤ q) (hX : X.Small T S univ loc) :
    (pathSteps (L := L) (nd := nd) (m := m) hq hX).length ≤ (2 * m + 1) * q ^ (nd + 2 * b) := by
  have hq1 : 1 ≤ q := NeZero.one_le
  have h1 : (procSteps (L := L) (nd := nd) (m := m) hX).length = q ^ b * m := by
    rw [procSteps, List.length_flatMap]
    simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate, Finset.length_sort,
      card_univ, card_rec, smul_eq_mul]
  have h2 : ((List.finRange m).flatMap fun i => diagSteps (L := L) (T := T) (b := b) (S := S) hq
      (coefReads (nd := nd) i) (coefG X i) (norm_coefG_le hX i)).length ≤ m * q ^ (nd + 2 * b) := by
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ (q ^ (nd + 2 * b)) fun x hx => ?_).trans (by simp)
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    rw [length_diagSteps]
    exact Nat.pow_le_pow_right (by omega) (card_coefReads_le i)
  rw [pathSteps, List.length_append, List.length_append, h1, length_diagSteps, card_numReads]
  have h3 : q ^ b ≤ q ^ (nd + 2 * b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : q ^ nd ≤ q ^ (nd + 2 * b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 := Nat.mul_le_mul_right m h3
  nlinarith

end Bounds

end SerialPath

/-- **The serial preparation (regime T3a), statement.** A path sum on the whole torus with small circuits of depth `T` and work
`S` prepares the direction of `M |0⟩` from the word of zeros, up to a phase, the error `C e^{-κ L²}` of the
final selection, and the distance `δ` of `M |0⟩` from the vector `v`. -/
def SerialPreparationStatement (q : ℕ) [NeZero q] : Prop :=
  ∃ (α κ : ℝ) (C n₀ : ℕ), 0 < α ∧ 0 < κ ∧
    ∀ {L : ℕ} [NeZero L] {b T S m : ℕ} {ζ δ : ℝ} {loc : Word (Fin b) q → Site L}
      (X : PathSum (Rec b q) (Site L) q) (v : Word (Site L) q → ℂ),
      X.Small T S univ loc → 0 ≤ ζ → ζ * (q : ℝ) ^ b ≤ 1 / 8 →
      (((m + 1) * (b + 1) * (2 * S + 1) ^ 2 : ℕ) : ℝ) ≤ α * (L : ℝ) ^ 2 →
      3 / 4 ≤ vnorm v → vnorm (X.run (fun _ => 0) 1 1 ζ m *ᵥ Pi.single 0 1 - v) ≤ δ →
      ∃ (V : Op (Site L) q) (θ : ℂ), HasDepth (C * (q ^ b) ^ n₀ * (L + m + b + T + S + 1) ^ n₀) V ∧
        ‖θ‖ = 1 ∧
        vnorm (V *ᵥ Pi.single 0 1 - θ • ((vnorm v : ℂ)⁻¹ • v)) ≤
          C * Real.exp (-(κ * (L : ℝ) ^ 2)) + C * δ

end GibbsDepth
