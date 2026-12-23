import GibbsDepth.PhaseTools

/-!
# Path sums for series of weak gates

Every gate `g` of a list `Bl` is given as a series `g - 1 ≈ ∑ₙ y rⁿ` of two operations with blocks. A record has three
fields: the position `j` of the gate in the list (the label), a counter `n`, and the digits of a site. The paths of the
label `j` are `(j, 0, s), (j, 1, s), …, (j, n, s)` with the operations `y, r, …, r`, and the operations vanish unless `s` are
the digits of the anchor of the gate. So the path sum of the label `j` is the truncated series (`total_only_series`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase (synthDepth)

namespace Series

section Fields
variable {q gw c a : ℕ} [NeZero q]

/-- The label of a record. -/
def lblOf (ρ : Rec (gw + (c + (a + a))) q) : Rec gw q := PathSum.fst ρ

/-- The counter of a record. -/
def ctrOf (ρ : Rec (gw + (c + (a + a))) q) : Rec c q := PathSum.fst (PathSum.snd ρ)

/-- The digits of the site of a record. -/
def steOf (ρ : Rec (gw + (c + (a + a))) q) : Rec (a + a) q := PathSum.snd (PathSum.snd ρ)

/-- The record with given fields. -/
def mkRec (u : Rec gw q) (t : Rec c q) (s : Rec (a + a) q) : Rec (gw + (c + (a + a))) q :=
  PathSum.join u (PathSum.join t s)

@[simp] theorem lblOf_mkRec (u : Rec gw q) (t : Rec c q) (s : Rec (a + a) q) : lblOf (mkRec u t s) = u :=
  PathSum.fst_join _ _

@[simp] theorem ctrOf_mkRec (u : Rec gw q) (t : Rec c q) (s : Rec (a + a) q) : ctrOf (mkRec u t s) = t := by
  rw [ctrOf, mkRec, PathSum.snd_join, PathSum.fst_join]

@[simp] theorem steOf_mkRec (u : Rec gw q) (t : Rec c q) (s : Rec (a + a) q) : steOf (mkRec u t s) = s := by
  rw [steOf, mkRec, PathSum.snd_join, PathSum.snd_join]

theorem mkRec_fields (ρ : Rec (gw + (c + (a + a))) q) : mkRec (lblOf ρ) (ctrOf ρ) (steOf ρ) = ρ := by
  rw [mkRec, ctrOf, steOf, PathSum.join_fst_snd, lblOf, PathSum.join_fst_snd]

theorem rec_ext {ρ σ : Rec (gw + (c + (a + a))) q} (h1 : lblOf ρ = lblOf σ) (h2 : ctrOf ρ = ctrOf σ)
    (h3 : steOf ρ = steOf σ) : ρ = σ := by
  rw [← mkRec_fields ρ, ← mkRec_fields σ, h1, h2, h3]

/-- The number with the digits of a string. -/
def idx {m : ℕ} (u : Rec m q) : ℕ := digitNum (ofLex u)

theorem idx_lt {m : ℕ} (u : Rec m q) : idx u < q ^ m := by
  rw [idx, PathSum.Coefs.digitNum_eq_lexNum]; exact (lexNum q m (ofLex u)).2

theorem idx_injective {m : ℕ} : Function.Injective (idx : Rec m q → ℕ) := fun u v h =>
  congrArg toLex (PathSum.Coefs.digitNum_injective h)

/-- The string of the digits of a number. -/
def numRec (m i : ℕ) (h : i < q ^ m) : Rec m q := toLex ((lexNum q m).symm ⟨i, h⟩)

@[simp] theorem idx_numRec {m i : ℕ} (h : i < q ^ m) : idx (numRec m i h : Rec m q) = i := by
  rw [idx, numRec, PathSum.Coefs.digitNum_eq_lexNum]
  simp

theorem numRec_idx {m : ℕ} (u : Rec m q) : numRec m (idx u) (idx_lt u) = u :=
  idx_injective (idx_numRec _)

theorem numRec_strictMono {m n : ℕ} (hn : n ≤ q ^ m) :
    StrictMono fun j : Fin n => (numRec m j (lt_of_lt_of_le j.2 hn) : Rec m q) := fun i j hij => by
  have h1 : lexNum q m (ofLex (numRec m i (lt_of_lt_of_le i.2 hn) : Rec m q)) <
      lexNum q m (ofLex (numRec m j (lt_of_lt_of_le j.2 hn) : Rec m q)) := by
    simp only [numRec, ofLex_toLex, Equiv.apply_symm_apply]
    exact hij
  exact (lexNum_lt_iff _ _).mp h1

theorem idx_eq_zero_iff {m : ℕ} (u : Rec m q) : idx u = 0 ↔ ofLex u = 0 := by
  constructor
  · intro h
    have : digitNum (ofLex u) = digitNum (0 : Word (Fin m) q) := by rw [PathSum.Coefs.digitNum_zero]; exact h
    exact PathSum.Coefs.digitNum_injective this
  · intro h; rw [idx, h, PathSum.Coefs.digitNum_zero]

/-- The places of the label. -/
def lblPlaces : Fin gw ↪ Fin (gw + (c + (a + a))) := Fin.castAddEmb (c + (a + a))

/-- The places of the counter. -/
def ctrPlaces : Fin c ↪ Fin (gw + (c + (a + a))) := (Fin.castAddEmb (a + a)).trans (Fin.natAddEmb gw)

/-- The places of the site. -/
def stePlaces : Fin (a + a) ↪ Fin (gw + (c + (a + a))) := (Fin.natAddEmb c).trans (Fin.natAddEmb gw)

end Fields

/-! ### The path sum -/

section Def
variable {N q : ℕ} [NeZero N] [NeZero q] {gw c a : ℕ}

/-- The operation of a record: the position `j` in the list, the counter `t` and the digits `s` of a site. -/
def gateOp (Bl : List (Gate (Site N) q)) (anchor : Gate (Site N) q → Site N) (Y R : Gate (Site N) q → Op (Site N) q)
    (o : Site N) (j t : ℕ) (s : Rec (a + a) q) : Op (Site N) q :=
  if h : j < Bl.length then
    (if anchor (Bl.get ⟨j, h⟩) = siteOf o s then (if t = 0 then Y (Bl.get ⟨j, h⟩) else R (Bl.get ⟨j, h⟩)) else 0)
  else 0

/-- The indicator of a proposition. -/
def ind (p : Prop) [Decidable p] : ℂ := if p then 1 else 0

/-- **The path sum of the series.** -/
def paths (Bl : List (Gate (Site N) q)) (anchor : Gate (Site N) q → Site N) (Y R : Gate (Site N) q → Op (Site N) q)
    (o : Site N) : PathSum (Rec (gw + (c + (a + a))) q) (Site N) q where
  ini ρ := ind (idx (ctrOf ρ) = 0)
  nxt ρ σ := ind (ofLex (lblOf σ) = ofLex (lblOf ρ)) * ind (ofLex (steOf σ) = ofLex (steOf ρ)) *
    ind (digitNum (ofLex (ctrOf σ)) = digitNum (ofLex (ctrOf ρ)) + 1)
  fin _ := 1
  op ρ := gateOp Bl anchor Y R o (idx (lblOf ρ)) (idx (ctrOf ρ)) (steOf ρ)

theorem ind_ne_zero {p : Prop} [Decidable p] (h : ind p ≠ 0) : p := by
  by_contra h'; exact h (if_neg h')

theorem norm_ind_le (p : Prop) [Decidable p] : ‖ind p‖ ≤ 1 := by unfold ind; split_ifs <;> simp

variable {Bl : List (Gate (Site N) q)} {anchor : Gate (Site N) q → Site N} {Y R : Gate (Site N) q → Op (Site N) q}
  {o : Site N}

/-- Along a path, the label and the site are constant and the counter increases by one. -/
theorem tail_ne_zero : ∀ (l : List (Rec (gw + (c + (a + a))) q)) (r : Rec (gw + (c + (a + a))) q),
    (paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).tail r l ≠ 0 →
      ∀ i (hi : i < l.length), lblOf l[i] = lblOf r ∧ steOf l[i] = steOf r ∧ idx (ctrOf l[i]) = idx (ctrOf r) + (i + 1)
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | s :: l, r, h, i, hi => by
    rw [PathSum.tail_cons] at h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    have e1 : lblOf s = lblOf r := congrArg toLex (ind_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h1)))
    have e2 : steOf s = steOf r := congrArg toLex (ind_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h1)))
    have e3 : idx (ctrOf s) = idx (ctrOf r) + 1 := ind_ne_zero (right_ne_zero_of_mul h1)
    rcases i with _ | i
    · exact ⟨e1, e2, by simpa using e3⟩
    · obtain ⟨f1, f2, f3⟩ := tail_ne_zero l s h2 i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      exact ⟨f1.trans e1, f2.trans e2, by rw [f3, e3]; ring⟩

/-! ### The paths of one label -/

/-- The counter with the number `i`. -/
def ctrRec (c i : ℕ) : Rec c q := if h : i < q ^ c then numRec c i h else toLex 0

theorem idx_ctrRec {i : ℕ} (h : i < q ^ c) : idx (ctrRec c i : Rec c q) = i := by
  rw [ctrRec, dif_pos h, idx_numRec]

/-- The records of a path. -/
def pathRec (u : Rec gw q) (s : Rec (a + a) q) (i : ℕ) : Rec (gw + (c + (a + a))) q := mkRec u (ctrRec c i) s

/-- The path with `n + 1` records. -/
def pathOf (u : Rec gw q) (s : Rec (a + a) q) (n : ℕ) : List (Rec (gw + (c + (a + a))) q) :=
  pathRec u s 0 :: (List.range' 1 n).map (pathRec u s)

theorem tail_only {X : PathSum (Rec (gw + (c + (a + a))) q) (Site N) q} {ι : Type*} [DecidableEq ι]
    (gid : Rec (gw + (c + (a + a))) q → ι) (γ : ι) :
    ∀ (l : List (Rec (gw + (c + (a + a))) q)) r, (X.only gid γ).tail r l = X.tail r l
  | [], _ => rfl
  | s :: l, r => by rw [PathSum.tail_cons, PathSum.tail_cons, tail_only gid γ l s]; rfl

/-- **The paths of one label.** -/
theorem eq_pathOf {u : Rec gw q} {l : List (Rec (gw + (c + (a + a))) q)}
    (hl : ((paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).only lblOf u).coef l ≠ 0) :
    l = [] ∨ ∃ n < q ^ c, ∃ s, l = pathOf u s n := by
  rcases l with _ | ⟨r, l⟩
  · exact Or.inl rfl
  · right
    have h1 := left_ne_zero_of_mul hl
    have h2 := right_ne_zero_of_mul hl
    rw [tail_only] at h2
    have hu : lblOf r = u := by
      by_contra h; exact h1 (if_neg h)
    have h0 : idx (ctrOf r) = 0 := by
      have : (if lblOf r = u then ind (idx (ctrOf r) = 0) else 0) ≠ 0 := h1
      rw [if_pos hu] at this
      exact ind_ne_zero this
    have hf := tail_ne_zero l r h2
    have hn : l.length < q ^ c := by
      rcases Nat.eq_zero_or_pos l.length with h | h
      · rw [h]; exact Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne q))
      · have := (hf (l.length - 1) (by omega)).2.2
        have h3 := idx_lt (ctrOf l[l.length - 1])
        omega
    refine ⟨l.length, hn, steOf r, ?_⟩
    refine List.ext_getElem (by simp [pathOf]) fun i hi hi' => ?_
    rcases i with _ | i
    · refine rec_ext ?_ ?_ ?_
      · simp [pathOf, pathRec, hu]
      · simp only [pathOf, pathRec, List.getElem_cons_zero, ctrOf_mkRec]
        exact idx_injective (by rw [h0, idx_ctrRec (Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne q)))])
      · simp [pathOf, pathRec]
    · have hi2 : i < l.length := by simpa using hi
      obtain ⟨f1, f2, f3⟩ := hf i hi2
      simp only [pathOf, List.getElem_cons_succ, List.getElem_map, List.getElem_range']
      refine rec_ext ?_ ?_ ?_
      · rw [f1, hu]; simp [pathRec]
      · simp only [pathRec, ctrOf_mkRec]
        exact idx_injective (by rw [f3, h0, idx_ctrRec (by omega)]; ring)
      · rw [f2]; simp [pathRec]

theorem tail_pathOf (u : Rec gw q) (s : Rec (a + a) q) : ∀ k m, m + k < q ^ c →
    (paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).tail (pathRec u s m) ((List.range' (m + 1) k).map (pathRec u s)) = 1
  | 0, m, _ => rfl
  | k + 1, m, h => by
    rw [List.range'_succ, List.map_cons, PathSum.tail_cons, tail_pathOf u s k (m + 1) (by omega)]
    show ind _ * ind _ * ind _ * 1 = 1
    have e3 : digitNum (ofLex (ctrOf (pathRec (c := c) u s (m + 1)))) = digitNum (ofLex (ctrOf (pathRec (c := c) u s m))) + 1 := by
      show idx (ctrOf (pathRec (c := c) u s (m + 1))) = idx (ctrOf (pathRec (c := c) u s m)) + 1
      simp only [pathRec, ctrOf_mkRec, idx_ctrRec (show m + 1 < q ^ c by omega), idx_ctrRec (show m < q ^ c by omega)]
    simp only [pathRec, lblOf_mkRec, steOf_mkRec, ind, if_true, mul_one] at e3 ⊢
    rw [if_pos e3]
    norm_num

theorem coef_pathOf (u : Rec gw q) (s : Rec (a + a) q) {n : ℕ} (hn : n < q ^ c) :
    ((paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).only lblOf u).coef (pathOf u s n) = 1 := by
  rw [pathOf, PathSum.coef_cons, tail_only]
  have h := tail_pathOf (c := c) (Bl := Bl) (anchor := anchor) (Y := Y) (R := R) (o := o) u s n 0 (by omega)
  rw [h, mul_one]
  show (if lblOf (pathRec u s 0) = u then ind (idx (ctrOf (pathRec u s 0)) = 0) else 0) = 1
  simp only [pathRec, lblOf_mkRec, ctrOf_mkRec, idx_ctrRec (show 0 < q ^ c by omega), ind, if_true]

theorem pathRec_strictMono (u : Rec gw q) (s : Rec (a + a) q) {i j : ℕ} (hij : i < j) (hj : j < q ^ c) :
    pathRec (c := c) u s i < pathRec u s j := by
  refine PathSum.join_strictMono u (PathSum.join_lt_join_of_lt ?_ s s)
  have h1 : lexNum q c (ofLex (ctrRec c i : Rec c q)) < lexNum q c (ofLex (ctrRec c j : Rec c q)) := by
    rw [Fin.lt_def, ← PathSum.Coefs.digitNum_eq_lexNum, ← PathSum.Coefs.digitNum_eq_lexNum]
    show idx (ctrRec c i : Rec c q) < idx (ctrRec c j : Rec c q)
    rw [idx_ctrRec (by omega), idx_ctrRec hj]
    exact hij
  exact (lexNum_lt_iff _ _).mp h1

theorem pathOf_pairwise (u : Rec gw q) (s : Rec (a + a) q) {n : ℕ} (hn : n < q ^ c) :
    (pathOf (c := c) u s n).Pairwise (· ≤ ·) := by
  have h : (pathOf (c := c) u s n) = (List.range (n + 1)).map (pathRec u s) := by
    rw [pathOf, List.range_eq_range', List.range'_succ, List.map_cons]
  rw [h, List.pairwise_map]
  refine (List.pairwise_lt_range).imp_of_mem fun {i j} hi hj hij => (pathRec_strictMono u s hij ?_).le
  have := List.mem_range.mp hj
  omega

theorem word_pathOf (u : Rec gw q) (s : Rec (a + a) q) {n : ℕ} (hn : n < q ^ c) :
    (paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).word (pathOf u s n) =
      gateOp Bl anchor Y R o (idx u) 0 s * gateOp Bl anchor Y R o (idx u) 1 s ^ n := by
  rw [PathSum.word, (pathOf_pairwise u s hn).insertionSort_eq, pathOf, List.map_cons, List.prod_cons]
  congr 1
  · show gateOp Bl anchor Y R o (idx (lblOf (pathRec u s 0))) (idx (ctrOf (pathRec u s 0))) (steOf (pathRec u s 0)) = _
    simp only [pathRec, lblOf_mkRec, ctrOf_mkRec, steOf_mkRec, idx_ctrRec (show 0 < q ^ c by omega)]
  · rw [List.map_map]
    have e : ∀ i ∈ List.range' 1 n, ((paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).op ∘ pathRec u s) i =
        gateOp Bl anchor Y R o (idx u) 1 s := fun i hi => by
      obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hi
      show gateOp Bl anchor Y R o (idx (lblOf (pathRec u s i))) (idx (ctrOf (pathRec u s i))) (steOf (pathRec u s i)) = _
      have hi0 : i ≠ 0 := by omega
      simp only [pathRec, lblOf_mkRec, ctrOf_mkRec, steOf_mkRec, idx_ctrRec (show i < q ^ c by omega), gateOp, hi0,
        one_ne_zero, if_false]
    rw [List.map_congr_left e, List.map_const', List.prod_replicate, List.length_range']

theorem pathOf_injective {u : Rec gw q} {s s' : Rec (a + a) q} {n n' : ℕ}
    (h : pathOf (c := c) u s n = pathOf u s' n') : n = n' ∧ s = s' := by
  have h1 : (pathOf (c := c) u s n).length = (pathOf (c := c) u s' n').length := by rw [h]
  simp only [pathOf, List.length_cons, List.length_map, List.length_range'] at h1
  have h2 := List.head_eq_of_cons_eq h
  have h3 := congrArg steOf h2
  simp only [pathRec, steOf_mkRec] at h3
  exact ⟨by omega, h3⟩

/-- **The path sum of one label**, before the evaluation of the operations. -/
theorem total_only (u : Rec gw q) (ζ : ℝ) :
    ((paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).only lblOf u).total ζ =
      1 + ∑ n ∈ range (q ^ c), ∑ s : Rec (a + a) q,
        ((ζ : ℂ) ^ (n + 1)) • (gateOp Bl anchor Y R o (idx u) 0 s * gateOp Bl anchor Y R o (idx u) 1 s ^ n) := by
  classical
  set P := (paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).only lblOf u with hP
  set S : Finset (List (Rec (gw + (c + (a + a))) q)) :=
    insert [] ((range (q ^ c) ×ˢ (univ : Finset (Rec (a + a) q))).image fun p => pathOf (c := c) u p.2 p.1) with hS
  have hz : ∀ l ∉ S, P.term P.word ζ l = 0 := fun l hl => by
    have hc : P.coef l = 0 := by
      by_contra hc
      rcases eq_pathOf hc with rfl | ⟨n, hn, s, rfl⟩
      · exact hl (mem_insert_self _ _)
      · exact hl (mem_insert_of_mem (mem_image.mpr ⟨(n, s), mem_product.mpr ⟨mem_range.mpr hn, mem_univ _⟩, rfl⟩))
    simp [PathSum.term, hc]
  have hnot : [] ∉ (range (q ^ c) ×ˢ (univ : Finset (Rec (a + a) q))).image fun p => pathOf (c := c) u p.2 p.1 := by
    intro h
    obtain ⟨p, -, hp⟩ := mem_image.mp h
    simp [pathOf] at hp
  have hinj : Set.InjOn (fun p : ℕ × Rec (a + a) q => pathOf (c := c) u p.2 p.1)
      ↑(range (q ^ c) ×ˢ (univ : Finset (Rec (a + a) q))) := fun p _ p' _ h => by
    obtain ⟨h1, h2⟩ := pathOf_injective h
    exact Prod.ext h1 h2
  rw [PathSum.total, tsum_eq_sum hz, hS, sum_insert hnot, sum_image hinj, sum_product, PathSum.term_nil]
  congr 1
  refine sum_congr rfl fun n hn => sum_congr rfl fun s _ => ?_
  have hn' := mem_range.mp hn
  show P.term P.word ζ (pathOf u s n) = _
  rw [PathSum.term, hP, coef_pathOf u s hn', mul_one]
  have e1 : (pathOf (c := c) u s n).length = n + 1 := by simp [pathOf]
  rw [e1]
  congr 1
  exact word_pathOf u s hn'

/-- **The path sum of one label with a gate.** The operations vanish unless the digits of the site are those of the
anchor of the gate. -/
theorem total_only_gate (u : Rec gw q) (ζ : ℝ) (h : idx u < Bl.length) (s₀ : Rec (a + a) q)
    (hs₀ : siteOf o s₀ = anchor (Bl.get ⟨idx u, h⟩)) (hinj : ∀ s s' : Rec (a + a) q, siteOf o s = siteOf o s' → s = s') :
    ((paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).only lblOf u).total ζ =
      1 + ∑ n ∈ range (q ^ c), ((ζ : ℂ) ^ (n + 1)) • (Y (Bl.get ⟨idx u, h⟩) * R (Bl.get ⟨idx u, h⟩) ^ n) := by
  rw [total_only]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [sum_eq_single s₀]
  · simp only [gateOp, dif_pos h, hs₀, if_true, one_ne_zero, if_false]
  · intro s _ hs
    have h1 : anchor (Bl.get ⟨idx u, h⟩) ≠ siteOf o s := fun h' => hs (hinj _ _ (h'.symm.trans hs₀.symm))
    simp only [gateOp, dif_pos h, if_neg h1, zero_mul, smul_zero]
  · intro h'; exact absurd (mem_univ s₀) h'

/-- The path sum of a label without a gate is one. -/
theorem total_only_none (u : Rec gw q) (ζ : ℝ) (h : Bl.length ≤ idx u) :
    ((paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).only lblOf u).total ζ = 1 := by
  rw [total_only]
  have e : ∀ (t : ℕ) (s : Rec (a + a) q), gateOp Bl anchor Y R o (idx u) t s = 0 := fun t s => by
    simp only [gateOp, dif_neg (show ¬ idx u < Bl.length by omega)]
  simp [e]

theorem bounded_paths (hY : ∀ g ∈ Bl, ‖Y g‖ ≤ 1) (hR : ∀ g ∈ Bl, ‖R g‖ ≤ 1) :
    (paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).Bounded where
  ini _ := norm_ind_le _
  nxt _ _ := by
    simp only [paths, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (norm_ind_le _) (norm_nonneg _) (norm_ind_le _)) (norm_nonneg _) (norm_ind_le _)
  fin _ := by simp [paths]
  op ρ := by
    show ‖gateOp Bl anchor Y R o _ _ _‖ ≤ 1
    unfold gateOp
    split_ifs
    · exact hY _ (List.get_mem _ _)
    · exact hR _ (List.get_mem _ _)
    · simp
    · simp

end Def

/-! ### Circuits -/

section Circuits
variable {N q : ℕ} [NeZero N] [NeZero q] {L k : ℕ} [hL : LogScale q L] [hq : Fact (2 ≤ q)] {gw c a : ℕ}

/-- Two copies of a field, the second one first. -/
def swapPlaces {m b : ℕ} (e : Fin m ↪ Fin b) : Fin m ⊕ Fin m ↪ Fin b ⊕ Fin b :=
  (Function.Embedding.sumMap e e).trans (Equiv.sumComm _ _).toEmbedding

theorem lastDigits_eq_steOf (h : a + a ≤ gw + (c + (a + a))) (ρ : Rec (gw + (c + (a + a))) q) :
    lastDigits (a + a) h ρ = steOf ρ := by
  refine congrArg toLex (funext fun i => ?_)
  exact congrArg (ofLex ρ) (Fin.ext (by simp; omega))

include hL hq in
theorem fast_ctrZero (hm : c ≤ L ^ k) : Fast L 1 (k + 7) (Code.word q (Fin (gw + (c + (a + a))))) Code.bool
    fun w => decide (idx (ctrOf (toLex w : Rec (gw + (c + (a + a))) q)) = 0) :=
  (fast_const (ctrPlaces (gw := gw) (a := a)) 0 hm).congr fun w => decide_eq_decide.mpr (idx_eq_zero_iff _)

include hL hq in
theorem fast_lblIs (hm : gw ≤ L ^ k) {j : ℕ} (hj : j < q ^ gw) :
    Fast L 1 (k + 7) (Code.word q (Fin (gw + (c + (a + a))))) Code.bool
      fun w => decide (idx (lblOf (toLex w : Rec (gw + (c + (a + a))) q)) = j) := by
  refine (fast_const (lblPlaces (c := c) (a := a)) (ofLex (numRec gw j hj : Rec gw q)) hm).congr fun w =>
    decide_eq_decide.mpr ?_
  constructor
  · intro h
    have : lblOf (toLex w : Rec (gw + (c + (a + a))) q) = numRec gw j hj := idx_injective (by rw [h, idx_numRec])
    exact congrArg ofLex this
  · intro h
    have : lblOf (toLex w : Rec (gw + (c + (a + a))) q) = numRec gw j hj := congrArg toLex h
    rw [this, idx_numRec]

include hL hq in
/-- The coefficients of the series. -/
theorem coefs_paths (Bl : List (Gate (Site N) q)) (anchor : Gate (Site N) q → Site N)
    (Y R : Gate (Site N) q → Op (Site N) q) (o : Site N) (hb : gw + (c + (a + a)) ≤ L ^ k) :
    (paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).Coefs L (2 * (k + 13) + 6) := by
  have hk1 := LogScale.one_le_pow q (L := L) k
  have hB : Fintype.card (Fin (gw + (c + (a + a)))) ≤ L ^ k := by rw [Fintype.card_fin]; exact hb
  have hB2 : Fintype.card (Fin (gw + (c + (a + a))) ⊕ Fin (gw + (c + (a + a)))) ≤ L ^ (k + 13) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have := LogScale.mul_pow_le q (L := L) (c := 2) (by norm_num) k
    have := LogScale.pow_le_pow q (L := L) (show k + 1 ≤ k + 13 by omega)
    omega
  have one : ∀ (B : Type) [Fintype B] [DecidableEq B] (k' : ℕ),
      PowBlock L (k' + 1) (diagonal fun _ : Word B q => (1 : ℂ)) := fun B _ _ k' =>
    (PowBlock.diag_const (q := q) (B := B) (L := L) (z := 1) (by simp)).mono (by omega)
  have zero : ∀ (B : Type) [Fintype B] [DecidableEq B] (k' : ℕ),
      PowBlock L (k' + 1) (diagonal fun _ : Word B q => (0 : ℂ)) := fun B _ _ k' =>
    (PowBlock.diag_const (q := q) (B := B) (L := L) (z := 0) (by simp)).mono (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (fast_ctrZero (q := q) (gw := gw) (a := a) (L := L) (k := k + 6)
      (le_trans (show c ≤ gw + (c + (a + a)) by omega) (hb.trans
      (LogScale.pow_le_pow q (by omega))))).mono_exp (show k + 6 + 7 ≤ k + 13 by omega)
    have h2 := PowBlock.diag_ite (one _ (k + 12)) (zero _ (k + 12)) h1
      (hB.trans (LogScale.pow_le_pow q (by omega)))
    exact h2.mono (by omega)
  · -- three conditions
    have hl := fast_eq (B := Fin (gw + (c + (a + a))) ⊕ Fin (gw + (c + (a + a)))) (q := q) (L := L) (k := k + 8)
      (swapPlaces (lblPlaces (c := c) (a := a))) (le_trans (by omega) (hb.trans (LogScale.pow_le_pow q (by omega))))
    have hs := fast_eq (B := Fin (gw + (c + (a + a))) ⊕ Fin (gw + (c + (a + a)))) (q := q) (L := L) (k := k + 8)
      (swapPlaces (stePlaces (gw := gw) (c := c))) (le_trans (by omega) (hb.trans (LogScale.pow_le_pow q (by omega))))
    have hc := fast_succ (B := Fin (gw + (c + (a + a))) ⊕ Fin (gw + (c + (a + a)))) (q := q) (L := L) (k := k)
      (Function.Embedding.sumMap (ctrPlaces (gw := gw) (a := a)) (ctrPlaces (gw := gw) (a := a)))
      (le_trans (by omega) hb)
    have d1 := PowBlock.diag_ite (one _ (k + 12)) (zero _ (k + 12)) hl hB2
    have d2 := PowBlock.diag_ite (one _ (k + 12)) (zero _ (k + 12)) hs hB2
    have d3 := PowBlock.diag_ite (one _ (k + 12)) (zero _ (k + 12)) hc hB2
    have d4 := (d1.diag_mul d2).diag_mul (d3.mono (Nat.le_succ _))
    exact d4.mono (by omega)
  · have h1 := (one (Fin (gw + (c + (a + a)))) 0).mono (show 1 ≤ 2 * (k + 13) + 6 by omega)
    exact h1

/-! #### Cascades of cases -/

/-- The exponents of the cascades. -/
def cascExp (K₀ : ℕ) : ℕ → ℕ
  | 0 => 2 * K₀ + 8
  | m + 1 => 2 * cascExp K₀ m + 4

theorem le_cascExp (K₀ : ℕ) : ∀ m, 2 * K₀ + 8 ≤ cascExp K₀ m
  | 0 => le_rfl
  | m + 1 => by have := le_cascExp K₀ m; simp only [cascExp]; omega

theorem cascExp_mono (K₀ : ℕ) : Monotone (cascExp K₀) := by
  refine monotone_nat_of_le_succ fun m => ?_
  have := le_cascExp K₀ m
  simp only [cascExp]; omega

/-- **A cascade of cases.** The first case `j` of the list with `p j` selects the family `A j`. -/
def cascade {B V : Type*} [Fintype V] [DecidableEq V] (p : ℕ → Word B q → Prop) [∀ j, DecidablePred (p j)]
    (A : ℕ → Word B q → Op V q) : List ℕ → Word B q → Op V q
  | [], _ => 0
  | j :: J, w => if p j w then A j w else cascade p A J w

theorem cascade_eq {B V : Type*} [Fintype V] [DecidableEq V] (f : Word B q → ℕ) (A : ℕ → Word B q → Op V q) :
    ∀ (J : List ℕ) (w : Word B q), cascade (fun j w => f w = j) A J w = if f w ∈ J then A (f w) w else 0
  | [], w => by simp [cascade]
  | j :: J, w => by
    rw [cascade, cascade_eq f A J w]
    by_cases h : f w = j
    · rw [if_pos h, if_pos (List.mem_cons.mpr (Or.inl h)), h]
    · rw [if_neg h]
      exact if_congr (by simp [h]) rfl rfl

include hL hq in
theorem PowBlock.cascade {B V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]
    {p : ℕ → Word B q → Prop} [∀ j, DecidablePred (p j)] {A : ℕ → Word B q → Op V q} {K₀ : ℕ}
    (hB : Fintype.card V + Fintype.card B ≤ L ^ K₀) : ∀ (J : List ℕ),
    (∀ j ∈ J, Fast L 1 K₀ (Code.word q B) Code.bool fun w => decide (p j w)) →
    (∀ j ∈ J, PowBlock L (2 * K₀ + 4) (choice (A j))) →
      PowBlock L (cascExp K₀ J.length) (choice (cascade p A J))
  | [], _, _ => by
    have h4 := (PowBlock.scalar (V := V ⊕ B) (L := L) hq.out (z := 0) (by simp)).mono
      (show 1 ≤ cascExp K₀ 0 by simp [cascExp])
    convert h4 using 1
    ext i j
    simp only [choice, Series.cascade, Matrix.zero_apply, of_apply, smul_apply, zero_smul]
    split_ifs <;> rfl
  | j :: J, hp, hA => by
    have ih := PowBlock.cascade hB J (fun j' hj' => hp j' (List.mem_cons_of_mem j hj'))
      fun j' hj' => hA j' (List.mem_cons_of_mem j hj')
    have hk := le_cascExp K₀ J.length
    have h1 := (hA j List.mem_cons_self).mono (show 2 * K₀ + 4 ≤ cascExp K₀ J.length by omega)
    have h2 := (hp j List.mem_cons_self).mono_exp (show K₀ ≤ cascExp K₀ J.length by omega)
    have h3 := PowBlock.ite h1 ih h2 (hB.trans (LogScale.pow_le_pow q (by omega)))
    exact h3

/-! #### Processors -/

open Classical in
/-- The positions of the gates with the anchor `x`. -/
def atAnchor (Bl : List (Gate (Site N) q)) (anchor : Gate (Site N) q → Site N) (x : Site N) : List ℕ :=
  (List.range Bl.length).filter fun j => decide (∃ h : j < Bl.length, anchor (Bl.get ⟨j, h⟩) = x)

theorem mem_atAnchor {Bl : List (Gate (Site N) q)} {anchor : Gate (Site N) q → Site N} {x : Site N} {j : ℕ} :
    j ∈ atAnchor Bl anchor x ↔ ∃ h : j < Bl.length, anchor (Bl.get ⟨j, h⟩) = x := by
  classical
  simp only [atAnchor, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- The operations of a gate on a region. -/
def onRegion (Bl : List (Gate (Site N) q)) (y : ∀ g : Gate (Site N) q, Op g.supp q) (Z : Finset (Site N)) (j : ℕ) :
    Op Z q :=
  if h : j < Bl.length then
    (if hs : (Bl.get ⟨j, h⟩).supp ⊆ Z then extendOp (Subtype.impEmbedding _ _ hs) (y (Bl.get ⟨j, h⟩)) else 0)
  else 0

omit hq in
include hL in
theorem powBlock_onRegion {Bl : List (Gate (Site N) q)} {y : ∀ g : Gate (Site N) q, Op g.supp q} {T S : ℕ}
    (hblk : ∀ g ∈ Bl, HasBlock T S 1 (y g)) (hT : T ≤ L ^ k) (hS : S ≤ L ^ k) (hq2 : 2 ≤ q) (hk : 1 ≤ k)
    (Z : Finset (Site N)) (j : ℕ) : PowBlock L k (onRegion Bl y Z j) := by
  have hzero : PowBlock L k (0 : Op Z q) := by
    have h4 := (PowBlock.scalar (V := Z) (L := L) hq2 (z := 0) (by simp)).mono hk
    simpa using h4
  unfold onRegion
  split_ifs with h hs
  · exact ((hblk _ (List.get_mem _ _)).mono hT hS).extend _
  · exact hzero
  · exact hzero

theorem embed_onRegion {Bl : List (Gate (Site N) q)} {y : ∀ g : Gate (Site N) q, Op g.supp q} {Z : Finset (Site N)}
    {j : ℕ} (h : j < Bl.length) (hs : (Bl.get ⟨j, h⟩).supp ⊆ Z) :
    embed Z (onRegion Bl y Z j) = embed (Bl.get ⟨j, h⟩).supp (y (Bl.get ⟨j, h⟩)) := by
  rw [onRegion, dif_pos h, dif_pos hs, KernelPhase.embed_extendOp]

variable {Bl : List (Gate (Site N) q)} {anchor : Gate (Site N) q → Site N} {Y R : Gate (Site N) q → Op (Site N) q}
  {y r : ∀ g : Gate (Site N) q, Op g.supp q} {o : Site N} {Q : Finset (Site N)} {T S kl : ℕ}

include hL hq in
/-- **The processors of the series.** -/
theorem proc_paths (hb : gw + (c + (a + a)) ≤ L ^ k) (hlen : Bl.length ≤ q ^ gw)
    (hy : ∀ g ∈ Bl, HasBlock T S 1 (y g)) (hr : ∀ g ∈ Bl, HasBlock T S 1 (r g)) (hT : T ≤ L ^ k) (hS : S ≤ L ^ k)
    (hY : ∀ g ∈ Bl, Y g = embed g.supp (y g)) (hR : ∀ g ∈ Bl, R g = embed g.supp (r g))
    (hsupp : ∀ g ∈ Bl, g.supp ⊆ nbhd {anchor g} (L ^ k) ∩ Q) (hJ : ∀ x, (atAnchor Bl anchor x).length ≤ kl)
    (hle : a + a ≤ gw + (c + (a + a))) (x : Site N) :
    Proc L (cascExp (2 * k + 16) kl) (nbhd {x} (L ^ k) ∩ Q) (paths (gw := gw) (c := c) (a := a) Bl anchor Y R o).op
      fun ρ => siteOf o (lastDigits (a + a) hle ρ) = x := by
  classical
  set Z₀ := nbhd {x} (L ^ k) ∩ Q with hZ₀
  have hk1 := LogScale.one_le_pow q (L := L) k
  have hcard : Fintype.card Z₀ + Fintype.card (Fin (gw + (c + (a + a)))) ≤ L ^ (2 * k + 16) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (card_ball_le (q := q) x Q hb).trans (LogScale.pow_le_pow q (by omega))
  have hb9 : gw + (c + (a + a)) ≤ L ^ (2 * k + 9) := hb.trans (LogScale.pow_le_pow q (by omega))
  set A : ℕ → Word (Fin (gw + (c + (a + a)))) q → Op Z₀ q := fun j w =>
    if idx (ctrOf (toLex w : Rec (gw + (c + (a + a))) q)) = 0 then onRegion Bl y Z₀ j else onRegion Bl r Z₀ j with hA
  have hleaf : ∀ j, PowBlock L (2 * (2 * k + 16) + 4) (choice (A j)) := fun j => by
    have h1 : PowBlock L (2 * k + 16) (choice fun _ : Word (Fin (gw + (c + (a + a)))) q => onRegion Bl y Z₀ j) :=
      hasFamily_zero_iff.mp (HasFamily.const (powBlock_onRegion hy (hT.trans (LogScale.pow_le_pow q (by omega)))
        (hS.trans (LogScale.pow_le_pow q (by omega))) hq.out (by omega) Z₀ j))
    have h2 : PowBlock L (2 * k + 16) (choice fun _ : Word (Fin (gw + (c + (a + a)))) q => onRegion Bl r Z₀ j) :=
      hasFamily_zero_iff.mp (HasFamily.const (powBlock_onRegion hr (hT.trans (LogScale.pow_le_pow q (by omega)))
        (hS.trans (LogScale.pow_le_pow q (by omega))) hq.out (by omega) Z₀ j))
    have h3 := fast_ctrZero (q := q) (gw := gw) (a := a) (L := L) (k := 2 * k + 9)
      (le_trans (show c ≤ gw + (c + (a + a)) by omega) hb9)
    exact PowBlock.ite h1 h2 h3 hcard
  have hcasc := PowBlock.cascade (p := fun j w => idx (lblOf (toLex w : Rec (gw + (c + (a + a))) q)) = j) (A := A)
    hcard (atAnchor Bl anchor x) (fun j hj => by
      obtain ⟨h, -⟩ := mem_atAnchor.mp hj
      exact fast_lblIs (k := 2 * k + 9) (le_trans (by omega) hb9) (lt_of_lt_of_le h hlen))
    fun j _ => hleaf j
  refine ⟨cascade (fun j w => idx (lblOf (toLex w : Rec (gw + (c + (a + a))) q)) = j) A (atAnchor Bl anchor x),
    hcasc.mono (cascExp_mono _ (hJ x)), fun ρ hρ' => ?_⟩
  have hρ : siteOf o (steOf ρ) = x := by
    have h0 : siteOf o (lastDigits (a + a) hle ρ) = x := hρ'
    rwa [lastDigits_eq_steOf] at h0
  rw [cascade_eq (fun w => idx (lblOf (toLex w : Rec (gw + (c + (a + a))) q))) A]
  simp only [toLex_ofLex]
  show gateOp Bl anchor Y R o (idx (lblOf ρ)) (idx (ctrOf ρ)) (steOf ρ) = _
  by_cases hm : idx (lblOf ρ) ∈ atAnchor Bl anchor x
  · obtain ⟨h, hx⟩ := mem_atAnchor.mp hm
    have hmem : Bl.get ⟨idx (lblOf ρ), h⟩ ∈ Bl := List.get_mem Bl ⟨idx (lblOf ρ), h⟩
    have hs : (Bl.get ⟨idx (lblOf ρ), h⟩).supp ⊆ Z₀ := by
      have := hsupp _ hmem
      rwa [hx] at this
    rw [if_pos hm, hA]
    simp only [gateOp, dif_pos h, hx, hρ, if_true, toLex_ofLex]
    split_ifs
    · rw [embed_onRegion h hs, hY _ hmem]
    · rw [embed_onRegion h hs, hR _ hmem]
  · rw [if_neg hm, map_zero]
    by_cases h : idx (lblOf ρ) < Bl.length
    · have h2 : anchor (Bl.get ⟨idx (lblOf ρ), h⟩) ≠ siteOf o (steOf ρ) := fun h2 =>
        hm (mem_atAnchor.mpr ⟨h, h2.trans hρ⟩)
      simp only [gateOp, dif_pos h, if_neg h2]
    · simp only [gateOp, dif_neg h]

include hL hq in
/-- **The format of the series.** -/
theorem isBox_paths (hb : gw + (c + (a + a)) ≤ L ^ k) (hlen : Bl.length ≤ q ^ gw)
    (hy : ∀ g ∈ Bl, HasBlock T S 1 (y g)) (hr : ∀ g ∈ Bl, HasBlock T S 1 (r g)) (hT : T ≤ L ^ k) (hS : S ≤ L ^ k)
    (hY : ∀ g ∈ Bl, Y g = embed g.supp (y g)) (hR : ∀ g ∈ Bl, R g = embed g.supp (r g))
    (hsupp : ∀ g ∈ Bl, g.supp ⊆ nbhd {anchor g} (L ^ k) ∩ Q) (hJ : ∀ x, (atAnchor Bl anchor x).length ≤ kl) :
    IsBox L (cascExp (2 * k + 16) kl) o a Q (paths (gw := gw) (c := c) (a := a) Bl anchor Y R o) where
  le := by omega
  coefs := (coefs_paths Bl anchor Y R o hb).mono (by have := le_cascExp (2 * k + 16) kl; omega)
  proc x := by
    have h1 := proc_paths (o := o) (c := c) hb hlen hy hr hT hS hY hR hsupp hJ (by omega) x
    exact h1.mono_region (inter_subset_inter_right (nbhd_mono subset_rfl
      (LogScale.pow_le_pow q (by have := le_cascExp (2 * k + 16) kl; omega))))

end Circuits

end Series

/-! ### The values of the series -/

namespace Series

section Values
variable {N q : ℕ} [NeZero N] [NeZero q] {gw c a : ℕ}

/-- The tail of a series of blocks. -/
theorem norm_tsum_sub_sum_le {V : Type*} [Fintype V] [DecidableEq V] {y r : Op V q} {ζ : ℝ} (hy : ‖y‖ ≤ ζ)
    (hr : ‖r‖ ≤ ζ) (hζ : ζ < 1) (K : ℕ) :
    ‖(∑' n, y * r ^ n) - ∑ n ∈ range K, y * r ^ n‖ ≤ ζ ^ (K + 1) / (1 - ζ) := by
  have hζ0 : 0 ≤ ζ := (norm_nonneg _).trans hy
  have hb : ∀ n, ‖y * r ^ n‖ ≤ ζ ^ (n + 1) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hy
    · refine (norm_mul_le _ _).trans ?_
      rw [pow_succ']
      exact mul_le_mul hy ((norm_pow_le' r hn).trans (pow_le_pow_left₀ (norm_nonneg _) hr n))
        (norm_nonneg _) hζ0
  have hs : Summable fun n => ζ ^ (n + 1) := (summable_geometric_of_lt_one hζ0 hζ).mul_left ζ |>.congr
    fun n => by ring
  have hs' : Summable fun n => y * r ^ n := Summable.of_norm_bounded hs hb
  rw [← hs'.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have hs2 : Summable fun n => ζ ^ (n + K + 1) := (summable_nat_add_iff K).mpr hs
  refine (tsum_of_norm_bounded hs2.hasSum fun n => hb (n + K)).trans_eq ?_
  have e : ∀ n, ζ ^ (n + K + 1) = ζ ^ (K + 1) * ζ ^ n := fun n => by ring
  simp_rw [e]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hζ0 hζ, div_eq_mul_inv]

/-- The normalized operations: `y / ζ`. -/
def unit {V : Type*} [Fintype V] [DecidableEq V] (ζ : ℝ) (y : Op V q) : Op V q := ((ζ : ℂ)⁻¹) • y

theorem smul_unit_mul_pow {V : Type*} [Fintype V] [DecidableEq V] {ζ : ℝ} (hζ : 0 < ζ) (y r : Op V q) (n : ℕ) :
    ((ζ : ℂ) ^ (n + 1)) • (unit ζ y * unit ζ r ^ n) = y * r ^ n := by
  have hζ' : (ζ : ℂ) ≠ 0 := by exact_mod_cast hζ.ne'
  simp only [unit, smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (ζ : ℂ) ^ (n + 1) * ((ζ : ℂ)⁻¹ ^ n * (ζ : ℂ)⁻¹) = 1 by
    rw [← pow_succ, ← mul_pow, mul_inv_cancel₀ hζ', one_pow], one_smul]

variable {Bl : List (Gate (Site N) q)} {anchor : Gate (Site N) q → Site N} {o : Site N}

/-- The paths of the series of the weak gates, with the normalized operations. -/
def weakPaths (gw c a : ℕ) (Bl : List (Gate (Site N) q)) (anchor : Gate (Site N) q → Site N) (o : Site N) (ζ : ℝ)
    (y r : ∀ g : Gate (Site N) q, Op g.supp q) : PathSum (Rec (gw + (c + (a + a))) q) (Site N) q :=
  paths Bl anchor (fun g => embed g.supp (unit ζ (y g))) (fun g => embed g.supp (unit ζ (r g))) o

theorem norm_unit_le {V : Type*} [Fintype V] [DecidableEq V] {ζ : ℝ} (hζ : 0 < ζ) {A : Op V q} (hA : ‖A‖ ≤ ζ) :
    ‖unit ζ A‖ ≤ 1 := by
  rw [unit, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hζ.le, inv_mul_le_iff₀ hζ]
  linarith

theorem bounded_weakPaths {ζ : ℝ} (hζ : 0 < ζ) {y r : ∀ g : Gate (Site N) q, Op g.supp q}
    (hy : ∀ g ∈ Bl, ‖y g‖ ≤ ζ) (hr : ∀ g ∈ Bl, ‖r g‖ ≤ ζ) : (weakPaths gw c a Bl anchor o ζ y r).Bounded :=
  bounded_paths (fun g hg => (norm_embed_le _).trans (norm_unit_le hζ (hy g hg)))
    (fun g hg => (norm_embed_le _).trans (norm_unit_le hζ (hr g hg)))

/-- The value of a label with a gate. -/
theorem sum_weakPaths_gate {ζ δ' : ℝ} (hζ : 0 < ζ) (hζ2 : ζ ≤ 1 / 2) {y r : ∀ g : Gate (Site N) q, Op g.supp q}
    (hy : ∀ g ∈ Bl, ‖y g‖ ≤ ζ) (hr : ∀ g ∈ Bl, ‖r g‖ ≤ ζ)
    (hval : ∀ g ∈ Bl, ‖(∑' n, y g * r g ^ n) - restrict g.supp (g.op - 1)‖ ≤ δ')
    (hanchor : ∀ g ∈ Bl, ∃ s : Rec (a + a) q, siteOf o s = anchor g)
    (hinj : ∀ s s' : Rec (a + a) q, siteOf o s = siteOf o s' → s = s')
    (hcard : ζ * Fintype.card (Rec (gw + (c + (a + a))) q) < 1) (u : Rec gw q) (h : idx u < Bl.length) :
    ‖((weakPaths gw c a Bl anchor o ζ y r).only lblOf u).sum ζ - ((Bl.get ⟨idx u, h⟩).op - 1)‖ ≤
      δ' + 2 * ζ ^ (q ^ c + 1) := by
  set g := Bl.get ⟨idx u, h⟩ with hg
  have hmem : g ∈ Bl := List.get_mem Bl ⟨idx u, h⟩
  obtain ⟨s₀, hs₀⟩ := hanchor g hmem
  have hB := (bounded_weakPaths (gw := gw) (c := c) (a := a) (anchor := anchor) (o := o) hζ hy hr).only lblOf u
  have e1 := hB.total_eq hζ.le hcard
  have e2 := total_only_gate (gw := gw) (c := c) (a := a) (Bl := Bl) (anchor := anchor)
    (Y := fun g => embed g.supp (unit ζ (y g))) (R := fun g => embed g.supp (unit ζ (r g))) (o := o) u ζ h s₀ hs₀ hinj
  have e3 : ((weakPaths gw c a Bl anchor o ζ y r).only lblOf u).sum ζ =
      embed g.supp (∑ n ∈ range (q ^ c), y g * r g ^ n) := by
    have e4 : ((weakPaths gw c a Bl anchor o ζ y r).only lblOf u).total ζ =
        1 + embed g.supp (∑ n ∈ range (q ^ c), y g * r g ^ n) := by
      rw [weakPaths, e2, map_sum]
      congr 1
      refine sum_congr rfl fun n _ => ?_
      rw [← map_pow, ← map_mul, ← map_smul, smul_unit_mul_pow hζ]
    rw [e1] at e4
    exact add_left_cancel e4
  have e5 : g.op - 1 = embed g.supp (restrict g.supp (g.op - 1)) :=
    (embed_restrict (g.supp_op.sub (SupportedOn.one _))).symm
  rw [e3, e5, ← map_sub]
  refine (norm_embed_le _).trans ?_
  have h1 := norm_tsum_sub_sum_le (hy g hmem) (hr g hmem) (by linarith) (q ^ c)
  have h2 := hval g hmem
  have h3 : ζ ^ (q ^ c + 1) / (1 - ζ) ≤ 2 * ζ ^ (q ^ c + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ ζ ^ (q ^ c + 1) := by positivity
    nlinarith
  have h4 := norm_sub_le_norm_sub_add_norm_sub (∑ n ∈ range (q ^ c), y g * r g ^ n) (∑' n, y g * r g ^ n)
    (restrict g.supp (g.op - 1))
  have h5 := norm_sub_rev (∑ n ∈ range (q ^ c), y g * r g ^ n) (∑' n, y g * r g ^ n)
  linarith

/-- **The series of the weak gates.** The ordered product over the labels approximates the product of the gates. -/
theorem norm_chain_weakPaths_sub_le {ζ δ' : ℝ} (hζ : 0 < ζ) (hζ2 : ζ ≤ 1 / 2) (hδ' : 0 ≤ δ')
    {y r : ∀ g : Gate (Site N) q, Op g.supp q} (hy : ∀ g ∈ Bl, ‖y g‖ ≤ ζ) (hr : ∀ g ∈ Bl, ‖r g‖ ≤ ζ)
    (hval : ∀ g ∈ Bl, ‖(∑' n, y g * r g ^ n) - restrict g.supp (g.op - 1)‖ ≤ δ')
    (hanchor : ∀ g ∈ Bl, ∃ s : Rec (a + a) q, siteOf o s = anchor g)
    (hinj : ∀ s s' : Rec (a + a) q, siteOf o s = siteOf o s' → s = s') (hlen : Bl.length ≤ q ^ gw)
    (hcard : ζ * Fintype.card (Rec (gw + (c + (a + a))) q) < 1) :
    ‖((weakPaths gw c a Bl anchor o ζ y r).chain (lead (Nat.le_add_right gw (c + (a + a))))).total ζ - gprod Bl‖ ≤
      ((1 - ζ * Fintype.card (Rec (gw + (c + (a + a))) q))⁻¹ + (δ' + 2 * ζ ^ (q ^ c + 1))) ^ Bl.length *
        (Bl.length * (δ' + 2 * ζ ^ (q ^ c + 1))) := by
  have hB := bounded_weakPaths (gw := gw) (c := c) (a := a) (anchor := anchor) (o := o) hζ hy hr
  have hlab := numRec_strictMono (q := q) (m := gw) hlen
  have hδ : 0 ≤ δ' + 2 * ζ ^ (q ^ c + 1) := by positivity
  have h := PathSum.norm_chain_total_sub_le hB hζ.le hcard (Nat.le_add_right gw (c + (a + a)))
    (fun ρ σ h => ?_) hlab (fun γ hγ => ?_) (G := fun j => (Bl.get j).op) hδ (fun j => ?_)
  · have e : ((List.finRange Bl.length).map fun j => (Bl.get j).op).prod = gprod Bl := by
      conv_rhs => rw [gprod, ← List.map_get_finRange Bl]
      rw [List.map_map]
      rfl
    rwa [e] at h
  · have h' : ofLex (lblOf σ) ≠ ofLex (lblOf ρ) := fun h'' => h (congrArg toLex h'').symm
    show ind _ * ind _ * ind _ = 0
    rw [ind, if_neg h', zero_mul, zero_mul]
  · have hn : Bl.length ≤ idx γ := by
      by_contra hn
      push Not at hn
      exact hγ ⟨idx γ, hn⟩ (numRec_idx γ)
    have e1 := (hB.only lblOf γ).total_eq hζ.le hcard
    have e0 : ((weakPaths gw c a Bl anchor o ζ y r).only lblOf γ).total ζ = 1 := total_only_none γ ζ hn
    rw [e0] at e1
    have e2 : ((weakPaths gw c a Bl anchor o ζ y r).only lblOf γ).sum ζ = 0 := by
      have := congrArg (· - 1) e1
      simp only [sub_self, add_sub_cancel_left] at this
      exact this.symm
    exact e2
  · have hj : idx (numRec gw j (lt_of_lt_of_le j.2 hlen) : Rec gw q) < Bl.length := by
      rw [idx_numRec]; exact j.2
    have h1 := sum_weakPaths_gate (o := o) (anchor := anchor) (c := c) (a := a) hζ hζ2 hy hr hval hanchor hinj hcard
      (numRec gw j (lt_of_lt_of_le j.2 hlen)) hj
    have e : (⟨idx (numRec gw j (lt_of_lt_of_le j.2 hlen) : Rec gw q), hj⟩ : Fin Bl.length) = j :=
      Fin.ext (idx_numRec _)
    rw [e] at h1
    exact h1

end Values

end Series

end GibbsDepth
