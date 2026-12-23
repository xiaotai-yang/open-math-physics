import GibbsDepth.PhasePrograms

/-!
# Tools for the path sums of the phases

* `PathSum.padTo`: zero digits in front, so that two path sums get records of the same length.
* `PowBlock.cases_of_le`, `Proc.cases_of_le`: case distinctions over more digits, if the number of the values is
  bounded by the scale.
* `norm_list_prod_sub_le`: products of approximations.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase (synthDepth)

namespace PathSum

section Pad
variable {V : Type*} {q b B : ℕ} [NeZero q]

/-- The first `B - b` digits are zero. -/
def headZero (h : b ≤ B) (ρ : Rec B q) : Prop := (fun i : Fin (B - b) => ofLex ρ ⟨i, by omega⟩) = 0

instance (h : b ≤ B) (ρ : Rec B q) : Decidable (headZero h ρ) := by unfold headZero; infer_instance

/-- The indicator of `headZero`. -/
def zeroInd (h : b ≤ B) (ρ : Rec B q) : ℂ := if headZero h ρ then 1 else 0

/-- **Zero digits in front.** -/
def padTo (B : ℕ) (h : b ≤ B) (X : PathSum (Rec b q) V q) : PathSum (Rec B q) V q where
  ini ρ := zeroInd h ρ * X.ini (lastDigits b h ρ)
  nxt ρ σ := zeroInd h ρ * zeroInd h σ * X.nxt (lastDigits b h ρ) (lastDigits b h σ)
  fin ρ := X.fin (lastDigits b h ρ)
  op ρ := X.op (lastDigits b h ρ)

/-- The padding of a record. -/
def padRec (h : b ≤ B) (r : Rec b q) : Rec B q :=
  toLex fun i => if hi : (i : ℕ) < B - b then 0 else ofLex r ⟨i - (B - b), by omega⟩

theorem lastDigits_padRec (h : b ≤ B) (r : Rec b q) : lastDigits b h (padRec h r) = r := by
  refine congrArg toLex (funext fun i => ?_)
  show (if hi : B - b + (i : ℕ) < B - b then 0 else ofLex r ⟨B - b + i - (B - b), by omega⟩) = ofLex r i
  rw [dif_neg (by omega)]
  exact congrArg (ofLex r) (Fin.ext (by show B - b + (i : ℕ) - (B - b) = i; omega))

theorem headZero_padRec (h : b ≤ B) (r : Rec b q) : headZero h (padRec h r) := by
  funext i
  show (if hi : (i : ℕ) < B - b then 0 else _) = 0
  rw [dif_pos i.2]

theorem padRec_lastDigits {h : b ≤ B} {ρ : Rec B q} (hρ : headZero h ρ) : padRec h (lastDigits b h ρ) = ρ := by
  refine congrArg toLex (funext fun i => ?_)
  show (if hi : (i : ℕ) < B - b then 0 else ofLex ρ ⟨B - b + (i - (B - b)), by omega⟩) = ofLex ρ i
  by_cases hi : (i : ℕ) < B - b
  · rw [dif_pos hi]
    exact (congrFun hρ ⟨i, hi⟩).symm
  · rw [dif_neg hi]
    exact congrArg (ofLex ρ) (Fin.ext (by show B - b + ((i : ℕ) - (B - b)) = i; omega))

theorem padRec_strictMono (h : b ≤ B) : StrictMono (padRec h : Rec b q → Rec B q) := fun r r' hr => by
  obtain ⟨i, h1, h2⟩ := hr
  refine ⟨⟨B - b + i, by omega⟩, fun j hj => ?_, ?_⟩
  · show (if hi : (j : ℕ) < B - b then 0 else ofLex r ⟨j - (B - b), by omega⟩) =
      (if hi : (j : ℕ) < B - b then 0 else ofLex r' ⟨j - (B - b), by omega⟩)
    by_cases hj' : (j : ℕ) < B - b
    · rw [dif_pos hj', dif_pos hj']
    · rw [dif_neg hj', dif_neg hj']
      have hj2 : (j : ℕ) < B - b + i := hj
      exact h1 ⟨j - (B - b), by omega⟩ (Fin.lt_def.mpr (by simp only; omega))
  · show (if hi : B - b + (i : ℕ) < B - b then 0 else ofLex r ⟨B - b + i - (B - b), by omega⟩) <
      (if hi : B - b + (i : ℕ) < B - b then 0 else ofLex r' ⟨B - b + i - (B - b), by omega⟩)
    rw [dif_neg (by omega), dif_neg (by omega)]
    have e1 : (⟨B - b + i - (B - b), by omega⟩ : Fin b) = i := by ext; simp
    rw [e1]
    exact h2

variable (X : PathSum (Rec b q) V q)

theorem zeroInd_padRec (h : b ≤ B) (r : Rec b q) : zeroInd h (padRec h r) = 1 := if_pos (headZero_padRec h r)

theorem headZero_of_zeroInd_ne_zero {h : b ≤ B} {ρ : Rec B q} (hρ : zeroInd h ρ ≠ 0) : headZero h ρ := by
  by_contra h'
  exact hρ (if_neg h')

theorem padTo_tail_ne_zero {h : b ≤ B} : ∀ (l : List (Rec B q)) (r : Rec B q),
    (X.padTo B h).tail r l ≠ 0 → ∀ s ∈ l, headZero h s
  | [], _, _, s, hs => absurd hs List.not_mem_nil
  | s' :: l, r, hl, s, hs => by
    rw [tail_cons] at hl
    have h1 : (X.padTo B h).nxt r s' ≠ 0 := left_ne_zero_of_mul hl
    have h2 : (X.padTo B h).tail s' l ≠ 0 := right_ne_zero_of_mul hl
    rcases List.mem_cons.mp hs with rfl | hs
    · exact headZero_of_zeroInd_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h1))
    · exact padTo_tail_ne_zero l s' h2 s hs

theorem padTo_coef_ne_zero {h : b ≤ B} {l : List (Rec B q)} (hl : (X.padTo B h).coef l ≠ 0) :
    ∀ s ∈ l, headZero h s := by
  cases l with
  | nil => exact fun s hs => absurd hs List.not_mem_nil
  | cons r l =>
    intro s hs
    have h1 : (X.padTo B h).ini r ≠ 0 := left_ne_zero_of_mul hl
    have h2 : (X.padTo B h).tail r l ≠ 0 := right_ne_zero_of_mul hl
    rcases List.mem_cons.mp hs with rfl | hs
    · exact headZero_of_zeroInd_ne_zero (left_ne_zero_of_mul h1)
    · exact X.padTo_tail_ne_zero l r h2 s hs

variable [Fintype V] [DecidableEq V] {ζ : ℝ}

theorem total_padTo (h : b ≤ B) : (X.padTo B h).total ζ = X.total ζ := by
  refine total_reindex (padRec_strictMono (q := q) h) (fun r => ?_) (fun r s => ?_) (fun r => ?_) (fun r => ?_)
    fun l hl _ ρ hρ => ⟨lastDigits b h ρ, padRec_lastDigits (X.padTo_coef_ne_zero hl ρ hρ)⟩
  · show zeroInd h (padRec h r) * X.ini (lastDigits b h (padRec h r)) = X.ini r
    rw [zeroInd_padRec, lastDigits_padRec, one_mul]
  · show zeroInd h (padRec h r) * zeroInd h (padRec h s) *
      X.nxt (lastDigits b h (padRec h r)) (lastDigits b h (padRec h s)) = X.nxt r s
    rw [zeroInd_padRec, zeroInd_padRec, lastDigits_padRec, lastDigits_padRec, one_mul, one_mul]
  · show X.fin (lastDigits b h (padRec h r)) = X.fin r
    rw [lastDigits_padRec]
  · show X.op (lastDigits b h (padRec h r)) = X.op r
    rw [lastDigits_padRec]

theorem Bounded.padTo {X : PathSum (Rec b q) V q} (hX : X.Bounded) (h : b ≤ B) : (X.padTo B h).Bounded where
  ini ρ := by
    show ‖zeroInd h ρ * X.ini (lastDigits b h ρ)‖ ≤ 1
    rw [norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) (hX.ini _)
    unfold zeroInd; split_ifs <;> simp
  nxt ρ σ := by
    show ‖zeroInd h ρ * zeroInd h σ * X.nxt (lastDigits b h ρ) (lastDigits b h σ)‖ ≤ 1
    rw [norm_mul, norm_mul]
    have h1 : ∀ τ : Rec B q, ‖zeroInd h τ‖ ≤ 1 := fun τ => by unfold zeroInd; split_ifs <;> simp
    exact mul_le_one₀ (mul_le_one₀ (h1 ρ) (norm_nonneg _) (h1 σ)) (norm_nonneg _) (hX.nxt _ _)
  fin ρ := hX.fin _
  op ρ := hX.op _

end Pad

end PathSum

section PadBox
variable {N q : ℕ} [NeZero N] [NeZero q] {L k : ℕ} [hL : LogScale q L] [hq : Fact (2 ≤ q)] {a b B : ℕ}
  {o : Site N} {Q : Finset (Site N)} {X : PathSum (Rec b q) (Site N) q}

/-- The places of the last `b` digits. -/
def lastPlaces (h : b ≤ B) : Fin b ↪ Fin B where
  toFun i := ⟨B - b + i, by omega⟩
  inj' i j hij := Fin.ext (by have := congrArg Fin.val hij; simp only at this; omega)

omit [NeZero q] hq in
theorem lastDigits_lastDigits {m : ℕ} (h : b ≤ B) (hm : m ≤ b) (hm' : m ≤ B) (ρ : Rec B q) :
    lastDigits m hm (lastDigits b h ρ) = lastDigits m hm' ρ := by
  refine congrArg toLex (funext fun i => ?_)
  exact congrArg (ofLex ρ) (Fin.ext (by show B - b + (b - m + (i : ℕ)) = B - m + i; omega))

include hL hq in
/-- The indicator of zero leading digits. -/
theorem powBlock_zeroInd (h : b ≤ B) (hB : B ≤ L ^ k) :
    PowBlock L (2 * (k + 7) + 4) (diagonal fun w : Word (Fin B) q => PathSum.zeroInd h (toLex w)) := by
  have h1 := LogScale.one_le_pow q (L := L) k
  have hp : Fast L 1 (k + 7) (Code.word q (Fin B)) Code.bool
      fun w : Word (Fin B) q => decide (PathSum.headZero h (toLex w)) :=
    (fast_const (fun i : Fin (B - b) => (⟨i, by omega⟩ : Fin B)) 0 (by omega)).congr fun w => rfl
  have h2 := (PowBlock.diag_const (q := q) (B := Fin B) (L := L) (z := 1) (by simp)).mono
    (show 1 ≤ k + 7 by omega)
  have h3 := (PowBlock.diag_const (q := q) (B := Fin B) (L := L) (z := 0) (by simp)).mono
    (show 1 ≤ k + 7 by omega)
  have h4 := PowBlock.diag_ite h2 h3 hp (by rw [Fintype.card_fin]; exact hB.trans (LogScale.pow_le_pow q (by omega)))
  exact h4

include hL hq in
/-- **Zero digits in front** keep the format. -/
theorem IsBox.padTo (hX : IsBox L k o a Q X) (h : b ≤ B) (hB : B ≤ L ^ k) :
    IsBox L (2 * (k + 7) + 6) o a Q (X.padTo B h) where
  le := le_trans hX.le h
  coefs := by
    have hz := powBlock_zeroInd (L := L) (q := q) h hB
    have hz1 := hz.diag_sub (Function.Embedding.inl : Fin B ↪ Fin B ⊕ Fin B)
    have hz2 := hz.diag_sub (Function.Embedding.inr : Fin B ↪ Fin B ⊕ Fin B)
    have hk : k ≤ 2 * (k + 7) + 4 := by omega
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (hX.coefs.ini.mono hk).diag_sub (lastPlaces h)
      exact (hz.diag_mul h1).mono (by omega)
    · have h1 := (hX.coefs.nxt.mono hk).diag_sub ((lastPlaces h).sumMap (lastPlaces h))
      have h2 := (hz1.diag_mul hz2).diag_mul (h1.mono (Nat.le_succ _))
      exact h2.mono (by omega)
    · exact ((hX.coefs.fin.mono hk).diag_sub (lastPlaces h)).mono (by omega)
  proc x := by
    have h1 := ((hX.proc x).sub (lastPlaces h)).mono (show k ≤ 2 * (k + 7) + 6 by omega)
    refine ((h1.mono_region (inter_subset_inter_right (nbhd_mono subset_rfl
      (LogScale.pow_le_pow q (by omega))))).anti fun ρ hρ => ?_).congr fun ρ _ => rfl
    have e1 := lastDigits_lastDigits h hX.le (le_trans hX.le h) ρ
    have hρ' : siteOf o (lastDigits (a + a) (le_trans hX.le h) ρ) = x := hρ
    rw [← e1] at hρ'
    exact hρ'

end PadBox

/-! ### Products of approximations -/

section Products
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem norm_list_prod_map_le {ι : Type*} (l : List ι) (f : ι → Op V q) {M : ℝ} (hM : 1 ≤ M)
    (hf : ∀ i ∈ l, ‖f i‖ ≤ M) : ‖(l.map f).prod‖ ≤ M ^ l.length := by
  induction l with
  | nil => simpa using (GateCalculus.norm_one_le (V := V) (q := q))
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    refine (norm_mul_le _ _).trans (mul_le_mul (hf i List.mem_cons_self)
      (ih fun j hj => hf j (List.mem_cons_of_mem i hj)) (norm_nonneg _) (by linarith))

/-- **Products of approximations.** -/
theorem norm_list_prod_sub_le {ι : Type*} (l : List ι) (f g : ι → Op V q) {M δ : ℝ} (hM : 1 ≤ M)
    (hf : ∀ i ∈ l, ‖f i‖ ≤ M) (hg : ∀ i ∈ l, ‖g i‖ ≤ M) (hfg : ∀ i ∈ l, ‖f i - g i‖ ≤ δ) :
    ‖(l.map f).prod - (l.map g).prod‖ ≤ M ^ l.length * (l.length * δ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hf' : ∀ j ∈ l, ‖f j‖ ≤ M := fun j hj => hf j (List.mem_cons_of_mem i hj)
    have hg' : ∀ j ∈ l, ‖g j‖ ≤ M := fun j hj => hg j (List.mem_cons_of_mem i hj)
    have h1 := ih hf' hg' fun j hj => hfg j (List.mem_cons_of_mem i hj)
    have h2 := norm_list_prod_map_le l f hM hf'
    have h3 := hg i List.mem_cons_self
    have h4 := hfg i List.mem_cons_self
    have hδ : 0 ≤ δ := (norm_nonneg _).trans h4
    have hMn : 1 ≤ M ^ l.length := one_le_pow₀ hM
    have e : (List.map f (i :: l)).prod - (List.map g (i :: l)).prod =
        (f i - g i) * (l.map f).prod + g i * ((l.map f).prod - (l.map g).prod) := by
      simp only [List.map_cons, List.prod_cons, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e, List.length_cons, pow_succ']
    have k1 : ‖(f i - g i) * (l.map f).prod‖ ≤ δ * M ^ l.length :=
      (norm_mul_le _ _).trans (mul_le_mul h4 h2 (norm_nonneg _) hδ)
    have k2 : ‖g i * ((l.map f).prod - (l.map g).prod)‖ ≤ M * (M ^ l.length * (l.length * δ)) :=
      (norm_mul_le _ _).trans (mul_le_mul h3 h1 (norm_nonneg _) (by linarith))
    have h5 : M ^ l.length ≤ M * M ^ l.length := le_mul_of_one_le_left (by positivity) hM
    have h6 : δ * M ^ l.length ≤ M * M ^ l.length * δ := by
      rw [mul_comm δ]; exact mul_le_mul_of_nonneg_right h5 hδ
    calc _ ≤ δ * M ^ l.length + M * (M ^ l.length * (l.length * δ)) := (norm_add_le _ _).trans (add_le_add k1 k2)
      _ ≤ M * M ^ l.length * δ + M * (M ^ l.length * (l.length * δ)) := by linarith
      _ = M * M ^ l.length * (((l.length + 1 : ℕ) : ℝ) * δ) := by push_cast; ring

end Products

/-! ### Labels -/

namespace PathSum

section Labels
variable {V : Type*} [Fintype V] [DecidableEq V] {q b g : ℕ} [NeZero q] {X : PathSum (Rec b q) V q} {ζ : ℝ}

/-- All strings of `g` digits, in increasing order. -/
def allRecs (g q : ℕ) [NeZero q] : List (Rec g q) := (Finset.univ : Finset (Rec g q)).sort

theorem allRecs_pairwise : (allRecs g q).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)

theorem mem_allRecs (γ : Rec g q) : γ ∈ allRecs g q := (Finset.mem_sort _).mpr (Finset.mem_univ γ)

omit [NeZero q] in
/-- The first digits of records are monotone in the records. -/
theorem lead_monotone (hg : g ≤ b) : Monotone (lead hg : Rec b q → Rec g q) := fun r r' h => by
  rcases h.lt_or_eq with h | h
  · obtain ⟨i, hi, hlt⟩ := h
    by_cases hig : (i : ℕ) < g
    · exact le_of_lt ⟨⟨i, hig⟩, fun j hj => hi (Fin.castLE hg j) hj, hlt⟩
    · refine le_of_eq (congrArg toLex (funext fun j => hi (Fin.castLE hg j) ?_))
      show (j : ℕ) < i
      have := j.2
      omega
  · rw [h]

theorem list_prod_map_filter {ι M : Type*} [Monoid M] (l : List ι) (f : ι → M) (p : ι → Bool)
    (h : ∀ i ∈ l, p i = false → f i = 1) : (l.map f).prod = ((l.filter p).map f).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ih' := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    by_cases hi : p i
    · rw [List.filter_cons_of_pos hi, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih']
    · rw [List.filter_cons_of_neg hi, List.map_cons, List.prod_cons,
        h i List.mem_cons_self (by simpa using hi), one_mul, ih']

open Classical in
theorem allRecs_filter_range {n : ℕ} {lab : Fin n → Rec g q} (hlab : StrictMono lab) :
    (allRecs g q).filter (fun γ => decide (γ ∈ Set.range lab)) = (List.finRange n).map lab := by
  refine List.Pairwise.eq_of_mem_iff (allRecs_pairwise.filter _) ?_ fun γ => ?_
  · exact List.pairwise_map.mpr ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange n)).imp
      fun h => hlab h)
  · simp [mem_allRecs]

theorem Bounded.norm_total_le (hX : X.Bounded) (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card (Rec b q) < 1) :
    ‖X.total ζ‖ ≤ (1 - ζ * Fintype.card (Rec b q))⁻¹ := by
  have h0 : 0 ≤ ζ * Fintype.card (Rec b q) := by positivity
  have hb := hX.norm_weight_le hX.norm_word_le hζ
  have hs := summable_geometric_of_lt_one h0 h1
  rw [total, hX.tsum_term_eq hX.norm_word_le hζ h1]
  exact (tsum_of_norm_bounded hs.hasSum fun n => hb n).trans_eq (tsum_geometric_of_lt_one h0 h1)

theorem chain_total_lab (hX : X.Bounded) (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card (Rec b q) < 1) (hg : g ≤ b)
    (hsame : ∀ r s, lead hg r ≠ lead hg s → X.nxt r s = 0) {n : ℕ} {lab : Fin n → Rec g q} (hlab : StrictMono lab)
    (hrest : ∀ γ, (∀ k, lab k ≠ γ) → (X.only (lead hg) γ).sum ζ = 0) :
    (X.chain (lead hg)).total ζ = ((List.finRange n).map fun k => (X.only (lead hg) (lab k)).total ζ).prod := by
  have e1 := allRecs_filter_range hlab
  rw [chain_total hX hζ h1 (lead_monotone hg) hsame allRecs_pairwise fun r => mem_allRecs _,
    list_prod_map_filter _ _ _ ?_, e1, List.map_map]
  · refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
    simp only [Function.comp_apply]
    congr!
  · intro γ _ hγ
    have hγ' : ∀ k, lab k ≠ γ := fun k hk => by
      have : γ ∈ Set.range lab := ⟨k, hk⟩
      simp only [this, decide_true] at hγ
      exact Bool.noConfusion hγ
    have e2 := (hX.only (lead hg) γ).total_eq hζ h1
    rw [hrest γ hγ', add_zero] at e2
    convert e2 using 2
    congr!
/-- **Products over labels.** Every label `lab k` gives the factor `G k` up to `δ`. -/
theorem norm_chain_total_sub_le (hX : X.Bounded) (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card (Rec b q) < 1) (hg : g ≤ b)
    (hsame : ∀ r s, lead hg r ≠ lead hg s → X.nxt r s = 0) {n : ℕ} {lab : Fin n → Rec g q} (hlab : StrictMono lab)
    (hrest : ∀ γ, (∀ k, lab k ≠ γ) → (X.only (lead hg) γ).sum ζ = 0) {G : Fin n → Op V q} {δ : ℝ} (hδ : 0 ≤ δ)
    (hval : ∀ k, ‖(X.only (lead hg) (lab k)).sum ζ - (G k - 1)‖ ≤ δ) :
    ‖(X.chain (lead hg)).total ζ - ((List.finRange n).map G).prod‖ ≤
      ((1 - ζ * Fintype.card (Rec b q))⁻¹ + δ) ^ n * (n * δ) := by
  rw [chain_total_lab hX hζ h1 hg hsame hlab hrest]
  have h0 : 0 ≤ ζ * Fintype.card (Rec b q) := by positivity
  have hM0 : 1 ≤ (1 - ζ * Fintype.card (Rec b q))⁻¹ := one_le_inv₀ (by linarith) |>.mpr (by linarith)
  have hF : ∀ k, ‖(X.only (lead hg) (lab k)).total ζ‖ ≤ (1 - ζ * Fintype.card (Rec b q))⁻¹ := fun k =>
    (hX.only _ _).norm_total_le hζ h1
  have hFG : ∀ k, ‖(X.only (lead hg) (lab k)).total ζ - G k‖ ≤ δ := fun k => by
    rw [(hX.only _ _).total_eq hζ h1]
    have e : 1 + (X.only (lead hg) (lab k)).sum ζ - G k = (X.only (lead hg) (lab k)).sum ζ - (G k - 1) := by abel
    rw [e]; exact hval k
  have h2 := norm_list_prod_sub_le (List.finRange n) (fun k => (X.only (lead hg) (lab k)).total ζ) G
    (M := (1 - ζ * Fintype.card (Rec b q))⁻¹ + δ) (by linarith) (fun k _ => (hF k).trans (by linarith))
    (fun k _ => by
      have := norm_sub_norm_le ((X.only (lead hg) (lab k)).total ζ) (G k)
      have h3 := hF k; have h4 := hFG k
      have h5 : ‖G k‖ ≤ ‖(X.only (lead hg) (lab k)).total ζ‖ + ‖(X.only (lead hg) (lab k)).total ζ - G k‖ := by
        have := norm_sub_le ((X.only (lead hg) (lab k)).total ζ) ((X.only (lead hg) (lab k)).total ζ - G k)
        rwa [sub_sub_cancel] at this
      linarith) fun k _ => hFG k
  rwa [List.length_finRange] at h2

end Labels

end PathSum

end GibbsDepth
