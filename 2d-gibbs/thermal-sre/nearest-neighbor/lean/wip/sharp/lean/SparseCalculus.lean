import GibbsDepth.SparseExpansion
import GibbsDepth.LocalProjection
import Mathlib.Data.List.TakeWhile

/-!
# Rules for path sums

The algebra of the path sums of `SparseExpansion.lean`. Circuits are treated in `SparseCircuits.lean`.

* `word_append`, `word_perm`: products of the operations in the order of the records.
* `Bounded`, `norm_part_le`, `summable_norm_term`: if all factors are at most one, the paths with `n` records have total
  weight at most `|R| ^ n`. For `ζ |R| < 1` the sums converge.
* `tsum_append`: sums over lists that factorize at a unique place.
* `chain`, `one_add_chain_sum`: **ordered products.** If the label `gid` of the records is monotone, then
  `∏_γ (1 + B_γ)` with the sums `B_γ` over the paths of label `γ` is the sum of one path sum.
* `alt`, `alt_sum`: **alternating series with separators**, `∑_j (-1)^j (P B)^j P`.
* `part_reindex`, `adjoint`: other records, adjoints.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

namespace PathSum

/-! ### Words -/

section Words
variable {R V : Type*} {q : ℕ} [Fintype V] [DecidableEq V] [LinearOrder R] (X : PathSum R V q) {l l' : List R}

@[simp] theorem word_nil : X.word [] = 1 := rfl

@[simp] theorem word_singleton (r : R) : X.word [r] = X.op r := by simp [word]

/-- The word depends only on the multiset of the records. -/
theorem word_perm (h : l.Perm l') : X.word l = X.word l' := by
  rw [word, word, List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) l)
    (List.pairwise_insertionSort (· ≤ ·) l')
    (((List.perm_insertionSort (· ≤ ·) l).trans h).trans (List.perm_insertionSort (· ≤ ·) l').symm)]

theorem insertionSort_append (h : ∀ r ∈ l, ∀ s ∈ l', r ≤ s) : (l ++ l').insertionSort (· ≤ ·) =
    l.insertionSort (· ≤ ·) ++ l'.insertionSort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) _) ?_
    ((List.perm_insertionSort _ _).trans
      ((List.perm_insertionSort _ l).symm.append (List.perm_insertionSort _ l').symm))
  refine List.pairwise_append.mpr ⟨List.pairwise_insertionSort _ _, List.pairwise_insertionSort _ _, ?_⟩
  intro r hr s hs
  exact h r ((List.mem_insertionSort _).mp hr) s ((List.mem_insertionSort _).mp hs)

/-- If the records of `l` are smaller than those of `l'`, the words are multiplied. -/
theorem word_append (h : ∀ r ∈ l, ∀ s ∈ l', r ≤ s) : X.word (l ++ l') = X.word l * X.word l' := by
  rw [word, insertionSort_append h, List.map_append, List.prod_append]; rfl

theorem word_eq_zero {r : R} (hr : r ∈ l) (h : X.op r = 0) : X.word l = 0 :=
  List.prod_eq_zero (List.mem_map.mpr ⟨r, (List.mem_insertionSort _).mpr hr, h⟩)

theorem word_congr {Y : PathSum R V q} (h : ∀ r ∈ l, X.op r = Y.op r) : X.word l = Y.word l := by
  rw [word, word, List.map_congr_left fun r hr => h r ((List.mem_insertionSort _).mp hr)]

/-- A strictly monotone change of the names of the records. -/
theorem word_map {R' : Type*} [LinearOrder R'] {φ : R → R'} (hφ : StrictMono φ) (Y : PathSum R' V q)
    (h : ∀ r ∈ l, Y.op (φ r) = X.op r) : Y.word (l.map φ) = X.word l := by
  rw [word, word, ← List.map_insertionSort (r := (· ≤ ·)) (s := (· ≤ ·)) φ l fun a _ b _ => hφ.le_iff_le.symm,
    List.map_map]
  exact congrArg List.prod (List.map_congr_left fun r hr => h r ((List.mem_insertionSort _).mp hr))

/-- A strictly antitone change of the names of the records together with adjoint operations. -/
theorem word_map_adjoint {R' : Type*} [LinearOrder R'] {φ : R → R'} (hφ : StrictAnti φ) (Y : PathSum R' V q)
    (h : ∀ r ∈ l, Y.op (φ r) = (X.op r)ᴴ) : Y.word (l.map φ) = (X.word l)ᴴ := by
  have h1 : (l.map φ).insertionSort (· ≤ ·) = ((l.insertionSort (· ≤ ·)).map φ).reverse := by
    refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) _) ?_ ?_
    · rw [List.pairwise_reverse, List.pairwise_map]
      exact (List.pairwise_insertionSort (· ≤ ·) l).imp fun hab => hφ.le_iff_ge.mpr hab
    · exact (List.perm_insertionSort _ _).trans
        (((List.perm_insertionSort _ l).symm.map φ).trans (List.reverse_perm _).symm)
  rw [word, h1, word, Matrix.conjTranspose_list_prod, List.map_reverse, List.map_map, List.map_map]
  refine congrArg (fun m => (List.reverse m).prod) (List.map_congr_left fun r hr => ?_)
  exact h r ((List.mem_insertionSort _).mp hr)

end Words

/-! ### Coefficients -/

section Coef
variable {R V : Type*} {q : ℕ} (X : PathSum R V q) {l l' : List R}

@[simp] theorem coef_nil : X.coef [] = 1 := rfl

@[simp] theorem coef_cons (r : R) (l : List R) : X.coef (r :: l) = X.ini r * X.tail r l := rfl

@[simp] theorem tail_nil (r : R) : X.tail r [] = X.fin r := rfl

@[simp] theorem tail_cons (r s : R) (l : List R) : X.tail r (s :: l) = X.nxt r s * X.tail s l := rfl

theorem tail_congr {Y : PathSum R V q} {p : R → Prop} (h1 : ∀ r s, p r → p s → X.nxt r s = Y.nxt r s)
    (h2 : ∀ r, p r → X.fin r = Y.fin r) : ∀ (l : List R) (r : R), p r → (∀ s ∈ l, p s) → X.tail r l = Y.tail r l
  | [], r, hr, _ => h2 r hr
  | s :: l, r, hr, h => by
    rw [tail_cons, tail_cons, h1 r s hr (h s List.mem_cons_self),
      tail_congr h1 h2 l s (h s List.mem_cons_self) fun t ht => h t (List.mem_cons_of_mem s ht)]

theorem tail_map {R' : Type*} (φ : R → R') (Y : PathSum R' V q) (h1 : ∀ r s, Y.nxt (φ r) (φ s) = X.nxt r s)
    (h2 : ∀ r, Y.fin (φ r) = X.fin r) : ∀ (l : List R) (r : R), Y.tail (φ r) (l.map φ) = X.tail r l
  | [], r => h2 r
  | s :: l, r => by rw [List.map_cons, tail_cons, tail_cons, h1, tail_map φ Y h1 h2 l s]

theorem coef_map {R' : Type*} (φ : R → R') (Y : PathSum R' V q) (h0 : ∀ r, Y.ini (φ r) = X.ini r)
    (h1 : ∀ r s, Y.nxt (φ r) (φ s) = X.nxt r s) (h2 : ∀ r, Y.fin (φ r) = X.fin r) :
    ∀ l : List R, Y.coef (l.map φ) = X.coef l
  | [] => rfl
  | r :: l => by rw [List.map_cons, coef_cons, coef_cons, h0, tail_map X φ Y h1 h2]

end Coef

/-! ### Bounds and convergence -/

/-- All coefficients have modulus at most one and all operations are contractions. -/
structure Bounded {R V : Type*} {q : ℕ} [Fintype V] [DecidableEq V] (X : PathSum R V q) : Prop where
  ini : ∀ r, ‖X.ini r‖ ≤ 1
  nxt : ∀ r s, ‖X.nxt r s‖ ≤ 1
  fin : ∀ r, ‖X.fin r‖ ≤ 1
  op : ∀ r, ‖X.op r‖ ≤ 1

section Bounds
variable {R V : Type*} {q : ℕ} [Fintype V] [DecidableEq V] {X : PathSum R V q}

theorem Bounded.norm_tail_le (h : X.Bounded) : ∀ (l : List R) (r : R), ‖X.tail r l‖ ≤ 1
  | [], r => h.fin r
  | s :: l, r => by
    rw [tail_cons, norm_mul]
    exact mul_le_one₀ (h.nxt r s) (norm_nonneg _) (h.norm_tail_le l s)

theorem Bounded.norm_coef_le (h : X.Bounded) : ∀ l : List R, ‖X.coef l‖ ≤ 1
  | [] => by simp
  | r :: l => by
    rw [coef_cons, norm_mul]
    exact mul_le_one₀ (h.ini r) (norm_nonneg _) (h.norm_tail_le l r)

theorem norm_list_prod_le_one {l : List (Op V q)} (h : ∀ A ∈ l, ‖A‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => exact GateCalculus.norm_one_le
  | cons A l ih =>
    rw [List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_one₀ (h A List.mem_cons_self) (norm_nonneg _)
      (ih fun B hB => h B (List.mem_cons_of_mem A hB)))

/-- One term of the sum over all paths: the weight, the coefficient, and an operator `W l`. -/
def term (X : PathSum R V q) (W : List R → Op V q) (ζ : ℝ) (l : List R) : Op V q :=
  ((ζ : ℂ) ^ l.length * X.coef l) • W l

@[simp] theorem term_nil (W : List R → Op V q) (ζ : ℝ) : X.term W ζ [] = W [] := by simp [term]

theorem Bounded.norm_term_le (h : X.Bounded) {W : List R → Op V q} (hW : ∀ l, ‖W l‖ ≤ 1) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (l : List R) : ‖X.term W ζ l‖ ≤ ζ ^ l.length := by
  rw [term, norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hζ, mul_assoc]
  exact mul_le_of_le_one_right (pow_nonneg hζ _) (mul_le_one₀ (h.norm_coef_le l) (norm_nonneg _) (hW l))

theorem summable_pow_length [Fintype R] {ζ : ℝ} (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card R < 1) :
    Summable fun l : List R => ζ ^ l.length := by
  rw [← List.equivSigmaTuple.symm.summable_iff]
  refine (summable_sigma_of_nonneg fun _ => pow_nonneg hζ _).mpr ⟨fun n => Summable.of_finite, ?_⟩
  have h2 : (fun n : ℕ => ∑' v : Fin n → R, ζ ^ (List.equivSigmaTuple.symm ⟨n, v⟩).length) =
      fun n : ℕ => (ζ * Fintype.card R) ^ n := by
    funext n
    simp [List.equivSigmaTuple, tsum_fintype, mul_pow, mul_comm]
  exact h2 ▸ summable_geometric_of_lt_one (by positivity) h1

theorem Bounded.summable_norm_term [Fintype R] (h : X.Bounded) {W : List R → Op V q} (hW : ∀ l, ‖W l‖ ≤ 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card R < 1) : Summable fun l => ‖X.term W ζ l‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (h.norm_term_le hW hζ) (summable_pow_length hζ h1)

/-- The sum over all lists, sorted by the number of records. -/
theorem Bounded.tsum_term_eq [Fintype R] (h : X.Bounded) {W : List R → Op V q} (hW : ∀ l, ‖W l‖ ≤ 1) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card R < 1) : ∑' l, X.term W ζ l =
      ∑' n : ℕ, (ζ : ℂ) ^ n • ∑ v : Fin n → R, X.coef (List.ofFn v) • W (List.ofFn v) := by
  have h2 := (h.summable_norm_term hW hζ h1).of_norm
  have h3 : Summable fun c : Σ n, Fin n → R => X.term W ζ (List.equivSigmaTuple.symm c) :=
    List.equivSigmaTuple.symm.summable_iff.mpr h2
  rw [← List.equivSigmaTuple.symm.tsum_eq, h3.tsum_sigma' fun n => Summable.of_finite]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, smul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [term, smul_smul]
  simp [List.equivSigmaTuple]

/-- The weight of the paths with `n` records. -/
theorem Bounded.norm_weight_le [Fintype R] (h : X.Bounded) {W : List R → Op V q} (hW : ∀ l, ‖W l‖ ≤ 1) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (n : ℕ) : ‖(ζ : ℂ) ^ n • ∑ v : Fin n → R, X.coef (List.ofFn v) • W (List.ofFn v)‖ ≤
      (ζ * Fintype.card R) ^ n := by
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hζ, mul_pow]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (pow_nonneg hζ n)
  refine (sum_le_sum fun v _ => (?_ : _ ≤ (1 : ℝ))).trans_eq (by simp)
  rw [norm_smul]
  exact mul_le_one₀ (h.norm_coef_le _) (norm_nonneg _) (hW _)

variable [LinearOrder R]

theorem Bounded.norm_word_le (h : X.Bounded) (l : List R) : ‖X.word l‖ ≤ 1 := by
  refine norm_list_prod_le_one fun A hA => ?_
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hA
  exact h.op r

theorem Bounded.norm_sepWord_le (h : X.Bounded) (ep : R → ℕ) (A : ℕ) {P : Op V q} (hP : ‖P‖ ≤ 1) (l : List R) :
    ‖X.sepWord ep A P l‖ ≤ 1 := by
  rw [sepWord]
  refine (norm_mul_le _ _).trans (mul_le_one₀ hP (norm_nonneg _) (norm_list_prod_le_one fun B hB => ?_))
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hB
  exact (norm_mul_le _ _).trans (mul_le_one₀ (h.norm_word_le _) (norm_nonneg _) hP)

end Bounds

/-! ### Sums over lists that factorize -/

section Append
variable {R M : Type*} [NormedRing M] [CompleteSpace M]

/-- **Factorization.** Every list is uniquely `l₁ ++ l₂`, where the records of `l₁` have the property `c` and the first
record of `l₂` does not. If `F (l₁ ++ l₂) = F₁ l₁ * F₂ l₂` for these pairs, the sum of `F` is the product of the sums. -/
theorem tsum_append (c : R → Prop) [DecidablePred c] {F F₁ F₂ : List R → M}
    (h1 : ∀ l, F₁ l ≠ 0 → ∀ r ∈ l, c r) (h2 : ∀ l, F₂ l ≠ 0 → ∀ r ∈ l.head?, ¬ c r)
    (hmul : ∀ l₁ l₂, (∀ r ∈ l₁, c r) → (∀ r ∈ l₂.head?, ¬ c r) → F (l₁ ++ l₂) = F₁ l₁ * F₂ l₂)
    (hs₁ : Summable fun l => ‖F₁ l‖) (hs₂ : Summable fun l => ‖F₂ l‖) :
    ∑' l, F l = (∑' l, F₁ l) * ∑' l, F₂ l := by
  let ψ : List R → List R × List R := fun l => (l.takeWhile fun r => decide (c r), l.dropWhile fun r => decide (c r))
  have hψ : ∀ l₁ l₂ : List R, (∀ r ∈ l₁, c r) → (∀ r ∈ l₂.head?, ¬ c r) → ψ (l₁ ++ l₂) = (l₁, l₂) := by
    intro l₁ l₂ hl₁ hl₂
    have e1 : l₂.takeWhile (fun r => decide (c r)) = [] := by
      cases l₂ with
      | nil => rfl
      | cons r l => exact List.takeWhile_cons_of_neg (by simpa using hl₂ r rfl)
    have e2 : l₂.dropWhile (fun r => decide (c r)) = l₂ := by
      cases l₂ with
      | nil => rfl
      | cons r l => exact List.dropWhile_cons_of_neg (by simpa using hl₂ r rfl)
    refine Prod.ext ?_ ?_
    · show (l₁ ++ l₂).takeWhile _ = l₁
      rw [List.takeWhile_append_of_pos (by simpa using hl₁), e1, List.append_nil]
    · show (l₁ ++ l₂).dropWhile _ = l₂
      rw [List.dropWhile_append_of_pos (by simpa using hl₁), e2]
  have hinj : Function.Injective ψ := fun l l' h => by
    have h' := Prod.ext_iff.mp h
    rw [← List.takeWhile_append_dropWhile (p := fun r => decide (c r)) (l := l),
      ← List.takeWhile_append_dropWhile (p := fun r => decide (c r)) (l := l')]
    exact congrArg₂ (· ++ ·) h'.1 h'.2
  have hF : ∀ l, F l = F₁ (ψ l).1 * F₂ (ψ l).2 := fun l => by
    rw [← hmul (ψ l).1 (ψ l).2 (fun r hr => of_decide_eq_true (List.mem_takeWhile_imp (p := fun r => decide (c r)) (l := l) hr)) fun r hr => ?_]
    · exact congrArg F (List.takeWhile_append_dropWhile (p := fun r => decide (c r)) (l := l)).symm
    · have := List.head?_dropWhile_not (fun r => decide (c r)) l
      rw [Option.mem_def] at hr
      rw [show (l.dropWhile fun r => decide (c r)).head? = some r from hr] at this
      simpa using this
  rw [tsum_congr hF, tsum_mul_tsum_of_summable_norm hs₁ hs₂]
  refine hinj.tsum_eq (f := fun p : List R × List R => F₁ p.1 * F₂ p.2) fun p hp => ?_
  have h3 : F₁ p.1 ≠ 0 := fun h => hp (by simp [h])
  have h4 : F₂ p.2 ≠ 0 := fun h => hp (by simp [h])
  exact ⟨p.1 ++ p.2, hψ _ _ (h1 _ h3) (h2 _ h4)⟩

end Append

/-! ### The sum over all paths -/

section Total
variable {R V : Type*} {q : ℕ} [Fintype V] [DecidableEq V] [LinearOrder R]

/-- The sum over all paths, including the empty one, without separators. -/
def total (X : PathSum R V q) (ζ : ℝ) : Op V q := ∑' l : List R, X.term X.word ζ l

variable {X : PathSum R V q} {ζ : ℝ}

variable [Fintype R]

theorem Bounded.total_eq (h : X.Bounded) (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card R < 1) :
    X.total ζ = 1 + X.sum ζ := by
  have hs : Summable fun n : ℕ => (ζ : ℂ) ^ n • X.part n := .of_norm_bounded
    (summable_geometric_of_lt_one (by positivity) h1) fun n => h.norm_weight_le h.norm_word_le hζ n
  rw [total, h.tsum_term_eq h.norm_word_le hζ h1]
  change ∑' n : ℕ, (ζ : ℂ) ^ n • X.part n = _
  rw [hs.tsum_eq_zero_add, sum]
  simp [part]

/-- **Truncation.** The paths with more than `m` records. -/
theorem Bounded.norm_tsum_sub_le (h : X.Bounded) {W : List R → Op V q} (hW : ∀ l, ‖W l‖ ≤ 1) (hζ : 0 ≤ ζ)
    (h1 : ζ * Fintype.card R < 1) (m : ℕ) : ‖∑' l, X.term W ζ l -
      ∑ n ∈ range (m + 1), (ζ : ℂ) ^ n • ∑ v : Fin n → R, X.coef (List.ofFn v) • W (List.ofFn v)‖ ≤
        (ζ * Fintype.card R) ^ (m + 1) / (1 - ζ * Fintype.card R) := by
  have h0 : 0 ≤ ζ * Fintype.card R := by positivity
  have hb := h.norm_weight_le hW hζ
  have hs := summable_geometric_of_lt_one h0 h1
  have hs' := Summable.of_norm_bounded hs hb
  rw [h.tsum_term_eq hW hζ h1, ← hs'.sum_add_tsum_nat_add (m + 1), add_sub_cancel_left]
  have hs2 : Summable fun n => (ζ * (Fintype.card R : ℝ)) ^ (n + (m + 1)) := (summable_nat_add_iff (m + 1)).mpr hs
  refine (tsum_of_norm_bounded hs2.hasSum fun n => hb (n + (m + 1))).trans_eq ?_
  simp_rw [pow_add _ _ (m + 1)]
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, div_eq_inv_mul]

end Total

/-! ### Labels -/

section Labels
variable {R V I : Type*} {q : ℕ} {X Y : PathSum R V q} {gid : R → I}

/-- A path with factors that vanish between different labels has one label. -/
theorem tail_eq_zero_of_label (hsame : ∀ r s, gid r ≠ gid s → X.nxt r s = 0) : ∀ (l : List R) (r : R),
    (∃ s ∈ l, gid s ≠ gid r) → X.tail r l = 0
  | [], _, h => by simp at h
  | t :: l, r, ⟨s, hs, h⟩ => by
    rw [tail_cons]
    by_cases ht : gid r = gid t
    · rw [tail_eq_zero_of_label hsame l t ⟨s, ?_, ht ▸ h⟩, mul_zero]
      rcases List.mem_cons.mp hs with rfl | hs
      · exact absurd ht.symm h
      · exact hs
    · rw [hsame r t ht, zero_mul]

theorem only_coef [DecidableEq I] (hsame : ∀ r s, gid r ≠ gid s → X.nxt r s = 0) (γ : I) (l : List R) :
    (X.only gid γ).coef l = if ∀ r ∈ l, gid r = γ then X.coef l else 0 := by
  cases l with
  | nil => simp
  | cons r l =>
    have h1 : (X.only gid γ).tail r l = X.tail r l :=
      tail_congr (X.only gid γ) (Y := X) (p := fun _ => True) (fun _ _ _ _ => rfl) (fun _ _ => rfl) l r trivial
        fun _ _ => trivial
    rw [coef_cons, coef_cons, h1]
    change (if gid r = γ then X.ini r else 0) * _ = _
    by_cases hr : gid r = γ
    · rw [if_pos hr]
      by_cases hl : ∀ s ∈ l, gid s = γ
      · rw [if_pos]
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        exacts [hr, hl s hs]
      · rw [if_neg fun h => hl fun s hs => h s (List.mem_cons_of_mem r hs)]
        push Not at hl
        obtain ⟨s, hs, h⟩ := hl
        rw [tail_eq_zero_of_label hsame l r ⟨s, hs, hr ▸ h⟩, mul_zero]
    · rw [if_neg hr, zero_mul, if_neg fun h => hr (h r List.mem_cons_self)]

/-- A path of `X` that is continued by another path. -/
theorem tail_append {p : R → Prop} (h1 : ∀ r t, p r → p t → Y.nxt r t = X.nxt r t) {s : R} {κ : ℂ}
    (h2 : ∀ r, p r → Y.nxt r s = X.fin r * κ) (l' : List R) : ∀ (l : List R) (r : R), p r → (∀ t ∈ l, p t) →
      Y.tail r (l ++ s :: l') = X.tail r l * (κ * Y.tail s l')
  | [], r, hr, _ => by rw [List.nil_append, tail_cons, h2 r hr, tail_nil, mul_assoc]
  | t :: l, r, hr, h => by
    rw [List.cons_append, tail_cons, tail_cons, h1 r t hr (h t List.mem_cons_self),
      tail_append h1 h2 l' l t (h t List.mem_cons_self) fun u hu => h u (List.mem_cons_of_mem t hu), mul_assoc]

/-- If the factors vanish between decreasing labels, the labels increase along a path. -/
theorem le_of_tail_ne_zero [Preorder I] (h : ∀ r s, X.nxt r s ≠ 0 → gid r ≤ gid s) : ∀ (l : List R) (r : R),
    X.tail r l ≠ 0 → ∀ s ∈ l, gid r ≤ gid s
  | [], _, _, _, hs => by simp at hs
  | t :: l, r, h0, s, hs => by
    rw [tail_cons] at h0
    have h1 := h r t (left_ne_zero_of_mul h0)
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h1
    · exact h1.trans (le_of_tail_ne_zero h l t (right_ne_zero_of_mul h0) s hs)

/-- A path that contains a part with the coefficient zero. -/
theorem tail_append_eq_zero {s : R} {l' : List R} (h : X.tail s l' = 0) : ∀ (l : List R) (r : R),
    X.tail r (l ++ s :: l') = 0
  | [], r => by rw [List.nil_append, tail_cons, h, mul_zero]
  | u :: l, r => by rw [List.cons_append, tail_cons, tail_append_eq_zero h l u, mul_zero]

theorem coef_append_eq_zero {s : R} {l' : List R} (h : X.tail s l' = 0) (l : List R) :
    X.coef (l ++ s :: l') = 0 := by
  cases l with
  | nil => rw [List.nil_append, coef_cons, h, mul_zero]
  | cons r l => rw [List.cons_append, coef_cons, tail_append_eq_zero h, mul_zero]

end Labels

/-! ### Ordered products -/

section Chain
variable {R V I : Type*} {q : ℕ} [LinearOrder I]

/-- **Ordered products.** The paths are the concatenations of paths of `X` with increasing labels. -/
def chain (X : PathSum R V q) (gid : R → I) : PathSum R V q where
  ini := X.ini
  nxt r s := if gid r = gid s then X.nxt r s else if gid r < gid s then X.fin r * X.ini s else 0
  fin := X.fin
  op := X.op

variable [Fintype V] [DecidableEq V] {X : PathSum R V q} {gid : R → I} {ζ : ℝ}

theorem Bounded.chain (h : X.Bounded) (gid : R → I) : (X.chain gid).Bounded where
  ini := h.ini
  nxt r s := by
    change ‖if gid r = gid s then X.nxt r s else if gid r < gid s then X.fin r * X.ini s else 0‖ ≤ 1
    split_ifs
    · exact h.nxt r s
    · rw [norm_mul]
      exact mul_le_one₀ (h.fin r) (norm_nonneg _) (h.ini s)
    · simp
  fin := h.fin
  op := h.op

omit [LinearOrder I] in
theorem Bounded.only [DecidableEq I] (h : X.Bounded) (gid : R → I) (γ : I) : (X.only gid γ).Bounded where
  ini r := by
    change ‖if gid r = γ then X.ini r else 0‖ ≤ 1
    split_ifs
    · exact h.ini r
    · simp
  nxt := h.nxt
  fin := h.fin
  op := h.op

omit [Fintype V] [DecidableEq V] in
theorem chain_nxt_ne_zero {r s : R} (h : (X.chain gid).nxt r s ≠ 0) : gid r ≤ gid s := by
  by_contra h'
  push Not at h'
  exact h ((if_neg h'.ne').trans (if_neg h'.not_gt))

omit [Fintype V] [DecidableEq V] in
theorem chain_coef_append {γ : I} {l l' : List R} (hl : ∀ r ∈ l, gid r = γ) (hl' : ∀ r ∈ l', γ < gid r) :
    (X.chain gid).coef (l ++ l') = X.coef l * (X.chain gid).coef l' := by
  cases l with
  | nil => simp
  | cons r l =>
    have hr := hl r List.mem_cons_self
    have hl2 : ∀ t ∈ l, gid t = γ := fun t ht => hl t (List.mem_cons_of_mem r ht)
    have h1 : ∀ s t, gid s = γ → gid t = γ → (X.chain gid).nxt s t = X.nxt s t := fun s t hs ht =>
      if_pos (hs.trans ht.symm)
    cases l' with
    | nil =>
      rw [List.append_nil, coef_nil, mul_one, coef_cons, coef_cons]
      exact congrArg (X.ini r * ·) (tail_congr _ h1 (fun _ _ => rfl) l r hr hl2)
    | cons s l' =>
      have hs := hl' s List.mem_cons_self
      rw [List.cons_append, coef_cons, coef_cons, coef_cons, mul_assoc]
      refine congrArg (X.ini r * ·) (tail_append (κ := X.ini s) h1 (fun t ht => ?_) l' l r hr hl2)
      change (if gid t = gid s then _ else if gid t < gid s then X.fin t * X.ini s else 0) = _
      rw [if_neg (ht ▸ hs.ne), if_pos (ht ▸ hs)]

variable [LinearOrder R] [Fintype R]

theorem chain_total_aux (hX : X.Bounded) (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card R < 1) (hgid : Monotone gid)
    (hsame : ∀ r s, gid r ≠ gid s → X.nxt r s = 0) : ∀ γs : List I, γs.Pairwise (· < ·) →
      ∑' l : List R, (if ∀ r ∈ l, gid r ∈ γs then (X.chain gid).term X.word ζ l else 0) =
        (γs.map fun γ => (X.only gid γ).total ζ).prod := by
  intro γs hγs
  have hsum : ∀ γs : List I, Summable fun l : List R =>
      ‖if ∀ r ∈ l, gid r ∈ γs then (X.chain gid).term X.word ζ l else 0‖ := fun γs => by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_)
      ((hX.chain gid).summable_norm_term hX.norm_word_le hζ h1)
    split_ifs
    · exact le_rfl
    · simp
  induction γs with
  | nil =>
    rw [tsum_eq_single [] fun l hl => ?_]
    · simp
    · obtain ⟨r, l', rfl⟩ := List.exists_cons_of_ne_nil hl
      exact if_neg fun h => by simpa using h r List.mem_cons_self
  | cons γ γs ih =>
    obtain ⟨hγ, hγs'⟩ := List.pairwise_cons.mp hγs
    rw [List.map_cons, List.prod_cons, ← ih hγs', total]
    refine tsum_append (fun r => gid r = γ) (fun l hl r hr => ?_) (fun l hl r hr => ?_)
      (fun l l' hl hl' => ?_) ((hX.only gid γ).summable_norm_term (hX.only gid γ).norm_word_le hζ h1) (hsum γs)
    · by_contra h
      refine hl ?_
      rw [term, only_coef hsame, if_neg fun h' => h (h' r hr), mul_zero, zero_smul]
    · have h2 : ∀ r ∈ l, gid r ∈ γs := by
        by_contra h
        exact hl (if_neg h)
      exact (hγ _ (h2 r (List.mem_of_mem_head? hr))).ne'
    · by_cases h2 : ∀ r ∈ l', gid r ∈ γs
      · have h3 : ∀ r ∈ l', γ < gid r := fun r hr => hγ _ (h2 r hr)
        have h4 : ∀ r ∈ l ++ l', gid r ∈ γ :: γs := fun r hr => by
          rcases List.mem_append.mp hr with hr | hr
          · exact hl r hr ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem γ (h2 r hr)
        have h5 : X.word (l ++ l') = X.word l * X.word l' := X.word_append fun r hr s hs =>
          (lt_of_not_ge fun h => absurd (hgid h) (not_le.mpr (hl r hr ▸ h3 s hs))).le
        rw [if_pos h2, if_pos h4, term, term, term, chain_coef_append hl h3, only_coef hsame, if_pos hl, h5,
          List.length_append, pow_add, smul_mul_smul_comm]
        change _ = _ • (X.word l * X.word l')
        congr 1
        ring
      · rw [if_neg h2, mul_zero]
        split_ifs with h3
        · -- the labels of the second part decrease somewhere
          push Not at h2
          obtain ⟨t, ht, htγ⟩ := h2
          have ht' : gid t = γ := by
            rcases List.mem_cons.mp (h3 t (List.mem_append_right l ht)) with h | h
            exacts [h, absurd h htγ]
          obtain ⟨s, l'', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ht)
          have hs : γ < gid s := by
            rcases List.mem_cons.mp (h3 s (List.mem_append_right l List.mem_cons_self)) with h | h
            exacts [absurd h (hl' s rfl), hγ _ h]
          have ht2 : t ∈ l'' := by
            rcases List.mem_cons.mp ht with rfl | h
            exacts [absurd ht' hs.ne', h]
          have h5 : (X.chain gid).tail s l'' = 0 := by
            by_contra h
            exact absurd (le_of_tail_ne_zero (fun _ _ => chain_nxt_ne_zero) l'' s h t ht2) (not_le.mpr (ht' ▸ hs))
          rw [term, coef_append_eq_zero h5, mul_zero, zero_smul]
        · rfl

/-- **Ordered products of path sums.** The list `γs` contains all labels in increasing order. The product of the sums
over the paths of the labels, including the empty paths, is the sum over the paths of `X.chain gid`. -/
theorem chain_total (hX : X.Bounded) (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card R < 1) (hgid : Monotone gid)
    (hsame : ∀ r s, gid r ≠ gid s → X.nxt r s = 0) {γs : List I} (hγs : γs.Pairwise (· < ·))
    (h : ∀ r, gid r ∈ γs) : (X.chain gid).total ζ = (γs.map fun γ => (X.only gid γ).total ζ).prod := by
  rw [← chain_total_aux hX hζ h1 hgid hsame γs hγs, total]
  exact tsum_congr fun l => (if_pos fun r _ => h r).symm

end Chain

/-! ### Alternating series with separators -/

section Alt
variable {R V : Type*} {q : ℕ} {X : PathSum R V q} {ep : R → ℕ} {ζ : ℝ}

/-- **Alternating products.** The paths are the concatenations of nonempty paths of `X` with the epochs `a, a + 1, …`, in
which no epoch is omitted. Every epoch has the sign `-1`. -/
def alt (X : PathSum R V q) (ep : R → ℕ) (a : ℕ) : PathSum R V q where
  ini r := if ep r = a then -X.ini r else 0
  nxt r s := if ep r = ep s then X.nxt r s else if ep s = ep r + 1 then X.fin r * -X.ini s else 0
  fin := X.fin
  op := X.op

theorem alt_nxt_ne_zero {a : ℕ} {r s : R} (h : (X.alt ep a).nxt r s ≠ 0) : ep r ≤ ep s := by
  by_contra h'
  push Not at h'
  exact h ((if_neg h'.ne').trans (if_neg (by omega)))

theorem alt_tail (a a' : ℕ) (r : R) (l : List R) : (X.alt ep a).tail r l = (X.alt ep a').tail r l :=
  tail_congr (X.alt ep a) (Y := X.alt ep a') (p := fun _ => True) (fun _ _ _ _ => rfl) (fun _ _ => rfl) l r trivial
    fun _ _ => trivial

theorem alt_coef_append {a : ℕ} {r : R} {l l' : List R} (hr : ep r = a) (hl : ∀ s ∈ l, ep s = a)
    (hl' : ∀ s ∈ l'.head?, ep s ≠ a) :
    (X.alt ep a).coef (r :: l ++ l') = -X.coef (r :: l) * (X.alt ep (a + 1)).coef l' := by
  have h1 : ∀ s t, ep s = a → ep t = a → (X.alt ep a).nxt s t = X.nxt s t := fun s t hs ht =>
    if_pos (hs.trans ht.symm)
  have h2 : (X.alt ep a).ini r = -X.ini r := if_pos hr
  cases l' with
  | nil =>
    rw [List.append_nil, coef_nil, mul_one, coef_cons, coef_cons, h2, neg_mul]
    exact congrArg (fun z => -(X.ini r * z)) (tail_congr _ h1 (fun _ _ => rfl) l r hr hl)
  | cons s l' =>
    have hs := hl' s rfl
    rw [List.cons_append, coef_cons, coef_cons, coef_cons, h2, neg_mul, neg_mul, mul_assoc, alt_tail (a + 1) a]
    refine congrArg (fun z => -(X.ini r * z)) (tail_append (κ := (X.alt ep (a + 1)).ini s) h1 (fun t ht => ?_) l' l r
      hr hl)
    change (if ep t = ep s then _ else if ep s = ep t + 1 then X.fin t * -X.ini s else 0) =
      X.fin t * (if ep s = a + 1 then -X.ini s else 0)
    rw [if_neg (ht ▸ hs.symm), ht]
    split_ifs <;> simp

variable [Fintype V] [DecidableEq V]

theorem Bounded.alt (h : X.Bounded) (ep : R → ℕ) (a : ℕ) : (X.alt ep a).Bounded where
  ini r := by
    change ‖if ep r = a then -X.ini r else 0‖ ≤ 1
    split_ifs
    · rw [norm_neg]; exact h.ini r
    · simp
  nxt r s := by
    change ‖if ep r = ep s then X.nxt r s else if ep s = ep r + 1 then X.fin r * -X.ini s else 0‖ ≤ 1
    split_ifs
    · exact h.nxt r s
    · rw [norm_mul, norm_neg]
      exact mul_le_one₀ (h.fin r) (norm_nonneg _) (h.ini s)
    · simp
  fin := h.fin
  op := h.op

theorem sepProd_shift {P : Op V q} (hP : P * P = P) (f : ℕ → Op V q) {a J : ℕ} (ha : a ≤ J)
    (h : ∀ b < a, f b = 1) : P * ((List.range J).map fun b => f b * P).prod =
      P * ((List.range (J - a)).map fun b => f (a + b) * P).prod := by
  have h1 : ∀ n, (∀ b < n, f b = 1) → P * ((List.range n).map fun b => f b * P).prod = P := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ← Matrix.mul_assoc,
        ih fun b hb => hn b (hb.trans n.lt_succ_self)]
      simp [hn n n.lt_succ_self, hP]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left, List.range_add, List.map_append, List.prod_append, ← Matrix.mul_assoc, h1 a h,
    List.map_map]
  rfl

variable [LinearOrder R]

theorem sepWord_nil {P : Op V q} (hP : P * P = P) (J : ℕ) : X.sepWord ep J P [] = P := by
  have := sepProd_shift hP (fun _ => (1 : Op V q)) (le_refl J) fun _ _ => rfl
  simpa [sepWord] using this

/-- The first epoch of a word with separators. -/
theorem sepWord_append {P : Op V q} (hP : P * P = P) {a J : ℕ} (ha : a < J) {l l' : List R} (hl : ∀ r ∈ l, ep r = a)
    (hl' : ∀ r ∈ l', a < ep r) : X.sepWord ep J P (l ++ l') = P * X.word l * X.sepWord ep J P l' := by
  have e1 : ∀ b, b ≠ a → l.filter (fun r => decide (ep r = b)) = [] := fun b hb =>
    List.filter_eq_nil_iff.mpr fun r hr => by simpa [hl r hr] using hb.symm
  have e2 : ∀ b ≤ a, l'.filter (fun r => decide (ep r = b)) = [] := fun b hb =>
    List.filter_eq_nil_iff.mpr fun r hr => by simpa using (hb.trans_lt (hl' r hr)).ne'
  have e3 : l.filter (fun r => decide (ep r = a)) = l := List.filter_eq_self.mpr fun r hr => by simpa using hl r hr
  rw [sepWord, sepWord, sepProd_shift hP _ ha.le fun b hb => ?_,
    sepProd_shift (a := a + 1) hP (fun b => X.word (l'.filter fun r => decide (ep r = b))) ha fun b hb => ?_]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt ha
    rw [show J - a = k + 1 by omega, show J - (a + 1) = k by omega, List.range_succ_eq_map, List.map_cons,
      List.prod_cons, List.map_map, add_zero, List.filter_append, e3, e2 a le_rfl, List.append_nil]
    simp only [← Matrix.mul_assoc]
    refine congrArg (P * X.word l * P * ·) (congrArg List.prod (List.map_congr_left fun b _ => ?_))
    simp only [Function.comp_apply, List.filter_append]
    rw [e1 (a + b.succ) (by omega), List.nil_append, show a + b.succ = a + 1 + b by omega]
  · exact (congrArg X.word (e2 b (Nat.lt_succ_iff.mp hb))).trans X.word_nil
  · rw [List.filter_append, e1 b hb.ne, e2 b hb.le, List.append_nil, word_nil]

variable [Fintype R]

/-- One step of the alternating series. -/
theorem alt_step (hX : X.Bounded) (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card R < 1) {P : Op V q} (hP : P * P = P)
    (hP1 : ‖P‖ ≤ 1) (hsame : ∀ r s, ep r ≠ ep s → X.nxt r s = 0) {a J : ℕ} (ha : a < J) :
    ∑' l, (X.alt ep a).term (X.sepWord ep J P) ζ l =
      P - P * (X.only ep a).sum ζ * ∑' l, (X.alt ep (a + 1)).term (X.sepWord ep J P) ζ l := by
  have hW := hX.norm_sepWord_le ep J hP1
  have hs := (hX.alt ep a).summable_norm_term hW hζ h1
  have hs' := (hX.alt ep (a + 1)).summable_norm_term hW hζ h1
  have hsX := (hX.only ep a).summable_norm_term (hX.only ep a).norm_word_le hζ h1
  have hsum : (X.only ep a).sum ζ = (X.only ep a).total ζ - 1 := by
    rw [(hX.only ep a).total_eq hζ h1, add_sub_cancel_left]
  -- the first part of a path is not empty
  have h2 : (X.only ep a).total ζ - 1 =
      ∑' l : List R, if l = [] then 0 else (X.only ep a).term (X.only ep a).word ζ l := by
    rw [total, hsX.of_norm.tsum_eq_add_tsum_ite [], term_nil, word_nil, add_sub_cancel_left]
  have h3 : ∑' l, (X.alt ep a).term (X.sepWord ep J P) ζ l =
      P + ∑' l : List R, if l = [] then 0 else (X.alt ep a).term (X.sepWord ep J P) ζ l := by
    rw [hs.of_norm.tsum_eq_add_tsum_ite [], term_nil, sepWord_nil hP]
  have hite : ∀ (F : List R → Op V q), Summable (fun l => ‖F l‖) →
      Summable fun l : List R => ‖if l = [] then 0 else F l‖ := fun F hF => by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) hF
    split_ifs
    · simp
    · exact le_rfl
  have h4 := (hite _ hsX).of_norm
  have h5 : -(P * ∑' l : List R, if l = [] then 0 else (X.only ep a).term (X.only ep a).word ζ l) =
      ∑' l : List R, -(P * if l = [] then 0 else (X.only ep a).term (X.only ep a).word ζ l) := by
    rw [tsum_neg, h4.tsum_mul_left]
  rw [h3, hsum, h2, sub_eq_add_neg, ← Matrix.neg_mul, h5]
  congr 1
  refine tsum_append (fun r => ep r = a) (fun l hl r hr => ?_) (fun l hl r hr h => ?_) (fun l l' hl hl' => ?_) ?_ hs'
  · by_contra h
    have h' : (X.only ep a).coef l = 0 := by rw [only_coef hsame, if_neg fun h' => h (h' r hr)]
    exact hl (by rw [term, h', mul_zero, zero_smul, ite_self, Matrix.mul_zero, neg_zero])
  · refine hl ?_
    obtain ⟨l'', rfl⟩ : ∃ l'', l = r :: l'' := by
      cases l with
      | nil => simp at hr
      | cons s l'' => exact ⟨l'', by rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hr; rw [hr]⟩
    rw [term, coef_cons, show (X.alt ep (a + 1)).ini r = 0 from if_neg (by omega), zero_mul, mul_zero, zero_smul]
  · cases l with
    | nil =>
      rw [List.nil_append, if_pos rfl, Matrix.mul_zero, neg_zero, Matrix.zero_mul]
      split_ifs with h
      · rfl
      · obtain ⟨s, l'', rfl⟩ := List.exists_cons_of_ne_nil h
        rw [term, coef_cons, show (X.alt ep a).ini s = 0 from if_neg (hl' s rfl), zero_mul, mul_zero, zero_smul]
    | cons r l =>
      have hr := hl r List.mem_cons_self
      have hl2 : ∀ s ∈ l, ep s = a := fun s hs => hl s (List.mem_cons_of_mem r hs)
      rw [if_neg (by simp), if_neg (by simp), term, term, term, alt_coef_append hr hl2 hl', only_coef hsame, if_pos hl]
      by_cases h5 : (X.alt ep (a + 1)).coef l' = 0
      · simp [h5]
      · have h6 : ∀ s ∈ l', a < ep s := by
          cases l' with
          | nil => simp
          | cons s l' =>
            rw [coef_cons] at h5
            have hs : ep s = a + 1 := by
              by_contra h
              exact h5 (by rw [show (X.alt ep (a + 1)).ini s = 0 from if_neg h, zero_mul])
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · omega
            · have := le_of_tail_ne_zero (fun _ _ => alt_nxt_ne_zero) l' s (right_ne_zero_of_mul h5) t ht
              omega
        have h7 : X.sepWord ep J P (r :: l ++ l') = P * X.word (r :: l) * X.sepWord ep J P l' :=
          sepWord_append hP ha hl h6
        change _ = -(P * (_ • X.word (r :: l))) * _
        rw [h7, List.length_append, pow_add]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, smul_neg, smul_smul]
        rw [← neg_smul]
        congr 1
        ring
  · refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) (hite _ hsX)
    rw [norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP1)

/-- **The alternating series.** If the paths of `X` with the epoch `a` have the same sum `H` for all `a < J`, then the
paths of `X.alt ep 0` with separators `P` have the sum `∑_{j ≤ J} (-P H) ^ j P`. -/
theorem alt_total (hX : X.Bounded) (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card R < 1) {P : Op V q} (hP : P * P = P)
    (hP1 : ‖P‖ ≤ 1) (hsame : ∀ r s, ep r ≠ ep s → X.nxt r s = 0) {J : ℕ} (hJ : ∀ r, ep r < J) {H : Op V q}
    (hH : ∀ a < J, (X.only ep a).sum ζ = H) :
    ∑' l, (X.alt ep 0).term (X.sepWord ep J P) ζ l = ∑ j ∈ range (J + 1), (-(P * H)) ^ j * P := by
  have key : ∀ k ≤ J, ∑' l, (X.alt ep (J - k)).term (X.sepWord ep J P) ζ l =
      ∑ j ∈ range (k + 1), (-(P * H)) ^ j * P := by
    intro k hk
    induction k with
    | zero =>
      rw [tsum_eq_single [] fun l hl => ?_]
      · rw [term_nil, sepWord_nil hP]
        simp
      · obtain ⟨r, l', rfl⟩ := List.exists_cons_of_ne_nil hl
        rw [term, coef_cons, show (X.alt ep (J - 0)).ini r = 0 from if_neg (by have := hJ r; omega), zero_mul, mul_zero,
          zero_smul]
    | succ k ih =>
      rw [alt_step hX hζ h1 hP hP1 hsame (show J - (k + 1) < J by omega), show J - (k + 1) + 1 = J - k by omega,
        ih (by omega), hH _ (by omega), Finset.sum_range_succ' _ (k + 1), pow_zero, Matrix.one_mul, sub_eq_add_neg,
        add_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [pow_succ', Matrix.mul_assoc (-(P * H)), Matrix.neg_mul]
  simpa using key J le_rfl

end Alt

/-! ### Other names of the records -/

section Reindex
variable {R R' V : Type*} {q : ℕ} [Fintype V] [DecidableEq V] [LinearOrder R] [LinearOrder R']
  {X : PathSum R V q} {Y : PathSum R' V q} {ζ : ℝ}

/-- **Other names of the records.** If `Y` restricts to `X` along a strictly monotone map, and all other paths of `Y` give
no contribution, the sums agree. -/
theorem total_reindex {φ : R → R'} (hφ : StrictMono φ) (h0 : ∀ r, Y.ini (φ r) = X.ini r)
    (h1 : ∀ r s, Y.nxt (φ r) (φ s) = X.nxt r s) (h2 : ∀ r, Y.fin (φ r) = X.fin r) (h3 : ∀ r, Y.op (φ r) = X.op r)
    (h4 : ∀ l : List R', Y.coef l ≠ 0 → (∀ r ∈ l, Y.op r ≠ 0) → ∀ r ∈ l, r ∈ Set.range φ) :
    Y.total ζ = X.total ζ := by
  rw [total, total, ← (List.map_injective_iff.mpr hφ.injective).tsum_eq (f := Y.term Y.word ζ) fun l hl => ?_]
  · refine tsum_congr fun l => ?_
    rw [term, term, List.length_map, coef_map X φ Y h0 h1 h2, X.word_map hφ Y fun r _ => h3 r]
  · have h5 : Y.coef l ≠ 0 := fun h => hl (by simp [term, h])
    have h6 : ∀ r ∈ l, Y.op r ≠ 0 := fun r hr h => hl (by simp [term, Y.word_eq_zero hr h])
    rw [Set.range_list_map]
    exact h4 l h5 h6

end Reindex

/-! ### Conjugation -/

section Conj
variable {R V : Type*} {q : ℕ} [Fintype V] [DecidableEq V]

/-- All operations conjugated by a unitary. -/
def conj (X : PathSum R V q) (U : Op V q) : PathSum R V q := { X with op := fun r => Uᴴ * X.op r * U }

variable {X : PathSum R V q} {U : Op V q} {ζ : ℝ}

theorem conj_coef (l : List R) : (X.conj U).coef l = X.coef l := by
  cases l with
  | nil => rfl
  | cons r l => exact congrArg (X.ini r * ·) (tail_congr (X.conj U) (Y := X) (p := fun _ => True) (fun _ _ _ _ => rfl)
      (fun _ _ => rfl) l r trivial fun _ _ => trivial)

theorem Bounded.conj (h : X.Bounded) (hU : U ∈ unitary (Op V q)) : (X.conj U).Bounded where
  ini := h.ini
  nxt := h.nxt
  fin := h.fin
  op r := by
    have h1 := LocalProjection.norm_unitary_le_one hU
    have h2 : ‖Uᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose U).trans_le h1
    refine (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans ?_) (norm_nonneg _) h1)
    exact mul_le_one₀ h2 (norm_nonneg _) (h.op r)

variable [LinearOrder R]

theorem conj_word (hU : U ∈ unitary (Op V q)) (l : List R) : (X.conj U).word l = Uᴴ * X.word l * U := by
  have h1 : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  have h2 : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have key : ∀ l : List R, (l.map fun r => Uᴴ * X.op r * U).prod = Uᴴ * (l.map X.op).prod * U := by
    intro l
    induction l with
    | nil => simp [h2]
    | cons r l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
      calc Uᴴ * X.op r * U * (Uᴴ * (l.map X.op).prod * U) = Uᴴ * X.op r * (U * Uᴴ) * (l.map X.op).prod * U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  exact key _

theorem conj_total [Fintype R] (hX : X.Bounded) (hζ : 0 ≤ ζ) (h1 : ζ * Fintype.card R < 1)
    (hU : U ∈ unitary (Op V q)) : (X.conj U).total ζ = Uᴴ * X.total ζ * U := by
  have hs := (hX.summable_norm_term hX.norm_word_le hζ h1).of_norm
  rw [total, total, ← hs.tsum_mul_left, ← (hs.mul_left Uᴴ).tsum_mul_right]
  refine tsum_congr fun l => ?_
  rw [term, term, conj_coef, conj_word hU, Matrix.mul_smul, Matrix.smul_mul]

end Conj

/-! ### Strings -/

section Strings
variable {V : Type*} {q b c e : ℕ}

/-- The string `u` followed by the string `r`. -/
def join (u : Rec e q) (r : Rec b q) : Rec (e + b) q := toLex (Fin.append (ofLex u) (ofLex r))

/-- The first `e` digits. -/
def fst (ρ : Rec (e + b) q) : Rec e q := toLex fun i => ofLex ρ (Fin.castAdd b i)

/-- The last `b` digits. -/
def snd (ρ : Rec (e + b) q) : Rec b q := toLex fun i => ofLex ρ (Fin.natAdd e i)

@[simp] theorem fst_join (u : Rec e q) (r : Rec b q) : fst (join u r) = u := by
  refine congrArg toLex (funext fun i => ?_)
  exact Fin.append_left (ofLex u) (ofLex r) i

@[simp] theorem snd_join (u : Rec e q) (r : Rec b q) : snd (join u r) = r := by
  refine congrArg toLex (funext fun i => ?_)
  exact Fin.append_right (ofLex u) (ofLex r) i

@[simp] theorem join_fst_snd (ρ : Rec (e + b) q) : join (fst ρ) (snd ρ) = ρ := by
  refine congrArg toLex (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact Fin.append_left _ _ i
  · exact Fin.append_right _ _ i

theorem join_lt_join_of_lt {u u' : Rec e q} (h : u < u') (r r' : Rec b q) : join u r < join u' r' := by
  obtain ⟨i, h1, h2⟩ := h
  refine ⟨Fin.castAdd b i, fun j hj => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j' : Fin e, Fin.castAdd b j' = j :=
      ⟨⟨j, (Fin.lt_def.mp hj).trans i.2⟩, Fin.ext rfl⟩
    exact (Fin.append_left _ _ j).trans ((h1 j (Fin.lt_def.mp hj)).trans (Fin.append_left _ _ j).symm)
  · show Fin.append (ofLex u) (ofLex r) (Fin.castAdd b i) < Fin.append (ofLex u') (ofLex r') (Fin.castAdd b i)
    rw [Fin.append_left, Fin.append_left]
    exact h2

theorem join_strictMono (u : Rec e q) : StrictMono (join u : Rec b q → Rec (e + b) q) := fun r r' h => by
  obtain ⟨i, h1, h2⟩ := h
  refine ⟨Fin.natAdd e i, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro _
      exact (Fin.append_left _ _ j).trans (Fin.append_left _ _ j).symm
    · intro hj
      have hj' : j < i := by
        have h3 : (Fin.natAdd e j : ℕ) < Fin.natAdd e i := hj
        rw [Fin.val_natAdd, Fin.val_natAdd] at h3
        exact Fin.lt_def.mpr (by omega)
      exact (Fin.append_right _ _ j).trans ((h1 j hj').trans (Fin.append_right _ _ j).symm)
  · show Fin.append (ofLex u) (ofLex r) (Fin.natAdd e i) < Fin.append (ofLex u) (ofLex r') (Fin.natAdd e i)
    rw [Fin.append_right, Fin.append_right]
    exact h2

theorem fst_monotone : Monotone (fst : Rec (e + b) q → Rec e q) := fun ρ ρ' h => by
  by_contra h'
  push Not at h'
  have := join_lt_join_of_lt h' (snd ρ') (snd ρ)
  rw [join_fst_snd, join_fst_snd] at this
  exact absurd h (not_le.mpr this)

/-- **Path sums under labels.** The first `e` digits of a record are a label, which is constant along a path. The other
digits are a record of the path sum of this label. -/
def glue (Xs : Rec e q → PathSum (Rec b q) V q) : PathSum (Rec (e + b) q) V q where
  ini ρ := (Xs (fst ρ)).ini (snd ρ)
  nxt ρ ρ' := if fst ρ = fst ρ' then (Xs (fst ρ)).nxt (snd ρ) (snd ρ') else 0
  fin ρ := (Xs (fst ρ)).fin (snd ρ)
  op ρ := (Xs (fst ρ)).op (snd ρ)

/-- **Further digits.** The records get `c` further digits at the end, which are a function of the record. The operation is
zero if these digits are wrong. -/
def append (X : PathSum (Rec b q) V q) (tl : Rec b q → Rec c q) : PathSum (Rec (b + c) q) V q where
  ini ρ := X.ini (fst ρ)
  nxt ρ ρ' := X.nxt (fst ρ) (fst ρ')
  fin ρ := X.fin (fst ρ)
  op ρ := if snd ρ = tl (fst ρ) then X.op (fst ρ) else 0

/-- The string of the complementary digits. -/
def flip (r : Rec b q) : Rec b q := toLex fun i => Fin.rev (ofLex r i)

@[simp] theorem flip_flip (r : Rec b q) : flip (flip r) = r := congrArg toLex (funext fun i => Fin.rev_rev _)

theorem flip_strictAnti : StrictAnti (flip : Rec b q → Rec b q) := fun r r' h => by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, fun j hj => (congrArg Fin.rev (h1 j hj)).symm, Fin.rev_lt_rev.mpr h2⟩

variable [Fintype V] [DecidableEq V]

/-- The adjoint operations. The digits are replaced by their complements, so the order of the operations is reversed. -/
def adj (X : PathSum (Rec b q) V q) : PathSum (Rec b q) V q where
  ini r := star (X.ini (flip r))
  nxt r s := star (X.nxt (flip r) (flip s))
  fin r := star (X.fin (flip r))
  op r := (X.op (flip r))ᴴ

variable {ζ : ℝ}

theorem Bounded.glue {Xs : Rec e q → PathSum (Rec b q) V q} (h : ∀ u, (Xs u).Bounded) : (glue Xs).Bounded where
  ini ρ := (h _).ini _
  nxt ρ ρ' := by
    change ‖if fst ρ = fst ρ' then (Xs (fst ρ)).nxt (snd ρ) (snd ρ') else 0‖ ≤ 1
    split_ifs
    · exact (h _).nxt _ _
    · simp
  fin ρ := (h _).fin _
  op ρ := (h _).op _

theorem Bounded.append {X : PathSum (Rec b q) V q} (h : X.Bounded) (tl : Rec b q → Rec c q) : (X.append tl).Bounded where
  ini ρ := h.ini _
  nxt ρ ρ' := h.nxt _ _
  fin ρ := h.fin _
  op ρ := by
    change ‖if snd ρ = tl (fst ρ) then X.op (fst ρ) else 0‖ ≤ 1
    split_ifs
    · exact h.op _
    · simp

theorem Bounded.adj {X : PathSum (Rec b q) V q} (h : X.Bounded) : X.adj.Bounded where
  ini r := (norm_star _).trans_le (h.ini _)
  nxt r s := (norm_star _).trans_le (h.nxt _ _)
  fin r := (norm_star _).trans_le (h.fin _)
  op r := (Matrix.l2_opNorm_conjTranspose _).trans_le (h.op _)

omit [Fintype V] [DecidableEq V] in
theorem glue_same (Xs : Rec e q → PathSum (Rec b q) V q) (ρ ρ' : Rec (e + b) q) (h : fst ρ ≠ fst ρ') :
    (glue Xs).nxt ρ ρ' = 0 := if_neg h

theorem glue_only_total (Xs : Rec e q → PathSum (Rec b q) V q) (u : Rec e q) :
    ((glue Xs).only fst u).total ζ = (Xs u).total ζ := by
  refine total_reindex (join_strictMono u) (fun r => ?_) (fun r s => ?_) (fun r => ?_) (fun r => ?_) fun l hl _ ρ hρ => ?_
  · change (if fst (join u r) = u then (Xs (fst (join u r))).ini (snd (join u r)) else 0) = _
    rw [if_pos (fst_join u r), fst_join, snd_join]
  · change (if fst (join u r) = fst (join u s) then (Xs (fst (join u r))).nxt (snd (join u r)) (snd (join u s)) else 0) = _
    rw [if_pos ((fst_join u r).trans (fst_join u s).symm), fst_join, snd_join, snd_join]
  · change (Xs (fst (join u r))).fin (snd (join u r)) = _
    rw [fst_join, snd_join]
  · change (Xs (fst (join u r))).op (snd (join u r)) = _
    rw [fst_join, snd_join]
  · rw [only_coef (glue_same Xs)] at hl
    have h1 : ∀ ρ ∈ l, fst ρ = u := by
      by_contra h
      exact hl (if_neg h)
    exact ⟨snd ρ, by rw [← h1 ρ hρ, join_fst_snd]⟩

theorem append_total (X : PathSum (Rec b q) V q) (tl : Rec b q → Rec c q) : (X.append tl).total ζ = X.total ζ := by
  refine total_reindex (φ := fun r => join r (tl r)) (fun r r' h => join_lt_join_of_lt h _ _) (fun r => ?_) (fun r s => ?_)
    (fun r => ?_) (fun r => ?_) fun l _ hl ρ hρ => ?_
  · exact congrArg X.ini (fst_join _ _)
  · exact congrArg₂ X.nxt (fst_join _ _) (fst_join _ _)
  · exact congrArg X.fin (fst_join _ _)
  · change (if snd (join r (tl r)) = tl (fst (join r (tl r))) then X.op (fst (join r (tl r))) else 0) = _
    rw [fst_join, snd_join, if_pos rfl]
  · have h1 : snd ρ = tl (fst ρ) := by
      by_contra h
      exact hl ρ hρ (if_neg h)
    exact ⟨fst ρ, by show join (fst ρ) (tl (fst ρ)) = ρ; rw [← h1, join_fst_snd]⟩

theorem adj_total (X : PathSum (Rec b q) V q) : X.adj.total ζ = (X.total ζ)ᴴ := by
  have h1 : Function.Bijective (List.map (flip : Rec b q → Rec b q)) := by
    refine ⟨List.map_injective_iff.mpr flip_strictAnti.injective, fun l => ⟨l.map flip, ?_⟩⟩
    rw [List.map_map, show (flip ∘ flip : Rec b q → Rec b q) = id from funext flip_flip, List.map_id]
  have h2 : ∀ (l : List (Rec b q)) r, X.adj.tail (flip r) (l.map flip) = star (X.tail r l) := by
    intro l
    induction l with
    | nil => intro r; exact congrArg star (congrArg X.fin (flip_flip r))
    | cons s l ih =>
      intro r
      rw [List.map_cons, tail_cons, tail_cons, ih s, star_mul']
      exact congrArg (· * _) (congrArg star (congrArg₂ X.nxt (flip_flip r) (flip_flip s)))
  have h3 : ∀ l : List (Rec b q), X.adj.coef (l.map flip) = star (X.coef l) := by
    intro l
    cases l with
    | nil => simp
    | cons r l =>
      rw [List.map_cons, coef_cons, coef_cons, h2, star_mul']
      exact congrArg (· * _) (congrArg star (congrArg X.ini (flip_flip r)))
  rw [total, total, Matrix.conjTranspose_tsum, ← (Equiv.ofBijective _ h1).tsum_eq]
  refine tsum_congr fun l => ?_
  change X.adj.term X.adj.word ζ (l.map flip) = _
  rw [term, term, h3, List.length_map, Matrix.conjTranspose_smul, star_mul', star_pow,
    X.word_map_adjoint flip_strictAnti X.adj fun r _ => congrArg (fun r => (X.op r)ᴴ) (flip_flip r)]
  rw [Complex.star_def, Complex.conj_ofReal]

end Strings

/-! ### Encodings of abstract records -/

section Encode
variable {R V : Type*} {q b : ℕ} [LinearOrder R]

open Classical in
/-- **Encoding of abstract records.** A path sum on any linearly ordered type of records, transported to strings of
digits along an order embedding. Strings that encode no record have the coefficients and the operation zero. -/
def encode (X : PathSum R V q) (φ : R ↪o Rec b q) : PathSum (Rec b q) V q where
  ini ρ := if h : ∃ r, φ r = ρ then X.ini h.choose else 0
  nxt ρ σ := if h : (∃ r, φ r = ρ) ∧ ∃ s, φ s = σ then X.nxt h.1.choose h.2.choose else 0
  fin ρ := if h : ∃ r, φ r = ρ then X.fin h.choose else 0
  op ρ := if h : ∃ r, φ r = ρ then X.op h.choose else 0

variable (X : PathSum R V q) (φ : R ↪o Rec b q)

theorem encode_choose {ρ : Rec b q} (h : ∃ r, φ r = ρ) {r : R} (hr : φ r = ρ) : h.choose = r :=
  φ.injective (h.choose_spec.trans hr.symm)

@[simp] theorem encode_ini (r : R) : (X.encode φ).ini (φ r) = X.ini r := by
  have h : ∃ s, φ s = φ r := ⟨r, rfl⟩
  simp only [encode, dif_pos h, encode_choose φ h rfl]

@[simp] theorem encode_nxt (r s : R) : (X.encode φ).nxt (φ r) (φ s) = X.nxt r s := by
  have h : (∃ r', φ r' = φ r) ∧ ∃ s', φ s' = φ s := ⟨⟨r, rfl⟩, ⟨s, rfl⟩⟩
  simp only [encode, dif_pos h, encode_choose φ h.1 rfl, encode_choose φ h.2 rfl]

@[simp] theorem encode_fin (r : R) : (X.encode φ).fin (φ r) = X.fin r := by
  have h : ∃ s, φ s = φ r := ⟨r, rfl⟩
  simp only [encode, dif_pos h, encode_choose φ h rfl]

@[simp] theorem encode_op (r : R) : (X.encode φ).op (φ r) = X.op r := by
  have h : ∃ s, φ s = φ r := ⟨r, rfl⟩
  simp only [encode, dif_pos h, encode_choose φ h rfl]

theorem encode_op_eq_zero {ρ : Rec b q} (h : ∀ r, φ r ≠ ρ) : (X.encode φ).op ρ = 0 :=
  dif_neg fun ⟨r, hr⟩ => h r hr

theorem encode_ini_eq_zero {ρ : Rec b q} (h : ∀ r, φ r ≠ ρ) : (X.encode φ).ini ρ = 0 :=
  dif_neg fun ⟨r, hr⟩ => h r hr

theorem encode_fin_eq_zero {ρ : Rec b q} (h : ∀ r, φ r ≠ ρ) : (X.encode φ).fin ρ = 0 :=
  dif_neg fun ⟨r, hr⟩ => h r hr

theorem encode_nxt_eq_zero {ρ σ : Rec b q} (h : ¬ ((∃ r, φ r = ρ) ∧ ∃ s, φ s = σ)) : (X.encode φ).nxt ρ σ = 0 :=
  dif_neg h

theorem encode_only {I : Type*} [DecidableEq I] (gid : Rec b q → I) (γ : I) :
    (X.encode φ).only gid γ = (X.only (fun r => gid (φ r)) γ).encode φ := by
  classical
  have e : ∀ ρ, (∃ r, φ r = ρ) → ∀ h : ∃ r, φ r = ρ, gid ρ = gid (φ h.choose) := fun ρ _ h =>
    congrArg gid h.choose_spec.symm
  cases X
  simp only [only, encode]
  congr 1
  funext ρ
  by_cases h : ∃ r, φ r = ρ
  · rw [dif_pos h, dif_pos h, e ρ h h]
  · rw [dif_neg h, dif_neg h, ite_self]

variable [Fintype V] [DecidableEq V] {X} {ζ : ℝ}

theorem Bounded.encode (h : X.Bounded) : (X.encode φ).Bounded where
  ini ρ := by
    by_cases hρ : ∃ r, φ r = ρ
    · obtain ⟨r, rfl⟩ := hρ; rw [encode_ini]; exact h.ini r
    · rw [encode_ini_eq_zero X φ fun r hr => hρ ⟨r, hr⟩, norm_zero]; exact zero_le_one
  nxt ρ σ := by
    by_cases hρ : (∃ r, φ r = ρ) ∧ ∃ s, φ s = σ
    · obtain ⟨⟨r, rfl⟩, ⟨s, rfl⟩⟩ := hρ; rw [encode_nxt]; exact h.nxt r s
    · rw [encode_nxt_eq_zero X φ hρ, norm_zero]; exact zero_le_one
  fin ρ := by
    by_cases hρ : ∃ r, φ r = ρ
    · obtain ⟨r, rfl⟩ := hρ; rw [encode_fin]; exact h.fin r
    · rw [encode_fin_eq_zero X φ fun r hr => hρ ⟨r, hr⟩, norm_zero]; exact zero_le_one
  op ρ := by
    by_cases hρ : ∃ r, φ r = ρ
    · obtain ⟨r, rfl⟩ := hρ; rw [encode_op]; exact h.op r
    · rw [encode_op_eq_zero X φ fun r hr => hρ ⟨r, hr⟩, norm_zero]; exact zero_le_one

/-- **The sum over the encoded paths** is the sum over the abstract paths. -/
theorem total_encode : (X.encode φ).total ζ = X.total ζ := by
  refine total_reindex φ.strictMono (encode_ini X φ) (encode_nxt X φ) (encode_fin X φ) (encode_op X φ)
    fun l _ hl ρ hρ => ?_
  by_contra h
  exact hl ρ hρ (encode_op_eq_zero X φ fun r hr => h ⟨r, hr⟩)

/-- The same for the nonempty paths of one label. -/
theorem sum_only_encode [Fintype R] (hX : X.Bounded) (hζ : 0 ≤ ζ) (h1 : ζ * q ^ b < 1) {I : Type*} [DecidableEq I]
    (gid : Rec b q → I) (γ : I) :
    ((X.encode φ).only gid γ).sum ζ = (X.only (fun r => gid (φ r)) γ).sum ζ := by
  have hcard : (Fintype.card R : ℝ) ≤ q ^ b := by
    have := Fintype.card_le_of_injective φ φ.injective
    rw [Fintype.card_lex, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast this
  have h2 : ζ * Fintype.card R < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcard hζ) h1
  have h3 : ζ * Fintype.card (Rec b q) < 1 := by
    rw [Fintype.card_lex, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact_mod_cast h1
  have e1 := ((hX.only (fun r => gid (φ r)) γ).encode φ).total_eq hζ h3
  have e2 := (hX.only (fun r => gid (φ r)) γ).total_eq hζ h2
  rw [encode_only, ← add_right_inj (1 : Op V q), ← e1, ← e2, total_encode]

end Encode

/-! ### Weights -/

section Scale
variable {R V : Type*} {q : ℕ}

/-- Every record gets the factor `c`, in the first coefficient and in the factors between records. -/
def scale (X : PathSum R V q) (c : ℂ) : PathSum R V q :=
  { X with ini := fun r => c * X.ini r, nxt := fun r s => c * X.nxt r s }

variable {X : PathSum R V q} {c : ℂ}

theorem tail_scale : ∀ (l : List R) (r : R), (X.scale c).tail r l = c ^ l.length * X.tail r l
  | [], r => by simp [scale, tail]
  | s :: l, r => by
    rw [tail_cons, tail_cons, tail_scale l s, List.length_cons, pow_succ]
    change c * X.nxt r s * (c ^ l.length * X.tail s l) = _
    ring

theorem coef_scale (l : List R) : (X.scale c).coef l = c ^ l.length * X.coef l := by
  cases l with
  | nil => simp
  | cons r l =>
    rw [coef_cons, coef_cons, tail_scale, List.length_cons, pow_succ]
    change c * X.ini r * (c ^ l.length * X.tail r l) = _
    ring

variable [Fintype V] [DecidableEq V]

theorem Bounded.scale (h : X.Bounded) (hc : ‖c‖ ≤ 1) : (X.scale c).Bounded where
  ini r := by
    change ‖c * X.ini r‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) (h.ini r)
  nxt r s := by
    change ‖c * X.nxt r s‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) (h.nxt r s)
  fin := h.fin
  op := h.op

variable [LinearOrder R]

/-- A factor `c ≥ 0` for every record is a change of the weight. -/
theorem total_scale {c : ℝ} (ζ : ℝ) : (X.scale c).total ζ = X.total (ζ * c) := by
  refine tsum_congr fun l => ?_
  rw [term, term, coef_scale]
  change (((ζ : ℂ) ^ l.length * ((c : ℂ) ^ l.length * X.coef l)) • X.word l) = _
  rw [Complex.ofReal_mul, mul_pow, mul_assoc]

theorem only_scale {I : Type*} [DecidableEq I] (gid : R → I) (γ : I) :
    (X.scale c).only gid γ = (X.only gid γ).scale c := by
  cases X
  simp only [only, scale]
  congr 1
  funext r
  split_ifs <;> simp

end Scale

end PathSum

end GibbsDepth
