import GibbsDepth.PatchVisitGram

/-!
# One visit on a patch: the order of vanishing of the Gram difference

The graded Gram matrices of the new and of the old columns of a visit agree up to `O(t ^ n₀)`.

* `exists_words`, `exists_gram_words`: the graded product and its Gram matrix are sums of words of gates with
  the prefactors `t ^ (degree)`.
* `card_pair_sites`, `siteBound_le`: a word of degree below `a X` meets few storage sites.
* `isBigO_seed_average`, `exists_juntas`: the average over the old seed is the mean under the product law of
  the labels, up to `O(t ^ n₀)`, since every coefficient below `n₀` is a sum of functions of few labels.
* `isBigO_old_gram`: the Gram matrix of the old columns, collected with the amplitudes `√C_t` and a character
  of the old seed, is the one that is expected for the new densities and the new product.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset Asymptotics Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

namespace GibbsDepth
namespace PatchVisit
open Transport ProductLaws LocalReplacement ExactCodes GradedTransport GradedGram CircuitVisits CodeBlocks
  WordPhase QuantumCode

/-! ### The graded product as a sum of words -/

section Words
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {E : Type*} (gate : E → Gate V q) (len : E → ℕ)
    (X : ℕ)

/-- The total degree of a word of gates. -/
def wdeg (w : List E) : ℕ := (w.map (deg X len)).sum

/-- The union of the supports of the gates of a word. -/
def wsupp (w : List E) : Finset V := w.foldr (fun e Z => (gate e).supp ∪ Z) ∅

/-- **The graded product is a sum of words.** The word of a sublist has the total degree of its gates, and is
supported on the union of their supports. -/
theorem exists_words (l : List E) : ∃ (ι : Type) (_ : Fintype ι) (w : ι → List E) (A : ι → Op V q),
    (∀ i, (w i).Sublist l ∧ SupportedOn (wsupp gate (w i)) (A i)) ∧
      ∀ t : ℂ, gopT gate len X l t = ∑ i, t ^ wdeg len X (w i) • A i := by
  induction l with
  | nil => exact ⟨Unit, inferInstance, fun _ => [], fun _ => 1, fun _ =>
    ⟨List.Sublist.refl _, SupportedOn.one _⟩,
      fun t => by simp [gopT, wdeg]⟩
  | cons e l ih =>
    obtain ⟨ι, _, w, A, h1, h2⟩ := ih
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim w fun i => e :: w i,
      Sum.elim A fun i => ((gate e).op - 1) * A i, ?_, fun t => ?_⟩
    · rintro (i | i)
      · exact ⟨(h1 i).1.trans (List.sublist_cons_self _ _), (h1 i).2⟩
      · refine ⟨(h1 i).1.cons_cons e, ?_⟩
        have h3 : SupportedOn (gate e).supp ((gate e).op - 1) := (gate e).supp_op.sub (SupportedOn.one _)
        exact (h3.mono subset_union_left).mul ((h1 i).2.mono subset_union_right)
    · have h3 : gopT gate len X (e :: l) t =
          (1 + t ^ deg X len e • ((gate e).op - 1)) * gopT gate len X l t := by
        rw [gopT, List.map_cons, List.prod_cons]; rfl
      rw [h3, h2, Fintype.sum_sum_type, Matrix.add_mul, Matrix.one_mul]
      congr 1
      rw [Matrix.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [Sum.elim_inr]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, wdeg, wdeg, List.map_cons, List.sum_cons, pow_add]

/-- The graded Gram matrix as a sum of words: a word for the bra and one for the ket. -/
theorem exists_gram_words (l : List E) : ∃ (ι : Type) (_ : Fintype ι) (w w' : ι → List E) (A : ι → Op V q),
    (∀ i, (w i).Sublist l ∧ (w' i).Sublist l ∧ SupportedOn (wsupp gate (w i) ∪ wsupp gate (w' i)) (A i)) ∧
      ∀ t : ℂ, gramT gate len X l t = ∑ i, t ^ (wdeg len X (w i) + wdeg len X (w' i)) • A i := by
  obtain ⟨ι, _, w, A, h1, h2⟩ := exists_words gate len X l
  refine ⟨ι × ι, inferInstance, fun p => w p.1, fun p => w p.2, fun p => (A p.1)ᴴ * A p.2, fun p =>
    ⟨(h1 p.1).1, (h1 p.2).1, ((h1 p.1).2.conjTranspose.mono subset_union_left).mul
      ((h1 p.2).2.mono subset_union_right)⟩, fun t => ?_⟩
  rw [gramT, h2, h2, conjTranspose_sum, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, star_pow, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]

end Words

/-! ### The storage sites that a word meets -/

section Count
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {E : Type*} {dist : V → V → ℕ} {C c : ℝ} {X y₀ : ℕ}
  {gate : E → Gate V q} {len : E → ℕ} {l : List E} {I : Finset V} {U : Finset I}

/-- The bound for the number of the storage sites in the supports of gates of total degree `D`. -/
def siteBound (C : ℝ) (X y₀ : ℕ) (D : ℝ) : ℝ :=
  2 * C ^ 2 * D ^ 2 / y₀ ^ 2 + (2 * C ^ 2 * (X : ℝ) ^ (1 / 4 : ℝ) / y₀ ^ 2 + 18) * D

theorem siteBound_add_le (C : ℝ) (X y₀ : ℕ) {D D' : ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D') :
    siteBound C X y₀ D + siteBound C X y₀ D' ≤ siteBound C X y₀ (D + D') := by
  have h1 : 0 ≤ 2 * C ^ 2 * (2 * D * D') / (y₀ : ℝ) ^ 2 := by positivity
  have h2 : siteBound C X y₀ (D + D') = siteBound C X y₀ D + siteBound C X y₀ D' +
      2 * C ^ 2 * (2 * D * D') / (y₀ : ℝ) ^ 2 := by rw [siteBound, siteBound, siteBound]; ring
  linarith

/-- **One gate.** The support of a gate lies in a ball, and it meets few storage sites. -/
theorem card_gate_sites (hC : 1 ≤ C) (H : WeakList dist C c X gate len l)
    (hs : ∀ (x : V) (r : ℕ), #(U.filter fun u : I => dist x u ≤ r) ≤ (r / y₀ + 3) ^ 2) {e : E} (he : e ∈ l) :
    (#((gate e).supp.subtype (· ∈ I) ∩ U) : ℝ) ≤ siteBound C X y₀ (deg X len e) := by
  have hC0 : 0 ≤ C := by linarith
  rcases (gate e).supp.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · have h1 : (gate e).supp.subtype (· ∈ I) ∩ U = ∅ := by rw [h0]; ext y; simp
    rw [h1, card_empty, Nat.cast_zero, siteBound]
    positivity
  set m : ℝ := max ((X : ℝ) ^ (1 / 8 : ℝ)) (len e) with hm
  have hm0 : 0 ≤ m := le_max_of_le_right (Nat.cast_nonneg _)
  have hCm : 0 ≤ C * m := mul_nonneg hC0 hm0
  -- the ball
  have h1 : (gate e).supp.subtype (· ∈ I) ∩ U ⊆ U.filter fun u : I => dist x u ≤ ⌊C * m⌋₊ := fun u hu => by
    rw [mem_inter, mem_subtype] at hu
    refine mem_filter.mpr ⟨hu.2, Nat.le_floor ?_⟩
    have h2 := H.cone_subset (len e) (H.len_pos e he) [e] (List.singleton_sublist.mpr he)
      (fun e' he' => by rw [List.mem_singleton.mp he']) {x}
    have h3 : (u : V) ∈ cone ([e].map gate) {x} := by
      rw [List.map_cons, List.map_nil, cone, if_neg (not_disjoint_iff.mpr ⟨x, hx, mem_singleton_self x⟩),
        cone]
      exact mem_union_right _ hu.1
    obtain ⟨y, hy, h4⟩ := mem_near.mp (h2 h3)
    rwa [mem_singleton.mp hy] at h4
  have h2 : (#((gate e).supp.subtype (· ∈ I) ∩ U) : ℝ) ≤ (C * m / y₀ + 3) ^ 2 := by
    have h3 : (#((gate e).supp.subtype (· ∈ I) ∩ U) : ℝ) ≤ (((⌊C * m⌋₊ / y₀ : ℕ) : ℝ) + 3) ^ 2 := by
      exact_mod_cast (card_le_card h1).trans (hs x _)
    refine h3.trans (pow_le_pow_left₀ (by positivity) (add_le_add_left ?_ 3) 2)
    refine Nat.cast_div_le.trans ?_
    exact div_le_div_of_nonneg_right (Nat.floor_le hCm) (Nat.cast_nonneg _)
  have h3 : (C * m / y₀ + 3) ^ 2 ≤ 2 * C ^ 2 * m ^ 2 / y₀ ^ 2 + 18 := by
    have h4 : 0 ≤ (C * m / y₀ - 3) ^ 2 := sq_nonneg _
    have h5 : 2 * C ^ 2 * m ^ 2 / (y₀ : ℝ) ^ 2 = 2 * (C * m / y₀) ^ 2 := by
      rw [div_pow, mul_pow]; ring
    rw [h5]
    nlinarith
  refine h2.trans (h3.trans ?_)
  have hX0 : 0 ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by positivity
  by_cases hshort : (len e : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ)
  · have h4 : m = (X : ℝ) ^ (1 / 8 : ℝ) := max_eq_left hshort.le
    have h5 : m ^ 2 = (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    rw [deg, if_pos hshort, siteBound, h5, Nat.cast_one]
    have h6 : 0 ≤ 2 * C ^ 2 * (1 : ℝ) ^ 2 / (y₀ : ℝ) ^ 2 := by positivity
    linarith
  · have h4 : m = len e := max_eq_right (not_lt.mp hshort)
    have h5 : (1 : ℝ) ≤ len e := by exact_mod_cast H.len_pos e he
    rw [deg, if_neg hshort, siteBound, h4]
    have h6 : 0 ≤ 2 * C ^ 2 * (X : ℝ) ^ (1 / 4 : ℝ) / (y₀ : ℝ) ^ 2 * len e := by positivity
    nlinarith

/-- **A word.** The supports of the gates of a word of total degree `D` meet at most `siteBound D` storage
sites. -/
theorem card_word_sites (hC : 1 ≤ C) (H : WeakList dist C c X gate len l)
    (hs : ∀ (x : V) (r : ℕ), #(U.filter fun u : I => dist x u ≤ r) ≤ (r / y₀ + 3) ^ 2) :
    ∀ w : List E, (∀ e ∈ w, e ∈ l) →
      (#((wsupp gate w).subtype (· ∈ I) ∩ U) : ℝ) ≤ siteBound C X y₀ (wdeg len X w) := by
  intro w
  induction w with
  | nil =>
    intro _
    have h1 : (wsupp gate ([] : List E)).subtype (· ∈ I) ∩ U = ∅ := by ext y; simp [wsupp]
    rw [h1, card_empty, wdeg, List.map_nil, List.sum_nil, siteBound]
    simp
  | cons e w ih =>
    intro hw
    have h1 : (wsupp gate (e :: w)).subtype (· ∈ I) ∩ U ⊆
        ((gate e).supp.subtype (· ∈ I) ∩ U) ∪ ((wsupp gate w).subtype (· ∈ I) ∩ U) := fun u hu => by
      rw [mem_inter, mem_subtype] at hu
      rcases mem_union.mp (show (u : V) ∈ (gate e).supp ∪ wsupp gate w from hu.1) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_subtype.mpr h, hu.2⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_subtype.mpr h, hu.2⟩)
    have h2 : (#((wsupp gate (e :: w)).subtype (· ∈ I) ∩ U) : ℝ) ≤
        #((gate e).supp.subtype (· ∈ I) ∩ U) + #((wsupp gate w).subtype (· ∈ I) ∩ U) := by
      exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    refine h2.trans ((add_le_add (card_gate_sites hC H hs (hw e List.mem_cons_self))
      (ih fun e' he' => hw e' (List.mem_cons_of_mem _ he'))).trans
        ((siteBound_add_le C X y₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_))
    rw [wdeg, wdeg, List.map_cons, List.sum_cons, Nat.cast_add]

/-- The two words of an entry of the Gram matrix. -/
theorem card_pair_sites (hC : 1 ≤ C) (H : WeakList dist C c X gate len l)
    (hs : ∀ (x : V) (r : ℕ), #(U.filter fun u : I => dist x u ≤ r) ≤ (r / y₀ + 3) ^ 2) {w w' : List E}
    (hw : ∀ e ∈ w, e ∈ l) (hw' : ∀ e ∈ w', e ∈ l) :
    (#((wsupp gate w ∪ wsupp gate w').subtype (· ∈ I) ∩ U) : ℝ) ≤
      siteBound C X y₀ ((wdeg len X w + wdeg len X w' : ℕ) : ℝ) := by
  have h1 : (wsupp gate w ∪ wsupp gate w').subtype (· ∈ I) ∩ U ⊆
      ((wsupp gate w).subtype (· ∈ I) ∩ U) ∪ ((wsupp gate w').subtype (· ∈ I) ∩ U) := fun u hu => by
    rw [mem_inter, mem_subtype] at hu
    rcases mem_union.mp hu.1 with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_subtype.mpr h, hu.2⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_subtype.mpr h, hu.2⟩)
  have h2 : (#((wsupp gate w ∪ wsupp gate w').subtype (· ∈ I) ∩ U) : ℝ) ≤
      #((wsupp gate w).subtype (· ∈ I) ∩ U) + #((wsupp gate w').subtype (· ∈ I) ∩ U) := by
    exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
  refine h2.trans ((add_le_add (card_word_sites hC H hs w hw) (card_word_sites hC H hs w' hw')).trans
    ((siteBound_add_le C X y₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_))
  rw [Nat.cast_add]

/-- **Words of small degree meet few storage sites.** The order `a X` is small for `κ₀`. -/
theorem siteBound_le {κ₀ a D : ℝ} (hκ : 0 < κ₀) (ha : 0 ≤ a) (ha1 : a ≤ 1) (haC : 9 * C ^ 2 * a ^ 2 ≤ κ₀)
    (hy : 1 ≤ y₀) (hyX : y₀ ^ 4 ≤ X) (hX1 : 8 * C ^ 2 / κ₀ ≤ (X : ℝ) ^ (3 / 4 : ℝ))
    (hX2 : 72 / κ₀ ≤ (X : ℝ) ^ (1 / 2 : ℝ)) (hD : 0 ≤ D) (hDa : D ≤ a * X) :
    siteBound C X y₀ D ≤ κ₀ * ((X : ℝ) / y₀) ^ 2 := by
  have hy0 : (0 : ℝ) < y₀ := by exact_mod_cast hy
  have hX : (0 : ℝ) < X := by
    have : 1 ≤ y₀ ^ 4 := Nat.one_le_pow _ _ hy
    exact_mod_cast this.trans hyX
  have hDX : D ≤ X := hDa.trans (mul_le_of_le_one_left hX.le ha1)
  -- `y₀ ^ 2 ≤ X ^ (1/2)`
  have hy2 : (y₀ : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((y₀ : ℝ) ^ 4) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hyX) (by norm_num)
    refine le_trans (le_of_eq ?_) h1
    rw [← Real.rpow_natCast (y₀ : ℝ) 4, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast]
    norm_num
  have h1 : 2 * C ^ 2 * D ^ 2 ≤ κ₀ / 2 * X ^ 2 := by
    have h2 : D ^ 2 ≤ a ^ 2 * X ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hD hDa 2
    have h3 : 0 ≤ (X : ℝ) ^ 2 := by positivity
    have h4 : 0 ≤ C ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h2 h4, mul_le_mul_of_nonneg_right haC h3]
  have h2 : 2 * C ^ 2 * (X : ℝ) ^ (1 / 4 : ℝ) * D ≤ κ₀ / 4 * X ^ 2 := by
    have h3 : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) = X := by
      rw [← Real.rpow_add hX]; norm_num
    have h4 : 8 * C ^ 2 ≤ κ₀ * (X : ℝ) ^ (3 / 4 : ℝ) := by
      have h := (div_le_iff₀ hκ).mp hX1
      linarith
    have h5 : 0 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have h6 : 8 * C ^ 2 * (X : ℝ) ^ (1 / 4 : ℝ) ≤ κ₀ * X := by
      calc 8 * C ^ 2 * (X : ℝ) ^ (1 / 4 : ℝ) ≤ κ₀ * (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h4 h5
        _ = κ₀ * X := by rw [mul_assoc, mul_comm ((X : ℝ) ^ (3 / 4 : ℝ)), h3]
    have h7 : 8 * C ^ 2 * (X : ℝ) ^ (1 / 4 : ℝ) * D ≤ κ₀ * X * X :=
      mul_le_mul h6 hDX hD (by positivity)
    nlinarith
  have h3 : 18 * D * (y₀ : ℝ) ^ 2 ≤ κ₀ / 4 * X ^ 2 := by
    have h4 : 72 ≤ κ₀ * (X : ℝ) ^ (1 / 2 : ℝ) := by linarith [(div_le_iff₀ hκ).mp hX2]
    have h5 : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add hX]; norm_num
    have h6 : 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have h7 : 72 * (y₀ : ℝ) ^ 2 ≤ κ₀ * X := by
      calc 72 * (y₀ : ℝ) ^ 2 ≤ κ₀ * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul h4 hy2 (by positivity) (by positivity)
        _ = κ₀ * X := by rw [mul_assoc, h5]
    have h8 : D * (72 * (y₀ : ℝ) ^ 2) ≤ X * (κ₀ * X) := mul_le_mul hDX h7 (by positivity) hX.le
    nlinarith
  have hy2' : (0 : ℝ) < (y₀ : ℝ) ^ 2 := by positivity
  have h4 : siteBound C X y₀ D =
      (2 * C ^ 2 * D ^ 2 + 2 * C ^ 2 * (X : ℝ) ^ (1 / 4 : ℝ) * D + 18 * D * (y₀ : ℝ) ^ 2) / (y₀ : ℝ) ^ 2 := by
    rw [siteBound]; field_simp; ring
  rw [h4, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hy2'.le

end Count

/-! ### The average over the old seed, up to a high order -/

section Average
variable {I : Type*} [Fintype I] [DecidableEq I] {q m k : ℕ} [NeZero q] {S : Type*} [Fintype S]
  [DecidableEq S]

/-- **The average of a polynomial over the seeds.** If the coefficients below the order `n₀` are sums of
functions of at most `k` labels, then the average over the seeds is the mean under the product law, up to
`O(t ^ n₀)`. -/
theorem isBigO_seed_average {Mg : I → Matrix (Fin (m + 2)) S (ZMod q)} (hM : SmallUniform k Mg)
    (a : I → Fin q × Fin q) (s : I → Fin (m + 2) → ZMod q) {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (T : ι → Finset I) (g : ι → (I → Fin q × Fin q) → ℂ)
    (hg : ∀ i w w', (∀ x ∈ T i, w x = w' x) → g i w = g i w') {n₀ : ℕ} (hk : ∀ i, n i < n₀ → #(T i) ≤ k) :
    (fun t : ℂ => ((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q, ∑ i, t ^ n i * g i (shortLabel Mg a l s) -
      ∑ w, (plaw q m a w : ℂ) * ∑ i, t ^ n i * g i w) =O[𝓝 0] fun t => t ^ n₀ := by
  have h1 : ∀ t : ℂ, ((q : ℂ) ^ Fintype.card S)⁻¹ *
      ∑ l : S → ZMod q, ∑ i, t ^ n i * g i (shortLabel Mg a l s) -
      ∑ w, (plaw q m a w : ℂ) * ∑ i, t ^ n i * g i w = ∑ i, t ^ n i *
        (((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q, g i (shortLabel Mg a l s) -
          ∑ w, (plaw q m a w : ℂ) * g i w) := fun t => by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    · rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
    · rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun w _ => by ring
  simp only [h1]
  refine IsBigO.sum fun i _ => ?_
  by_cases hi : n i < n₀
  · have h2 := average_seed_eq hM a s (hk i hi) (g i) (hg i)
    simp only [h2, sub_self, mul_zero]
    exact isBigO_zero _ _
  · refine (IsBigO.of_bound ‖((q : ℂ) ^ Fintype.card S)⁻¹ * ∑ l : S → ZMod q, g i (shortLabel Mg a l s) -
      ∑ w, (plaw q m a w : ℂ) * g i w‖ (Eventually.of_forall fun t => ?_)).trans
        (isBigO_pow_pow (not_lt.mp hi))
    rw [norm_mul, mul_comm]

/-- A product of sums of one-site operators. -/
theorem productOp_add_sum (A B : I → Matrix (Fin q) (Fin q) ℂ) :
    productOp (fun x => A x + B x) = ∑ T : Finset I, productOp fun x => if x ∈ T then B x else A x := by
  ext i j
  rw [Matrix.sum_apply, productOp_apply]
  have h2 : ∀ x, (A x + B x) (i x) (j x) = B x (i x) (j x) + A x (i x) (j x) := fun x => add_comm _ _
  simp only [h2]
  rw [Fintype.prod_add]
  refine sum_congr rfl fun T _ => ?_
  rw [productOp_apply, ← prod_mul_prod_compl T fun x => (if x ∈ T then B x else A x) (i x) (j x)]
  congr 1
  · exact prod_congr rfl fun x hx => by rw [if_pos hx]
  · exact prod_congr rfl fun x hx => by rw [if_neg (mem_compl.mp hx)]

/-- The expansion of a graded product density. Every label comes with a factor `t ^ 2`. -/
theorem productOp_graded (P D : I → Matrix (Fin q) (Fin q) ℂ) (t : ℂ) :
    productOp (fun x => P x + t ^ 2 • D x) =
      ∑ T : Finset I, t ^ (2 * #T) • productOp fun x => if x ∈ T then D x else P x := by
  rw [productOp_add_sum]
  refine sum_congr rfl fun T _ => ?_
  have h1 : (fun x => if x ∈ T then t ^ 2 • D x else P x) =
      fun x => (if x ∈ T then t ^ 2 else 1) • if x ∈ T then D x else P x := funext fun x => by
    split_ifs <;> simp
  rw [h1, productOp_smul', prod_ite_mem, univ_inter, prod_const, ← pow_mul]

/-- **The stored coordinates times a test are polynomials of juntas.** Let the coefficient of `t ^ n` in
`C_t(w)` be a sum of functions of at most `n + r` labels. Then the coefficient of `t ^ n` in `C_t(w) Tr
(ξ_t(w) W_t)` is one too, for the graded product densities `ξ_t(w) = P + t² D(w)` and a polynomial `W_t`. -/
theorem exists_juntas {I : Type} [Fintype I] [DecidableEq I] {N r : ℕ} {Cw : (I → Fin q × Fin q) → ℕ → ℂ}
    (hC : ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (Tl : ι → Finset I) (f : ι → (I → Fin q × Fin q) → ℂ),
      (∀ i, #(Tl i) ≤ n + r ∧ ∀ w w', (∀ x ∈ Tl i, w x = w' x) → f i w = f i w') ∧ ∀ w, Cw w n = ∑ i, f i w)
    (P : I → Matrix (Fin q) (Fin q) ℂ) (D : I → Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ) {J : Type}
    [Fintype J] (nJ : J → ℕ) (B : J → Op I q) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (T : ι → Finset I) (g : ι → (I → Fin q × Fin q) → ℂ),
      (∀ i w w', (∀ x ∈ T i, w x = w' x) → g i w = g i w') ∧ (∀ i, #(T i) ≤ n i + r) ∧
      ∀ (t : ℂ) w, evalP N (Cw w) t * trace (productOp (fun x => P x + t ^ 2 • D x (w x)) *
        ∑ j, t ^ nJ j • B j) = ∑ i, t ^ n i * g i w := by
  choose κ hκ Tl f h1 h2 using hC
  refine ⟨(Σ n : Fin N, κ n) × (Finset I × J), inferInstance, fun p => p.1.1 + 2 * #p.2.1 + nJ p.2.2,
    fun p => Tl p.1.1 p.1.2 ∪ p.2.1, fun p w => f p.1.1 p.1.2 w *
      trace (productOp (fun x => if x ∈ p.2.1 then D x (w x) else P x) * B p.2.2), ?_, ?_, ?_⟩
  · rintro ⟨⟨n, i⟩, A, j⟩ w w' h
    dsimp only at h ⊢
    rw [(h1 n i).2 w w' fun x hx => h x (mem_union_left _ hx)]
    congr 4
    funext x
    split_ifs with hx
    · rw [h x (mem_union_right _ hx)]
    · rfl
  · rintro ⟨⟨n, i⟩, A, j⟩
    dsimp only
    have h3 := (h1 n i).1
    have h4 := card_union_le (Tl n i) A
    omega
  · intro t w
    rw [productOp_graded, evalP, Fintype.sum_prod_type, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
      (fun n => t ^ n • Cw w n), Finset.sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [h2, smul_sum, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.sum_mul, trace_sum, mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun A _ => ?_
    rw [Matrix.mul_sum, trace_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      pow_add,
      pow_add]
    ring

end Average

/-! ### The Gram matrix of the collected old columns -/

section OldGram
variable {q : ℕ} [NeZero q]

/-- An entry of a small matrix is small. -/
theorem isBigO_entry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : ℂ → Matrix m n ℂ} {g : ℂ → ℂ} {l : Filter ℂ} (h : M =O[l] g) (i : m) (j : n) :
    (fun t => M t i j) =O[l] g :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun t => by
    rw [one_mul]; exact ProductLaws.norm_entry_le (M t) i j)).trans h

/-- The sites that carry no label: `1/q` at the storage sites and the letters elsewhere. -/
def pureDens {I : Type*} [DecidableEq I] (U : Finset I) (w : I → Fin q) (x : I) : Matrix (Fin q) (Fin q) ℂ :=
  if x ∈ U then (q : ℂ)⁻¹ • 1 else Matrix.single (w x) (w x) 1

/-- The deviations of the graded old densities, without the factor `t ^ 2`. -/
def pureDev {I : Type*} [DecidableEq I] (U : Finset I) (η : I → ℝ)
    (R₀ : I → Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ) (x : I) (z : Fin q × Fin q) :
    Matrix (Fin q) (Fin q) ℂ := if x ∈ U then 0 else ((η x : ℂ) ^ 2) • R₀ x z

theorem gradedDens_eq {I : Type*} [DecidableEq I] (U : Finset I) (w : I → Fin q) (η : I → ℝ)
    (R₀ : I → Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ) (t : ℂ) (x : I) (z : Fin q × Fin q) :
    gradedDens U w η R₀ 0 t x z = pureDens U w x + t ^ 2 • pureDev U η R₀ x z := by
  rw [gradedDens, pureDens, pureDev]
  split_ifs
  · rw [smul_zero, add_zero]
  · rw [Pi.zero_apply, Pi.zero_apply, smul_zero, add_zero, mul_pow, smul_smul]

variable {V : Type} [Fintype V] [DecidableEq V] {I : Finset V} {S Y' D₁ : Type} [Fintype S] [DecidableEq S]
  [Fintype Y'] [DecidableEq Y'] [Fintype D₁] [DecidableEq D₁] {m k₀ r : ℕ} {U : Finset I}
  {good₁ : Finset I → Prop}

/-- **The Gram matrix of the collected old columns.** Let `C_t` be the coordinates of the densities `Ω_t(z)`
in the graded old basis, and let the partial traces of `Ω_t(z) F_t` and `Ξ_t(z) F'_t` agree up to `O(t ^ n₀)`,
where `Ξ_t(z)` is the graded new product density. Then the old columns, collected with the amplitudes `A` (`A²
= C_t`) and a character of the old seed, have the Gram matrix against `F_t` that is expected for the new
densities against `F'_t`, up to `O(t ^ n₀)`. -/
theorem isBigO_old_gram (hq : 2 ≤ q) (c₁ : Code q I D₁ (S ⊕ (S ⊕ Y')) 5 U good₁) (p₁ : Word D₁ q)
    (r₁ : I × Fin 6 → ZMod q) {Mg : I → Matrix (Fin (m + 2)) S (ZMod q)} (hM : SmallUniform k₀ Mg)
    (a : I → Fin q × Fin q) (s : I → Fin (m + 2) → ZMod q) {w : I → Fin q} {η : I → ℝ}
    {R₀ : I → Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ} {τ : ℝ} (h : GradedData U w η R₀ 0 τ) (hτ : 0 < τ)
    -- the operator `F_t` as a sum of words
    {J : Type} [Fintype J] {R : J → Finset V} {B : J → Op V q} {nJ : J → ℕ} {n₀ : ℕ}
    (hB : ∀ j, SupportedOn (R j) (B j))
    (hgood : ∀ j, ∀ T : Finset I, Disjoint T U → #T + nJ j < n₀ → good₁ (T ∪ ((R j).subtype (· ∈ I) ∩ U)))
    {F F' : ℂ → Op V q} (hF : ∀ t, F t = ∑ j, t ^ nJ j • B j)
    -- the coordinates and the densities
    {N : ℕ} {Cc : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℕ → ℂ}
    (hC : ∀ z (n : ℕ), ∃ (ι : Type) (_ : Fintype ι) (Tl : ι → Finset I) (f : ι → (I → Fin q × Fin q) → ℂ),
      (∀ i, #(Tl i) ≤ n + r ∧ ∀ w w', (∀ x ∈ Tl i, w x = w' x) → f i w = f i w') ∧
        ∀ w, Cc z w n = ∑ i, f i w)
    (hk : n₀ + r ≤ k₀) {Ω Ξ : (I → Fin q × Fin q) → ℂ → Op V q} (hΩ : ∀ z t, SupportedOn I (Ω z t))
    (hΞ : ∀ z t, SupportedOn I (Ξ z t))
    (hcoord : ∀ z t, ∑ w', ((plaw q m a w' : ℂ) * evalP N (Cc z w') t) •
      productOp (fun x => gradedDens U w η R₀ 0 t x (w' x)) = restrict I (Ω z t))
    {ξ' : (I → Fin q × Fin q) → ℂ → I → Matrix (Fin q) (Fin q) ℂ}
    (hξ' : ∀ z t, restrict I (Ξ z t) = productOp (ξ' z t))
    (htr : ∀ z, (fun t => ptrace I (Ω z t * F t) - ptrace I (Ξ z t * F' t)) =O[𝓝 0] fun t => t ^ n₀)
    -- the amplitudes
    (z' : Word (S ⊕ Y') q → I → Fin q × Fin q) {A : ℂ → Word S q → Word (S ⊕ Y') q → ℂ}
    (hA : ∀ l y, ContinuousAt (fun t => A t l y) 0)
    (hA2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ l y, star (A (conj t) l y) * A t l y =
      evalP N (Cc (z' y) (shortLabel Mg a (digits l) s)) t) (k : Word S q) :
    (fun t => (cols I (charCol I (labelVecs c₁ p₁ r₁ Mg a s (gradedFrame U w η R₀ 0 (conj t))) (A (conj t))
      k))ᴴ *
        F t * cols I (charCol I (labelVecs c₁ p₁ r₁ Mg a s (gradedFrame U w η R₀ 0 t)) (A t) k) -
      gramDens I (fun y => ξ' (z' y) t) (F' t)) =O[𝓝 0] fun t => t ^ n₀ := by
  -- the old vectors and their Gram matrix
  set v : ℂ → Word (S ⊕ (S ⊕ Y')) q → Word I q → ℂ :=
    fun t => labelVecs c₁ p₁ r₁ Mg a s (gradedFrame U w η R₀ 0 t) with hv
  set zo : Word (S ⊕ (S ⊕ Y')) q → I → Fin q × Fin q := fun L => shortLabel Mg a (seedOf L) s with hzo
  have h1 := isBigO_gram_graded hq c₁ p₁ r₁ h hτ zo univ (fun j _ => hB j) (n := nJ) (n₀ := n₀)
    (fun j _ => hgood j)
  refine isBigO_of_entries fun e e' => ?_
  obtain ⟨y, o⟩ := e
  obtain ⟨y', o'⟩ := e'
  set W : ℂ → Op I q := fun t => sand I (oind o) (oind o') (F t) with hW
  -- the elements between the old vectors
  set G : ℂ → Word (S ⊕ (S ⊕ Y')) q → Word (S ⊕ (S ⊕ Y')) q → ℂ :=
    fun t L L' => star (v (conj t) L) ⬝ᵥ (W t *ᵥ v t L') with hG
  set tr : ℂ → (I → Fin q × Fin q) → ℂ :=
    fun t w' => trace (productOp (fun x => gradedDens U w η R₀ 0 t x (w' x)) * W t) with htrdef
  have h2 : ∀ L L', (fun t => G t L L' - if L = L' then tr t (zo L) else 0) =O[𝓝 0] fun t => t ^ n₀ :=
    fun L L' => by
      refine (isBigO_entry h1 (L, o) (L', o')).congr_left fun t => ?_
      rw [Matrix.sub_apply, gram_cols_apply, gramDens, of_apply, ← hF]
      rfl
  -- the collected columns
  set zs : Word S q → I → Fin q × Fin q := fun l => shortLabel Mg a (digits l) s with hzs
  have hzo' : ∀ l y, zo (Sum.elim l y) = zs l := fun l y => rfl
  have hsum : ∀ t, star (charCol I (v (conj t)) (A (conj t)) k y) ⬝ᵥ (W t *ᵥ charCol I (v t) (A t) k y') =
      ((q ^ Fintype.card S : ℕ) : ℂ)⁻¹ * ∑ l, ∑ l', star (seedPhase k l * A (conj t) l y) *
        (seedPhase k l' * A t l' y') * G t (Sum.elim l y) (Sum.elim l' y') := fun t => by
    have h3 : star (((√((q ^ Fintype.card S : ℕ) : ℝ) : ℝ) : ℂ)⁻¹) =
        ((√((q ^ Fintype.card S : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [charCol, charCol, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, h3,
      HidingCode.inv_sqrt_mul_self, smul_eq_mul, star_sum, sum_dotProduct]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [mulVec_sum, dotProduct_sum]
    refine sum_congr rfl fun l' _ => ?_
    rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hG]
    ring
  -- the main term, before the average
  set mainT : ℂ → ℂ := fun t => if y = y' then ((q ^ Fintype.card S : ℕ) : ℂ)⁻¹ *
    ∑ l, evalP N (Cc (z' y) (zs l)) t * tr t (zs l) else 0 with hmainT
  have hconj : Tendsto (fun t : ℂ => conj t) (𝓝 0) (𝓝 0) := Complex.continuous_conj.tendsto' 0 0 (map_zero _)
  have hbd : ∀ l y, (fun t => A t l y) =O[𝓝 0] fun _ => (1 : ℂ) := fun l y => (hA l y).isBigO_one ℂ
  have hbd' : ∀ l y, (fun t => star (seedPhase k l * A (conj t) l y)) =O[𝓝 0] fun _ => (1 : ℂ) :=
    fun l y => by
    refine IsBigO.of_norm_left ?_
    simp only [norm_star]
    exact (((hbd l y).comp_tendsto hconj).const_mul_left (seedPhase k l)).norm_left
  have h4 : (fun t => star (charCol I (v (conj t)) (A (conj t)) k y) ⬝ᵥ
      (W t *ᵥ charCol I (v t) (A t) k y') - mainT t) =O[𝓝 0] fun t => t ^ n₀ := by
    have h5 : (fun t => ((q ^ Fintype.card S : ℕ) : ℂ)⁻¹ * ∑ l, ∑ l', star (seedPhase k l * A (conj t) l y) *
        (seedPhase k l' * A t l' y') * (G t (Sum.elim l y) (Sum.elim l' y') -
          if (Sum.elim l y : Word (S ⊕ (S ⊕ Y')) q) = Sum.elim l' y' then tr t (zo (Sum.elim l y))
            else 0)) =O[𝓝 0]
        fun t => t ^ n₀ := by
      refine (IsBigO.sum fun l _ => IsBigO.sum fun l' _ => ?_).const_mul_left _
      have h6 := ((hbd' l y).mul ((hbd l' y').const_mul_left (seedPhase k l'))).mul
        (h2 (Sum.elim l y) (Sum.elim l' y'))
      simpa only [mul_one, one_mul] using h6
    refine h5.congr' (hA2.mono fun t ht => ?_) EventuallyEq.rfl
    dsimp only
    rw [hsum]
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    rw [hmainT]
    dsimp only
    split_ifs with hy
    · subst hy
      congr 1
      refine sum_congr rfl fun l _ => ?_
      rw [sum_eq_single l (fun l' _ hl => by
        rw [if_neg fun h => hl (funext fun i => congrFun h (Sum.inl i)).symm, mul_zero]) (by simp),
          if_pos rfl,
        hzo', ← ht l y]
      have h7 := star_seedPhase_mul_self k l
      rw [star_mul']
      calc star (seedPhase k l) * star (A (conj t) l y) * (seedPhase k l * A t l y) * tr t (zs l) =
            (star (seedPhase k l) * seedPhase k l) * (star (A (conj t) l y) * A t l y * tr t (zs l)) := by
              ring
        _ = _ := by rw [h7, one_mul]
    · rw [sum_eq_zero fun l _ => sum_eq_zero fun l' _ => ?_, mul_zero]
      rw [if_neg fun h => hy (funext fun i => congrFun h (Sum.inr i)), mul_zero]
  -- the entry of the expected Gram matrix
  have h8 : (fun t => mainT t - gramDens I (fun y => ξ' (z' y) t) (F' t) (y, o) (y', o')) =O[𝓝 0]
      fun t => t ^ n₀ := by
    by_cases hy : y = y'
    swap
    · refine (isBigO_zero _ _).congr_left fun t => ?_
      rw [hmainT, gramDens, of_apply]
      dsimp only
      rw [if_neg hy, if_neg hy, sub_zero]
    subst hy
    -- the average over the seeds
    obtain ⟨ι, _, n, T, g, hg, hT, hjun⟩ := exists_juntas (N := N) (hC (z' y)) (pureDens U w) (pureDev U η R₀)
      nJ
      fun j => sand I (oind o) (oind o') (B j)
    have h9 : ∀ t w', evalP N (Cc (z' y) w') t * tr t w' = ∑ i, t ^ n i * g i w' := fun t w' => by
      rw [← hjun, htrdef, hW]
      dsimp only
      rw [hF, map_sum]
      simp only [map_smul, gradedDens_eq]
    have h10 := isBigO_seed_average hM a s n T g hg (n₀ := n₀) fun i hi => (hT i).trans (by omega)
    -- the coordinates
    have h11 : ∀ t, ∑ w', (plaw q m a w' : ℂ) * (evalP N (Cc (z' y) w') t * tr t w') =
        trace (restrict I (Ω (z' y) t) * W t) := fun t => by
      rw [← hcoord, Matrix.sum_mul, trace_sum]
      refine sum_congr rfl fun w' _ => ?_
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul, mul_assoc]
    -- the transport
    have h12 : (fun t => trace (restrict I (Ω (z' y) t) * W t) - trace (productOp (ξ' (z' y) t) *
        sand I (oind o) (oind o') (F' t))) =O[𝓝 0] fun t => t ^ n₀ := by
      have h13 : ∀ t, trace (restrict I (Ω (z' y) t) * W t) - trace (productOp (ξ' (z' y) t) *
          sand I (oind o) (oind o') (F' t)) = star (col I (ind I fun _ => 0) (oind o)) ⬝ᵥ
            ((ptrace I (Ω (z' y) t * F t) - ptrace I (Ξ (z' y) t * F' t)) *ᵥ
              col I (ind I fun _ => 0) (oind o')) := fun t => by
        rw [← hξ', hW]
        dsimp only
        rw [trace_restrict_mul_sand I (hΩ _ _), trace_restrict_mul_sand I (hΞ _ _), ← dotProduct_sub,
          ← sub_mulVec]
      simp only [h13]
      refine (IsBigO.of_bound (vnorm (col I (ind I fun _ => (0 : Fin q)) (oind o)) *
        vnorm (col I (ind I fun _ => (0 : Fin q)) (oind o'))) (Eventually.of_forall fun t => ?_)).trans
          (htr (z' y))
      refine (norm_form_le _ _ _).trans_eq ?_
      ring
    refine (h10.add h12).congr_left fun t => ?_
    have h14 : ((q ^ Fintype.card S : ℕ) : ℂ) = (q : ℂ) ^ Fintype.card S := by push_cast; rfl
    have h15 : ∑ l : Word S q, evalP N (Cc (z' y) (zs l)) t * tr t (zs l) =
        ∑ l : S → ZMod q, ∑ i, t ^ n i * g i (shortLabel Mg a l s) := by
      simp only [h9]
      exact digits.sum_comp fun l : S → ZMod q => ∑ i, t ^ n i * g i (shortLabel Mg a l s)
    rw [hmainT, gramDens, of_apply]
    dsimp only
    rw [if_pos rfl, if_pos rfl, h15, h14, ← h11]
    simp only [h9]
    ring
  refine (h4.add h8).congr_left fun t => ?_
  rw [Matrix.sub_apply, gram_cols_apply]
  ring

end OldGram

end PatchVisit
end GibbsDepth
