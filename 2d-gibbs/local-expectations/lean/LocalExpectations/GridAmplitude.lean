import Gibbs.Quantum.Gibbs
import GibbsDepth.AssemblyAux
import LocalExpectations.DigitAlgebra
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Vacuum amplitudes on a grid

Section 7.4 of the paper needs vacuum expectations `⟨0| B₁ B₂ ⋯ B_N |0⟩`, where every operator `B i` acts on
the spins in a patch `S i` of diameter at most `ρ`. All patches together can contain so many spins that the
product cannot be computed as one matrix. A grid of pitch `w` divides the torus into cells. If `w` is much
larger than `ρ`, then the lines of the grid cut only a few patches. The operators on these patches are
expanded in matrix units, and a matrix unit is a product over the cells. So the expectation is a sum of
products of numbers, and every number is computed in one cell.

In the paper the grid is chosen for a random word of operators. Here nothing is random. The grid depends only
on the patches and not on the operators, so the formula holds for operators that depend on the input in any
way.

* `PatchGrid S w ρ`: a grid for the patches `S i`. The cells have diameter at most `4 w`. The set `crossing`
  contains the patches that are cut, and `w #crossing ≤ 4 ρ N`.
* `exists_patchGrid`: there is such a grid. A coordinate is cut at the points `o + k w` with `k < L / w`, and
  the offset `o < w` is chosen by averaging. For each coordinate at most `2 ρ` of the offsets cut a given
  patch.
* `PatchGrid.amplitude_eq`: **the expansion**. The sum is over two words `(a i, b i)` on the spins of every
  crossing patch (`PatchGrid.terms`). A term is the product of the matrix elements `B i (a i) (b i)` and of
  the amplitudes of the cells (`PatchGrid.cellAmp`).
* `PatchGrid.amplitude_eq_coeff`: the amplitude of a cell that contains no whole patch does not depend on the
  operators, so it is a part of the coefficient. The other factors of a term are at most `N`: one for every
  crossing patch and one for every cell that contains a patch (`PatchGrid.cells`).
* `PatchGrid.card_terms_le`: the number of terms. `PatchGrid.norm_cellAmp_le`: the amplitudes have modulus at
  most one if the operators have norm at most one. `PatchGrid.cellAmp_congr`: the amplitude of a cell depends
  only on the operators in this cell.
* `Letter.localSum_prod`: for a word of at most `N` letters the vacuum expectation is a `LocalSum`, a sum of
  products of scalar local functions of the input. This is the hypothesis `GridBound` of
  `WordExpectation.lean`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations
namespace GridAmplitude

/-! ### Cuts of a cycle -/

section Cycle
variable {L : ℕ} [NeZero L] {w o ρ : ℕ}

/-- The index of the piece that contains `a`, if the cycle of length `L` is cut at the points `o + k w` with
`k < L / w`. All pieces have `w` points, except for the last one, which has fewer than `2 w` points. For
`L < w` there is no cut and only one piece. -/
def piece (w o : ℕ) (a : ZMod L) : ℕ := min ((a - (o : ZMod L)).val / w) (L / w - 1)

/-- Two points of one piece are at distance at most `2 w`. -/
theorem cyc_le_of_piece_eq (hw : 1 ≤ w) {a b : ZMod L} (h : piece w o a = piece w o b) :
    cyc (a - b) ≤ 2 * w := by
  wlog hba : (b - (o : ZMod L)).val ≤ (a - (o : ZMod L)).val generalizing a b
  · rw [cyc_sub_comm]
    exact this h.symm (le_of_not_ge hba)
  have h₁ : cyc (a - b) ≤ (a - (o : ZMod L)).val - (b - (o : ZMod L)).val := by
    have h₁ := cyc_sub_of_le hba
    rw [sub_sub_sub_cancel_right] at h₁
    omega
  have h₂ := ZMod.val_lt (a - (o : ZMod L))
  rw [piece, piece] at h
  generalize (a - (o : ZMod L)).val = x at *
  generalize (b - (o : ZMod L)).val = y at *
  have h₃ : x / w ≤ L / w := Nat.div_le_div_right h₂.le
  have h₄ : y / w ≤ x / w := Nat.div_le_div_right hba
  have h₅ : x / w ≤ y / w + 1 := by omega
  have h₆ := Nat.lt_div_mul_add (a := x) (b := w) hw
  have h₇ := Nat.div_mul_le_self y w
  have h₈ := Nat.mul_le_mul_right w h₅
  rw [add_mul, one_mul] at h₈
  omega

/-- The piece changes between `a` and `a + 1` only for the offset `(a + 1) mod w`. -/
theorem offset_of_step (hw : 1 ≤ w) (ho : o < w) {a : ZMod L} (h : piece w o a ≠ piece w o (a + 1)) :
    (a + 1).val % w = o := by
  have h₀ : (a + 1 - (o : ZMod L)).val = ((a - (o : ZMod L)).val + 1) % L := by
    rw [show a + 1 - (o : ZMod L) = a - o + 1 by ring, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have h₁ : ((o + (a + 1 - (o : ZMod L)).val : ℕ) : ZMod L) = a + 1 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  have h₂ := ZMod.val_lt (a - (o : ZMod L))
  have h₃ := Nat.div_mul_le_self L w
  rw [piece, piece] at h
  -- the new point is a cut with index `k < L / w`
  obtain ⟨k, hk, hk'⟩ : ∃ k, (a + 1 - (o : ZMod L)).val = w * k ∧ k + 1 ≤ L / w := by
    generalize (a - (o : ZMod L)).val = x at *
    generalize (a + 1 - (o : ZMod L)).val = x' at *
    rcases Nat.lt_or_ge (x + 1) L with hx | hx
    · rw [Nat.mod_eq_of_lt hx] at h₀
      subst h₀
      rw [Nat.succ_div] at h
      split_ifs at h with hd
      · obtain ⟨k, hk⟩ := hd
        refine ⟨k, hk, ?_⟩
        have h₄ : x / w + 1 = k := by
          have h₄ := Nat.succ_div (a := x) (b := w)
          rw [if_pos ⟨k, hk⟩] at h₄
          rw [← h₄, hk, Nat.mul_div_cancel_left k hw]
        generalize x / w = X at *
        generalize L / w = m at *
        omega
      · exact absurd rfl h
    · rw [show x + 1 = L by omega, Nat.mod_self] at h₀
      subst h₀
      refine ⟨0, rfl, ?_⟩
      rw [Nat.zero_div] at h
      generalize x / w = X at *
      generalize L / w = m at *
      omega
  have h₅ : o + w * k < L := by
    have h₆ := Nat.mul_le_mul_right w hk'
    rw [add_mul, one_mul, mul_comm k w] at h₆
    omega
  rw [← h₁, hk, ZMod.val_natCast_of_lt h₅, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho]

/-- **Few offsets cut a patch.** At most `2 ρ` of the offsets `o < w` separate a point from another point at
distance at most `ρ`. -/
theorem card_offsets_le (hw : 1 ≤ w) (a : ZMod L) (ρ : ℕ) :
    #{o ∈ range w | ∃ b : ZMod L, cyc (b - a) ≤ ρ ∧ piece w o b ≠ piece w o a} ≤ 2 * ρ := by
  have h : {o ∈ range w | ∃ b : ZMod L, cyc (b - a) ≤ ρ ∧ piece w o b ≠ piece w o a} ⊆
      (range (2 * ρ)).image fun j : ℕ => (a - (ρ : ZMod L) + (j : ZMod L) + 1).val % w := fun o ho => by
    obtain ⟨ho, b, hb, hab⟩ := mem_filter.mp ho
    by_contra hno
    -- otherwise all points `a - ρ, …, a + ρ` lie in one piece
    have hstep : ∀ j ≤ 2 * ρ, piece w o (a - (ρ : ZMod L) + (j : ZMod L)) = piece w o (a - (ρ : ZMod L)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        rw [← ih (by omega)]
        by_contra hne
        refine hno (mem_image.mpr ⟨j, mem_range.mpr hj, offset_of_step hw (mem_range.mp ho) fun h => hne ?_⟩)
        rw [h, Nat.cast_succ, add_assoc]
    have h₁ := hstep ρ (by omega)
    rw [sub_add_cancel] at h₁
    have h₂ : (b - a).valMinAbs.natAbs ≤ ρ := hb
    have h₃ := hstep ((ρ : ℤ) + (b - a).valMinAbs).toNat (by omega)
    have h₄ : ((((ρ : ℤ) + (b - a).valMinAbs).toNat : ℕ) : ZMod L) = ρ + (b - a) := by
      rw [← Int.cast_natCast (R := ZMod L), Int.toNat_of_nonneg (by omega), Int.cast_add, ZMod.coe_valMinAbs,
        Int.cast_natCast]
    rw [h₄, show a - (ρ : ZMod L) + (ρ + (b - a)) = b by ring] at h₃
    exact hab (h₃.trans h₁.symm)
  exact (card_le_card h).trans (card_image_le.trans_eq (card_range _))

/-- The cell of the site `x` in the grid with pitch `w` and offset `o`. -/
def cellAt (w o : ℕ) (x : Site L) : ℕ × ℕ := (piece w o x.1, piece w o x.2)

theorem dist_le_of_cellAt_eq (hw : 1 ≤ w) {x y : Site L} (h : cellAt w o x = cellAt w o y) :
    Site.dist x y ≤ 4 * w := by
  have h₁ := cyc_le_of_piece_eq hw (congrArg Prod.fst h)
  have h₂ := cyc_le_of_piece_eq hw (congrArg Prod.snd h)
  rw [Site.dist]
  omega

/-- At most `4 ρ` of the offsets `o < w` cut a set of diameter `ρ`. -/
theorem card_cellAt_offsets_le (hw : 1 ≤ w) {Z : Finset (Site L)} (hZ : DiamLE Z ρ) (x₀ : Site L)
    (hx₀ : Z.Nonempty → x₀ ∈ Z) :
    #{o ∈ range w | ∃ x ∈ Z, cellAt w o x ≠ cellAt w o x₀} ≤ 4 * ρ := by
  have h : {o ∈ range w | ∃ x ∈ Z, cellAt w o x ≠ cellAt w o x₀} ⊆
      {o ∈ range w | ∃ b : ZMod L, cyc (b - x₀.1) ≤ ρ ∧ piece w o b ≠ piece w o x₀.1} ∪
        {o ∈ range w | ∃ b : ZMod L, cyc (b - x₀.2) ≤ ρ ∧ piece w o b ≠ piece w o x₀.2} := fun o ho => by
    obtain ⟨ho, x, hx, hne⟩ := mem_filter.mp ho
    have hd := hZ x hx x₀ (hx₀ ⟨x, hx⟩)
    rw [mem_union, mem_filter, mem_filter]
    by_cases h₁ : piece w o x.1 = piece w o x₀.1
    · exact Or.inr ⟨ho, x.2, (Site.cyc_snd_le x x₀).trans hd, fun h₂ => hne (Prod.ext h₁ h₂)⟩
    · exact Or.inl ⟨ho, x.1, (Site.cyc_fst_le x x₀).trans hd, h₁⟩
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  have h₁ := card_offsets_le hw x₀.1 ρ
  have h₂ := card_offsets_le hw x₀.2 ρ
  omega

end Cycle

/-! ### Matrix units -/

section Units
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} {Z Z' : Finset W} {B : Op W q} {a b : Word W q}

/-- The matrix unit `|a⟩⟨b|` on the spins in `Z`, and the identity on all other spins. -/
def unitOn (Z : Finset W) (a b : Word W q) : Op W q :=
  embed Z (Matrix.single (Z.restrict a) (Z.restrict b) 1)

theorem supportedOn_unitOn (Z : Finset W) (a b : Word W q) : SupportedOn Z (unitOn Z a b) :=
  supportedOn_embed Z _

theorem unitOn_apply (Z : Finset W) (a b i j : Word W q) :
    unitOn Z a b i j = if AgreeOff Z i j ∧ AgreeOn Z a i ∧ AgreeOn Z b j then 1 else 0 := by
  rw [unitOn, embed_apply, Matrix.single_apply, ← ite_and]
  exact if_congr (and_congr_right' (and_congr agreeOn_iff_restrict.symm agreeOn_iff_restrict.symm)) rfl rfl

theorem norm_single_le {n : Type*} [Fintype n] [DecidableEq n] (j k : n) :
    ‖Matrix.single j k (1 : ℂ)‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (Matrix.single j k (1 : ℂ))
  have h1 : (Matrix.single j k (1 : ℂ))ᴴ * Matrix.single j k (1 : ℂ) = diagonal (Pi.single k (1 : ℂ)) := by
    rw [conjTranspose_single, star_one, single_mul_single_same, one_mul, diagonal_single]
  have h2 : ‖(diagonal (Pi.single k (1 : ℂ)) : Matrix n n ℂ)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  rw [h1] at h
  nlinarith [norm_nonneg (Matrix.single j k (1 : ℂ))]

theorem norm_unitOn_le (Z : Finset W) (a b : Word W q) : ‖unitOn Z a b‖ ≤ 1 :=
  (norm_embed_le _).trans (norm_single_le _ _)

@[simp] theorem unitOn_empty (a b : Word W q) : unitOn ∅ a b = 1 := by
  ext i j
  rw [unitOn_apply, one_apply]
  refine if_congr ⟨fun h => funext fun x => h.1 x (notMem_empty x), ?_⟩ rfl rfl
  rintro rfl
  exact ⟨AgreeOff.refl _ _, fun x hx => absurd hx (notMem_empty x), fun x hx => absurd hx (notMem_empty x)⟩

/-- A matrix unit is a product over the parts of a region. -/
theorem unitOn_union (h : Disjoint Z Z') (a b : Word W q) :
    unitOn (Z ∪ Z') a b = unitOn Z a b * unitOn Z' a b := by
  ext i j
  -- the only intermediate word is `b` on `Z` and `i` elsewhere
  rw [mul_apply, sum_eq_single (fun x => if x ∈ Z then b x else i x)]
  · rw [unitOn_apply, unitOn_apply, unitOn_apply, ite_zero_mul_ite_zero, mul_one]
    refine if_congr ⟨fun ⟨h₁, h₂, h₃⟩ => ?_, fun ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ => ?_⟩ rfl rfl
    · refine ⟨⟨fun x hx => (if_neg hx).symm, h₂.mono subset_union_left, fun x hx => (if_pos hx).symm⟩,
        fun x hx => ?_, fun x hx => ?_, h₃.mono subset_union_right⟩
      · dsimp only
        split_ifs with hx'
        · exact h₃ x (mem_union_left _ hx')
        · exact h₁ x fun h' => (mem_union.mp h').elim hx' hx
      · dsimp only
        rw [if_neg fun hx' => disjoint_left.mp h hx' hx]
        exact h₂ x (mem_union_right _ hx)
    · refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [mem_union, not_or] at hx
        have h₇ := h₄ x hx.2
        dsimp only at h₇
        rwa [if_neg hx.1] at h₇
      · rcases mem_union.mp hx with hx | hx
        · exact h₂ x hx
        · have h₇ := h₅ x hx
          dsimp only at h₇
          rwa [if_neg fun hx' => disjoint_left.mp h hx' hx] at h₇
      · rcases mem_union.mp hx with hx | hx
        · have h₇ := h₄ x fun hx' => disjoint_left.mp h hx hx'
          dsimp only at h₇
          rwa [if_pos hx] at h₇
        · exact h₆ x hx
  · intro k _ hk
    rw [unitOn_apply, unitOn_apply, ite_zero_mul_ite_zero, if_neg]
    rintro ⟨⟨h₁, -, h₃⟩, -⟩
    refine hk (funext fun x => ?_)
    split_ifs with hx
    · exact (h₃ x hx).symm
    · exact (h₁ x hx).symm
  · exact fun h => absurd (mem_univ _) h

variable [NeZero q]

/-- The words with the letter zero off `Z`. -/
def wordsOn (Z : Finset W) (q : ℕ) [NeZero q] : Finset (Word W q) :=
  Fintype.piFinset fun x => if x ∈ Z then univ else {0}

theorem mem_wordsOn {a : Word W q} : a ∈ wordsOn Z q ↔ ∀ x ∉ Z, a x = 0 := by
  rw [wordsOn, Fintype.mem_piFinset]
  refine forall_congr' fun x => ?_
  split_ifs with h <;> simp [h]

theorem card_wordsOn (Z : Finset W) : #(wordsOn Z q) = q ^ #Z := by
  rw [wordsOn, Fintype.card_piFinset]
  have h (x : W) : #(if x ∈ Z then (univ : Finset (Fin q)) else {0}) = if x ∈ Z then q else 1 := by
    split_ifs <;> simp
  rw [prod_congr rfl fun x _ => h x, prod_ite_mem, univ_inter, prod_const]

/-- **Expansion in matrix units** of an operator on the spins in `Z`. -/
theorem eq_sum_unitOn (hB : SupportedOn Z B) :
    B = ∑ p ∈ wordsOn Z q ×ˢ wordsOn Z q, B p.1 p.2 • unitOn Z p.1 p.2 := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : AgreeOff Z i j
  · -- only the restrictions of `i` and `j` contribute
    rw [sum_eq_single ((fun x => if x ∈ Z then i x else 0), fun x => if x ∈ Z then j x else 0)]
    · rw [Matrix.smul_apply, unitOn_apply, if_pos ⟨hij, fun x hx => if_pos hx, fun x hx => if_pos hx⟩,
        smul_eq_mul, mul_one]
      exact hB.same _ _ _ _ hij (fun x hx => by simp [hx]) (fun x hx => (if_pos hx).symm)
        fun x hx => (if_pos hx).symm
    · rintro ⟨a, b⟩ hp hne
      rw [mem_product, mem_wordsOn, mem_wordsOn] at hp
      rw [Matrix.smul_apply, unitOn_apply, if_neg, smul_zero]
      rintro ⟨-, h₁, h₂⟩
      refine hne (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
      · by_cases hx : x ∈ Z
        · simpa [hx] using h₁ x hx
        · simpa [hx] using hp.1 x hx
      · by_cases hx : x ∈ Z
        · simpa [hx] using h₂ x hx
        · simpa [hx] using hp.2 x hx
    · refine fun h => absurd (mem_product.mpr ⟨?_, ?_⟩) h <;>
        exact mem_wordsOn.mpr fun x hx => if_neg hx
  · rw [hB.zero i j hij]
    refine (sum_eq_zero fun p _ => ?_).symm
    rw [Matrix.smul_apply, unitOn_apply, if_neg fun h => hij h.1, smul_zero]

end Units

/-! ### Products over the cells -/

section Cells
variable {W κ ι : Type*} [Fintype W] [DecidableEq W] [DecidableEq κ] {q : ℕ} {D : κ → Finset W}

/-- The vacuum expectation of a product of operators on disjoint regions. -/
theorem mul_apply_zero [NeZero q] {A B : Op W q} {X Y : Finset W} (hA : SupportedOn X A)
    (hB : SupportedOn Y B) (h : Disjoint X Y) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  rw [Matrix.mul_apply, sum_eq_single 0]
  · intro k _ hk
    by_cases h₁ : AgreeOff X 0 k
    · by_cases h₂ : AgreeOff Y k 0
      · refine absurd (funext fun x => ?_) hk
        by_cases hx : x ∈ X
        · exact h₂ x (disjoint_left.mp h hx)
        · exact (h₁ x hx).symm
      · rw [hB.zero _ _ h₂, mul_zero]
    · rw [hA.zero _ _ h₁, zero_mul]
  · exact fun h => absurd (mem_univ _) h

theorem cprod_apply_zero [NeZero q] (hD : ∀ c c', c ≠ c' → Disjoint (D c) (D c')) {X : κ → Op W q}
    (hX : ∀ c, SupportedOn (D c) (X c)) (s : Finset κ) : cprod s X 0 0 = ∏ c ∈ s, X c 0 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [cprod_insert hc (commute_of_supp hD hX hX), prod_insert hc, ← ih]
    refine mul_apply_zero (hX c)
      (supportedOn_cprod fun c' hc' => (hX c').mono (subset_biUnion_of_mem D hc')) ?_
    rw [disjoint_biUnion_right]
    exact fun c' hc' => hD c c' fun h => hc (h ▸ hc')

/-- A product of products over the cells is the product over the cells of the products. -/
theorem list_prod_cprod (hD : ∀ c c', c ≠ c' → Disjoint (D c) (D c')) {F : ι → κ → Op W q}
    (hF : ∀ i c, SupportedOn (D c) (F i c)) (s : Finset κ) (l : List ι) :
    (l.map fun i => cprod s (F i)).prod = cprod s fun c => (l.map fun i => F i c).prod := by
  induction l with
  | nil => simp [cprod_one]
  | cons i l ih =>
    have h : ∀ c, SupportedOn (D c) (l.map fun i => F i c).prod := fun c =>
      SupportedOn.list_prod fun A hA => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hA
        exact hF j c
    simp only [List.map_cons, List.prod_cons]
    rw [ih, ← cprod_mul (commute_of_supp hD (hF i) (hF i)) (commute_of_supp hD h h)
      (commute_of_supp hD (hF i) h)]

theorem unitOn_biUnion {Z : κ → Finset W} (hZ : ∀ c c', c ≠ c' → Disjoint (Z c) (Z c')) (a b : Word W q)
    (s : Finset κ) : unitOn (s.biUnion Z) a b = cprod s fun c => unitOn (Z c) a b := by
  have h := fun c => supportedOn_unitOn (Z c) a b
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [biUnion_insert, unitOn_union, ih, cprod_insert hc (commute_of_supp hZ h h)]
    rw [disjoint_biUnion_right]
    exact fun c' hc' => hZ c c' fun h => hc (h ▸ hc')

theorem cprod_ite_eq {M : Type*} [Monoid M] {s : Finset κ} {c₀ : κ} (hc : c₀ ∈ s) (X : M) :
    cprod s (fun c => if c₀ = c then X else 1) = X := by
  have h : ∀ i j, i ≠ j → Commute (if c₀ = i then X else 1) (if c₀ = j then X else 1) := by
    intro i j hij
    by_cases h₁ : c₀ = i
    · rw [if_neg fun h₂ : c₀ = j => hij (h₁.symm.trans h₂)]
      exact Commute.one_right _
    · rw [if_neg h₁]
      exact Commute.one_left _
  rw [← insert_erase hc, cprod_insert (notMem_erase _ _) h, if_pos rfl,
    cprod_congr (g := fun _ => 1) fun c hc' => if_neg (ne_of_mem_erase hc').symm, cprod_one, mul_one]

theorem norm_list_prod_le_one {l : List (Op W q)} (h : ∀ A ∈ l, ‖A‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => exact GateCalculus.norm_one_le
  | cons A l ih =>
    rw [List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_one₀ (h A List.mem_cons_self) (norm_nonneg _)
      (ih fun B hB => h B (List.mem_cons_of_mem A hB)))

/-- The number of spins in a set of diameter `ρ`, if there are at most `N₀` spins at every site. -/
theorem card_spinsAt_le {L N₀ ρ : ℕ} [NeZero L] {pos : W → Site L} {Z : Finset (Site L)}
    (hN₀ : ∀ s, #{v | pos v = s} ≤ N₀) (hZ : DiamLE Z ρ) : #(spinsAt pos Z) ≤ N₀ * (2 * ρ + 1) ^ 2 := by
  have h : spinsAt pos Z = Z.biUnion fun s => {v | pos v = s} := by
    ext v
    simp [mem_spinsAt]
  rw [h, mul_comm]
  exact (card_biUnion_le_card_mul _ _ _ fun s _ => hN₀ s).trans
    (Nat.mul_le_mul_right _ (EvoAux.card_le_of_diamLE hZ))

end Cells
end GridAmplitude

open GridAmplitude

/-! ### The grid -/

section Grid
variable {L N w ρ : ℕ} {S : Fin N → Finset (Site L)}

/-- **A grid** for the patches `S i`. The sites are divided into cells of diameter at most `4 w`. The patch
`i` lies in the cell `home i`, except for the few patches in `crossing`. -/
structure PatchGrid (S : Fin N → Finset (Site L)) (w ρ : ℕ) where
  cell : Site L → ℕ × ℕ
  home : Fin N → ℕ × ℕ
  crossing : Finset (Fin N)
  dist_le : ∀ x y, cell x = cell y → Site.dist x y ≤ 4 * w
  inside : ∀ i ∉ crossing, ∀ x ∈ S i, cell x = home i
  few : w * #crossing ≤ 4 * ρ * N

/-- **Choice of the grid.** For patches of diameter at most `ρ` one of the `w` translates of the grid with
pitch `w` cuts at most `4 ρ N / w` of the `N` patches. -/
theorem exists_patchGrid [NeZero L] (hw : 1 ≤ w) (hS : ∀ i, DiamLE (S i) ρ) : Nonempty (PatchGrid S w ρ) := by
  -- a point of every patch
  have h₀ : ∀ i, ∃ x, (S i).Nonempty → x ∈ S i := fun i => by
    by_cases h : (S i).Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose x₀ hx₀ using h₀
  let Cr : ℕ → Finset (Fin N) := fun o => {i | ∃ x ∈ S i, cellAt w o x ≠ cellAt w o (x₀ i)}
  -- average over the offsets
  have h₁ : ∑ o ∈ range w, #(Cr o) ≤ 4 * ρ * N := by
    calc ∑ o ∈ range w, #(Cr o)
        = ∑ i : Fin N, #{o ∈ range w | ∃ x ∈ S i, cellAt w o x ≠ cellAt w o (x₀ i)} :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            fun o i => ∃ x ∈ S i, cellAt w o x ≠ cellAt w o (x₀ i)
      _ ≤ ∑ _i : Fin N, 4 * ρ := sum_le_sum fun i _ => card_cellAt_offsets_le hw (hS i) (x₀ i) (hx₀ i)
      _ = 4 * ρ * N := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  obtain ⟨o, -, ho⟩ : ∃ o ∈ range w, w * #(Cr o) ≤ 4 * ρ * N := by
    refine exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) ?_
    rw [← mul_sum, sum_const, card_range, smul_eq_mul]
    exact Nat.mul_le_mul_left w h₁
  refine ⟨⟨cellAt w o, fun i => cellAt w o (x₀ i), Cr o, fun x y => dist_le_of_cellAt_eq hw, ?_, ho⟩⟩
  intro i hi x hx
  by_contra hne
  exact hi (mem_filter.mpr ⟨mem_univ i, x, hx, hne⟩)

end Grid

/-! ### The expansion at the crossing patches -/

namespace PatchGrid
variable {L N w ρ N₀ : ℕ} {S : Fin N → Finset (Site L)} (G : PatchGrid S w ρ)

/-- The cells that contain a patch. -/
def cells : Finset (ℕ × ℕ) := G.crossingᶜ.image G.home

/-- The cells that contain a patch or a part of a crossing patch. -/
def occupied : Finset (ℕ × ℕ) := G.cells ∪ G.crossing.biUnion fun i => (S i).image G.cell

theorem card_crossing_add_card_cells_le : #G.crossing + #G.cells ≤ N := by
  have h₁ : #G.cells ≤ #G.crossingᶜ := card_image_le
  have h₂ : #G.crossing + #G.crossingᶜ = N := by rw [card_add_card_compl, Fintype.card_fin]
  omega

variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} (pos : W → Site L)

/-- The part of the factor `i` in the cell `c`. For a crossing patch it is the part of the matrix unit
`|a i⟩⟨b i|` in this cell. For all other patches it is the operator `B i` in the cell of the patch, and one in
all other cells. -/
def part (B : Fin N → Op W q) (α : Fin N → Word W q × Word W q) (c : ℕ × ℕ) (i : Fin N) : Op W q :=
  if i ∈ G.crossing then unitOn {v ∈ spinsAt pos (S i) | G.cell (pos v) = c} (α i).1 (α i).2
  else if G.home i = c then B i else 1

variable {pos} {B B' : Fin N → Op W q} {α : Fin N → Word W q × Word W q} {c : ℕ × ℕ}

theorem supportedOn_part (hB : ∀ i, SupportedOn (spinsAt pos (S i)) (B i)) (α : Fin N → Word W q × Word W q)
    (c : ℕ × ℕ) (i : Fin N) :
    SupportedOn ({v | G.cell (pos v) = c} : Finset W) (G.part pos B α c i) := by
  rw [part]
  split_ifs with h₁ h₂
  · exact (supportedOn_unitOn _ _ _).mono fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
  · refine (hB i).mono fun v hv => mem_filter.mpr ⟨mem_univ v, ?_⟩
    rw [G.inside i h₁ _ (mem_spinsAt.mp hv), h₂]
  · exact SupportedOn.one _

theorem norm_part_le (hB : ∀ i, ‖B i‖ ≤ 1) (α : Fin N → Word W q × Word W q) (c : ℕ × ℕ) (i : Fin N) :
    ‖G.part pos B α c i‖ ≤ 1 := by
  rw [part]
  split_ifs
  exacts [norm_unitOn_le _ _ _, hB i, GateCalculus.norm_one_le]

theorem part_congr (h : ∀ i ∉ G.crossing, G.home i = c → B i = B' i) :
    G.part pos B α c = G.part pos B' α c := funext fun i => by
  rw [part, part]
  split_ifs with h₁ h₂
  exacts [rfl, h i h₁ h₂, rfl]

variable [NeZero q]

variable (pos) in
/-- The terms of the expansion: a pair of words `(a i, b i)` on the spins of every crossing patch `i`. -/
def terms (q : ℕ) [NeZero q] : Finset (Fin N → Word W q × Word W q) :=
  Fintype.piFinset fun i =>
    if i ∈ G.crossing then wordsOn (spinsAt pos (S i)) q ×ˢ wordsOn (spinsAt pos (S i)) q else {(0, 0)}

variable (pos) in
/-- The amplitude of the cell `c`: the vacuum expectation of the product of the parts in this cell. -/
def cellAmp (B : Fin N → Op W q) (α : Fin N → Word W q × Word W q) (c : ℕ × ℕ) : ℂ :=
  (List.ofFn (G.part pos B α c)).prod 0 0

/-- **The expansion of Section 7.4.** The vacuum expectation of a product of operators on the patches is a sum
over the matrix units at the crossing patches. Every term is a product of matrix elements of the crossing
operators and of the amplitudes of the cells. The grid does not depend on the operators. -/
theorem amplitude_eq (hB : ∀ i, SupportedOn (spinsAt pos (S i)) (B i)) :
    (List.ofFn B).prod 0 0 = ∑ α ∈ G.terms pos q,
      (∏ i ∈ G.crossing, B i (α i).1 (α i).2) * ∏ c ∈ G.occupied, G.cellAmp pos B α c := by
  let P : Fin N → Word W q × Word W q → ℕ × ℕ → Op W q := fun i p c =>
    if i ∈ G.crossing then unitOn {v ∈ spinsAt pos (S i) | G.cell (pos v) = c} p.1 p.2
    else if G.home i = c then B i else 1
  let e : Fin N → Word W q × Word W q → ℂ := fun i p => if i ∈ G.crossing then B i p.1 p.2 else 1
  let t : Fin N → Finset (Word W q × Word W q) := fun i =>
    if i ∈ G.crossing then wordsOn (spinsAt pos (S i)) q ×ˢ wordsOn (spinsAt pos (S i)) q else {(0, 0)}
  have hD : ∀ c c' : ℕ × ℕ, c ≠ c' →
      Disjoint ({v | G.cell (pos v) = c} : Finset W) ({v | G.cell (pos v) = c'} : Finset W) := fun c c' h =>
    disjoint_left.mpr fun v hv hv' => h ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2)
  -- the sum for one operator
  have h₁ : ∀ i, B i = ∑ p ∈ t i, e i p • cprod G.occupied (P i p) := fun i => by
    by_cases hi : i ∈ G.crossing
    · have h₂ : spinsAt pos (S i) =
          G.occupied.biUnion fun c => {v ∈ spinsAt pos (S i) | G.cell (pos v) = c} := by
        ext v
        rw [mem_biUnion]
        refine ⟨fun hv => ⟨G.cell (pos v), ?_, mem_filter.mpr ⟨hv, rfl⟩⟩,
          fun ⟨c, _, hv⟩ => (mem_filter.mp hv).1⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ (mem_spinsAt.mp hv)⟩)
      conv_lhs => rw [eq_sum_unitOn (hB i)]
      simp only [t, e, P, if_pos hi]
      refine sum_congr rfl fun p _ => ?_
      rw [← unitOn_biUnion (fun c c' h => (hD c c' h).mono
        (fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩)
        fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩), ← h₂]
    · simp only [t, e, P, if_neg hi, sum_singleton, one_smul]
      exact (cprod_ite_eq (mem_union_left _ (mem_image_of_mem _ (mem_compl.mpr hi))) _).symm
  -- the sum for the product
  have h₂ : (List.ofFn B).prod = ∑ α ∈ G.terms pos q, (∏ i ∈ G.crossing, B i (α i).1 (α i).2) •
      cprod G.occupied fun c => (List.ofFn (G.part pos B α c)).prod := by
    calc (List.ofFn B).prod
        = MultilinearMap.mkPiAlgebraFin ℂ N (Op W q)
            fun i => ∑ p ∈ t i, e i p • cprod G.occupied (P i p) := by
          rw [MultilinearMap.mkPiAlgebraFin_apply]
          exact congrArg (fun F => (List.ofFn F).prod) (funext h₁)
      _ = ∑ α ∈ G.terms pos q, MultilinearMap.mkPiAlgebraFin ℂ N (Op W q)
            fun i => e i (α i) • cprod G.occupied (P i (α i)) := MultilinearMap.map_sum_finset _ _ _
      _ = _ := by
          refine sum_congr rfl fun α _ => ?_
          rw [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply]
          congr 1
          · simp only [e]
            rw [prod_ite_mem, univ_inter]
          · rw [List.ofFn_eq_map, list_prod_cprod hD fun i c => ?_]
            · simp only [List.ofFn_eq_map]
              rfl
            · exact G.supportedOn_part hB α c i
  rw [h₂, Matrix.sum_apply]
  refine sum_congr rfl fun α _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, cprod_apply_zero hD fun c => ?_]
  · rfl
  · refine SupportedOn.list_prod fun A hA => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    exact G.supportedOn_part hB α c i

/-- The amplitude of a cell depends only on the operators whose patches lie in this cell. -/
theorem cellAmp_congr (h : ∀ i ∉ G.crossing, G.home i = c → B i = B' i) :
    G.cellAmp pos B α c = G.cellAmp pos B' α c := by
  rw [cellAmp, cellAmp, G.part_congr h]

/-- The amplitude of a cell has modulus at most one, if the operators have norm at most one. -/
theorem norm_cellAmp_le (hB : ∀ i, ‖B i‖ ≤ 1) : ‖G.cellAmp pos B α c‖ ≤ 1 := by
  rw [cellAmp]
  refine (Gibbs.entry_le_norm (List.ofFn (G.part pos B α c)).prod 0 0).trans
    (norm_list_prod_le_one fun A hA => ?_)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
  exact G.norm_part_le hB α c i

variable (pos) in
/-- The amplitudes of the cells that contain only parts of crossing patches. All factors in such a cell are
parts of matrix units, so the number does not depend on the operators. -/
def coeff (α : Fin N → Word W q × Word W q) : ℂ :=
  ∏ c ∈ G.occupied \ G.cells, G.cellAmp pos (fun _ => 1) α c

theorem norm_coeff_le : ‖G.coeff pos α‖ ≤ 1 := by
  rw [coeff, norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun c _ => G.norm_cellAmp_le fun _ => GateCalculus.norm_one_le

/-- The expansion with at most `N` factors in every term: one for every crossing patch and one for every cell
that contains a patch. The coefficients do not depend on the operators. -/
theorem amplitude_eq_coeff (hB : ∀ i, SupportedOn (spinsAt pos (S i)) (B i)) :
    (List.ofFn B).prod 0 0 = ∑ α ∈ G.terms pos q, G.coeff pos α *
      ((∏ i ∈ G.crossing, B i (α i).1 (α i).2) * ∏ c ∈ G.cells, G.cellAmp pos B α c) := by
  rw [G.amplitude_eq hB]
  refine sum_congr rfl fun α _ => ?_
  have h : G.coeff pos α = ∏ c ∈ G.occupied \ G.cells, G.cellAmp pos B α c :=
    prod_congr rfl fun c hc => G.cellAmp_congr fun i hi h =>
      absurd (mem_image.mpr ⟨i, mem_compl.mpr hi, h⟩) (mem_sdiff.mp hc).2
  have h' : G.cells ⊆ G.occupied := subset_union_left
  rw [h, ← prod_sdiff h']
  ring

/-- The number of terms. -/
theorem card_terms : #(G.terms pos q) = ∏ i ∈ G.crossing, q ^ (2 * #(spinsAt pos (S i))) := by
  rw [terms, Fintype.card_piFinset]
  have h (i : Fin N) : #(if i ∈ G.crossing then
      wordsOn (spinsAt pos (S i)) q ×ˢ wordsOn (spinsAt pos (S i)) q else {(0, 0)}) =
      if i ∈ G.crossing then q ^ (2 * #(spinsAt pos (S i))) else 1 := by
    split_ifs
    · rw [card_product, card_wordsOn, ← pow_add, two_mul]
    · exact card_singleton _
  rw [prod_congr rfl fun i _ => h i, prod_ite_mem, univ_inter]

/-- **There are few terms**, if the pitch `w` of the grid is large. Here `N₀` bounds the number of spins at
one site. -/
theorem card_terms_le [NeZero L] (hw : 1 ≤ w) (hS : ∀ i, DiamLE (S i) ρ) (hN₀ : ∀ s, #{v | pos v = s} ≤ N₀) :
    #(G.terms pos q) ≤ q ^ (2 * (N₀ * (2 * ρ + 1) ^ 2) * (4 * ρ * N / w)) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h₁ : #G.crossing ≤ 4 * ρ * N / w := (Nat.le_div_iff_mul_le hw).mpr (by rw [mul_comm]; exact G.few)
  rw [card_terms]
  calc ∏ i ∈ G.crossing, q ^ (2 * #(spinsAt pos (S i)))
      ≤ ∏ _i ∈ G.crossing, q ^ (2 * (N₀ * (2 * ρ + 1) ^ 2)) := prod_le_prod' fun i _ =>
        Nat.pow_le_pow_right hq (Nat.mul_le_mul_left 2 (card_spinsAt_le hN₀ (hS i)))
    _ = q ^ (2 * (N₀ * (2 * ρ + 1) ^ 2) * #G.crossing) := by rw [prod_const, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _ h₁)

end PatchGrid

/-! ### Digit norms, and scalar local functions -/

namespace GridAmplitude

section Digits
variable {J : Type*} [Fintype J] [DecidableEq J] {R : J → ℝ}

theorem digitNorm_list_prod_le {𝔸 ι : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] (hR : ∀ j, 1 ≤ R j) {A : ℝ}
    (hA : 0 ≤ A) (F : ι → (J → Bool) → 𝔸) (l : List ι) (h : ∀ i ∈ l, digitNorm R (F i) ≤ A) :
    digitNorm R (fun y => (l.map fun i => F i y).prod) ≤ A ^ l.length := by
  induction l with
  | nil => simp [digitNorm_const]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [pow_succ']
    exact (digitNorm_mul_le hR (F i) fun y => (l.map fun i => F i y).prod).trans
      (mul_le_mul (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem i hj))
        (digitNorm_nonneg hR) hA)

theorem digitNorm_entry_le {m : Type*} [Fintype m] [DecidableEq m] (hR : ∀ j, 1 ≤ R j)
    (f : (J → Bool) → Matrix m m ℂ) (a b : m) : digitNorm R (fun y => f y a b) ≤ digitNorm R f := by
  refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => zero_le_one.trans (hR j))
  have h : digitCoeff (fun y => f y a b) T = digitCoeff f T a b := by
    rw [digitCoeff, digitCoeff, Matrix.sum_apply]
    rfl
  rw [h]
  exact Gibbs.entry_le_norm (digitCoeff f T) a b

end Digits
end GridAmplitude

section Scalars
variable {L : ℕ} {𝒳 : Bits L} {ρ ρ' m N : ℕ} {A A' P : ℝ} {f : 𝒳.Cfg → ℂ}

/-- The constant one. -/
def ScalarLetter.one (𝒳 : Bits L) (ρ : ℕ) (hA : 1 ≤ A) : ScalarLetter 𝒳 ρ A where
  fn _ := 1
  patch := ∅
  diam := diamLE_empty ρ
  loc _ _ _ := rfl
  norm_le _ := norm_one.le
  digits _ := by rw [digitNorm_const, norm_one]; exact hA

/-- A scalar local function with weaker bounds. -/
def ScalarLetter.mono (F : ScalarLetter 𝒳 ρ A) (hρ : ρ ≤ ρ') (hA : A ≤ A') : ScalarLetter 𝒳 ρ' A' where
  fn := F.fn
  patch := F.patch
  diam x hx y hy := (F.diam x hx y hy).trans hρ
  loc := F.loc
  norm_le := F.norm_le
  digits u := (F.digits u).trans hA

/-- **Padding.** A sum with at most `m` terms of products of at most `N` scalar local functions is a local
computation with `m` terms and `N` factors. -/
theorem GridAmplitude.localSum_of_card_le {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hA : 1 ≤ A) (hP : 0 ≤ P) (c : ι → ℂ) (F : ∀ i, κ i → ScalarLetter 𝒳 ρ A) (hm : Fintype.card ι ≤ m)
    (hN : ∀ i, Fintype.card (κ i) ≤ N) (hc : ∀ i, ‖c i‖ ≤ P)
    (hf : ∀ x, f x = ∑ i, c i * ∏ k, (F i k).fn x) : LocalSum 𝒳 ρ A P m N f := by
  classical
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let e' : ∀ i, κ i ↪ Fin N := fun i =>
    (Function.Embedding.nonempty_of_card_le (by simpa using hN i) : Nonempty (κ i ↪ Fin N)).some
  -- the missing factors are one, and the missing coefficients are zero
  let one : ScalarLetter 𝒳 ρ A := ScalarLetter.one 𝒳 ρ hA
  let F' : ι → Fin N → ScalarLetter 𝒳 ρ A := fun i => Function.extend (e' i) (F i) fun _ => one
  refine ⟨Function.extend e c 0, Function.extend e F' fun _ _ => one, fun i => ?_, fun x => ?_⟩
  · by_cases h : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hc k
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, norm_zero]
      exact hP
  · rw [hf x]
    refine Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun i => ?_
    · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_mul]
    · rw [e.injective.extend_apply, e.injective.extend_apply]
      congr 1
      refine Fintype.prod_of_injective (e' i) (e' i).injective _ _ (fun j hj => ?_) fun k => ?_
      · simp only [F']
        rw [Function.extend_apply' _ _ _ hj]
        rfl
      · simp only [F']
        rw [(e' i).injective.extend_apply]

end Scalars

/-! ### The amplitude of a word of letters -/

section Letters
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q ρ w N N₀ : ℕ}
  {A : ℝ}

/-- A matrix element of a letter. -/
def Letter.entry (a : Letter 𝒳 pos q ρ A) (i j : Word W q) : ScalarLetter 𝒳 ρ A where
  fn x := a.op x i j
  patch := a.patch
  diam := a.diam
  loc x x' h := by rw [a.loc x x' h]
  norm_le x := (Gibbs.entry_le_norm (a.op x) i j).trans (a.norm_le x)
  digits u := (digitNorm_entry_le 𝒳.one_le_R (fun y => a.op (u, y)) i j).trans (a.digits u)

variable [NeZero L] [NeZero q] {l : List (Letter 𝒳 pos q ρ A)}

/-- The amplitude of a cell for a word of letters. It depends only on the bits in this cell. -/
def PatchGrid.cellLetter (G : PatchGrid (fun i : Fin l.length => (l.get i).patch) w ρ) (hA : 1 ≤ A)
    (α : Fin l.length → Word W q × Word W q) (c : ℕ × ℕ) : ScalarLetter 𝒳 (4 * w) (A ^ l.length) where
  fn x := G.cellAmp pos (fun i => (l.get i).op x) α c
  patch := {s | G.cell s = c}
  diam x hx y hy := G.dist_le x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  loc x x' h := G.cellAmp_congr fun i hi hc => (l.get i).loc x x' <| h.mono fun s hs =>
    mem_filter.mpr ⟨mem_univ s, (G.inside i hi s hs).trans hc⟩
  norm_le x := G.norm_cellAmp_le fun i => (l.get i).norm_le x
  digits u := by
    simp only [PatchGrid.cellAmp, List.ofFn_eq_map]
    refine (digitNorm_entry_le 𝒳.one_le_R (fun y =>
      ((List.finRange l.length).map (G.part pos (fun i => (l.get i).op (u, y)) α c)).prod) 0 0).trans ?_
    refine (digitNorm_list_prod_le 𝒳.one_le_R (zero_le_one.trans hA)
      (fun i y => G.part pos (fun i => (l.get i).op (u, y)) α c i) _ fun i _ => ?_).trans_eq
        (by rw [List.length_finRange])
    simp only [PatchGrid.part]
    split_ifs
    · rw [digitNorm_const]
      exact (norm_unitOn_le _ _ _).trans hA
    · exact (l.get i).digits u
    · rw [digitNorm_const, norm_one]
      exact hA

/-- **The amplitude of a word of letters** is a sum of products of scalar local functions of the input: one
matrix element for every letter that the grid cuts, and one amplitude for every cell that contains a letter.
For at most `N` letters of diameter `ρ` there are at most `N` factors and `q ^ O(ρ³ N / w)` terms. Every
function depends only on the bits in a set of diameter `4 w`. -/
theorem Letter.localSum_prod (l : List (Letter 𝒳 pos q ρ A)) (hl : l.length ≤ N) (hA : 1 ≤ A) (hw : 1 ≤ w)
    (hρ : ρ ≤ 4 * w) (hN₀ : ∀ s, #{v | pos v = s} ≤ N₀) :
    LocalSum 𝒳 (4 * w) (A ^ N) 1 (q ^ (2 * (N₀ * (2 * ρ + 1) ^ 2) * (4 * ρ * N / w))) N
      fun x => Letter.prod l x 0 0 := by
  have hS : ∀ i : Fin l.length, DiamLE (l.get i).patch ρ := fun i => (l.get i).diam
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨G⟩ := exists_patchGrid hw hS
  refine localSum_of_card_le (ι := G.terms pos q) (κ := fun _ => G.crossing ⊕ G.cells) (one_le_pow₀ hA)
    zero_le_one (fun α => G.coeff pos α.1)
    (fun α => Sum.elim (fun i => ((l.get i).entry (α.1 i).1 (α.1 i).2).mono hρ ?_)
      fun c => (G.cellLetter hA α.1 c).mono le_rfl (pow_le_pow_right₀ hA hl))
    ?_ (fun _ => ?_) (fun α => G.norm_coeff_le) fun x => ?_
  · exact le_self_pow₀ hA (Nat.pos_iff_ne_zero.mp (((Nat.zero_le _).trans_lt i.1.2).trans_le hl))
  · rw [Fintype.card_coe]
    exact (G.card_terms_le hw hS hN₀).trans (Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ hl))))
  · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    exact G.card_crossing_add_card_cells_le.trans hl
  · have h₁ : Letter.prod l x = (List.ofFn fun i => (l.get i).op x).prod := by
      rw [show (fun i => (l.get i).op x) = (fun a : Letter 𝒳 pos q ρ A => a.op x) ∘ l.get from rfl,
        ← List.map_ofFn, List.ofFn_get]
      rfl
    rw [h₁, G.amplitude_eq_coeff fun i => (l.get i).supp x, ← sum_coe_sort]
    refine sum_congr rfl fun α _ => ?_
    rw [Fintype.prod_sum_type, ← prod_coe_sort, ← prod_coe_sort G.cells]
    rfl

end Letters

end LocalExpectations
