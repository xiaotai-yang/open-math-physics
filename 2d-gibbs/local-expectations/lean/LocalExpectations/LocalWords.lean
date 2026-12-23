import GibbsDepth.GateCalculus
import GibbsDepth.TorusGeometry
import GibbsDepth.FreeCircuits

/-!
# Local functions of the input, letters and word sums

The local computations of Section 7 are organized here without random sampling. The input is a word of bits with
positions on the torus (`Bits`). The bits `I` are few per site and are read from tables. The bits `J` are the low
digits of the matrix elements. A function depends very little on them, and this is measured by `digitNorm`.

* `Letter`: a family of operators that act near one place, depend only on the bits near this place, and have norm
  at most one.
* `Words`: an operator that is a finite sum of products of letters. The places and the coefficients do not depend
  on the input. With `n` the number of letters of a word, `P` bounds the sum of `|c| Λ ^ n` over all words and `M`
  bounds the sum of `μ ^ n`. With `Λ > 1` long words are negligible, and with `μ < 1` there are few short words,
  `Words.exists_truncation`.
* `ScalarLetter`, `LocalSum`: the same for numbers. This is the form that a program evaluates.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

/-! ### Bits and digits -/

/-- The input bits of a local computation with their positions. The bits `I` are read from tables. The bits `J`
are low digits, and a large number `R j` means that the digit `j` matters little. -/
structure Bits (L : ℕ) where
  I : Type
  J : Type
  [fintypeI : Fintype I]
  [decI : DecidableEq I]
  [fintypeJ : Fintype J]
  [decJ : DecidableEq J]
  posI : I → Site L
  posJ : J → Site L
  R : J → ℝ
  one_le_R : ∀ j, 1 ≤ R j

attribute [instance] Bits.fintypeI Bits.decI Bits.fintypeJ Bits.decJ

namespace Bits
variable {L : ℕ} (𝒳 : Bits L)

/-- The values of all input bits. -/
abbrev Cfg := (𝒳.I → Bool) × (𝒳.J → Bool)

/-- Two inputs agree on the sites in `S`. -/
def AgreeOn (S : Finset (Site L)) (x x' : 𝒳.Cfg) : Prop :=
  (∀ i, 𝒳.posI i ∈ S → x.1 i = x'.1 i) ∧ ∀ j, 𝒳.posJ j ∈ S → x.2 j = x'.2 j

variable {𝒳}

theorem AgreeOn.mono {S S' : Finset (Site L)} {x x' : 𝒳.Cfg} (h : 𝒳.AgreeOn S' x x') (hS : S ⊆ S') :
    𝒳.AgreeOn S x x' := ⟨fun i hi => h.1 i (hS hi), fun j hj => h.2 j (hS hj)⟩

theorem AgreeOn.symm {S : Finset (Site L)} {x x' : 𝒳.Cfg} (h : 𝒳.AgreeOn S x x') : 𝒳.AgreeOn S x' x :=
  ⟨fun i hi => (h.1 i hi).symm, fun j hj => (h.2 j hj).symm⟩

end Bits

/-- The coefficient of the product of the digits in `T`, if a function of digits is written as a polynomial of
degree one in every digit. -/
def digitCoeff {J E : Type*} [DecidableEq J] [AddCommGroup E] (f : (J → Bool) → E) (T : Finset J) : E :=
  ∑ T' ∈ T.powerset, (-1 : ℤ) ^ (#T - #T') • f fun j => decide (j ∈ T')

/-- The sum of the norms of all coefficients with the weights `R`. A bound means that the coefficient of `T` is
small like `1 / ∏ R`. -/
def digitNorm {J E : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] (R : J → ℝ) (f : (J → Bool) → E) :
    ℝ := ∑ T, (∏ j ∈ T, R j) * ‖digitCoeff f T‖

section Digits
variable {J E : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] {R : J → ℝ} {f : (J → Bool) → E}

theorem digitNorm_nonneg (hR : ∀ j, 1 ≤ R j) : 0 ≤ digitNorm R f :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun j _ => zero_le_one.trans (hR j)) (norm_nonneg _)

theorem digitCoeff_const (c : E) (T : Finset J) : digitCoeff (fun _ => c) T = if T = ∅ then c else 0 := by
  rw [digitCoeff, ← sum_smul]
  have h : ∑ T' ∈ T.powerset, (-1 : ℤ) ^ (#T - #T') = if T = ∅ then 1 else 0 := by
    have h1 : ∑ T' ∈ T.powerset, (-1 : ℤ) ^ (#T - #T') = (-1) ^ #T * ∑ T' ∈ T.powerset, (-1 : ℤ) ^ #T' := by
      rw [mul_sum]
      refine sum_congr rfl fun T' hT' => ?_
      have h2 := card_le_card (mem_powerset.mp hT')
      rw [← pow_add]
      have h3 : #T + #T' = (#T - #T') + 2 * #T' := by omega
      rw [h3, pow_add, pow_mul]; simp
    rw [h1, sum_powerset_neg_one_pow_card]
    split_ifs with h2 <;> simp [h2]
  rw [h]; split_ifs <;> simp

theorem digitNorm_const (c : E) : digitNorm R (fun _ : J → Bool => c) = ‖c‖ := by
  rw [digitNorm, sum_eq_single ∅]
  · rw [digitCoeff_const, if_pos rfl]; simp
  · intro T _ hT
    rw [digitCoeff_const, if_neg hT, norm_zero, mul_zero]
  · intro h; exact absurd (mem_univ _) h

theorem digitCoeff_add (f g : (J → Bool) → E) (T : Finset J) :
    digitCoeff (fun y => f y + g y) T = digitCoeff f T + digitCoeff g T := by
  simp only [digitCoeff, smul_add, sum_add_distrib]

theorem digitNorm_add_le (hR : ∀ j, 1 ≤ R j) (f g : (J → Bool) → E) :
    digitNorm R (fun y => f y + g y) ≤ digitNorm R f + digitNorm R g := by
  rw [digitNorm, digitNorm, digitNorm, ← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  rw [digitCoeff_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (prod_nonneg fun j _ => zero_le_one.trans (hR j))

/-- Isometries respect the digit norm. -/
theorem digitNorm_comp {F : Type*} [NormedAddCommGroup F] (φ : E →+ F) (h : ∀ e, ‖φ e‖ = ‖e‖) :
    digitNorm R (fun y => φ (f y)) = digitNorm R f := by
  refine sum_congr rfl fun T _ => ?_
  have h1 : digitCoeff (fun y => φ (f y)) T = φ (digitCoeff f T) := by
    simp only [digitCoeff, map_sum, map_zsmul]
  rw [h1, h]

end Digits

/-! ### Letters -/

section Letters
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

/-- The spins at the sites of `S`. -/
def spinsAt (pos : W → Site L) (S : Finset (Site L)) : Finset W := univ.filter fun w => pos w ∈ S

theorem mem_spinsAt {pos : W → Site L} {S : Finset (Site L)} {w : W} : w ∈ spinsAt pos S ↔ pos w ∈ S := by
  simp [spinsAt]

theorem spinsAt_mono {pos : W → Site L} {S S' : Finset (Site L)} (h : S ⊆ S') : spinsAt pos S ⊆ spinsAt pos S' :=
  fun w hw => mem_spinsAt.mpr (h (mem_spinsAt.mp hw))

/-- **A letter**: a family of operators of norm at most one on the spins at a set of sites of diameter at most
`ρ`. It depends only on the bits at these sites, and `A` bounds its dependence on the digits. -/
structure Letter (𝒳 : Bits L) (pos : W → Site L) (q ρ : ℕ) (A : ℝ) where
  op : 𝒳.Cfg → Op W q
  patch : Finset (Site L)
  diam : DiamLE patch ρ
  supp : ∀ x, SupportedOn (spinsAt pos patch) (op x)
  loc : ∀ x x', 𝒳.AgreeOn patch x x' → op x = op x'
  norm_le : ∀ x, ‖op x‖ ≤ 1
  digits : ∀ u, digitNorm 𝒳.R (fun y => op (u, y)) ≤ A

/-- The product of a list of letters. -/
def Letter.prod {𝒳 : Bits L} {pos : W → Site L} {q ρ : ℕ} {A : ℝ} (l : List (Letter 𝒳 pos q ρ A)) (x : 𝒳.Cfg) :
    Op W q := (l.map fun a => a.op x).prod

variable {𝒳 : Bits L} {pos : W → Site L} {q ρ : ℕ} {A : ℝ}

theorem Letter.prod_append (l l' : List (Letter 𝒳 pos q ρ A)) (x : 𝒳.Cfg) :
    Letter.prod (l ++ l') x = Letter.prod l x * Letter.prod l' x := by
  rw [Letter.prod, List.map_append, List.prod_append]; rfl

theorem Letter.norm_prod_le [NeZero q] (l : List (Letter 𝒳 pos q ρ A)) (x : 𝒳.Cfg) : ‖Letter.prod l x‖ ≤ 1 := by
  induction l with
  | nil => rw [Letter.prod, List.map_nil, List.prod_nil]; exact norm_one.le
  | cons a l ih =>
    have h : Letter.prod (a :: l) x = a.op x * Letter.prod l x := by simp [Letter.prod]
    rw [h]
    exact (norm_mul_le _ _).trans (mul_le_one₀ (a.norm_le x) (norm_nonneg _) ih)

theorem digitNorm_conjTranspose {J : Type*} [Fintype J] [DecidableEq J] (R : J → ℝ) (f : (J → Bool) → Op W q) :
    digitNorm R (fun y => (f y)ᴴ) = digitNorm R f := by
  refine sum_congr rfl fun T _ => ?_
  have h1 : digitCoeff (fun y => (f y)ᴴ) T = (digitCoeff f T)ᴴ := by
    rw [digitCoeff, digitCoeff, conjTranspose_sum]
    exact sum_congr rfl fun T' _ => (conjTranspose_zsmul _ _).symm
  rw [h1, l2_opNorm_conjTranspose]

/-- The adjoint of a letter. -/
def Letter.adj (a : Letter 𝒳 pos q ρ A) : Letter 𝒳 pos q ρ A where
  op x := (a.op x)ᴴ
  patch := a.patch
  diam := a.diam
  supp x := (a.supp x).conjTranspose
  loc x x' h := by rw [a.loc x x' h]
  norm_le x := by rw [l2_opNorm_conjTranspose]; exact a.norm_le x
  digits u := (digitNorm_conjTranspose 𝒳.R fun y => a.op (u, y)).le.trans (a.digits u)

theorem Letter.prod_adj (l : List (Letter 𝒳 pos q ρ A)) (x : 𝒳.Cfg) :
    Letter.prod (l.reverse.map Letter.adj) x = (Letter.prod l x)ᴴ := by
  induction l with
  | nil => simp [Letter.prod]
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, Letter.prod_append, ih]
    have h : Letter.prod (a :: l) x = a.op x * Letter.prod l x := by simp [Letter.prod]
    rw [h, conjTranspose_mul]
    simp [Letter.prod, Letter.adj]

/-! ### Word sums -/

/-- **A word sum**: a finite sum of products of letters. The places of the letters and the coefficients do not
depend on the input. Two weights are bounded separately: `P` bounds the sum of `|c| Λ ^ n` and controls the
values, and `M` bounds the sum of `μ ^ n` and controls the number of words. Here `n` is the number of letters. -/
def Words (𝒳 : Bits L) (pos : W → Site L) {q : ℕ} (ρ : ℕ) (A Λ μ P M : ℝ) (f : 𝒳.Cfg → Op W q) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℂ) (w : Fin m → List (Letter 𝒳 pos q ρ A)),
    ∑ i, ‖c i‖ * Λ ^ (w i).length ≤ P ∧ ∑ i, μ ^ (w i).length ≤ M ∧ ∀ x, f x = ∑ i, c i • Letter.prod (w i) x

variable {Λ μ P P' M M' : ℝ} {f g : 𝒳.Cfg → Op W q}

/-- Word sums may be indexed by any finite type. -/
theorem Words.of_fintype {ι : Type*} [Fintype ι] (c : ι → ℂ) (w : ι → List (Letter 𝒳 pos q ρ A))
    (hP : ∑ i, ‖c i‖ * Λ ^ (w i).length ≤ P) (hM : ∑ i, μ ^ (w i).length ≤ M)
    (hf : ∀ x, f x = ∑ i, c i • Letter.prod (w i) x) : Words 𝒳 pos ρ A Λ μ P M f := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => c (e.symm i), fun i => w (e.symm i), ?_, ?_, fun x => ?_⟩
  · rw [e.symm.sum_comp fun i => ‖c i‖ * Λ ^ (w i).length]; exact hP
  · rw [e.symm.sum_comp fun i => μ ^ (w i).length]; exact hM
  · rw [hf x, e.symm.sum_comp fun i => c i • Letter.prod (w i) x]

theorem Words.mono (h : Words 𝒳 pos ρ A Λ μ P M f) (hP : P ≤ P') (hM : M ≤ M') :
    Words 𝒳 pos ρ A Λ μ P' M' f := by
  obtain ⟨m, c, w, h1, h2, h3⟩ := h
  exact ⟨m, c, w, h1.trans hP, h2.trans hM, h3⟩

theorem Words.congr (h : Words 𝒳 pos ρ A Λ μ P M f) (hf : ∀ x, g x = f x) : Words 𝒳 pos ρ A Λ μ P M g := by
  obtain ⟨m, c, w, h1, h2, h3⟩ := h
  exact ⟨m, c, w, h1, h2, fun x => (hf x).trans (h3 x)⟩

theorem Words.nonneg (hΛ : 0 ≤ Λ) (h : Words 𝒳 pos ρ A Λ μ P M f) : 0 ≤ P := by
  obtain ⟨m, c, w, h1, -, -⟩ := h
  exact (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hΛ _)).trans h1

theorem Words.count_nonneg (hμ : 0 ≤ μ) (h : Words 𝒳 pos ρ A Λ μ P M f) : 0 ≤ M := by
  obtain ⟨m, c, w, -, h2, -⟩ := h
  exact (sum_nonneg fun i _ => pow_nonneg hμ _).trans h2

theorem Words.zero : Words 𝒳 pos ρ A Λ μ 0 0 (fun _ => (0 : Op W q)) :=
  ⟨0, Fin.elim0, Fin.elim0, by simp, by simp, fun x => by simp⟩

/-- Multiples of one. -/
theorem Words.scalar (c : ℂ) : Words 𝒳 pos ρ A Λ μ ‖c‖ 1 (fun _ => c • (1 : Op W q)) :=
  Words.of_fintype (ι := Unit) (fun _ => c) (fun _ => []) (by simp) (by simp) fun x => by simp [Letter.prod]

theorem Words.one : Words 𝒳 pos ρ A Λ μ 1 1 (fun _ => (1 : Op W q)) :=
  ((Words.scalar (1 : ℂ)).mono (by simp) le_rfl).congr fun _ => (one_smul ℂ _).symm

/-- A multiple of one letter. -/
theorem Words.letter (c : ℂ) (a : Letter 𝒳 pos q ρ A) :
    Words 𝒳 pos ρ A Λ μ (‖c‖ * Λ) μ fun x => c • a.op x :=
  Words.of_fintype (ι := Unit) (fun _ => c) (fun _ => [a]) (by simp) (by simp) fun x => by simp [Letter.prod]

theorem Words.add (h : Words 𝒳 pos ρ A Λ μ P M f) (h' : Words 𝒳 pos ρ A Λ μ P' M' g) :
    Words 𝒳 pos ρ A Λ μ (P + P') (M + M') fun x => f x + g x := by
  obtain ⟨m, c, w, h1, h2, h3⟩ := h
  obtain ⟨m', c', w', h1', h2', h3'⟩ := h'
  refine Words.of_fintype (ι := Fin m ⊕ Fin m') (Sum.elim c c') (Sum.elim w w') ?_ ?_ fun x => ?_
  · rw [Fintype.sum_sum_type]; exact add_le_add h1 h1'
  · rw [Fintype.sum_sum_type]; exact add_le_add h2 h2'
  · rw [Fintype.sum_sum_type, h3 x, h3' x]; rfl

theorem Words.sum {ι : Type*} (s : Finset ι) {P M : ι → ℝ} {f : ι → 𝒳.Cfg → Op W q}
    (h : ∀ i ∈ s, Words 𝒳 pos ρ A Λ μ (P i) (M i) (f i)) :
    Words 𝒳 pos ρ A Λ μ (∑ i ∈ s, P i) (∑ i ∈ s, M i) fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Words.zero
  | insert i s hi ih =>
    have h1 := (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using h1

theorem Words.mul (hΛ : 0 ≤ Λ) (hμ : 0 ≤ μ) (h : Words 𝒳 pos ρ A Λ μ P M f) (h' : Words 𝒳 pos ρ A Λ μ P' M' g) :
    Words 𝒳 pos ρ A Λ μ (P * P') (M * M') fun x => f x * g x := by
  have hP := h.nonneg hΛ
  have hM := h.count_nonneg hμ
  obtain ⟨m, c, w, h1, h2, h3⟩ := h
  obtain ⟨m', c', w', h1', h2', h3'⟩ := h'
  refine Words.of_fintype (ι := Fin m × Fin m') (fun i => c i.1 * c' i.2) (fun i => w i.1 ++ w' i.2)
    ?_ ?_ fun x => ?_
  · refine le_trans (le_of_eq ?_) (mul_le_mul h1 h1'
      (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hΛ _)) hP)
    rw [Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [List.length_append, norm_mul, pow_add, mul_mul_mul_comm]
  · refine le_trans (le_of_eq ?_) (mul_le_mul h2 h2' (sum_nonneg fun i _ => pow_nonneg hμ _) hM)
    rw [Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [List.length_append, pow_add]
  · rw [Fintype.sum_prod_type, h3 x, h3' x, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Letter.prod_append, smul_mul_smul_comm]

/-- Multiplication with a number that does not depend on the input. -/
theorem Words.smul (c : ℂ) (h : Words 𝒳 pos ρ A Λ μ P M f) :
    Words 𝒳 pos ρ A Λ μ (‖c‖ * P) M fun x => c • f x := by
  obtain ⟨m, a, w, h1, h2, h3⟩ := h
  refine ⟨m, fun i => c * a i, w, ?_, h2, fun x => ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (norm_nonneg c))
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [norm_mul, mul_assoc]
  · beta_reduce
    rw [h3 x, smul_sum]
    exact sum_congr rfl fun i _ => smul_smul _ _ _

theorem Words.listProd {ι : Type*} (hΛ : 0 ≤ Λ) (hμ : 0 ≤ μ) {P M : ι → ℝ} {f : ι → 𝒳.Cfg → Op W q} (l : List ι)
    (h : ∀ i ∈ l, Words 𝒳 pos ρ A Λ μ (P i) (M i) (f i)) :
    Words 𝒳 pos ρ A Λ μ (l.map P).prod (l.map M).prod fun x => (l.map fun i => f i x).prod := by
  induction l with
  | nil => simpa using Words.one
  | cons i l ih =>
    have h1 := (h i List.mem_cons_self).mul hΛ hμ (ih fun j hj => h j (List.mem_cons_of_mem i hj))
    simpa only [List.map_cons, List.prod_cons] using h1

theorem Words.adj (h : Words 𝒳 pos ρ A Λ μ P M f) : Words 𝒳 pos ρ A Λ μ P M fun x => (f x)ᴴ := by
  obtain ⟨m, c, w, h1, h2, h3⟩ := h
  refine ⟨m, fun i => star (c i), fun i => (w i).reverse.map Letter.adj, ?_, ?_, fun x => ?_⟩
  · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h1
    rw [List.length_map, List.length_reverse, norm_star]
  · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h2
    rw [List.length_map, List.length_reverse]
  · beta_reduce
    rw [h3 x, conjTranspose_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, Letter.prod_adj]

theorem Words.norm_le [NeZero q] (hΛ : 1 ≤ Λ) (h : Words 𝒳 pos ρ A Λ μ P M f) (x : 𝒳.Cfg) : ‖f x‖ ≤ P := by
  obtain ⟨m, c, w, h1, -, h3⟩ := h
  rw [h3 x]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun i _ => ?_) h1)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((Letter.norm_prod_le _ x).trans (one_le_pow₀ hΛ)) (norm_nonneg _)

/-- **Long words are negligible, and there are few short ones.** -/
theorem Words.exists_truncation [NeZero q] (hΛ : 1 < Λ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (h : Words 𝒳 pos ρ A Λ μ P M f) (N : ℕ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (w : Fin m → List (Letter 𝒳 pos q ρ A)),
      (m : ℝ) ≤ M * (1 / μ) ^ N ∧ (∀ i, (w i).length ≤ N) ∧ (∀ i, ‖c i‖ ≤ P) ∧
        ∀ x, ‖f x - ∑ i, c i • Letter.prod (w i) x‖ ≤ P * (1 / Λ) ^ (N + 1) := by
  classical
  obtain ⟨m, c, w, h1, h1', h2⟩ := h
  have hΛ0 : 0 < Λ := by linarith
  have h0 : ∀ i, 0 ≤ ‖c i‖ * Λ ^ (w i).length := fun i => by positivity
  set s : Finset (Fin m) := univ.filter fun i => (w i).length ≤ N with hs
  let e : Fin #s ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨#s, fun i => c (e i), fun i => w (e i), ?_, fun i => (mem_filter.mp (e i).2).2, fun i => ?_, fun x => ?_⟩
  · have h3 : (#s : ℝ) * μ ^ N ≤ M := by
      refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ =>
        pow_nonneg hμ.le (w i).length).trans h1')
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun i hi => pow_le_pow_of_le_one hμ.le hμ1 (mem_filter.mp hi).2
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hμ N)]
    exact h3
  · refine le_trans ?_ ((single_le_sum (fun i _ => h0 i) (mem_univ (e i : Fin m))).trans h1)
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hΛ.le)
  · have h4 : ∑ i, c (e i) • Letter.prod (w (e i)) x = ∑ i ∈ s, c i • Letter.prod (w i) x := by
      rw [e.sum_comp fun i : s => c i • Letter.prod (w i) x]
      exact sum_coe_sort s fun i => c i • Letter.prod (w i) x
    rw [h4, h2 x, ← sum_sdiff (subset_univ s), add_sub_cancel_right]
    refine (norm_sum_le _ _).trans ?_
    have h5 : ∀ i ∈ univ \ s, ‖c i • Letter.prod (w i) x‖ ≤
        ‖c i‖ * Λ ^ (w i).length * (1 / Λ) ^ (N + 1) := fun i hi => by
      have hl : N + 1 ≤ (w i).length := by
        by_contra h6
        exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, by omega⟩)
      rw [norm_smul]
      calc ‖c i‖ * ‖Letter.prod (w i) x‖ ≤ ‖c i‖ * 1 :=
            mul_le_mul_of_nonneg_left (Letter.norm_prod_le _ x) (norm_nonneg _)
        _ = ‖c i‖ * (Λ ^ (N + 1) * (1 / Λ) ^ (N + 1)) := by
            rw [← mul_pow, mul_one_div_cancel hΛ0.ne', one_pow]
        _ ≤ ‖c i‖ * (Λ ^ (w i).length * (1 / Λ) ^ (N + 1)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ.le hl) ?_)
              (norm_nonneg _)
            positivity
        _ = _ := by ring
    refine (sum_le_sum h5).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h0 i).trans h1

/-! ### Word sums up to a small error -/

/-- A family of operators within `δ` of a word sum. -/
def NearWords (𝒳 : Bits L) (pos : W → Site L) {q : ℕ} (ρ : ℕ) (A Λ μ P M δ : ℝ) (f : 𝒳.Cfg → Op W q) : Prop :=
  ∃ g, Words 𝒳 pos ρ A Λ μ P M g ∧ ∀ x, ‖f x - g x‖ ≤ δ

variable {δ δ' : ℝ}

theorem Words.near (h : Words 𝒳 pos ρ A Λ μ P M f) : NearWords 𝒳 pos ρ A Λ μ P M 0 f :=
  ⟨f, h, fun x => by rw [sub_self, norm_zero]⟩

theorem NearWords.mono (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) (hP : P ≤ P') (hM : M ≤ M') (hδ : δ ≤ δ') :
    NearWords 𝒳 pos ρ A Λ μ P' M' δ' f := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, h1.mono hP hM, fun x => (h2 x).trans hδ⟩

theorem NearWords.add (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) (h' : NearWords 𝒳 pos ρ A Λ μ P' M' δ' g) :
    NearWords 𝒳 pos ρ A Λ μ (P + P') (M + M') (δ + δ') fun x => f x + g x := by
  obtain ⟨f₀, h1, h2⟩ := h
  obtain ⟨g₀, h1', h2'⟩ := h'
  refine ⟨_, h1.add h1', fun x => ?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (h2 x) (h2' x))

theorem NearWords.mul [NeZero q] (hΛ : 1 ≤ Λ) (hμ : 0 ≤ μ) (h : NearWords 𝒳 pos ρ A Λ μ P M δ f)
    (h' : NearWords 𝒳 pos ρ A Λ μ P' M' δ' g) (hg : ∀ x, ‖g x‖ ≤ P') :
    NearWords 𝒳 pos ρ A Λ μ (P * P') (M * M') (P * δ' + δ * P') fun x => f x * g x := by
  obtain ⟨f₀, h1, h2⟩ := h
  obtain ⟨g₀, h1', h2'⟩ := h'
  refine ⟨_, h1.mul (zero_le_one.trans hΛ) hμ h1', fun x => ?_⟩
  have e : f x * g x - f₀ x * g₀ x = f₀ x * (g x - g₀ x) + (f x - f₀ x) * g x := by noncomm_ring
  have hP := h1.norm_le hΛ x
  have hδ := h2 x
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul hP (h2' x) (norm_nonneg _) ((norm_nonneg _).trans hP))
  · exact (norm_mul_le _ _).trans (mul_le_mul hδ (hg x) (norm_nonneg _) ((norm_nonneg _).trans hδ))

theorem NearWords.adj (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) :
    NearWords 𝒳 pos ρ A Λ μ P M δ fun x => (f x)ᴴ := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨_, h1.adj, fun x => ?_⟩
  rw [← conjTranspose_sub, l2_opNorm_conjTranspose]
  exact h2 x

end Letters

/-! ### Scalar local functions -/

section Scalars
variable {L : ℕ}

/-- **A scalar local function**: it has modulus at most one, it depends only on the bits at a set of sites of
diameter at most `ρ`, and `A` bounds its dependence on the digits. -/
structure ScalarLetter (𝒳 : Bits L) (ρ : ℕ) (A : ℝ) where
  fn : 𝒳.Cfg → ℂ
  patch : Finset (Site L)
  diam : DiamLE patch ρ
  loc : ∀ x x', 𝒳.AgreeOn patch x x' → fn x = fn x'
  norm_le : ∀ x, ‖fn x‖ ≤ 1
  digits : ∀ u, digitNorm 𝒳.R (fun y => fn (u, y)) ≤ A

/-- **The form of a local computation**: a sum of `m` products of `N` scalar local functions, with coefficients
of modulus at most `P`. -/
def LocalSum (𝒳 : Bits L) (ρ : ℕ) (A P : ℝ) (m N : ℕ) (f : 𝒳.Cfg → ℂ) : Prop :=
  ∃ (c : Fin m → ℂ) (F : Fin m → Fin N → ScalarLetter 𝒳 ρ A),
    (∀ i, ‖c i‖ ≤ P) ∧ ∀ x, f x = ∑ i, c i * ∏ j, (F i j).fn x

end Scalars

/-! ### Hamiltonians that depend on the input -/

/-- **An interaction given by the input bits.** Every term depends only on the bits at its sites. The low digits
change a term little: the digit norm of this change is at most `ε`. -/
structure InputHam {L : ℕ} [NeZero L] (𝒳 : Bits L) (q r₀ : ℕ) (b ε : ℝ) where
  H : 𝒳.Cfg → Interaction L q r₀ b
  loc : ∀ Z x x', 𝒳.AgreeOn Z x x' → (H x).term Z = (H x').term Z
  empty : ∀ x, (H x).term ∅ = 0
  low : ∀ Z u, digitNorm 𝒳.R (fun y => (H (u, y)).term Z - (H (u, fun _ => false)).term Z) ≤ ε

end LocalExpectations
