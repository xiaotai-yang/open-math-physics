import GibbsDepth.EvolutionWords
import GibbsDepth.Support
import GibbsDepth.ThermalBlocks
import GibbsDepth.WeightedEvolution
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A block frame for real-time evolutions

Let `K` be a sum of local terms and let `|t|` be small compared to the side of a block. The evolution `A ↦
e^{itK} A e^{-itK}` is compared here with evolutions that act inside single blocks. The blocks have finitely
many colours, blocks of one colour are disjoint, and every term is added together with one block that
contains it.

**The frame.** For the colour `c` let `inner` be the sum of the earlier terms that lie in a block of this
colour, and let `outer` be the sum of these terms and of the terms that are added with this colour.
* `pull c t` applies for each colour the evolution under `inner` and then the inverse evolution under
  `outer`. `push c t` is its inverse. Both are products of evolutions in disjoint blocks, so they are
  strictly local.
* `res c t i` is the residual of the term `i`: the term in the frame of the earlier colours minus the term
  in the frame of its own block, conjugated by the later colours.

**The equation of motion**, `hasDerivAt_pull_evo`. The operator `Y(t) = pull (e^{itK} A e^{-itK})` satisfies
`Y' = i [R, Y]`, where `R` is the sum of the residuals. This is exact.

**The residuals.**
* `sum_norm_res_le`: they are small, if every term evolves nearly in the same way under all earlier terms
  and under the earlier terms in its block. The proof is an induction over the colours. It uses the equation
  of motion for the earlier colours, so that only Lieb–Robinson bounds for single terms are needed.
* `supportedOn_res`, `res_congr`: the residual of a term acts near the term and depends only on the terms
  nearby. The same holds for `pull` and `push`: `supportedOn_push`, `push_congr`.

**The torus**, `torus`. The blocks are the tiles of a partition, enlarged by a margin `w`, with `16`
colours. `torus_sum_res_le` bounds the residuals by `(C b |t|)^k / k!` for a margin of `k` ranges, up to a
factor that is polynomial in the number of terms.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

/-- **A cover by coloured blocks** for a family of terms. The term `i` acts on `S i`, and it is added to the
Hamiltonian together with the block `home i`, which contains it. Blocks of one colour are disjoint. -/
structure BlockFrame (V ι κ : Type*) where
  /-- The supports of the terms. -/
  S : ι → Finset V
  /-- The blocks. -/
  X : κ → Finset V
  /-- The colours of the blocks. -/
  col : κ → ℕ
  /-- The block with which a term is added. -/
  home : ι → κ
  home_sub : ∀ i, S i ⊆ X (home i)
  disj : ∀ k k', k ≠ k' → col k = col k' → Disjoint (X k) (X k')

namespace BlockFrame
variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] {q : ℕ}
  (F : BlockFrame V ι κ) (h : ι → Op V q)

/-! ### The sets of terms -/

/-- The terms that are added with the blocks of the colour `c`. -/
def added (c : ℕ) : Finset ι := {i | F.col (F.home i) = c}

/-- The terms that are added before the colour `c`. -/
def before (c : ℕ) : Finset ι := {i | F.col (F.home i) < c}

/-- The earlier terms that lie in a block of the colour `c`. -/
def shared (c : ℕ) : Finset ι := {i | F.col (F.home i) < c ∧ ∃ k, F.col k = c ∧ F.S i ⊆ F.X k}

/-- The Hamiltonian of the shared terms. -/
def inner (c : ℕ) : Op V q := Words.ham h (F.shared c)

/-- The Hamiltonian of the shared and the added terms. -/
def outer (c : ℕ) : Op V q := Words.ham h (F.shared c) + Words.ham h (F.added c)

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
theorem mem_added {c : ℕ} {i : ι} : i ∈ F.added c ↔ F.col (F.home i) = c := by simp [added]

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
theorem mem_before {c : ℕ} {i : ι} : i ∈ F.before c ↔ F.col (F.home i) < c := by simp [before]

theorem mem_shared {c : ℕ} {i : ι} :
    i ∈ F.shared c ↔ F.col (F.home i) < c ∧ ∃ k, F.col k = c ∧ F.S i ⊆ F.X k := by simp [shared]

theorem ham_before_succ (c : ℕ) :
    Words.ham h (F.before (c + 1)) = Words.ham h (F.before c) + Words.ham h (F.added c) := by
  rw [Words.ham, Words.ham, Words.ham, ← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext i
    rw [mem_union, F.mem_before, F.mem_before, F.mem_added]
    omega
  · refine disjoint_left.mpr fun i hi hi' => ?_
    rw [F.mem_before] at hi
    rw [F.mem_added] at hi'
    omega

theorem before_zero : F.before 0 = ∅ := by
  ext i
  simp [F.mem_before]

theorem before_eq_univ {m : ℕ} (hm : ∀ k, F.col k < m) : F.before m = univ := by
  ext i
  simp [F.mem_before, hm]

/-! ### The frame maps -/

/-- **The frame map** `A ↦ V(t)† A V(t)`, where `V(t)` is the product of the evolutions in the blocks. For
each colour it applies the evolution of the shared terms, and then the inverse evolution of the shared and the
added terms. -/
def pull : ℕ → ℝ → Op V q → Op V q
  | 0, _, A => A
  | c + 1, t, A => evo (F.outer h c) (-t) (evo (F.inner h c) t (pull c t A))

/-- The inverse of the frame map, `A ↦ V(t) A V(t)†`. -/
def push : ℕ → ℝ → Op V q → Op V q
  | 0, _, A => A
  | c + 1, t, A => push c t (evo (F.inner h c) (-t) (evo (F.outer h c) t A))

/-- **The residual of the term `i`.** When the term is added, it is the difference of the term in the frame of
the earlier colours and of the term in the frame of its block. The later colours only conjugate it. -/
def res : ℕ → ℝ → ι → Op V q
  | 0, _, _ => 0
  | c + 1, t, i => evo (F.outer h c) (-t) (evo (F.inner h c) t (res c t i)) +
      if F.col (F.home i) = c then
        evo (F.outer h c) (-t) (evo (F.inner h c) t (F.pull h c t (h i)) - h i) else 0

section Algebra
variable {h} (c : ℕ) (t : ℝ) (A B : Op V q)

theorem pull_succ : F.pull h (c + 1) t A = evo (F.outer h c) (-t) (evo (F.inner h c) t (F.pull h c t A)) :=
    rfl

theorem push_succ : F.push h (c + 1) t A = F.push h c t (evo (F.inner h c) (-t) (evo (F.outer h c) t A)) :=
    rfl

theorem pull_push : F.pull h c t (F.push h c t A) = A := by
  induction c generalizing A with
  | zero => rfl
  | succ c ih => rw [pull_succ, push_succ, ih, evo_evo_neg, evo_neg_evo]

theorem push_pull : F.push h c t (F.pull h c t A) = A := by
  induction c generalizing A with
  | zero => rfl
  | succ c ih => rw [pull_succ, push_succ, evo_evo_neg, evo_neg_evo, ih]

theorem pull_add : F.pull h c t (A + B) = F.pull h c t A + F.pull h c t B := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pull_succ, pull_succ, pull_succ, ih, evo_add, evo_add]

theorem pull_sub : F.pull h c t (A - B) = F.pull h c t A - F.pull h c t B := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pull_succ, pull_succ, pull_succ, ih, evo_sub, evo_sub]

theorem pull_smul (z : ℂ) : F.pull h c t (z • A) = z • F.pull h c t A := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pull_succ, pull_succ, ih, evo_smul, evo_smul]

theorem pull_mul : F.pull h c t (A * B) = F.pull h c t A * F.pull h c t B := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pull_succ, pull_succ, pull_succ, ih, evo_mul, evo_mul]

theorem pull_zero_op : F.pull h c t 0 = 0 := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pull_succ, ih, evo_map_zero, evo_map_zero]

theorem pull_sum {J : Type*} (s : Finset J) (f : J → Op V q) :
    F.pull h c t (∑ j ∈ s, f j) = ∑ j ∈ s, F.pull h c t (f j) := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [pull_succ, ih, evo_sum]

theorem push_add : F.push h c t (A + B) = F.push h c t A + F.push h c t B := by
  induction c generalizing A B with
  | zero => rfl
  | succ c ih => rw [push_succ, push_succ, push_succ, evo_add, evo_add, ih]

theorem push_sub : F.push h c t (A - B) = F.push h c t A - F.push h c t B := by
  induction c generalizing A B with
  | zero => rfl
  | succ c ih => rw [push_succ, push_succ, push_succ, evo_sub, evo_sub, ih]

theorem push_smul (z : ℂ) : F.push h c t (z • A) = z • F.push h c t A := by
  induction c generalizing A with
  | zero => rfl
  | succ c ih => rw [push_succ, push_succ, evo_smul, evo_smul, ih]

theorem push_mul : F.push h c t (A * B) = F.push h c t A * F.push h c t B := by
  induction c generalizing A B with
  | zero => rfl
  | succ c ih => rw [push_succ, push_succ, push_succ, evo_mul, evo_mul, ih]

theorem push_sum {J : Type*} (s : Finset J) (f : J → Op V q) :
    F.push h c t (∑ j ∈ s, f j) = ∑ j ∈ s, F.push h c t (f j) := by
  induction c generalizing f with
  | zero => rfl
  | succ c ih => simp only [push_succ, evo_sum, ih]

theorem pull_at_zero : F.pull h c 0 A = A := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pull_succ, ih, evo_zero, neg_zero, evo_zero]

theorem push_at_zero : F.push h c 0 A = A := by
  have h1 := F.pull_push (h := h) c 0 A
  rwa [pull_at_zero] at h1

end Algebra

section Hermitian
variable {h} (hh : ∀ i, (h i).IsHermitian)
include hh

theorem inner_isHermitian (c : ℕ) : (F.inner h c).IsHermitian := Words.ham_isHermitian hh _

theorem outer_isHermitian (c : ℕ) : (F.outer h c).IsHermitian :=
  (Words.ham_isHermitian hh _).add (Words.ham_isHermitian hh _)

theorem norm_pull (c : ℕ) (t : ℝ) (A : Op V q) : ‖F.pull h c t A‖ = ‖A‖ := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pull_succ, norm_evo (F.outer_isHermitian hh c), norm_evo (F.inner_isHermitian hh c), ih]

theorem norm_push (c : ℕ) (t : ℝ) (A : Op V q) : ‖F.push h c t A‖ = ‖A‖ := by
  rw [← F.norm_pull hh c t, F.pull_push]

theorem pull_isHermitian (c : ℕ) (t : ℝ) {A : Op V q} (hA : A.IsHermitian) :
    (F.pull h c t A).IsHermitian := by
  induction c with
  | zero => exact hA
  | succ c ih =>
    exact evo_isHermitian (F.outer_isHermitian hh c) _ (evo_isHermitian (F.inner_isHermitian hh c) _ ih)

theorem res_isHermitian (c : ℕ) (t : ℝ) (i : ι) : (F.res h c t i).IsHermitian := by
  induction c with
  | zero => exact isHermitian_zero
  | succ c ih =>
    have h1 := F.outer_isHermitian hh c
    have h2 := F.inner_isHermitian hh c
    refine (evo_isHermitian h1 _ (evo_isHermitian h2 _ ih)).add ?_
    split_ifs
    · exact evo_isHermitian h1 _ ((evo_isHermitian h2 _ (F.pull_isHermitian hh c t (hh i))).sub (hh i))
    · exact isHermitian_zero

end Hermitian

/-! ### The equation of motion in the frame -/

/-- The generator of the frame, `-i V(t)† V'(t)`. -/
def drift : ℕ → ℝ → Op V q
  | 0, _ => 0
  | c + 1, t => evo (F.outer h c) (-t) (evo (F.inner h c) t (drift c t) - F.inner h c) + F.outer h c

variable {h}

theorem hasDerivAt_pull (c : ℕ) {A : ℝ → Op V q} {A' : Op V q} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun t => F.pull h c t (A t)) (F.pull h c t A' -
      Complex.I • (F.drift h c t * F.pull h c t (A t) - F.pull h c t (A t) * F.drift h c t)) t := by
  induction c with
  | zero =>
    have e : F.pull h 0 t A' - Complex.I • (F.drift h 0 t * F.pull h 0 t (A t) -
        F.pull h 0 t (A t) * F.drift h 0 t) = A' := by
      rw [show F.drift h 0 t = 0 from rfl, zero_mul, mul_zero, sub_zero, smul_zero, sub_zero]
      rfl
    rw [e]
    exact hA
  | succ c ih =>
    have h1 := hasDerivAt_evo_comp (H := F.inner h c) (hasDerivAt_id' t) ih
    have h2 := hasDerivAt_evo_comp (H := F.outer h c) (hasDerivAt_neg t) h1
    convert h2 using 1
    simp only [pull_succ, drift]
    set P := F.pull h c t (A t)
    set P' := F.pull h c t A'
    set Q := F.drift h c t
    set O := F.inner h c
    set X := F.outer h c
    have e1 : ∀ B : Op V q, X * evo X (-t) B = evo X (-t) (X * B) := fun B => by rw [evo_mul, evo_self]
    have e2 : ∀ B : Op V q, evo X (-t) B * X = evo X (-t) (B * X) := fun B => by rw [evo_mul, evo_self]
    have e3 : evo O t (O * P) = O * evo O t P := by rw [evo_mul, evo_self]
    have e4 : evo O t (P * O) = evo O t P * O := by rw [evo_mul, evo_self]
    simp only [add_mul, mul_add, e1, e2, ← evo_mul, ← evo_sub, ← evo_add, ← evo_smul]
    congr 1
    simp only [evo_add, evo_sub, evo_smul, e3, e4]
    simp only [evo_mul, sub_mul, mul_sub, Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_smul,
      smul_sub, smul_add]
    abel

/-- The Hamiltonian in the frame minus the generator of the frame is the sum of the residuals. -/
theorem pull_ham_sub_drift (c : ℕ) (t : ℝ) :
    F.pull h c t (Words.ham h (F.before c)) - F.drift h c t = ∑ i, F.res h c t i := by
  induction c with
  | zero => simp [F.before_zero, Words.ham, pull, drift, res]
  | succ c ih =>
    have e1 : ∑ i, F.res h (c + 1) t i = evo (F.outer h c) (-t) (evo (F.inner h c) t (∑ i, F.res h c t i)) +
        evo (F.outer h c) (-t) (evo (F.inner h c) t (F.pull h c t (Words.ham h (F.added c))) -
          Words.ham h (F.added c)) := by
      simp only [res, sum_add_distrib]
      rw [← sum_filter]
      simp only [evo_sum, evo_sub, Words.ham, pull_sum, sum_sub_distrib]
      rfl
    have e2 : evo (F.outer h c) (-t) (F.inner h c) + evo (F.outer h c) (-t) (Words.ham h (F.added c)) =
        F.outer h c := by
      rw [← evo_add]
      exact evo_self (-t) _
    rw [e1, ← ih, pull_succ, drift, F.ham_before_succ, pull_add]
    simp only [evo_add, evo_sub]
    rw [← sub_eq_zero, ← sub_eq_zero.mpr e2]
    abel

/-- **The equation of motion in the frame**, with the terms before the colour `c` as the Hamiltonian `K`. The
operator `Y(t) = V(t)† e^{itK} A e^{-itK} V(t)` satisfies `Y' = i [R(t), Y]`, where `R(t)` is the sum of the
residuals. -/
theorem hasDerivAt_pull_evo (c : ℕ) (A : Op V q) (t : ℝ) :
    HasDerivAt (fun t => F.pull h c t (evo (Words.ham h (F.before c)) t A))
      (Complex.I • ((∑ i, F.res h c t i) * F.pull h c t (evo (Words.ham h (F.before c)) t A) -
        F.pull h c t (evo (Words.ham h (F.before c)) t A) * ∑ i, F.res h c t i)) t := by
  have h1 := F.hasDerivAt_pull (h := h) c (hasDerivAt_evo (Words.ham h (F.before c)) A t)
  have h2 := F.pull_ham_sub_drift (h := h) c t
  convert h1 using 1
  rw [← h2, pull_smul, pull_sub, pull_mul, pull_mul, ← smul_sub]
  congr 1
  rw [sub_mul, mul_sub]
  abel

/-- The evolved operator is recovered from the frame. -/
theorem push_pull_evo (m : ℕ) (K A : Op V q) (t : ℝ) : F.push h m t (F.pull h m t (evo K t A)) = evo K t A :=
  F.push_pull m t _

theorem pull_evo_zero (m : ℕ) (K A : Op V q) : F.pull h m 0 (evo K 0 A) = A := by
  rw [evo_zero, pull_at_zero]

end BlockFrame

namespace BlockFrame
variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] {q : ℕ}
  (F : BlockFrame V ι κ) {h : ι → Op V q} (hh : ∀ i, (h i).IsHermitian)
include hh

/-! ### The residuals are small -/

/-- If the residuals are small, the frame map is close to the inverse of the evolution. -/
theorem norm_pull_sub_evo_le (c : ℕ) {t δ : ℝ} (hδ : ∀ s, |s| ≤ |t| → ∑ i, ‖F.res h c s i‖ ≤ δ) (A : Op V q) :
    ‖F.pull h c t A - evo (Words.ham h (F.before c)) (-t) A‖ ≤ 2 * |t| * δ * ‖A‖ := by
  set K := Words.ham h (F.before c) with hK
  have hKh : K.IsHermitian := Words.ham_isHermitian hh _
  set B := evo K (-t) A with hB
  have hBn : ‖B‖ = ‖A‖ := norm_evo hKh _ _
  set Z : ℝ → Op V q := fun s => F.pull h c s (evo K s B) with hZ
  have hZn : ∀ s, ‖Z s‖ = ‖A‖ := fun s => by rw [hZ]; simp only [F.norm_pull hh, norm_evo hKh, hBn]
  have hd : ∀ s, HasDerivAt Z (Complex.I • ((∑ i, F.res h c s i) * Z s - Z s * ∑ i, F.res h c s i)) s :=
    fun s => F.hasDerivAt_pull_evo c B s
  have hb : ∀ s ∈ Set.uIcc 0 t,
      ‖Complex.I • ((∑ i, F.res h c s i) * Z s - Z s * ∑ i, F.res h c s i)‖ ≤ 2 * δ * ‖A‖ := by
    intro s hs
    have hs' : |s| ≤ |t| := by
      rcases le_total 0 t with h0 | h0
      · rw [Set.uIcc_of_le h0] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
      · rw [Set.uIcc_of_ge h0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
    have h1 : ‖∑ i, F.res h c s i‖ ≤ δ := (norm_sum_le _ _).trans (hδ s hs')
    rw [norm_smul, Complex.norm_I, one_mul]
    calc _ ≤ ‖∑ i, F.res h c s i‖ * ‖Z s‖ + ‖Z s‖ * ‖∑ i, F.res h c s i‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * ‖∑ i, F.res h c s i‖ * ‖A‖ := by rw [hZn]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) (norm_nonneg _)
  have h2 := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  have e1 : Z t = F.pull h c t A := by simp only [hZ, hB, evo_evo_neg]
  have e2 : Z 0 = B := by simp only [hZ, evo_zero, pull_at_zero]
  rw [e1, e2, sub_zero, Real.norm_eq_abs] at h2
  exact h2.trans_eq (by ring)

theorem norm_res_succ_le (c : ℕ) (t : ℝ) (i : ι) : ‖F.res h (c + 1) t i‖ ≤ ‖F.res h c t i‖ +
    if F.col (F.home i) = c then ‖F.pull h c t (h i) - evo (F.inner h c) (-t) (h i)‖ else 0 := by
  have h1 := F.outer_isHermitian hh c
  have h2 := F.inner_isHermitian hh c
  rw [res]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_evo h1, norm_evo h2]
  · split_ifs
    · rw [norm_evo h1, ← norm_evo h2 (-t), evo_sub, evo_neg_evo]
    · rw [norm_zero]

/-- **The residuals are small.** Suppose that up to the time `T₀` the evolution of every term under the
earlier terms differs by at most `ε i` from its evolution under the earlier terms in its block. Then the sum
of the norms of all residuals is at most `(∑ ε) (1 + 2 T₀ ∑ ‖h‖)^c`, for `c` colours. -/
theorem sum_norm_res_le {T₀ B : ℝ} {ε : ι → ℝ} (hB : ∑ i, ‖h i‖ ≤ B) (hε0 : ∀ i, 0 ≤ ε i)
    (hε : ∀ i t, |t| ≤ T₀ → ‖evo (Words.ham h (F.before (F.col (F.home i)))) t (h i) -
      evo (F.inner h (F.col (F.home i))) t (h i)‖ ≤ ε i) (c : ℕ) {t : ℝ} (ht : |t| ≤ T₀) :
    ∑ i, ‖F.res h c t i‖ ≤ (∑ i ∈ F.before c, ε i) * (1 + 2 * T₀ * B) ^ c := by
  have hT : 0 ≤ T₀ := (abs_nonneg t).trans ht
  have hB0 : 0 ≤ B := (sum_nonneg fun _ _ => norm_nonneg _).trans hB
  have hx : 1 ≤ 1 + 2 * T₀ * B := by nlinarith [mul_nonneg hT hB0]
  induction c generalizing t with
  | zero => simp [res, F.before_zero]
  | succ c ih =>
    set δ := (∑ i ∈ F.before c, ε i) * (1 + 2 * T₀ * B) ^ c with hδ
    have hδ0 : 0 ≤ δ := mul_nonneg (sum_nonneg fun i _ => hε0 i) (by positivity)
    have hsplit : ∑ i ∈ F.before (c + 1), ε i = ∑ i ∈ F.before c, ε i + ∑ i ∈ F.added c, ε i := by
      rw [← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext i
        rw [mem_union, F.mem_before, F.mem_before, F.mem_added]
        omega
      · refine disjoint_left.mpr fun i hi hi' => ?_
        rw [F.mem_before] at hi
        rw [F.mem_added] at hi'
        omega
    have h1 : ∀ i ∈ F.added c, ‖F.pull h c t (h i) - evo (F.inner h c) (-t) (h i)‖ ≤
        2 * T₀ * δ * ‖h i‖ + ε i := by
      intro i hi
      have hc := F.mem_added.mp hi
      have h2 := F.norm_pull_sub_evo_le hh c (t := t) (δ := δ) (fun s hs => ih (hs.trans ht)) (h i)
      have h3 := hε i (-t) (by rwa [abs_neg])
      rw [hc] at h3
      calc _ ≤ ‖F.pull h c t (h i) - evo (Words.ham h (F.before c)) (-t) (h i)‖ +
            ‖evo (Words.ham h (F.before c)) (-t) (h i) - evo (F.inner h c) (-t) (h i)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * |t| * δ * ‖h i‖ + ε i := add_le_add h2 h3
        _ ≤ _ := by gcongr
    calc ∑ i, ‖F.res h (c + 1) t i‖
        ≤ ∑ i, (‖F.res h c t i‖ + if F.col (F.home i) = c then
            ‖F.pull h c t (h i) - evo (F.inner h c) (-t) (h i)‖ else 0) :=
          sum_le_sum fun i _ => F.norm_res_succ_le hh c t i
      _ = ∑ i, ‖F.res h c t i‖ + ∑ i ∈ F.added c, ‖F.pull h c t (h i) - evo (F.inner h c) (-t) (h i)‖ := by
          rw [sum_add_distrib, added, sum_filter]
      _ ≤ δ + ∑ i ∈ F.added c, (2 * T₀ * δ * ‖h i‖ + ε i) := add_le_add (ih ht) (sum_le_sum h1)
      _ = δ + 2 * T₀ * δ * ∑ i ∈ F.added c, ‖h i‖ + ∑ i ∈ F.added c, ε i := by
          rw [sum_add_distrib, mul_sum]; ring
      _ ≤ δ + 2 * T₀ * δ * B + (∑ i ∈ F.added c, ε i) * (1 + 2 * T₀ * B) ^ (c + 1) := by
          refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
            (le_mul_of_one_le_right (sum_nonneg fun i _ => hε0 i) (one_le_pow₀ hx))
          exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => norm_nonneg _).trans hB
      _ = _ := by rw [hsplit, hδ, pow_succ]; ring

end BlockFrame

namespace BlockFrame
variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] {q : ℕ}
  (F : BlockFrame V ι κ)

/-! ### Supports, and the dependence on the terms -/

/-- `Z` together with the blocks of the colour `c` that meet it. -/
def hull (c : ℕ) (Z : Finset V) : Finset V :=
  Z ∪ (univ.filter fun k => F.col k = c ∧ ¬ Disjoint (F.X k) Z).biUnion F.X

theorem mem_hull {c : ℕ} {Z : Finset V} {v : V} :
    v ∈ F.hull c Z ↔ v ∈ Z ∨ ∃ k, (F.col k = c ∧ ¬ Disjoint (F.X k) Z) ∧ v ∈ F.X k := by
  simp [hull]

theorem subset_hull (c : ℕ) (Z : Finset V) : Z ⊆ F.hull c Z := subset_union_left

theorem block_subset_hull {c : ℕ} {Z : Finset V} {k : κ} (hk : F.col k = c) (h : ¬ Disjoint (F.X k) Z) :
    F.X k ⊆ F.hull c Z := fun _ hv => F.mem_hull.mpr (Or.inr ⟨k, ⟨hk, h⟩, hv⟩)

theorem hull_hull (c : ℕ) (Z : Finset V) : F.hull c (F.hull c Z) = F.hull c Z := by
  refine Subset.antisymm (fun v hv => ?_) (F.subset_hull c _)
  rcases F.mem_hull.mp hv with hv | ⟨k, ⟨hk, hd⟩, hv⟩
  · exact hv
  · obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.mp hd
    rcases F.mem_hull.mp hw' with hz | ⟨k', ⟨hk', hd'⟩, hw''⟩
    · exact F.block_subset_hull hk (not_disjoint_iff.mpr ⟨w, hw, hz⟩) hv
    · have e : k = k' := by
        by_contra hne
        exact disjoint_left.mp (F.disj k k' hne (hk.trans hk'.symm)) hw hw''
      subst e
      exact F.block_subset_hull hk hd' hv

/-- The shared and the added terms of the colour `c`. -/
def joint (c : ℕ) : Finset ι := F.shared c ∪ F.added c

theorem outer_eq (h : ι → Op V q) (c : ℕ) : F.outer h c = Words.ham h (F.joint c) := by
  rw [outer, joint, Words.ham, Words.ham, Words.ham, sum_union]
  refine disjoint_left.mpr fun i hi hi' => ?_
  have h1 := (F.mem_shared.mp hi).1
  rw [F.mem_added] at hi'
  omega

theorem exists_block_shared {c : ℕ} : ∀ i ∈ F.shared c, ∃ k, F.col k = c ∧ F.S i ⊆ F.X k :=
  fun _ hi => (F.mem_shared.mp hi).2

theorem exists_block_joint {c : ℕ} : ∀ i ∈ F.joint c, ∃ k, F.col k = c ∧ F.S i ⊆ F.X k := fun i hi => by
  rcases mem_union.mp hi with hi | hi
  · exact F.exists_block_shared i hi
  · exact ⟨F.home i, F.mem_added.mp hi, F.home_sub i⟩

section Colour
variable {h h' : ι → Op V q} {c : ℕ} {𝒮 : Finset ι} (h𝒮 : ∀ i ∈ 𝒮, ∃ k, F.col k = c ∧ F.S i ⊆ F.X k)
  (hS : ∀ i, SupportedOn (F.S i) (h i)) {Z : Finset V} {A : Op V q} (hA : SupportedOn Z A)

/-- The terms of `𝒮` in the blocks of the colour `c` that meet `Z`. -/
def near (c : ℕ) (𝒮 : Finset ι) (Z : Finset V) : Finset ι :=
  {i ∈ 𝒮 | ∃ k, F.col k = c ∧ ¬ Disjoint (F.X k) Z ∧ F.S i ⊆ F.X k}

theorem mem_near {i : ι} : i ∈ F.near c 𝒮 Z ↔
    i ∈ 𝒮 ∧ ∃ k, F.col k = c ∧ ¬ Disjoint (F.X k) Z ∧ F.S i ⊆ F.X k := by simp [near]

theorem near_subset_hull {i : ι} (hi : i ∈ F.near c 𝒮 Z) : F.S i ⊆ F.hull c Z := by
  obtain ⟨-, k, hk, hd, hs⟩ := F.mem_near.mp hi
  exact hs.trans (F.block_subset_hull hk hd)

include h𝒮 hS hA in
/-- For an evolution inside the blocks of one colour, only the blocks that meet the support matter. -/
theorem evo_eq_near (t : ℝ) : evo (Words.ham h 𝒮) t A = evo (Words.ham h (F.near c 𝒮 Z)) t A := by
  classical
  have e : Words.ham h 𝒮 = Words.ham h (F.near c 𝒮 Z) + ∑ i ∈ 𝒮 with i ∉ F.near c 𝒮 Z, h i := by
    rw [Words.ham, Words.ham, ← sum_filter_add_sum_filter_not 𝒮 (fun i => i ∈ F.near c 𝒮 Z)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    rw [mem_filter]
    exact ⟨fun hi => hi.2, fun hi => ⟨(F.mem_near.mp hi).1, hi⟩⟩
  -- a term that is not near lies in a block that does not meet `Z`
  have hfar : ∀ i ∈ 𝒮, i ∉ F.near c 𝒮 Z → ∃ k, F.col k = c ∧ F.S i ⊆ F.X k ∧ Disjoint (F.X k) Z := by
    intro i hi hn
    obtain ⟨k, hk, hs⟩ := h𝒮 i hi
    refine ⟨k, hk, hs, ?_⟩
    by_contra hd
    exact hn (F.mem_near.mpr ⟨hi, k, hk, hd, hs⟩)
  rw [e]
  refine evo_add_eq_left t (Commute.sum_left _ _ _ fun i hi => ?_) (Commute.sum_left _ _ _ fun i hi => ?_)
  · obtain ⟨hi, hn⟩ := mem_filter.mp hi
    obtain ⟨k, hk, hs, hd⟩ := hfar i hi hn
    refine Commute.sum_right _ _ _ fun i' hi' => ?_
    obtain ⟨-, k', hk', hd', hs'⟩ := F.mem_near.mp hi'
    have hne : k ≠ k' := fun h => hd' (h ▸ hd)
    exact (hS i).commute (hS i') ((F.disj k k' hne (hk.trans hk'.symm)).mono hs hs')
  · obtain ⟨hi, hn⟩ := mem_filter.mp hi
    obtain ⟨k, hk, hs, hd⟩ := hfar i hi hn
    exact (hS i).commute hA (hd.mono_left hs)

include h𝒮 hS hA in
theorem supportedOn_evo_hull (t : ℝ) : SupportedOn (F.hull c Z) (evo (Words.ham h 𝒮) t A) := by
  rw [F.evo_eq_near h𝒮 hS hA]
  exact WeightedEvolution.supportedOn_evo
    (SupportedOn.sum fun i hi => (hS i).mono (F.near_subset_hull hi)) (hA.mono (F.subset_hull c Z)) t

include h𝒮 hS hA in
/-- An evolution inside the blocks of one colour depends only on the terms in the hull of the support. -/
theorem evo_congr_hull (hS' : ∀ i, SupportedOn (F.S i) (h' i)) (hag : ∀ i, F.S i ⊆ F.hull c Z → h i = h' i)
    (t : ℝ) : evo (Words.ham h 𝒮) t A = evo (Words.ham h' 𝒮) t A := by
  rw [F.evo_eq_near h𝒮 hS hA, F.evo_eq_near h𝒮 hS' hA]
  congr 1
  exact sum_congr rfl fun i hi => hag i (F.near_subset_hull hi)

end Colour

/-- The set reached from `Z` through the colours below `c`, in increasing order. -/
def reach : ℕ → Finset V → Finset V
  | 0, Z => Z
  | c + 1, Z => F.hull c (reach c Z)

/-- The set reached from `Z` through the colours below `c`, in decreasing order. -/
def coreach : ℕ → Finset V → Finset V
  | 0, Z => Z
  | c + 1, Z => coreach c (F.hull c Z)

theorem subset_reach (c : ℕ) (Z : Finset V) : Z ⊆ F.reach c Z := by
  induction c with
  | zero => exact Subset.rfl
  | succ c ih => exact ih.trans (F.subset_hull c _)

theorem subset_coreach (c : ℕ) (Z : Finset V) : Z ⊆ F.coreach c Z := by
  induction c generalizing Z with
  | zero => exact Subset.rfl
  | succ c ih => exact (F.subset_hull c Z).trans (ih _)

section Support
variable {h h' : ι → Op V q} (hS : ∀ i, SupportedOn (F.S i) (h i)) (hS' : ∀ i, SupportedOn (F.S i) (h' i))
  {Z : Finset V} {A : Op V q}
include hS

theorem supportedOn_inner_outer (c : ℕ) (t s : ℝ) (hA : SupportedOn Z A) :
    SupportedOn (F.hull c Z) (evo (F.outer h c) s (evo (F.inner h c) t A)) := by
  have h1 := F.supportedOn_evo_hull (𝒮 := F.shared c) F.exists_block_shared hS hA t
  have h2 := F.supportedOn_evo_hull (𝒮 := F.joint c) F.exists_block_joint hS h1 s
  rwa [F.hull_hull, ← F.outer_eq] at h2

theorem supportedOn_outer_inner (c : ℕ) (t s : ℝ) (hA : SupportedOn Z A) :
    SupportedOn (F.hull c Z) (evo (F.inner h c) s (evo (F.outer h c) t A)) := by
  have h1 := F.supportedOn_evo_hull (𝒮 := F.joint c) F.exists_block_joint hS hA t
  have h2 := F.supportedOn_evo_hull (𝒮 := F.shared c) F.exists_block_shared hS h1 s
  rwa [F.hull_hull, ← F.outer_eq] at h2

theorem supportedOn_pull (c : ℕ) (t : ℝ) (hA : SupportedOn Z A) :
    SupportedOn (F.reach c Z) (F.pull h c t A) := by
  induction c with
  | zero => exact hA
  | succ c ih => exact F.supportedOn_inner_outer hS c t (-t) ih

theorem supportedOn_push (c : ℕ) (t : ℝ) (hA : SupportedOn Z A) :
    SupportedOn (F.coreach c Z) (F.push h c t A) := by
  induction c generalizing Z A with
  | zero => exact hA
  | succ c ih => exact ih (F.supportedOn_outer_inner hS c t (-t) hA)

/-- The residual of a term acts on the set that is reached from the support of the term. -/
theorem supportedOn_res (c : ℕ) (t : ℝ) (i : ι) : SupportedOn (F.reach c (F.S i)) (F.res h c t i) := by
  induction c with
  | zero => exact supportedOn_zero _
  | succ c ih =>
    refine (F.supportedOn_inner_outer hS c t (-t) ih).add ?_
    split_ifs
    · have h1 := F.supportedOn_pull hS c t (hS i)
      have h2 := F.supportedOn_evo_hull (𝒮 := F.shared c) F.exists_block_shared hS h1 t
      have h3 := h2.sub ((hS i).mono ((F.subset_reach c _).trans (F.subset_hull c _)))
      have h4 := F.supportedOn_evo_hull (𝒮 := F.joint c) F.exists_block_joint hS h3 (-t)
      rwa [F.hull_hull, ← F.outer_eq] at h4
    · exact supportedOn_zero _

include hS'

theorem inner_outer_congr (c : ℕ) (t s : ℝ) (hA : SupportedOn Z A)
    (hag : ∀ i, F.S i ⊆ F.hull c Z → h i = h' i) :
    evo (F.outer h c) s (evo (F.inner h c) t A) = evo (F.outer h' c) s (evo (F.inner h' c) t A) := by
  have h1 := F.supportedOn_evo_hull (𝒮 := F.shared c) F.exists_block_shared hS hA t
  have h2 := F.evo_congr_hull (𝒮 := F.shared c) F.exists_block_shared hS hA hS' hag t
  have h3 := F.evo_congr_hull (𝒮 := F.joint c) F.exists_block_joint hS h1 hS' (by rwa [F.hull_hull]) s
  rw [F.outer_eq, F.outer_eq, inner, inner, h3, h2]

theorem outer_inner_congr (c : ℕ) (t s : ℝ) (hA : SupportedOn Z A)
    (hag : ∀ i, F.S i ⊆ F.hull c Z → h i = h' i) :
    evo (F.inner h c) s (evo (F.outer h c) t A) = evo (F.inner h' c) s (evo (F.outer h' c) t A) := by
  have h1 := F.supportedOn_evo_hull (𝒮 := F.joint c) F.exists_block_joint hS hA t
  have h2 := F.evo_congr_hull (𝒮 := F.joint c) F.exists_block_joint hS hA hS' hag t
  have h3 := F.evo_congr_hull (𝒮 := F.shared c) F.exists_block_shared hS h1 hS' (by rwa [F.hull_hull]) s
  rw [F.outer_eq, F.outer_eq, inner, inner, h3, h2]

/-- The frame map of a local operator depends only on the terms in the set that is reached. -/
theorem pull_congr (c : ℕ) (t : ℝ) (hA : SupportedOn Z A) (hag : ∀ i, F.S i ⊆ F.reach c Z → h i = h' i) :
    F.pull h c t A = F.pull h' c t A := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have h1 := ih fun i hi => hag i (hi.trans (F.subset_hull c _))
    rw [pull_succ, pull_succ, ← h1]
    exact F.inner_outer_congr hS hS' c t (-t) (F.supportedOn_pull hS c t hA) hag

/-- The same for the inverse of the frame map. -/
theorem push_congr (c : ℕ) (t : ℝ) (hA : SupportedOn Z A) (hag : ∀ i, F.S i ⊆ F.coreach c Z → h i = h' i) :
    F.push h c t A = F.push h' c t A := by
  induction c generalizing Z A with
  | zero => rfl
  | succ c ih =>
    have h1 := F.outer_inner_congr hS hS' c t (-t) hA fun i hi => hag i (hi.trans (F.subset_coreach c _))
    rw [push_succ, push_succ, ← h1]
    exact ih (F.supportedOn_outer_inner hS c t (-t) hA) hag

/-- **The residual of a term depends only on the terms nearby.** -/
theorem res_congr (c : ℕ) (t : ℝ) (i : ι) (hag : ∀ i', F.S i' ⊆ F.reach c (F.S i) → h i' = h' i') :
    F.res h c t i = F.res h' c t i := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have hag' : ∀ i', F.S i' ⊆ F.reach c (F.S i) → h i' = h' i' := fun i' hi =>
      hag i' (hi.trans (F.subset_hull c _))
    have h0 : h i = h' i := hag i (F.subset_reach _ _)
    have h1 := F.inner_outer_congr hS hS' c t (-t) (F.supportedOn_res hS c t i) hag
    have h2 := F.pull_congr hS hS' c t (hS i) hag'
    rw [res, res, ← ih hag', ← h1]
    congr 1
    split_ifs
    · have s1 := F.supportedOn_pull hS c t (hS i)
      have s2 := F.supportedOn_evo_hull (𝒮 := F.shared c) F.exists_block_shared hS s1 t
      have s3 := s2.sub ((hS i).mono ((F.subset_reach c _).trans (F.subset_hull c _)))
      have e1 := F.evo_congr_hull (𝒮 := F.shared c) F.exists_block_shared hS s1 hS' hag t
      have e2 := F.evo_congr_hull (𝒮 := F.joint c) F.exists_block_joint hS s3 hS' (by rwa [F.hull_hull]) (-t)
      rw [F.outer_eq, F.outer_eq, ← h0, ← h2]
      rw [inner, inner, ← e1]
      exact e2
    · rfl

end Support
end BlockFrame

namespace BlockFrame

/-! ### Blocks on the torus -/

section Torus
variable {L : ℕ} [NeZero L] {q : ℕ}

open scoped Classical in
/-- The support of a term. Sets of diameter more than `r₀` carry no term. -/
def termSupp (r₀ : ℕ) (Z : Finset (Site L)) : Finset (Site L) := if DiamLE Z r₀ then Z else ∅

theorem termSupp_eq {r₀ : ℕ} {Z : Finset (Site L)} (h : DiamLE Z r₀) : termSupp r₀ Z = Z := if_pos h

theorem termSupp_subset (r₀ : ℕ) (Z : Finset (Site L)) : termSupp r₀ Z ⊆ Z := by
  unfold termSupp; split_ifs <;> simp

theorem termSupp_diamLE (r₀ : ℕ) (Z : Finset (Site L)) : DiamLE (termSupp r₀ Z) r₀ := by
  unfold termSupp
  split_ifs with h
  · exact h
  · exact fun x hx => absurd hx (notMem_empty x)

theorem diamLE_of_mem_termSupp {r₀ : ℕ} {Z : Finset (Site L)} {x : Site L} (h : x ∈ termSupp r₀ Z) :
    DiamLE Z r₀ := by
  by_contra hd
  rw [termSupp, if_neg hd] at h
  exact notMem_empty x h

/-- The number of colours of the blocks on the torus. -/
def torusColours : ℕ := 16

/-- **The blocks on the torus**: the tiles of a partition with `n` arcs per axis, enlarged by the range `r₀`
and by the margin `w`. There are `16` colours. A term is added together with the block of the tile of its
anchor. -/
def torus (L : ℕ) [NeZero L] (n r₀ w : ℕ) (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n) :
    BlockFrame (Site L) (Finset (Site L)) (Fin n × Fin n) where
  S := termSupp r₀
  X k := thicken (tile L n (k.1, k.2)) (r₀ + w)
  col k := finProdFinEquiv (tileColor 1 n (k.1, k.2))
  home Z := (⟨arcIdx n (Scales.anchor Z).1, arcIdx_lt hn _⟩, ⟨arcIdx n (Scales.anchor Z).2, arcIdx_lt hn _⟩)
  home_sub Z x hx := by
    have hd := diamLE_of_mem_termSupp hx
    have hx' := termSupp_subset r₀ Z hx
    exact mem_thicken.mpr ⟨Scales.anchor Z, mem_tile.mpr rfl,
      (hd x hx' _ (Scales.anchor_mem ⟨x, hx'⟩)).trans (Nat.le_add_right _ _)⟩
  disj k k' hne h := by
    refine disjoint_thicken_tile hn (fun he => hne ?_) (finProdFinEquiv.injective (Fin.ext h))
      (by simpa using hw)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp he
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

variable {n r₀ w : ℕ} {hn : 1 ≤ n} {hw : 2 * (r₀ + w) ≤ L / n}

theorem torus_col_lt (k : Fin n × Fin n) : (torus L n r₀ w hn hw).col k < torusColours :=
  (finProdFinEquiv (tileColor 1 n (k.1, k.2))).2

theorem torus_block_diamLE (k : Fin n × Fin n) : DiamLE ((torus L n r₀ w hn hw).X k) (3 * (L / n)) :=
  ((tile_diamLE hn _).thicken (r₀ + w)).mono (by omega)

theorem torus_hull_subset (c : ℕ) (Z : Finset (Site L)) :
    (torus L n r₀ w hn hw).hull c Z ⊆ thicken Z (3 * (L / n)) := fun x hx => by
  rcases (mem_hull _).mp hx with hx | ⟨k, ⟨-, hd⟩, hx⟩
  · exact subset_thicken _ _ hx
  · obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp hd
    exact mem_thicken.mpr ⟨y, hy', torus_block_diamLE k x hx y hy⟩

theorem torus_reach_subset (c : ℕ) (Z : Finset (Site L)) :
    (torus L n r₀ w hn hw).reach c Z ⊆ thicken Z (c * (3 * (L / n))) := by
  induction c with
  | zero => exact subset_thicken _ _
  | succ c ih =>
    refine (torus_hull_subset c _).trans ((thicken_mono ih le_rfl).trans ?_)
    exact (thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl (le_of_eq (by ring)))

theorem torus_coreach_subset (c : ℕ) (Z : Finset (Site L)) :
    (torus L n r₀ w hn hw).coreach c Z ⊆ thicken Z (c * (3 * (L / n))) := by
  induction c generalizing Z with
  | zero => exact subset_thicken _ _
  | succ c ih =>
    refine (ih _).trans ((thicken_mono (torus_hull_subset c Z) le_rfl).trans ?_)
    exact (thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl (le_of_eq (by ring)))

/-! ### The Lieb–Robinson bound inside a block -/

/-- The terms that meet a given term. -/
def meets (r₀ : ℕ) (Z : Finset (Site L)) : Finset (Finset (Site L)) :=
  {Y | ¬ Disjoint (termSupp r₀ Y) (termSupp r₀ Z)}

/-- A bound for the number of terms that meet a given term. -/
def meetCount (r₀ : ℕ) : ℕ := (2 * (r₀ + 2 * r₀) + 1) ^ 2 * GateBlocks.setsAt r₀

theorem card_meets_le (r₀ : ℕ) (Z : Finset (Site L)) : #(meets r₀ Z) ≤ meetCount r₀ := by
  refine (GateBlocks.card_terms_le (W := thicken (termSupp r₀ Z) r₀) fun Y hY => ?_).trans
    (Nat.mul_le_mul_right _ (GateBlocks.card_le_of_diamLE ((termSupp_diamLE r₀ Z).thicken r₀)))
  obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp (mem_filter.mp hY).2
  have hd := diamLE_of_mem_termSupp hy
  have hy0 := termSupp_subset r₀ Y hy
  exact ⟨⟨y, hy0⟩, hd, mem_thicken.mpr ⟨y, hy', hd _ (Scales.anchor_mem ⟨y, hy0⟩) y hy0⟩⟩

variable (n r₀ w hn hw) in
/-- Near a term the earlier terms are the earlier terms in its block. -/
theorem torus_agree (Z : Finset (Site L)) {k : ℕ} (hk : k * r₀ ≤ w) :
    Words.Agree (meets r₀) ((torus L n r₀ w hn hw).shared ((torus L n r₀ w hn hw).col
      ((torus L n r₀ w hn hw).home Z))) ((torus L n r₀ w hn hw).before ((torus L n r₀ w hn hw).col
      ((torus L n r₀ w hn hw).home Z))) k Z := by
  set F := torus L n r₀ w hn hw with hF
  have key : ∀ (k m : ℕ) (Y : Finset (Site L)), (m + k) * r₀ ≤ w →
      (∀ y ∈ termSupp r₀ Y, ∃ x ∈ termSupp r₀ Z, Site.dist y x ≤ m * r₀) →
      Words.Agree (meets r₀) (F.shared (F.col (F.home Z))) (F.before (F.col (F.home Z))) k Y := by
    intro k
    induction k with
    | zero => intro _ _ _ _; trivial
    | succ k ih =>
      intro m Y hm hY Y' hY'
      obtain ⟨y₀, hy₀', hy₀⟩ := not_disjoint_iff.mp (mem_filter.mp hY').2
      obtain ⟨x, hx, hxy⟩ := hY y₀ hy₀
      have hnear : ∀ y ∈ termSupp r₀ Y', Site.dist y x ≤ (m + 1) * r₀ := fun y hy => by
        have h1 := Site.dist_triangle y y₀ x
        have h2 := termSupp_diamLE r₀ Y' y hy y₀ hy₀'
        rw [add_mul, one_mul]
        omega
      refine ⟨?_, fun _ => ih (m + 1) Y' (by rwa [show m + 1 + k = m + (k + 1) by omega]) fun y hy =>
        ⟨x, hx, hnear y hy⟩⟩
      rw [F.mem_shared, F.mem_before]
      refine ⟨fun h => h.1, fun h => ⟨h, F.home Z, rfl, fun y hy => ?_⟩⟩
      have hd := diamLE_of_mem_termSupp hx
      have hx0 := termSupp_subset r₀ Z hx
      have h1 := hd x hx0 _ (Scales.anchor_mem ⟨x, hx0⟩)
      have h2 := hnear y hy
      have h3 := Site.dist_triangle y x (Scales.anchor Z)
      have h4 : (m + 1) * r₀ ≤ (m + (k + 1)) * r₀ := Nat.mul_le_mul_right _ (by omega)
      exact mem_thicken.mpr ⟨Scales.anchor Z, mem_tile.mpr rfl, by omega⟩
  exact key k 0 Z (by rwa [zero_add]) fun y hy => ⟨y, hy, by rw [Site.dist_self]; exact Nat.zero_le _⟩

variable (n r₀ w hn hw) in
/-- **The residuals on the torus are small.** Let `𝒯` contain all terms that do not vanish, let every term
have norm at most `b`, and let the margin be at least `k` ranges. Up to the time `T₀` the sum of the norms of
the residuals is at most `|𝒯| 2 b (2 κ b T₀)^k / k! (1 + 2 T₀ |𝒯| b)^16`. -/
theorem torus_sum_res_le {h : Finset (Site L) → Op (Site L) q} (hh : ∀ Z, (h Z).IsHermitian)
    (hS : ∀ Z, SupportedOn (termSupp r₀ Z) (h Z)) {b : ℝ} (hb : ∀ Z, ‖h Z‖ ≤ b)
    {𝒯 : Finset (Finset (Site L))} (h𝒯 : ∀ Z, Z ∉ 𝒯 → h Z = 0) {k : ℕ} (hk : k * r₀ ≤ w) {T₀ t : ℝ}
    (ht : |t| ≤ T₀) :
    ∑ Z, ‖(torus L n r₀ w hn hw).res h torusColours t Z‖ ≤
      (#𝒯 * (2 * b * (2 * meetCount r₀ * b * T₀) ^ k / k.factorial)) * (1 + 2 * T₀ * (#𝒯 * b)) ^ 16 := by
  classical
  set F := torus L n r₀ w hn hw with hF
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb ∅)
  have hT : 0 ≤ T₀ := (abs_nonneg t).trans ht
  set e : ℝ := 2 * b * (2 * meetCount r₀ * b * T₀) ^ k / k.factorial with he
  have he0 : 0 ≤ e := by positivity
  have hsum : ∑ Z, ‖h Z‖ ≤ #𝒯 * b := by
    have h1 : ∑ Z ∈ 𝒯, ‖h Z‖ = ∑ Z, ‖h Z‖ := sum_subset (subset_univ _) fun Z _ hZ => by
      rw [h𝒯 Z hZ, norm_zero]
    rw [← h1, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun Z _ => hb Z
  have hnb : ∀ Z Z', Z' ∉ meets r₀ Z → Commute (h Z') (h Z) := fun Z Z' hZ' => by
    refine (hS Z').commute (hS Z) ?_
    by_contra hd
    exact hZ' (mem_filter.mpr ⟨mem_univ _, hd⟩)
  have h1 := F.sum_norm_res_le hh (T₀ := T₀) (ε := fun Z => if Z ∈ 𝒯 then e else 0) hsum
    (fun Z => by beta_reduce; split_ifs; exacts [he0, le_rfl]) (fun Z s hs => ?_) torusColours ht
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc ∑ Z ∈ F.before torusColours, (if Z ∈ 𝒯 then e else 0) ≤ ∑ Z, if Z ∈ 𝒯 then e else 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Z _ _ => by split_ifs; exacts [he0, le_rfl]
      _ = #𝒯 * e := by rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
  · beta_reduce
    split_ifs with hZ
    · have h2 := Words.norm_diff_le hh hnb hb (card_meets_le r₀) k (torus_agree n r₀ w hn hw Z hk) s
      refine h2.trans ?_
      rw [he]
      gcongr
    · rw [h𝒯 Z hZ, evo_map_zero, evo_map_zero, sub_zero, norm_zero]

end Torus
end BlockFrame

namespace BlockFrame
variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] {q : ℕ}
  (F : BlockFrame V ι κ) {h : ι → Op V q}

/-! ### Further facts -/

theorem pull_one (c : ℕ) (t : ℝ) : F.pull h c t 1 = 1 := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pull_succ, ih, evo_one, evo_one]

theorem push_one (c : ℕ) (t : ℝ) : F.push h c t 1 = 1 := by
  induction c with
  | zero => rfl
  | succ c ih => rw [push_succ, evo_one, evo_one, ih]

theorem push_zero_op (c : ℕ) (t : ℝ) : F.push h c t 0 = 0 := by
  induction c with
  | zero => rfl
  | succ c ih => rw [push_succ, evo_map_zero, evo_map_zero, ih]

/-- A term that vanishes has no residual. -/
theorem res_eq_zero {i : ι} (hi : h i = 0) (c : ℕ) (t : ℝ) : F.res h c t i = 0 := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [res, ih, hi, pull_zero_op, evo_map_zero, sub_zero, ite_self, add_zero]

theorem hasDerivAt_push_const (c : ℕ) (t : ℝ) {A : ℝ → Op V q} {A' : Op V q} {s : ℝ}
    (hA : HasDerivAt A A' s) :
    HasDerivAt (fun s => F.push h c t (A s)) (F.push h c t A') s := by
  let φ : Op V q →ₗ[ℝ] Op V q :=
    { toFun := F.push h c t
      map_add' := F.push_add c t
      map_smul' := fun r B => by
        refine (congrArg (F.push h c t) ?_).trans ((F.push_smul c t B (r : ℂ)).trans ?_)
        · ext i j; exact Complex.real_smul
        · ext i j; exact Complex.real_smul.symm }
  exact (LinearMap.toContinuousLinearMap φ).hasFDerivAt.comp_hasDerivAt s hA

theorem continuous_push (c : ℕ) (t : ℝ) : Continuous (F.push h c t) := by
  let φ : Op V q →ₗ[ℂ] Op V q :=
    { toFun := F.push h c t, map_add' := F.push_add c t, map_smul' := fun z A => F.push_smul c t A z }
  exact (LinearMap.toContinuousLinearMap φ).continuous

theorem continuous_pull {A : ℝ → Op V q} (hA : Continuous A) (c : ℕ) :
    Continuous fun t => F.pull h c t (A t) := by
  induction c with
  | zero => exact hA
  | succ c ih => exact continuous_evo_comp _ continuous_neg (continuous_evo_comp _ continuous_id ih)

theorem continuous_res (c : ℕ) (i : ι) : Continuous fun t => F.res h c t i := by
  induction c with
  | zero => exact continuous_const
  | succ c ih =>
    refine (continuous_evo_comp _ continuous_neg (continuous_evo_comp _ continuous_id ih)).add ?_
    split_ifs
    · exact continuous_evo_comp _ continuous_neg ((continuous_evo_comp _ continuous_id
        (F.continuous_pull continuous_const c)).sub continuous_const)
    · exact continuous_const

end BlockFrame

end LocalExpectations
