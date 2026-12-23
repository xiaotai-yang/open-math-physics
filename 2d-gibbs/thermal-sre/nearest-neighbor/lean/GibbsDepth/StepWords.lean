import GibbsDepth.MainLegs
import GibbsDepth.DysonRadius

/-!
# The Dyson expansion of a restoration step over legs

A restoration step is the propagator `V = prop A 1` of the generator `A(w) = stepGen ν K P w`, an entire
function of the coupling `w` whose coefficients are the legs of `LegWeights.lean`.

* **Bins.** `prop_one_eq_bins`, `propInv_one_eq_bins`: the time `[0, 1]` is cut into `B` bins. In the bin `β`
  the term `(β / B) P` is part of the family of terms (`binFamily`, `stepGen_shift`), and the coupling is
  small.
* **The interaction picture.** The main legs (`Leg.mainLegs`) give a polynomial generator `D(s)`. Its
  propagator `U(s)` and the inverse `Ũ(s)` are truncated at the total degree `N` (`MainPropagator.lean`). The
  rest of a bin is the propagator of `G(s) = (U(s) E(s) + R(s)) Ũ(s) ∑_m Q(s) ^ m`, where `E(s)` is the sum of
  the other legs, `R` the remainder of `U` and `Q = 1 - U Ũ` the defect. Its letters are `Leg.GLetter ι`.
* `Terms.hasSum_bin`, `Terms.hasSum_binInv`: **a bin** and its inverse as absolutely convergent sums over the
  words of letters, for a small step `τ`. The generic versions are `StepWords.hasSum_bin_of` and
  `StepWords.hasSum_binInv_of`, for any Banach algebra in which right inverses are inverses.
* `Terms.weight_bin`: the weights of the words, with a weight for every letter.
* `Terms.Dmain_congr`, `Terms.glOp_congr_inl`, `Terms.glOp_inl_eq_zero`, `Terms.glOp_inr_congr`: locality.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### Bins -/

section Bins
variable {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℂ}

theorem prop_add (hA : Continuous A) (s t : ℝ) : prop A (s + t) = prop A s * prop (fun r => A (s + r)) t := by
  have hA' : Continuous fun r => A (s + r) := hA.comp (continuous_const.add continuous_id)
  have h := prop_unique hA' (X := fun t => prop A (s + t)) (fun t => by
    have h1 := (hasDerivAt_prop hA (s + t)).scomp t ((hasDerivAt_id t).const_add s)
    simpa only [Function.comp_def, one_smul] using h1) t
  simpa only [add_zero] using h

theorem propInv_add (hA : Continuous A) (s t : ℝ) :
    propInv A (s + t) = propInv (fun r => A (s + r)) t * propInv A s := by
  have hA' : Continuous fun r => A (s + r) := hA.comp (continuous_const.add continuous_id)
  have h := propInv_unique hA' (Y := fun t => propInv A (s + t)) (fun t => by
    have h1 := (hasDerivAt_propInv hA (s + t)).scomp t ((hasDerivAt_id t).const_add s)
    simpa only [Function.comp_def, one_smul] using h1) t
  simpa only [add_zero] using h

/-- **Bins.** The propagator over `[0, 1]` is the product of the propagators of `B` bins. -/
theorem prop_one_eq_bins (hA : Continuous A) {B : ℕ} (hB : 0 < B) :
    prop A 1 = ((List.range B).map fun β : ℕ => prop (fun r => A ((β : ℝ) / B + r)) (1 / B)).prod := by
  have h (m : ℕ) : prop A ((m : ℝ) / B) =
      ((List.range m).map fun β : ℕ => prop (fun r => A ((β : ℝ) / B + r)) (1 / B)).prod := by
    induction m with
    | zero => simp [prop_zero]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← ih,
        ← prop_add hA]
      congr 1
      push_cast
      ring
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [← h B, div_self hB']

theorem propInv_one_eq_bins (hA : Continuous A) {B : ℕ} (hB : 0 < B) :
    propInv A 1 =
      ((List.range B).reverse.map fun β : ℕ => propInv (fun r => A ((β : ℝ) / B + r)) (1 / B)).prod := by
  have h (m : ℕ) : propInv A ((m : ℝ) / B) =
      ((List.range m).reverse.map fun β : ℕ => propInv (fun r => A ((β : ℝ) / B + r)) (1 / B)).prod := by
    induction m with
    | zero => simp [propInv_zero]
    | succ m ih =>
      rw [List.range_succ, List.reverse_append, List.map_append, List.prod_append, List.reverse_singleton,
        List.map_singleton, List.prod_singleton, ← ih, ← propInv_add hA]
      congr 1
      push_cast
      ring
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [← h B, div_self hB']

end Bins

/-! ### Products of absolutely convergent sums -/

namespace StepWords

section Products
variable {R : Type*} [NormedRing R] [CompleteSpace R]

theorem hasSum_mul_norm {β γ : Type*} {f : β → R} {g : γ → R} {x y : R} (hf : HasSum f x) (hg : HasSum g y)
    (hf' : Summable fun b => ‖f b‖) (hg' : Summable fun c => ‖g c‖) :
    HasSum (fun p : β × γ => f p.1 * g p.2) (x * y) ∧ Summable fun p : β × γ => ‖f p.1 * g p.2‖ :=
  ⟨hf.mul hg (summable_mul_of_summable_norm hf' hg'), hf'.mul_norm hg'⟩

omit [CompleteSpace R] in
theorem norm_list_prod_le (h1 : ‖(1 : R)‖ ≤ 1) {β : Type*} (f : β → R) (l : List β) :
    ‖(l.map f).prod‖ ≤ (l.map fun b => ‖f b‖).prod := by
  induction l with
  | nil => simpa using h1
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- **Products over lists.** The sum over all lists of the ordered products is the geometric series. -/
theorem hasSum_list_prod (h1 : ‖(1 : R)‖ ≤ 1) {β : Type*} {f : β → R} {x : R} (hf : HasSum f x)
    (hf' : Summable fun b => ‖f b‖) (hq : ∑' b, ‖f b‖ < 1) :
    HasSum (fun l : List β => (l.map f).prod) (∑' m, x ^ m) ∧
      Summable fun l : List β => ‖(l.map f).prod‖ := by
  have hk (k : ℕ) : HasSum (fun a : Fin k → β => ((List.ofFn a).map f).prod) (x ^ k) ∧
      Summable fun a : Fin k → β => ‖((List.ofFn a).map f).prod‖ := by
    induction k with
    | zero =>
      have h2 : HasSum (fun a : Fin 0 → β => ((List.ofFn a).map f).prod) (x ^ 0) := by
        simp
      exact ⟨h2, (hasSum_fintype _).summable⟩
    | succ k ih =>
      obtain ⟨h2, h3⟩ := hasSum_mul_norm hf ih.1 hf' ih.2
      have e : ∀ p : β × (Fin k → β), ((List.ofFn ((Fin.consEquiv fun _ => β) p)).map f).prod =
          f p.1 * ((List.ofFn p.2).map f).prod := fun p => by
        simp [Fin.consEquiv, List.ofFn_succ]
      refine ⟨(Fin.consEquiv fun _ => β).hasSum_iff.mp ?_, (Fin.consEquiv fun _ => β).summable_iff.mp ?_⟩
      · rw [pow_succ']
        exact h2.congr_fun fun p => e p
      · exact h3.congr fun p => by rw [Function.comp_apply, e p]
  have hx : ‖x‖ < 1 := by
    rw [← hf.tsum_eq]
    exact (norm_tsum_le_tsum_norm hf').trans_lt hq
  have hg : HasSum (fun m : ℕ => x ^ m) (∑' m, x ^ m) := (summable_geometric_of_norm_lt_one hx).hasSum
  have hB : Summable fun k : ℕ => (∑' b, ‖f b‖) ^ k :=
    summable_geometric_of_lt_one (tsum_nonneg fun b => norm_nonneg _) hq
  have hle (k : ℕ) (a : Fin k → β) : ‖((List.ofFn a).map f).prod‖ ≤ ∏ j, ‖f (a j)‖ := by
    refine (norm_list_prod_le h1 f _).trans (le_of_eq ?_)
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  have hpi (k : ℕ) := IntervalDyson.hasSum_pi_prod' (fun b => norm_nonneg (f b)) hf'.hasSum k
  obtain ⟨h4, -⟩ := IntervalDyson.summable_list (f := fun l : List β => ‖(l.map f).prod‖)
    (fun l => norm_nonneg _) hB
    (fun k => (hk k).2) fun k => ((hk k).2.tsum_le_tsum (hle k) (hpi k).summable).trans_eq (hpi k).tsum_eq
  exact ⟨IntervalDyson.hasSum_list (fun k => (hk k).1) hg h4, h4⟩

end Products

/-- Powers of a number in an ordered product. -/
theorem smul_list_prod {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (s : ℝ) (Q : ℕ → 𝔸) (ks : List ℕ) :
    s ^ ks.sum • (ks.map Q).prod = (ks.map fun k => s ^ k • Q k).prod := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.sum_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih, pow_add,
      smul_mul_smul_comm]

end StepWords

/-! ### Truncated series -/

section Series
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (D : ℕ → 𝔸)

/-- The polynomial generator `D(s) = ∑_{n ≤ M} s ^ n D n`. -/
def genSum (M : ℕ) (s : ℝ) : 𝔸 := ∑ n ∈ range (M + 1), s ^ n • D n

/-- The remainder `R(s)` of the truncated propagator, for a generator of degree at most `M`. -/
def remSum (N M : ℕ) (s : ℝ) : 𝔸 := ∑ i ∈ range (N + M + 1), s ^ i • remPart D N i

/-- The defect `Q(s) = 1 - U(s) Ũ(s)` of the truncated propagators. -/
def defectSum (N : ℕ) (s : ℝ) : 𝔸 := ∑ i ∈ range (2 * N + 1), s ^ i • defectPart D N i

end Series

namespace StepWords

section Algebra
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (D : ℕ → 𝔸)

theorem truncProp_zero (N : ℕ) : truncProp D N 0 = 1 := by
  rw [truncProp, sum_range_succ', sum_eq_zero fun i _ => by rw [pow_succ, mul_zero, zero_smul], zero_add,
    pow_zero, one_smul, propPart_zero]

theorem defectPart_eq_zero {N k : ℕ} (hk : 2 * N < k) : defectPart D N k = 0 := by
  rw [defectPart, if_neg (by omega), neg_eq_zero]
  exact sum_eq_zero fun j hj => if_neg (by have := mem_range.mp hj; omega)

end Algebra

theorem hasSum_ite_le {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (N : ℕ) (f : ℕ → E) :
    HasSum (fun i => if i ≤ N then f i else 0) (∑ i ∈ range (N + 1), f i) := by
  have : HasSum (fun i => if i ≤ N then f i else 0) (∑ i ∈ range (N + 1), if i ≤ N then f i else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi => if_neg (by rw [mem_range] at hi; omega)
  rwa [sum_congr rfl fun i hi => if_pos (Nat.lt_succ_iff.mp (mem_range.mp hi))] at this

theorem summable_norm_ite_le {E : Type*} [SeminormedAddCommGroup E] (N : ℕ) (f : ℕ → E) :
    Summable fun i => ‖if i ≤ N then f i else 0‖ := by
  have : HasSum (fun i => ‖if i ≤ N then f i else 0‖) (∑ i ∈ range (N + 1), ‖if i ≤ N then f i else 0‖) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by rw [if_neg (by rw [mem_range] at hi; omega), norm_zero]
  exact this.summable

theorem norm_pow_le_of {R : Type*} [NormedRing R] (h1 : ‖(1 : R)‖ ≤ 1) (x : R) (m : ℕ) :
    ‖x ^ m‖ ≤ ‖x‖ ^ m := by
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem prod_map_mul_pow (c t : ℝ) (g : ℕ → ℝ) (ks : List ℕ) :
    (ks.map fun k => c * (t ^ k * g k)).prod = c ^ ks.length * (t ^ ks.sum * (ks.map g).prod) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, List.sum_cons, pow_succ, pow_add]
    ring

/-! ### Letters -/

/-- The letters of the generator of a bin, for legs of the type `α`: `Sum.inl (i, p, l, ks)` stands for
`U_i · L_p · Ũ_l · Q_ks₁ ⋯ Q_ksₘ`, and `Sum.inr (i, l, ks)` for `R_i · Ũ_l · Q_ks₁ ⋯ Q_ksₘ`. -/
abbrev Letter (α : Type*) := (ℕ × α × ℕ × List ℕ) ⊕ (ℕ × ℕ × List ℕ)

section LetterDefs
variable {α : Type*}

/-- The degree of a letter: the total power of the time. -/
def letterDeg (dg : α → ℕ) : Letter α → ℕ
  | Sum.inl x => x.1 + dg x.2.1 + x.2.2.1 + x.2.2.2.sum
  | Sum.inr x => x.1 + x.2.1 + x.2.2.sum

/-- The weight of a letter: `ω` of its leg or `ωR` for a remainder, and `ωQ` for every defect. -/
def letterWeight (ω : α → ℝ) (ωR ωQ : ℝ) : Letter α → ℝ
  | Sum.inl x => ω x.2.1 * ωQ ^ x.2.2.2.length
  | Sum.inr x => ωR * ωQ ^ x.2.2.length

/-- A product over the parts of a letter. -/
def letterTerm {R : Type*} [Monoid R] (f1 : ℕ → R) (f2 : α → R) (f3 f4 g1 : ℕ → R) : Letter α → R
  | Sum.inl x => f1 x.1 * (f2 x.2.1 * (f3 x.2.2.1 * (x.2.2.2.map f4).prod))
  | Sum.inr x => g1 x.1 * (f3 x.2.1 * (x.2.2.map f4).prod)

/-- **The operator of a letter**, for the legs `Lg`, the main legs `M` and the main generator `D`, with the
truncation `N` and the degree `nw` of the main generator. It vanishes if a range condition fails. -/
def letterOp {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (Lg : α → 𝔸) (M : α → Prop) [DecidablePred M] (D : ℕ → 𝔸)
    (N nw : ℕ) : Letter α → 𝔸
  | Sum.inl x => if x.1 ≤ N ∧ ¬ M x.2.1 ∧ x.2.2.1 ≤ N then
      propPart D x.1 * Lg x.2.1 * invPart D x.2.2.1 * (x.2.2.2.map (defectPart D N)).prod else 0
  | Sum.inr x => if x.1 ≤ N + nw ∧ x.2.1 ≤ N then
      remPart D N x.1 * invPart D x.2.1 * (x.2.2.map (defectPart D N)).prod else 0

theorem letterWeight_nonneg {ω : α → ℝ} (hω : ∀ p, 0 ≤ ω p) {ωR ωQ : ℝ} (hωR : 0 ≤ ωR) (hωQ : 0 ≤ ωQ)
    (x : Letter α) : 0 ≤ letterWeight ω ωR ωQ x := by
  rcases x with x | x
  · exact mul_nonneg (hω _) (pow_nonneg hωQ _)
  · exact mul_nonneg hωR (pow_nonneg hωQ _)

theorem letterTerm_nonneg {f1 g1 f3 f4 : ℕ → ℝ} {f2 : α → ℝ} (h1 : ∀ i, 0 ≤ f1 i) (h2 : ∀ p, 0 ≤ f2 p)
    (h3 : ∀ l, 0 ≤ f3 l) (h4 : ∀ k, 0 ≤ f4 k) (h5 : ∀ i, 0 ≤ g1 i) (x : Letter α) :
    0 ≤ letterTerm f1 f2 f3 f4 g1 x := by
  have hl (ks : List ℕ) : 0 ≤ (ks.map f4).prod := List.prod_nonneg fun y hy => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hy
    exact h4 k
  rcases x with x | x
  · exact mul_nonneg (h1 _) (mul_nonneg (h2 _) (mul_nonneg (h3 _) (hl _)))
  · exact mul_nonneg (h5 _) (mul_nonneg (h3 _) (hl _))

end LetterDefs

/-- **The sum over the letters** of products of absolutely convergent sums. -/
theorem hasSum_letterTerm {R : Type*} [NormedRing R] [CompleteSpace R] (h1 : ‖(1 : R)‖ ≤ 1) {α : Type*}
    {f1 g1 f3 f4 : ℕ → R} {f2 : α → R} {x1 x2 x3 x4 y1 : R}
    (hf1 : HasSum f1 x1) (hf1' : Summable fun i => ‖f1 i‖) (hf2 : HasSum f2 x2)
    (hf2' : Summable fun p => ‖f2 p‖) (hf3 : HasSum f3 x3) (hf3' : Summable fun l => ‖f3 l‖)
    (hg1 : HasSum g1 y1) (hg1' : Summable fun i => ‖g1 i‖) (hf4 : HasSum f4 x4)
    (hf4' : Summable fun k => ‖f4 k‖) (hq : ∑' k, ‖f4 k‖ < 1) :
    HasSum (letterTerm f1 f2 f3 f4 g1) ((x1 * x2 + y1) * (x3 * ∑' m, x4 ^ m)) ∧
      Summable fun x => ‖letterTerm f1 f2 f3 f4 g1 x‖ := by
  obtain ⟨hL, hL'⟩ := hasSum_list_prod h1 hf4 hf4' hq
  obtain ⟨h34, h34'⟩ := hasSum_mul_norm hf3 hL hf3' hL'
  obtain ⟨h234, h234'⟩ := hasSum_mul_norm hf2 h34 hf2' h34'
  obtain ⟨h1234, h1234'⟩ := hasSum_mul_norm hf1 h234 hf1' h234'
  obtain ⟨hr, hr'⟩ := hasSum_mul_norm hg1 h34 hg1' h34'
  refine ⟨?_, Summable.sum _ h1234' hr'⟩
  have h5 := HasSum.sum (f := letterTerm f1 f2 f3 f4 g1) h1234 hr
  convert h5 using 1
  rw [add_mul, mul_assoc]

section Smul
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {α : Type*}

/-- The terms of the generator of a bin at the time `s` are products. -/
theorem smul_letterOp (Lg : α → 𝔸) (M : α → Prop) [DecidablePred M] (D : ℕ → 𝔸) (N nw : ℕ) (dg : α → ℕ)
    (s : ℝ) (x : Letter α) :
    s ^ letterDeg dg x • letterOp Lg M D N nw x =
      letterTerm (fun i => if i ≤ N then s ^ i • propPart D i else 0)
        (fun p => if M p then 0 else s ^ dg p • Lg p)
        (fun l => if l ≤ N then s ^ l • invPart D l else 0) (fun k => s ^ k • defectPart D N k)
        (fun i => if i ≤ N + nw then s ^ i • remPart D N i else 0) x := by
  rcases x with ⟨i, p, l, ks⟩ | ⟨i, l, ks⟩
  · simp only [letterDeg, letterOp, letterTerm]
    rw [← smul_list_prod]
    by_cases h1 : i ≤ N
    · by_cases h2 : M p
      · simp [h2]
      · by_cases h3 : l ≤ N
        · rw [if_pos ⟨h1, h2, h3⟩, if_pos h1, if_neg h2, if_pos h3]
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, ← pow_add]
          congr 2
          ring
        · simp [h3]
    · simp [h1]
  · simp only [letterDeg, letterOp, letterTerm]
    rw [← smul_list_prod]
    by_cases h1 : i ≤ N + nw
    · by_cases h3 : l ≤ N
      · rw [if_pos ⟨h1, h3⟩, if_pos h1, if_pos h3]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, ← pow_add]
        congr 2
        ring
      · simp [h3]
    · simp [h1]

end Smul

/-! ### The generator of a bin -/

section Interaction
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] [CompleteSpace 𝔹]

theorem hasDerivAt_inverse {U : ℝ → 𝔹} {U' : 𝔹} {s : ℝ} (hU : HasDerivAt U U' s) (hu : IsUnit (U s)) :
    HasDerivAt (fun r => Ring.inverse (U r)) (-(Ring.inverse (U s) * U' * Ring.inverse (U s))) s := by
  obtain ⟨u, hu⟩ := hu
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h
  have h2 := h.comp_hasDerivAt s hU
  rw [← hu, Ring.inverse_unit]
  simpa [Function.comp_def] using h2

/-- **The interaction picture**: `Y = V U⁻¹` for `V' = V A` and `U' = U D - R`. -/
theorem hasDerivAt_mul_inverse {V U : ℝ → 𝔹} {A Dg R : 𝔹} {s : ℝ} (hV : HasDerivAt V (V s * A) s)
    (hU : HasDerivAt U (U s * Dg - R) s) (hu : IsUnit (U s)) :
    HasDerivAt (fun r => V r * Ring.inverse (U r))
      (V s * Ring.inverse (U s) * ((U s * (A - Dg) + R) * Ring.inverse (U s))) s := by
  have h := hV.fun_mul (hasDerivAt_inverse hU hu)
  refine h.congr_deriv ?_
  have hi := Ring.inverse_mul_cancel (U s) hu
  calc V s * A * Ring.inverse (U s) + V s * -(Ring.inverse (U s) * (U s * Dg - R) * Ring.inverse (U s))
      = V s * (Ring.inverse (U s) * U s) * A * Ring.inverse (U s) +
          V s * -(Ring.inverse (U s) * (U s * Dg - R) * Ring.inverse (U s)) := by rw [hi, mul_one]
    _ = _ := by noncomm_ring

omit [CompleteSpace 𝔹] in
/-- The inverse: `U V⁻¹` for `(V⁻¹)' = -A V⁻¹`. -/
theorem hasDerivAt_mul_inv' {Vi U : ℝ → 𝔹} {A Dg R : 𝔹} {s : ℝ} (hV : HasDerivAt Vi (-(A * Vi s)) s)
    (hU : HasDerivAt U (U s * Dg - R) s) (hu : IsUnit (U s)) :
    HasDerivAt (fun r => U r * Vi r) (-((U s * (A - Dg) + R) * Ring.inverse (U s) * (U s * Vi s))) s := by
  have h := hU.fun_mul hV
  refine h.congr_deriv ?_
  have hi := Ring.inverse_mul_cancel (U s) hu
  calc (U s * Dg - R) * Vi s + U s * -(A * Vi s)
      = -((U s * (A - Dg) + R) * (Ring.inverse (U s) * U s) * Vi s) := by rw [hi, mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

variable {D : ℕ → 𝔹} {N : ℕ}

omit [CompleteSpace 𝔹] in
theorem norm_defectSum_le (D : ℕ → 𝔹) (N : ℕ) (s : ℝ) :
    ‖defectSum D N s‖ ≤ ∑ i ∈ range (2 * N + 1), |s| ^ i * ‖defectPart D N i‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_pow, Real.norm_eq_abs]

omit [CompleteSpace 𝔹] in
theorem sum_defect_mono {s τ : ℝ} (hs : |s| ≤ |τ|) :
    ∑ i ∈ range (2 * N + 1), |s| ^ i * ‖defectPart D N i‖ ≤
      ∑ i ∈ range (2 * N + 1), |τ| ^ i * ‖defectPart D N i‖ :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hs i) (norm_nonneg _)

/-- The truncated propagator is invertible if the defect is small. -/
theorem isUnit_truncProp (hcomm : ∀ x y : 𝔹, x * y = 1 → y * x = 1) {s : ℝ} (hQ : ‖defectSum D N s‖ < 1) :
    IsUnit (truncProp D N s) ∧
      Ring.inverse (truncProp D N s) = truncInv D N s * ∑' m, defectSum D N s ^ m := by
  have h2 : truncProp D N s * (truncInv D N s * ∑' m, defectSum D N s ^ m) = 1 := by
    rw [← mul_assoc, truncProp_mul_truncInv]
    exact mul_neg_geom_series _ hQ
  have hu : IsUnit (truncProp D N s) := ⟨⟨_, _, h2, hcomm _ _ h2⟩, rfl⟩
  refine ⟨hu, ?_⟩
  calc Ring.inverse (truncProp D N s)
      = Ring.inverse (truncProp D N s) *
          (truncProp D N s * (truncInv D N s * ∑' m, defectSum D N s ^ m)) := by
        rw [h2, mul_one]
    _ = _ := Ring.inverse_mul_cancel_left _ _ hu

end Interaction

section Bin
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] [CompleteSpace 𝔹] {α : Type*}
  {dg : α → ℕ} {Lg : α → 𝔹} {M : α → Prop} {instM : DecidablePred M} {D : ℕ → 𝔹} {N nw : ℕ}

/-- **The letters at the time `s`.** -/
theorem hasSum_letters_at (h1 : ‖(1 : 𝔹)‖ ≤ 1) {Erest : 𝔹} {s : ℝ}
    (hE : HasSum (fun p => if M p then 0 else s ^ dg p • Lg p) Erest)
    (hEn : Summable fun p => ‖Lg p‖ * |s| ^ dg p)
    (hQ : ∑ i ∈ range (2 * N + 1), |s| ^ i * ‖defectPart D N i‖ < 1) :
    HasSum (fun x => s ^ letterDeg dg x • letterOp Lg M D N nw x)
      ((truncProp D N s * Erest + remSum D N nw s) * (truncInv D N s * ∑' m, defectSum D N s ^ m)) ∧
    Summable fun x => ‖letterOp Lg M D N nw x‖ * |s| ^ letterDeg dg x := by
  have hf4 : HasSum (fun k => s ^ k • defectPart D N k) (defectSum D N s) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
      rw [defectPart_eq_zero D (by rw [mem_range] at hk; omega), smul_zero]
  have hf4n : HasSum (fun k => ‖s ^ k • defectPart D N k‖)
      (∑ i ∈ range (2 * N + 1), |s| ^ i * ‖defectPart D N i‖) := by
    have : HasSum (fun k => ‖s ^ k • defectPart D N k‖)
        (∑ k ∈ range (2 * N + 1), ‖s ^ k • defectPart D N k‖) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by
        rw [defectPart_eq_zero D (by rw [mem_range] at hk; omega), smul_zero, norm_zero]
    convert this using 1
    refine sum_congr rfl fun i _ => ?_
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
  have hf2n : Summable fun p => ‖if M p then (0 : 𝔹) else s ^ dg p • Lg p‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      split_ifs
      · rw [norm_zero]; positivity
      · rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]) hEn
  obtain ⟨h2, h3⟩ := hasSum_letterTerm h1 (hasSum_ite_le N fun i => s ^ i • propPart D i)
    (summable_norm_ite_le N _) hE hf2n (hasSum_ite_le N fun i => s ^ i • invPart D i)
    (summable_norm_ite_le N _)
    (hasSum_ite_le (N + nw) fun i => s ^ i • remPart D N i) (summable_norm_ite_le (N + nw) _) hf4
    hf4n.summable (by rw [hf4n.tsum_eq]; exact hQ)
  have e := smul_letterOp Lg M D N nw dg s
  refine ⟨?_, h3.congr fun x => ?_⟩
  · exact h2.congr_fun e
  · rw [← e, norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]

/-- The generator of a bin at a time `s` of the radius: the inverse of the truncated propagator. -/
theorem gen_letterOp (h1 : ‖(1 : 𝔹)‖ ≤ 1) (hcomm : ∀ x y : 𝔹, x * y = 1 → y * x = 1) {Erest : 𝔹} {s : ℝ}
    (hE : HasSum (fun p => if M p then 0 else s ^ dg p • Lg p) Erest)
    (hEn : Summable fun p => ‖Lg p‖ * |s| ^ dg p)
    (hQ : ∑ i ∈ range (2 * N + 1), |s| ^ i * ‖defectPart D N i‖ < 1) :
    IsUnit (truncProp D N s) ∧ IntervalDyson.gen (letterDeg dg) (letterOp Lg M D N nw) s =
      (truncProp D N s * Erest + remSum D N nw s) * Ring.inverse (truncProp D N s) := by
  obtain ⟨hu, hi⟩ := isUnit_truncProp hcomm ((norm_defectSum_le D N s).trans_lt hQ)
  refine ⟨hu, ?_⟩
  rw [hi, IntervalDyson.gen]
  exact (hasSum_letters_at h1 hE hEn hQ).1.tsum_eq

variable [Countable α]

/-- **A bin, in the interaction picture.** -/
theorem hasSum_bin_of (h1 : ‖(1 : 𝔹)‖ ≤ 1) (hcomm : ∀ x y : 𝔹, x * y = 1 → y * x = 1)
    (hD : ∀ n, nw < n → D n = 0) {A : ℝ → 𝔹}
    (hE : ∀ s, HasSum (fun p => if M p then 0 else s ^ dg p • Lg p) (A s - genSum D nw s))
    (hEn : ∀ s, Summable fun p => ‖Lg p‖ * |s| ^ dg p)
    {V : ℝ → 𝔹} (hV : ∀ s, HasDerivAt V (V s * A s) s) (hV0 : V 0 = 1) {τ : ℝ}
    (hτ : ∑ i ∈ range (2 * N + 1), |τ| ^ i * ‖defectPart D N i‖ ≤ 1 / 2) :
    HasSum (fun w : List (Letter α) => (IntervalDyson.coef (letterDeg dg) τ w •
      (w.map (letterOp Lg M D N nw)).prod) * truncProp D N τ) (V τ) := by
  have hτ' : ∀ s, |s| ≤ |τ| → ∑ i ∈ range (2 * N + 1), |s| ^ i * ‖defectPart D N i‖ < 1 := fun s hs =>
    (sum_defect_mono hs).trans_lt (by linarith)
  have hgen := fun s (hs : |s| ≤ |τ|) => gen_letterOp (nw := nw) h1 hcomm (hE s) (hEn s) (hτ' s hs)
  have hrad : Summable fun x => ‖letterOp Lg M D N nw x‖ * |τ| ^ letterDeg dg x := by
    have := (hasSum_letters_at (nw := nw) h1 (hE |τ|) (hEn |τ|)
      (by simpa only [abs_abs] using hτ' |τ| (abs_abs τ).le)).2
    simpa only [abs_abs] using this
  have hY : ∀ s, |s| ≤ |τ| → HasDerivAt (fun r => V r * Ring.inverse (truncProp D N r))
      (V s * Ring.inverse (truncProp D N s) * IntervalDyson.gen (letterDeg dg) (letterOp Lg M D N nw) s) s :=
    fun s hs => by
      rw [(hgen s hs).2]
      exact hasDerivAt_mul_inverse (hV s) (hasDerivAt_truncProp D hD N s) (hgen s hs).1
  have h2 := IntervalDyson.hasSum_mul_right_le hrad hY (le_refl |τ|)
  have hu := (hgen τ le_rfl).1
  have h3 : HasSum _ (V τ * Ring.inverse (truncProp D N τ) * truncProp D N τ) :=
    h2.mul_right (truncProp D N τ)
  rw [Ring.inverse_mul_cancel_right _ _ hu] at h3
  refine h3.congr_fun fun w => ?_
  have hY0 : V 0 * Ring.inverse (truncProp D N 0) = 1 := by
    rw [hV0, truncProp_zero, Ring.inverse_one, one_mul]
  rw [hY0, one_mul]

/-- **The inverse of a bin.** -/
theorem hasSum_binInv_of (h1 : ‖(1 : 𝔹)‖ ≤ 1) (hcomm : ∀ x y : 𝔹, x * y = 1 → y * x = 1)
    (hD : ∀ n, nw < n → D n = 0) {A : ℝ → 𝔹}
    (hE : ∀ s, HasSum (fun p => if M p then 0 else s ^ dg p • Lg p) (A s - genSum D nw s))
    (hEn : ∀ s, Summable fun p => ‖Lg p‖ * |s| ^ dg p)
    {Vi : ℝ → 𝔹} (hVi : ∀ s, HasDerivAt Vi (-(A s * Vi s)) s) (hVi0 : Vi 0 = 1) {τ : ℝ}
    (hτ : ∑ i ∈ range (2 * N + 1), |τ| ^ i * ‖defectPart D N i‖ ≤ 1 / 2) :
    HasSum (fun x : ℕ × List (Letter α) => truncInv D N τ * defectSum D N τ ^ x.1 *
      (((-1 : ℝ) ^ x.2.length * IntervalDyson.coef (letterDeg dg) τ x.2) •
        (x.2.map (letterOp Lg M D N nw)).reverse.prod)) (Vi τ) := by
  have hτ' : ∀ s, |s| ≤ |τ| → ∑ i ∈ range (2 * N + 1), |s| ^ i * ‖defectPart D N i‖ < 1 := fun s hs =>
    (sum_defect_mono hs).trans_lt (by linarith)
  have hgen := fun s (hs : |s| ≤ |τ|) => gen_letterOp (nw := nw) h1 hcomm (hE s) (hEn s) (hτ' s hs)
  have hrad : Summable fun x => ‖letterOp Lg M D N nw x‖ * |τ| ^ letterDeg dg x := by
    have := (hasSum_letters_at (nw := nw) h1 (hE |τ|) (hEn |τ|)
      (by simpa only [abs_abs] using hτ' |τ| (abs_abs τ).le)).2
    simpa only [abs_abs] using this
  have hZ : ∀ s, |s| ≤ |τ| → HasDerivAt (fun r => truncProp D N r * Vi r)
      (-(IntervalDyson.gen (letterDeg dg) (letterOp Lg M D N nw) s * (truncProp D N s * Vi s))) s :=
    fun s hs => by
      rw [(hgen s hs).2]
      exact hasDerivAt_mul_inv' (hVi s) (hasDerivAt_truncProp D hD N s) (hgen s hs).1
  have h2 := IntervalDyson.hasSum_neg_mul_left_le hrad hZ (le_refl |τ|)
  have hZ0 : truncProp D N 0 * Vi 0 = 1 := by rw [hVi0, truncProp_zero, one_mul]
  have h3 : HasSum (fun l : List (Letter α) => ((-1 : ℝ) ^ l.length * IntervalDyson.coef (letterDeg dg) τ l) •
      (l.map (letterOp Lg M D N nw)).reverse.prod) (truncProp D N τ * Vi τ) := by
    refine h2.congr_fun fun l => ?_
    beta_reduce
    rw [hZ0, mul_one]
  have hwn : Summable fun l : List (Letter α) =>
      ‖((-1 : ℝ) ^ l.length * IntervalDyson.coef (letterDeg dg) τ l) •
        (l.map (letterOp Lg M D N nw)).reverse.prod‖ := by
    have := (IntervalDyson.tsum_words_le (ℓ := fun x => ‖letterOp Lg M D N nw x‖) (fun x => norm_nonneg _)
      hrad).1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) this
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← List.map_reverse]
    refine (norm_list_prod_le h1 _ _).trans (le_of_eq ?_)
    rw [List.map_reverse, List.prod_reverse]
  have hQ : ‖defectSum D N τ‖ ≤ 1 / 2 := (norm_defectSum_le D N τ).trans hτ
  have hgeo : HasSum (fun m => defectSum D N τ ^ m) (∑' m, defectSum D N τ ^ m) :=
    (summable_geometric_of_norm_lt_one (by linarith)).hasSum
  have hgeon : Summable fun m => ‖defectSum D N τ ^ m‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_pow_le_of h1 _ m)
      (summable_geometric_of_lt_one (norm_nonneg _) (by linarith))
  obtain ⟨h4, -⟩ := hasSum_mul_norm hgeo h3 hgeon hwn
  have h5 := h4.mul_left (truncInv D N τ)
  have hu := (hgen τ le_rfl).1
  have hi := (isUnit_truncProp hcomm (hQ.trans_lt (by norm_num))).2
  have e : truncInv D N τ * ((∑' m, defectSum D N τ ^ m) * (truncProp D N τ * Vi τ)) = Vi τ := by
    rw [← mul_assoc, ← hi, Ring.inverse_mul_cancel_left _ _ hu]
  rw [e] at h5
  refine h5.congr_fun fun x => ?_
  rw [mul_assoc]

omit [CompleteSpace 𝔹] in
/-- **The weights of the words of a bin.** Every letter carries the weight `letterWeight ω ωR ωQ`. -/
theorem weight_of (h1 : ‖(1 : 𝔹)‖ ≤ 1) {ω : α → ℝ} (hω : ∀ p, 0 ≤ ω p) {ωR ωQ : ℝ} (hωR : 0 ≤ ωR)
    (hωQ : 0 ≤ ωQ) {τ : ℝ} (hq : ωQ * ∑ i ∈ range (2 * N + 1), |τ| ^ i * ‖defectPart D N i‖ ≤ 1 / 2)
    (hE : Summable fun p => ‖Lg p‖ * ω p * |τ| ^ dg p) :
    Summable (fun w : List (Letter α) => |IntervalDyson.coef (letterDeg dg) τ w| *
      (w.map fun x => ‖letterOp Lg M D N nw x‖ * letterWeight ω ωR ωQ x).prod) ∧
    ∑' w : List (Letter α), |IntervalDyson.coef (letterDeg dg) τ w| *
      (w.map fun x => ‖letterOp Lg M D N nw x‖ * letterWeight ω ωR ωQ x).prod ≤
      Real.exp (2 * |τ| * (((∑ i ∈ range (N + 1), |τ| ^ i * ‖propPart D i‖) *
        (∑' p, if M p then 0 else ‖Lg p‖ * ω p * |τ| ^ dg p) +
        ωR * ∑ i ∈ range (N + nw + 1), |τ| ^ i * ‖remPart D N i‖) *
        ∑ l ∈ range (N + 1), |τ| ^ l * ‖invPart D l‖)) := by
  have ht := abs_nonneg τ
  have hf1p : ∀ i, 0 ≤ |τ| ^ i * ‖propPart D i‖ := fun i => by positivity
  have hf3p : ∀ i, 0 ≤ |τ| ^ i * ‖invPart D i‖ := fun i => by positivity
  have hg1p : ∀ i, 0 ≤ ωR * (|τ| ^ i * ‖remPart D N i‖) := fun i => by positivity
  have hf4p : ∀ k, 0 ≤ ωQ * (|τ| ^ k * ‖defectPart D N k‖) := fun k => by positivity
  have hf2p : ∀ p, 0 ≤ (if M p then 0 else ‖Lg p‖ * ω p * |τ| ^ dg p) := fun p => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) (hω p)) (pow_nonneg ht _)
  have hite {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (K i : ℕ) : 0 ≤ if i ≤ K then f i else 0 := by
    split_ifs
    · exact hf i
    · exact le_rfl
  have hf2 : Summable fun p => if M p then 0 else ‖Lg p‖ * ω p * |τ| ^ dg p :=
    Summable.of_nonneg_of_le hf2p (fun p => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (norm_nonneg _) (hω p)) (pow_nonneg ht _)
      · exact le_rfl) hE
  have hf4 : HasSum (fun k => ωQ * (|τ| ^ k * ‖defectPart D N k‖))
      (ωQ * ∑ i ∈ range (2 * N + 1), |τ| ^ i * ‖defectPart D N i‖) := by
    rw [mul_sum]
    exact hasSum_sum_of_ne_finset_zero fun k hk => by
      rw [defectPart_eq_zero D (by rw [mem_range] at hk; omega), norm_zero, mul_zero, mul_zero]
  have hg1 : HasSum (fun i => if i ≤ N + nw then ωR * (|τ| ^ i * ‖remPart D N i‖) else 0)
      (ωR * ∑ i ∈ range (N + nw + 1), |τ| ^ i * ‖remPart D N i‖) := by
    rw [mul_sum]
    exact hasSum_ite_le (N + nw) _
  have hq' : ∑' k, ‖ωQ * (|τ| ^ k * ‖defectPart D N k‖)‖ < 1 := by
    rw [tsum_congr fun k => Real.norm_of_nonneg (hf4p k), hf4.tsum_eq]
    linarith
  obtain ⟨hT, -⟩ := hasSum_letterTerm (R := ℝ) (α := α) (by rw [norm_one])
    (hasSum_ite_le N fun i => |τ| ^ i * ‖propPart D i‖) (summable_norm_ite_le N _) hf2.hasSum
    (hf2.congr fun p => (Real.norm_of_nonneg (hf2p p)).symm)
    (hasSum_ite_le N fun i => |τ| ^ i * ‖invPart D i‖) (summable_norm_ite_le N _)
    hg1 (summable_norm_ite_le (N + nw) _) hf4
    (hf4.summable.congr fun k => (Real.norm_of_nonneg (hf4p k)).symm) hq'
  set ℓ : Letter α → ℝ := fun x => ‖letterOp Lg M D N nw x‖ * letterWeight ω ωR ωQ x with hℓ
  have hℓ0 : ∀ x, 0 ≤ ℓ x := fun x => mul_nonneg (norm_nonneg _) (letterWeight_nonneg hω hωR hωQ x)
  have hle : ∀ x, ℓ x * |τ| ^ letterDeg dg x ≤
      letterTerm (fun i => if i ≤ N then |τ| ^ i * ‖propPart D i‖ else 0)
      (fun p => if M p then 0 else ‖Lg p‖ * ω p * |τ| ^ dg p)
      (fun l => if l ≤ N then |τ| ^ l * ‖invPart D l‖ else 0) (fun k => ωQ * (|τ| ^ k * ‖defectPart D N k‖))
      (fun i => if i ≤ N + nw then ωR * (|τ| ^ i * ‖remPart D N i‖) else 0) x := by
    intro x
    have hT0 := letterTerm_nonneg (fun i => hite hf1p N i) hf2p (fun l => hite hf3p N l) hf4p
      (fun i => hite hg1p (N + nw) i) x
    rcases x with ⟨i, p, l, ks⟩ | ⟨i, l, ks⟩
    · by_cases hc : i ≤ N ∧ ¬ M p ∧ l ≤ N
      · simp only [hℓ, letterOp, letterWeight, letterDeg, letterTerm, prod_map_mul_pow]
        rw [if_pos hc, if_pos hc.1, if_neg hc.2.1, if_pos hc.2.2]
        have hn : ‖propPart D i * Lg p * invPart D l * (ks.map (defectPart D N)).prod‖ ≤
            ‖propPart D i‖ * ‖Lg p‖ * ‖invPart D l‖ * (ks.map fun k => ‖defectPart D N k‖).prod :=
          (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_list_prod_le h1 _ _)
            (norm_nonneg _) (by positivity))
        calc _ ≤ ‖propPart D i‖ * ‖Lg p‖ * ‖invPart D l‖ * (ks.map fun k => ‖defectPart D N k‖).prod *
              (ω p * ωQ ^ ks.length) * |τ| ^ (i + dg p + l + ks.sum) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn
              (mul_nonneg (hω p) (pow_nonneg hωQ _))) (pow_nonneg ht _)
          _ = _ := by rw [pow_add, pow_add, pow_add]; ring
      · refine le_trans (le_of_eq ?_) hT0
        simp only [hℓ, letterOp]
        rw [if_neg hc, norm_zero, zero_mul, zero_mul]
    · by_cases hc : i ≤ N + nw ∧ l ≤ N
      · simp only [hℓ, letterOp, letterWeight, letterDeg, letterTerm, prod_map_mul_pow]
        rw [if_pos hc, if_pos hc.1, if_pos hc.2]
        have hn : ‖remPart D N i * invPart D l * (ks.map (defectPart D N)).prod‖ ≤
            ‖remPart D N i‖ * ‖invPart D l‖ * (ks.map fun k => ‖defectPart D N k‖).prod :=
          (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) (norm_list_prod_le h1 _ _)
            (norm_nonneg _) (by positivity))
        calc _ ≤ ‖remPart D N i‖ * ‖invPart D l‖ * (ks.map fun k => ‖defectPart D N k‖).prod *
              (ωR * ωQ ^ ks.length) * |τ| ^ (i + l + ks.sum) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn
              (mul_nonneg hωR (pow_nonneg hωQ _))) (pow_nonneg ht _)
          _ = _ := by rw [pow_add, pow_add]; ring
      · refine le_trans (le_of_eq ?_) hT0
        simp only [hℓ, letterOp]
        rw [if_neg hc, norm_zero, zero_mul, zero_mul]
  have hs : Summable fun x => ℓ x * |τ| ^ letterDeg dg x :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hℓ0 x) (pow_nonneg ht _)) hle hT.summable
  have hsum := (hs.tsum_le_tsum hle hT.summable).trans_eq hT.tsum_eq
  obtain ⟨hw1, hw2⟩ := IntervalDyson.tsum_words_le hℓ0 hs
  refine ⟨hw1, hw2.trans (Real.exp_le_exp.mpr ?_)⟩
  have e1 : ∑' x, ℓ x * |τ| ^ (letterDeg dg x + 1) = |τ| * ∑' x, ℓ x * |τ| ^ letterDeg dg x := by
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by rw [pow_succ]; ring
  rw [e1]
  set X4 := ωQ * ∑ i ∈ range (2 * N + 1), |τ| ^ i * ‖defectPart D N i‖ with hX4
  have hx4 : 0 ≤ X4 := mul_nonneg hωQ (sum_nonneg fun i _ => by positivity)
  have hgeo : ∑' m : ℕ, X4 ^ m ≤ 2 := by
    rw [tsum_geometric_of_lt_one hx4 (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hx1 : 0 ≤ ∑ i ∈ range (N + 1), |τ| ^ i * ‖propPart D i‖ := sum_nonneg fun i _ => hf1p i
  have hx2 : 0 ≤ ∑' p, (if M p then 0 else ‖Lg p‖ * ω p * |τ| ^ dg p) := tsum_nonneg hf2p
  have hy1 : 0 ≤ ωR * ∑ i ∈ range (N + nw + 1), |τ| ^ i * ‖remPart D N i‖ :=
    mul_nonneg hωR (sum_nonneg fun i _ => by positivity)
  have hx3 : 0 ≤ ∑ l ∈ range (N + 1), |τ| ^ l * ‖invPart D l‖ := sum_nonneg fun i _ => hf3p i
  calc |τ| * ∑' x, ℓ x * |τ| ^ letterDeg dg x
      ≤ |τ| * (((∑ i ∈ range (N + 1), |τ| ^ i * ‖propPart D i‖) *
        (∑' p, if M p then 0 else ‖Lg p‖ * ω p * |τ| ^ dg p) +
        ωR * ∑ i ∈ range (N + nw + 1), |τ| ^ i * ‖remPart D N i‖) *
        ((∑ l ∈ range (N + 1), |τ| ^ l * ‖invPart D l‖) * ∑' m : ℕ, X4 ^ m)) :=
        mul_le_mul_of_nonneg_left hsum ht
    _ ≤ |τ| * (((∑ i ∈ range (N + 1), |τ| ^ i * ‖propPart D i‖) *
        (∑' p, if M p then 0 else ‖Lg p‖ * ω p * |τ| ^ dg p) +
        ωR * ∑ i ∈ range (N + nw + 1), |τ| ^ i * ‖remPart D N i‖) *
        ((∑ l ∈ range (N + 1), |τ| ^ l * ‖invPart D l‖) * 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeo hx3)
          (add_nonneg (mul_nonneg hx1 hx2) hy1)) ht
    _ = _ := by ring

end Bin

end StepWords

/-! ### The letters of a bin -/

/-- The cut-offs of the main part: at most `K₀` full steps, the order of the partial frame at most `N₀`,
insertions of order at most `m₀` and at most `nw` of them; the truncation of the main propagator at the total
degree `N`. -/
structure Cuts where
  K₀ : ℕ
  N₀ : ℕ
  m₀ : ℕ
  nw : ℕ
  N : ℕ

namespace Leg

/-- The legs, with the sign of the time and the number of the full steps. -/
abbrev Atom (ι : Type*) := Bool × Σ k : ℕ, LegData ι k

/-- **The letters of the generator of a bin.** `Sum.inl (i, p, l, ks)` is
`U_i · stepLeg p · Ũ_l · Q_ks₁ ⋯ Q_ksₘ` for a leg `p` outside the main part, and `Sum.inr (i, l, ks)` is
`R_i · Ũ_l · Q_ks₁ ⋯ Q_ksₘ`. -/
abbrev GLetter (ι : Type*) := StepWords.Letter (Atom ι)

/-- The degree of a letter: the total power of the time, `i + legIns p + l + ∑ ks` or `i + l + ∑ ks`. -/
abbrev glDeg {ι : Type*} : GLetter ι → ℕ := StepWords.letterDeg fun p => legIns p.2.2

/-- The weight of a letter: `ω` of its leg or `ωR` for a remainder, and `ωQ` for every defect. -/
abbrev glWeight {ι : Type*} (ω : Atom ι → ℝ) (ωR ωQ : ℝ) : GLetter ι → ℝ := StepWords.letterWeight ω ωR ωQ

end Leg

namespace TermLabels
open Leg

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ}

section Defs
variable (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q) (ν : ℝ → ℂ) (a : ℝ)
  (c : Cuts)

/-- The coefficients of the main generator of a step. -/
abbrev Dmain : ℕ → Op V q := G.mainCoeff h kS Z P ν a c.K₀ c.N₀ c.m₀ c.nw

open Classical in
/-- **The operator of a letter**: `U_i · stepLeg p · Ũ_l · Q_ks₁ ⋯ Q_ksₘ` if `i, l ≤ N` and `p` is not a main
leg, `R_i · Ũ_l · Q_ks₁ ⋯ Q_ksₘ` if `i ≤ N + nw` and `l ≤ N`, and `0` otherwise. -/
abbrev glOp : GLetter ι → Op V q :=
  StepWords.letterOp (G.stepLeg h kS Z P ν a) (· ∈ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw) (G.Dmain h kS Z P ν a c)
    c.N c.nw

end Defs

variable {G : TermLabels V ι Λ} {h h' : ι → Op V q} {b b' : ℝ} {kS : ℕ} {Z : Finset V} {P : Op V q}

/-! ### The family of a bin -/

section BinFamily
variable [DecidableEq ι]

/-- The family of a bin: the term `w₀ P` is added at the label `z₀`. -/
def binFamily (h : ι → Op V q) (z₀ : ι) (w₀ : ℝ) (P : Op V q) : ι → Op V q :=
  Function.update h z₀ (h z₀ + (w₀ : ℂ) • P)

omit [Fintype V] [DecidableEq V] in
theorem sum_binFamily (h : ι → Op V q) (z₀ : ι) (w₀ : ℝ) (P : Op V q) :
    ∑ i, binFamily h z₀ w₀ P i = ∑ i, h i + (w₀ : ℂ) • P := by
  rw [binFamily, Finset.sum_update_of_mem (mem_univ z₀), ← Finset.add_sum_erase univ h (mem_univ z₀),
    Finset.sdiff_singleton_eq_erase]
  abel

theorem Terms.binFamily (hh : G.Terms h b) {z₀ : ι} (hP : P.IsHermitian) (hPz : SupportedOn (G.supp z₀) P)
    (w₀ : ℝ) : G.Terms (binFamily h z₀ w₀ P) (b + |w₀| * ‖P‖) := by
  have hw : ((w₀ : ℂ) • P).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, hP.eq]
    simp
  have hn (i : ι) : ‖TermLabels.binFamily h z₀ w₀ P i‖ ≤ ‖h i‖ + if i = z₀ then |w₀| * ‖P‖ else 0 := by
    rw [TermLabels.binFamily]
    by_cases hi : i = z₀
    · subst hi
      rw [Function.update_self, if_pos rfl]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    · rw [Function.update_of_ne hi, if_neg hi, add_zero]
  refine ⟨fun i => ?_, fun i => ?_, fun x => ?_⟩
  · rw [TermLabels.binFamily]
    by_cases hi : i = z₀
    · subst hi; rw [Function.update_self]; exact (hh.hermitian i).add hw
    · rw [Function.update_of_ne hi]; exact hh.hermitian i
  · rw [TermLabels.binFamily]
    by_cases hi : i = z₀
    · subst hi; rw [Function.update_self]; exact (hh.support i).add (hPz.smul _)
    · rw [Function.update_of_ne hi]; exact hh.support i
  · refine (sum_le_sum fun i _ => hn i).trans ?_
    rw [sum_add_distrib]
    refine add_le_add (hh.strength x) ?_
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity

end BinFamily

theorem stepGen_shift (ν : ℝ → ℂ) (K P : Op V q) (w₀ w : ℝ) :
    stepGen ν K P (w₀ + w) = stepGen ν (K + (w₀ : ℂ) • P) P w := by
  rw [stepGen, stepGen, Complex.ofReal_add, add_smul, add_assoc]

/-! ### A bin -/

section Bin
variable {ν : ℝ → ℂ} {a : ℝ} (c : Cuts)

open Classical in
/-- The legs outside the main part give the rest of the generator of a step. -/
theorem Terms.hasSum_rest (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P)
    (hP : P.IsHermitian) (hν : RapidKernel ν) (ha : 0 < a) (s : ℝ) :
    HasSum (fun p : Atom ι => if p ∈ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw then 0 else
      s ^ legIns p.2.2 • G.stepLeg h kS Z P ν a p)
      (stepGen ν (∑ i, h i) P s - genSum (G.Dmain h kS Z P ν a c) c.nw s) := by
  have h1 : HasSum (fun p : Atom ι => s ^ legIns p.2.2 • G.stepLeg h kS Z P ν a p)
      (stepGen ν (∑ i, h i) P s) :=
    (hh.hasSum_stepGen_legs hb kS hPZ hP hν ha s).congr_fun fun p => by
      rw [← Complex.ofReal_pow, Complex.coe_smul]
      rfl
  have h2 : HasSum (fun p : Atom ι => if p ∈ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw then
      s ^ legIns p.2.2 • G.stepLeg h kS Z P ν a p else 0) (genSum (G.Dmain h kS Z P ν a c) c.nw s) := by
    have h3 : HasSum (fun p : Atom ι => if p ∈ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw then
        s ^ legIns p.2.2 • G.stepLeg h kS Z P ν a p else 0)
        (∑ p ∈ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw, if p ∈ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw then
          s ^ legIns p.2.2 • G.stepLeg h kS Z P ν a p else 0) :=
      hasSum_sum_of_ne_finset_zero fun p hp => if_neg hp
    have e1 : (∑ p ∈ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw, if p ∈ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw then
        s ^ legIns p.2.2 • G.stepLeg h kS Z P ν a p else 0) =
        ∑ p ∈ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw, s ^ legIns p.2.2 • G.stepLeg h kS Z P ν a p :=
      sum_congr rfl fun p hp => if_pos hp
    rw [e1, ← sum_fiberwise_of_maps_to (g := fun p : Atom ι => legIns p.2.2) (t := range (c.nw + 1))
      fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_mainLegs.mp hp).2.2.1)] at h3
    convert h3 using 1
    refine sum_congr rfl fun n _ => ?_
    show s ^ n • G.mainCoeff h kS Z P ν a c.K₀ c.N₀ c.m₀ c.nw n = _
    rw [mainCoeff]
    refine (Finset.smul_sum ..).trans (sum_congr rfl fun p hp => ?_)
    rw [(mem_filter.mp hp).2]
    rfl
  refine (h1.sub h2).congr_fun fun p => ?_
  split_ifs <;> simp

/-- **A bin as a sum over words of letters.** For a small step `τ` the propagator of a bin is the product of
the propagator of the letters and of the truncated main propagator `U(τ)`. -/
theorem Terms.hasSum_bin (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P) (hP : P.IsHermitian)
    (hν : RapidKernel ν) (ha : 0 < a) {τ : ℝ}
    (hτ : ∑ i ∈ range (2 * c.N + 1), |τ| ^ i * ‖defectPart (G.Dmain h kS Z P ν a c) c.N i‖ ≤ 1 / 2) :
    HasSum (fun w : List (GLetter ι) =>
      (IntervalDyson.coef glDeg τ w • (w.map (G.glOp h kS Z P ν a c)).prod) *
        truncProp (G.Dmain h kS Z P ν a c) c.N τ) (prop (fun r => stepGen ν (∑ i, h i) P r) τ) := by
  have hA : Continuous fun r => stepGen ν (∑ i, h i) P r := continuous_stepGen hν hh.isHermitian_sum hP
  exact StepWords.hasSum_bin_of norm_one_matrix_le (fun x y hxy => mul_eq_one_comm.mp hxy)
    (fun n hn => G.mainCoeff_eq_zero h kS Z P ν a hn) (hh.hasSum_rest c hb kS hPZ hP hν ha)
    (fun s => hh.summable_stepLeg hb kS hPZ hν ha |s|) (hasDerivAt_prop hA) (prop_zero _) hτ

/-- **The inverse of a bin.** -/
theorem Terms.hasSum_binInv (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P)
    (hP : P.IsHermitian) (hν : RapidKernel ν) (ha : 0 < a) {τ : ℝ}
    (hτ : ∑ i ∈ range (2 * c.N + 1), |τ| ^ i * ‖defectPart (G.Dmain h kS Z P ν a c) c.N i‖ ≤ 1 / 2) :
    HasSum (fun x : ℕ × List (GLetter ι) => truncInv (G.Dmain h kS Z P ν a c) c.N τ *
      defectSum (G.Dmain h kS Z P ν a c) c.N τ ^ x.1 *
        (((-1 : ℝ) ^ x.2.length * IntervalDyson.coef glDeg τ x.2) •
          (x.2.map (G.glOp h kS Z P ν a c)).reverse.prod))
      (propInv (fun r => stepGen ν (∑ i, h i) P r) τ) := by
  have hA : Continuous fun r => stepGen ν (∑ i, h i) P r := continuous_stepGen hν hh.isHermitian_sum hP
  exact StepWords.hasSum_binInv_of norm_one_matrix_le (fun x y hxy => mul_eq_one_comm.mp hxy)
    (fun n hn => G.mainCoeff_eq_zero h kS Z P ν a hn) (hh.hasSum_rest c hb kS hPZ hP hν ha)
    (fun s => hh.summable_stepLeg hb kS hPZ hν ha |s|) (hasDerivAt_propInv hA) (propInv_zero _) hτ

open Classical in
/-- **The weights of the words of a bin.** Every letter has the weight `glWeight ω ωR ωQ`. The norms of the
coefficients of the main propagator enter through `‖U‖_τ = ∑ |τ| ^ i ‖U_i‖` and the like. -/
theorem Terms.weight_bin (_hh : G.Terms h b) (_hb : 0 ≤ b) (kS : ℕ) (_hPZ : SupportedOn Z P)
    (_hν : RapidKernel ν) (_ha : 0 < a) {τ : ℝ} {ω : Atom ι → ℝ} (hω : ∀ p, 0 ≤ ω p) {ωR ωQ : ℝ}
    (hωR : 0 ≤ ωR) (hωQ : 0 ≤ ωQ)
    (hq : ωQ * ∑ i ∈ range (2 * c.N + 1), |τ| ^ i * ‖defectPart (G.Dmain h kS Z P ν a c) c.N i‖ ≤ 1 / 2)
    (hE : Summable fun p => ‖G.stepLeg h kS Z P ν a p‖ * ω p * |τ| ^ legIns p.2.2) :
    Summable (fun w : List (GLetter ι) => |IntervalDyson.coef glDeg τ w| *
      (w.map fun x => ‖G.glOp h kS Z P ν a c x‖ * glWeight ω ωR ωQ x).prod) ∧
    ∑' w : List (GLetter ι), |IntervalDyson.coef glDeg τ w| *
      (w.map fun x => ‖G.glOp h kS Z P ν a c x‖ * glWeight ω ωR ωQ x).prod ≤
      Real.exp (2 * |τ| * (((∑ i ∈ range (c.N + 1), |τ| ^ i * ‖propPart (G.Dmain h kS Z P ν a c) i‖) *
        (∑' p, if p ∈ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw then 0 else
          ‖G.stepLeg h kS Z P ν a p‖ * ω p * |τ| ^ legIns p.2.2) +
        ωR * ∑ i ∈ range (c.N + c.nw + 1), |τ| ^ i * ‖remPart (G.Dmain h kS Z P ν a c) c.N i‖) *
        ∑ l ∈ range (c.N + 1), |τ| ^ l * ‖invPart (G.Dmain h kS Z P ν a c) l‖)) :=
  StepWords.weight_of norm_one_matrix_le hω hωR hωQ hq hE

end Bin

/-! ### Locality -/

section Locality
variable {ν : ℝ → ℂ} {a : ℝ}

omit [Fintype V] in
/-- Insertions do not change the support bound. -/
theorem ivBound_of_isRight (B : Finset V) (c : List (Ev ι)) (hc : ∀ e ∈ c, e.isRight) :
    G.ivBound kS (some B) c = some B := by
  have : ∀ l : List (Ev ι), (∀ e ∈ l, e.isRight) → l.foldl (G.evBound kS) (some B) = some B := by
    intro l hl
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.foldl_cons]
      rcases e with e | m
      · exact absurd (hl _ List.mem_cons_self) (by simp)
      · exact ih fun e he => hl e (List.mem_cons_of_mem _ he)
  exact this _ fun e he => hc e (List.mem_reverse.mp he)

omit [Fintype V] in
/-- A leg with insertions only lives on the cone of `k + 1` steps. -/
theorem legBound_of_isRight {k : ℕ} (ω : LegData ι k) (h1 : ∀ e ∈ ω.2.1, e.isRight)
    (h2 : ∀ j, ∀ e ∈ ω.2.2 j, e.isRight) :
    G.legBound kS Z ω = some ((G.reach (suzuki Λ kS))^[k + 1] Z) := by
  have key : ∀ (L : List (List (Ev ι))) (B : Finset V), (∀ c ∈ L, ∀ e ∈ c, e.isRight) →
      L.foldl (fun B c => G.ivBound kS (B.map (G.reach (suzuki Λ kS))) c) (some B) =
        some ((G.reach (suzuki Λ kS))^[L.length] B) := by
    intro L
    induction L with
    | nil => intro B _; rfl
    | cons c L ih =>
      intro B hL
      rw [List.foldl_cons, Option.map_some, ivBound_of_isRight _ _ (hL c List.mem_cons_self),
        ih _ fun c' hc' => hL c' (List.mem_cons_of_mem _ hc'), List.length_cons, Function.iterate_succ_apply]
  have h3 : ∀ c ∈ List.ofFn ω.2.2, ∀ e ∈ c, e.isRight := fun c hc e he => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact h2 j e he
  rw [legBound, ivBound_of_isRight _ _ h1, key _ _ h3, List.length_ofFn, Function.iterate_succ_apply]

omit [Fintype V] in
theorem iterate_reach_subset (G : TermLabels V ι Λ) (l : Stages Λ) (Z : Finset V) {m n : ℕ} (hmn : m ≤ n) :
    (G.reach l)^[m] Z ⊆ (G.reach l)^[n] Z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact Subset.rfl
  | succ d ih =>
    rw [← add_assoc, Function.iterate_succ_apply']
    exact (ih (Nat.le_add_right _ _)).trans (G.subset_reach l _)

omit [Fintype ι] in
theorem isRight_of_isMainEv {m₀ : ℕ} {e : Ev ι} (he : IsMainEv m₀ e) : e.isRight := by
  rcases e with e | m
  · exact he.elim
  · rfl

/-- **Locality of the main part.** -/
theorem Terms.Dmain_congr (hh : G.Terms h b) (hh' : G.Terms h' b') (hPZ : SupportedOn Z P) (c : Cuts)
    (H : ∀ j, G.supp j ⊆ (G.reach (suzuki Λ kS))^[c.K₀ + 1] Z → h j = h' j) :
    G.Dmain h kS Z P ν a c = G.Dmain h' kS Z P ν a c := by
  funext n
  show G.mainCoeff h kS Z P ν a c.K₀ c.N₀ c.m₀ c.nw n = G.mainCoeff h' kS Z P ν a c.K₀ c.N₀ c.m₀ c.nw n
  rw [mainCoeff, mainCoeff]
  refine sum_congr rfl fun p hp => ?_
  have hm := mem_mainLegs.mp (mem_filter.mp hp).1
  have hB := legBound_of_isRight (G := G) (kS := kS) (Z := Z) p.2.2
    (fun e he => isRight_of_isMainEv (hm.2.2.2.1 e he)) fun j e he => isRight_of_isMainEv (hm.2.2.2.2 j e he)
  simp only [stepLeg]
  rw [hh.legOp_congr hh' hPZ hB fun j hj => H j (hj.trans (iterate_reach_subset G _ Z (by
    have := hm.1
    omega)))]

/-- **Locality of a letter with a leg.** -/
theorem Terms.glOp_congr_inl (hh : G.Terms h b) (hh' : G.Terms h' b') (hPZ : SupportedOn Z P) (c : Cuts)
    (H : ∀ j, G.supp j ⊆ (G.reach (suzuki Λ kS))^[c.K₀ + 1] Z → h j = h' j) {i l : ℕ} {p : Atom ι}
    {ks : List ℕ} {B : Finset V} (hp : G.legBound kS Z p.2.2 = some B) (HB : ∀ j, G.supp j ⊆ B → h j = h' j) :
    G.glOp h kS Z P ν a c (Sum.inl (i, p, l, ks)) = G.glOp h' kS Z P ν a c (Sum.inl (i, p, l, ks)) := by
  have hD := hh.Dmain_congr hh' hPZ c H (ν := ν) (a := a)
  have hL : G.stepLeg h kS Z P ν a p = G.stepLeg h' kS Z P ν a p := by
    simp only [stepLeg]
    rw [hh.legOp_congr hh' hPZ hp HB]
  simp only [glOp, StepWords.letterOp, hD, hL]

/-- A letter whose leg has an event that is not linked vanishes. -/
theorem Terms.glOp_inl_eq_zero (hh : G.Terms h b) (hPZ : SupportedOn Z P) (c : Cuts) {i l : ℕ} {p : Atom ι}
    {ks : List ℕ} (hp : G.legBound kS Z p.2.2 = none) :
    G.glOp h kS Z P ν a c (Sum.inl (i, p, l, ks)) = 0 := by
  have hL : G.stepLeg h kS Z P ν a p = 0 := by
    simp only [stepLeg]
    rw [hh.legOp_eq_zero hPZ hp, smul_zero]
  simp only [glOp, StepWords.letterOp, hL, mul_zero, zero_mul, ite_self]

/-- **Locality of a letter with a remainder.** -/
theorem Terms.glOp_inr_congr (hh : G.Terms h b) (hh' : G.Terms h' b') (hPZ : SupportedOn Z P) (c : Cuts)
    (H : ∀ j, G.supp j ⊆ (G.reach (suzuki Λ kS))^[c.K₀ + 1] Z → h j = h' j) (x : ℕ × ℕ × List ℕ) :
    G.glOp h kS Z P ν a c (Sum.inr x) = G.glOp h' kS Z P ν a c (Sum.inr x) := by
  have hD := hh.Dmain_congr hh' hPZ c H (ν := ν) (a := a)
  simp only [glOp, StepWords.letterOp, hD]

end Locality

end TermLabels

end GibbsDepth
