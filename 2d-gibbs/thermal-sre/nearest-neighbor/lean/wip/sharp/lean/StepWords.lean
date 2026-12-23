import GibbsDepth.MainLegs
import GibbsDepth.DysonRadius

/-!
# The Dyson expansion of a restoration step over legs

A restoration step is the propagator `V = prop A 1` of the generator `A(w) = stepGen ν K P w`, an entire function
of the coupling `w` whose coefficients are the legs of `LegWeights.lean`.

* **Bins.** `prop_one_eq_bins`, `propInv_one_eq_bins`: the time `[0, 1]` is cut into `B` bins. In the bin `β` the
  term `(β / B) P` is part of the family of terms (`binFamily`, `stepGen_shift`), and the coupling is small.
* **The interaction picture.** The main legs (`Leg.mainLegs`) give a polynomial generator `D(s)`. Its propagator
  `U(s)` and the inverse `Ũ(s)` are truncated at the total degree `N` (`MainPropagator.lean`). The rest of a bin is
  the propagator of the generator `G(s) = (U(s) E(s) + R(s)) Ũ(s) ∑_m Q(s) ^ m`, where `E(s)` is the sum of the
  other legs, `R` the remainder of `U` and `Q = 1 - U Ũ` the defect. Its letters are `GLetter ι`.
* `Terms.hasSum_bin`, `Terms.hasSum_binInv`: **a bin** and its inverse as absolutely convergent sums over the words
  of letters, for a small step `τ`.
* `Terms.weight_bin`: the weights of the words, with a weight for every letter.
* `Terms.Dmain_congr`, `Terms.glOp_congr_inl`, `Terms.glOp_inr_congr`: locality.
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
    HasSum (fun l : List β => (l.map f).prod) (∑' m, x ^ m) ∧ Summable fun l : List β => ‖(l.map f).prod‖ := by
  have hk (k : ℕ) : HasSum (fun a : Fin k → β => ((List.ofFn a).map f).prod) (x ^ k) ∧
      Summable fun a : Fin k → β => ‖((List.ofFn a).map f).prod‖ := by
    induction k with
    | zero =>
      have h2 : HasSum (fun a : Fin 0 → β => ((List.ofFn a).map f).prod) (x ^ 0) := by
        have := hasSum_fintype (fun a : Fin 0 → β => ((List.ofFn a).map f).prod)
        simpa using this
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
  obtain ⟨h4, -⟩ := IntervalDyson.summable_list (f := fun l : List β => ‖(l.map f).prod‖) (fun l => norm_nonneg _) hB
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

/-! ### The letters of a bin -/

/-- The cut-offs of the main part: at most `K₀` full steps, the order of the partial frame at most `N₀`, insertions
of order at most `m₀` and at most `nw` of them; the truncation of the main propagator at the total degree `N`. -/
structure Cuts where
  K₀ : ℕ
  N₀ : ℕ
  m₀ : ℕ
  nw : ℕ
  N : ℕ

namespace Leg

/-- The legs, with the sign of the time and the number of the full steps. -/
abbrev Atom (ι : Type*) := Bool × Σ k : ℕ, LegData ι k

/-- **The letters of the generator of a bin.** `Sum.inl (i, p, l, ks)` is `U_i · stepLeg p · Ũ_l · Q_ks₁ ⋯ Q_ksₘ` for a
leg `p` outside the main part, and `Sum.inr (i, l, ks)` is `R_i · Ũ_l · Q_ks₁ ⋯ Q_ksₘ`. -/
abbrev GLetter (ι : Type*) := (ℕ × Atom ι × ℕ × List ℕ) ⊕ (ℕ × ℕ × List ℕ)

/-- The degree of a letter: the total power of the time. -/
def glDeg {ι : Type*} : GLetter ι → ℕ
  | Sum.inl x => x.1 + legIns x.2.1.2.2 + x.2.2.1 + x.2.2.2.sum
  | Sum.inr x => x.1 + x.2.1 + x.2.2.sum

/-- The weight of a letter: `ω` of its leg or `ωR` for a remainder, and `ωQ` for every defect. -/
def glWeight {ι : Type*} (ω : Atom ι → ℝ) (ωR ωQ : ℝ) : GLetter ι → ℝ
  | Sum.inl x => ω x.2.1 * ωQ ^ x.2.2.2.length
  | Sum.inr x => ωR * ωQ ^ x.2.2.length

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
/-- **The operator of a letter.** It vanishes if a range condition fails. -/
def glOp : GLetter ι → Op V q
  | Sum.inl x => if x.1 ≤ c.N ∧ x.2.1 ∉ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw ∧ x.2.2.1 ≤ c.N then
      propPart (G.Dmain h kS Z P ν a c) x.1 * G.stepLeg h kS Z P ν a x.2.1 *
        invPart (G.Dmain h kS Z P ν a c) x.2.2.1 * (x.2.2.2.map (defectPart (G.Dmain h kS Z P ν a c) c.N)).prod
      else 0
  | Sum.inr x => if x.2.1 ≤ c.N then
      remPart (G.Dmain h kS Z P ν a c) c.N x.1 * invPart (G.Dmain h kS Z P ν a c) x.2.1 *
        (x.2.2.map (defectPart (G.Dmain h kS Z P ν a c) c.N)).prod
      else 0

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

/-- **A bin as a sum over words of letters.** For a small step `τ` the propagator of a bin is the product of the
propagator of the letters and of the truncated main propagator `U(τ)`. -/
theorem Terms.hasSum_bin (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P) (hP : P.IsHermitian)
    (hν : RapidKernel ν) (ha : 0 < a) {τ : ℝ}
    (hτ : ∑ i ∈ range (2 * c.N + 1), |τ| ^ i * ‖defectPart (G.Dmain h kS Z P ν a c) c.N i‖ ≤ 1 / 2) :
    HasSum (fun w : List (GLetter ι) => (IntervalDyson.coef glDeg τ w • (w.map (G.glOp h kS Z P ν a c)).prod) *
      truncProp (G.Dmain h kS Z P ν a c) c.N τ) (prop (fun r => stepGen ν (∑ i, h i) P r) τ) := by
  sorry

/-- **The inverse of a bin.** -/
theorem Terms.hasSum_binInv (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P)
    (hP : P.IsHermitian) (hν : RapidKernel ν) (ha : 0 < a) {τ : ℝ}
    (hτ : ∑ i ∈ range (2 * c.N + 1), |τ| ^ i * ‖defectPart (G.Dmain h kS Z P ν a c) c.N i‖ ≤ 1 / 2) :
    HasSum (fun x : ℕ × List (GLetter ι) => truncInv (G.Dmain h kS Z P ν a c) c.N τ *
      defectSum (G.Dmain h kS Z P ν a c) c.N τ ^ x.1 * (((-1 : ℝ) ^ x.2.length * IntervalDyson.coef glDeg τ x.2) •
        (x.2.map (G.glOp h kS Z P ν a c)).reverse.prod))
      (propInv (fun r => stepGen ν (∑ i, h i) P r) τ) := by
  sorry

open Classical in
/-- **The weights of the words of a bin.** Every letter has the weight `glWeight ω ωR ωQ`. The norms of the
coefficients of the main propagator enter through `‖U‖_τ = ∑ |τ| ^ i ‖U_i‖` and the like. -/
theorem Terms.weight_bin (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P) (hν : RapidKernel ν)
    (ha : 0 < a) {τ : ℝ} {ω : Atom ι → ℝ} (hω : ∀ p, 0 ≤ ω p) {ωR ωQ : ℝ} (hωR : 0 ≤ ωR) (hωQ : 0 ≤ ωQ)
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
        ∑ l ∈ range (c.N + 1), |τ| ^ l * ‖invPart (G.Dmain h kS Z P ν a c) l‖)) := by
  sorry

end Bin

/-! ### Locality -/

section Locality
variable {ν : ℝ → ℂ} {a : ℝ}

/-- A leg with insertions only lives on the cone of `k + 1` steps. -/
theorem legBound_of_isRight {k : ℕ} (ω : LegData ι k) (h1 : ∀ e ∈ ω.2.1, e.isRight)
    (h2 : ∀ j, ∀ e ∈ ω.2.2 j, e.isRight) :
    G.legBound kS Z ω = some ((G.reach (suzuki Λ kS))^[k + 1] Z) := by
  sorry

/-- **Locality of the main part.** -/
theorem Terms.Dmain_congr (hh : G.Terms h b) (hh' : G.Terms h' b') (hPZ : SupportedOn Z P) (c : Cuts)
    (H : ∀ j, G.supp j ⊆ (G.reach (suzuki Λ kS))^[c.K₀ + 1] Z → h j = h' j) :
    G.Dmain h kS Z P ν a c = G.Dmain h' kS Z P ν a c := by
  sorry

/-- **Locality of a letter with a leg.** -/
theorem Terms.glOp_congr_inl (hh : G.Terms h b) (hh' : G.Terms h' b') (hPZ : SupportedOn Z P) (c : Cuts)
    (H : ∀ j, G.supp j ⊆ (G.reach (suzuki Λ kS))^[c.K₀ + 1] Z → h j = h' j) {i l : ℕ} {p : Atom ι}
    {ks : List ℕ} {B : Finset V} (hp : G.legBound kS Z p.2.2 = some B) (HB : ∀ j, G.supp j ⊆ B → h j = h' j) :
    G.glOp h kS Z P ν a c (Sum.inl (i, p, l, ks)) = G.glOp h' kS Z P ν a c (Sum.inl (i, p, l, ks)) := by
  sorry

/-- A letter whose leg has an event that is not linked vanishes. -/
theorem Terms.glOp_inl_eq_zero (hh : G.Terms h b) (hPZ : SupportedOn Z P) (c : Cuts) {i l : ℕ} {p : Atom ι}
    {ks : List ℕ} (hp : G.legBound kS Z p.2.2 = none) : G.glOp h kS Z P ν a c (Sum.inl (i, p, l, ks)) = 0 := by
  sorry

/-- **Locality of a letter with a remainder.** -/
theorem Terms.glOp_inr_congr (hh : G.Terms h b) (hh' : G.Terms h' b') (hPZ : SupportedOn Z P) (c : Cuts)
    (H : ∀ j, G.supp j ⊆ (G.reach (suzuki Λ kS))^[c.K₀ + 1] Z → h j = h' j) (x : ℕ × ℕ × List ℕ) :
    G.glOp h kS Z P ν a c (Sum.inr x) = G.glOp h' kS Z P ν a c (Sum.inr x) := by
  sorry

end Locality

end TermLabels

end GibbsDepth
