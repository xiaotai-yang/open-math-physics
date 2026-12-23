import GibbsDepth.DriftDyson
import GibbsDepth.KernelMoments

/-!
# Legs: the real-time evolution of a slope as a sum over words of local events (P1c)

The restoration steps of Section 7 integrate `e^{itK'} P e^{-itK'}`, `K' = K + w P`, against the tail of a kernel. The
product formula `S(s)` of `ResidualGenerator.lean` (step `a`) and its rest `W(s)` give, for `t = σ (k a + v)`,
`0 ≤ v < a`, with `u = -σ a` and `u' = -σ v` (`Terms.evo_neg_eq_add`):

  `evo K' t P = Step^k (W(u')† [S(u')† P S(u')] W(u'))`,   `Step Y = W(u)† [S(u)† Y S(u)] W(u)`.

The conjugation `S(u')† P S(u')` of the partial step is expanded in its Taylor series (`frameCoeff`), every rest `W` in
words of events (`DriftDyson.lean`): residual events `R_i^[m]` and insertions `w (S† P S)^[m]`.

* `LegData ι k`: a leg with `k` full steps: the Taylor order of the partial frame, the events of the partial interval and of
  every full interval (each list in time order). `legOp` is its operator (nested commutators), `legCoef` its coefficient.
* `Terms.hasSum_evo_legs`: **the exact expansion** of the evolution over all legs with `k` full steps.
* `legBound`: the support bound along the leg. A residual event is LINKED if the cone of its support meets the current
  bound. `Terms.legOp_eq_zero`: legs with an event that is not linked vanish (the two sides of its commutator cancel).
  `Terms.supportedOn_legOp`: the other legs live on the bound.
* `Terms.legOp_congr`: **locality**. Two families of terms that agree on all labels inside the bound give the same operator.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-- Events of a drift interval: `Sum.inl (i, m)` is the coefficient `R_i^[m]` of the residual generator, `Sum.inr m` the
coefficient of order `m` of `S(s)† (w P) S(s)`. -/
abbrev Ev (ι : Type*) := (ι × ℕ) ⊕ ℕ

/-- **A leg with `k` full steps**: the Taylor order of the partial frame on the slope, the events of the partial interval,
and the events of the full intervals in the order of their application. Every list of events is in time order. -/
abbrev LegData (ι : Type*) (k : ℕ) := ℕ × List (Ev ι) × (Fin k → List (Ev ι))

namespace Leg

/-- The coefficient of the words of one interval of length `t`. -/
def ivCoef {ι : Type*} (t : ℝ) (c : List (Ev ι)) : ℂ :=
  (-Complex.I) ^ c.length * (IntervalDyson.coef TermLabels.eventDeg t c : ℂ)

/-- **The coefficient of a leg**, for the partial step `u'` and the full step `u`. -/
def legCoef {ι : Type*} {k : ℕ} (u' u : ℝ) (ω : LegData ι k) : ℂ :=
  (u' : ℂ) ^ ω.1 * ivCoef u' ω.2.1 * ∏ j, ivCoef u (ω.2.2 j)

/-- The power of the partial time `v` in the coefficient of a leg. -/
def legDeg {ι : Type*} {k : ℕ} (ω : LegData ι k) : ℕ := ω.1 + ω.2.1.length + (ω.2.1.map TermLabels.eventDeg).sum

/-- The coefficient of a leg without the power of `v`: `legCoef (-σ v) (-σ a) ω = (σ v)^N / N! • legCoef' σ a ω`. -/
def legCoef' {ι : Type*} {k : ℕ} (σ : Bool) (a : ℝ) (ω : LegData ι k) : ℂ :=
  ((legDeg ω).factorial : ℂ) * (-1) ^ legDeg ω * (-Complex.I) ^ ω.2.1.length *
    (simplexWeight (ω.2.1.map TermLabels.eventDeg) : ℂ) * ∏ j, ivCoef (-(timeSign σ * a)) (ω.2.2 j)

/-- The number of residual events of a leg. -/
def legRes {ι : Type*} {k : ℕ} (ω : LegData ι k) : ℕ :=
  (ω.2.1.filter Sum.isLeft).length + ∑ j, ((ω.2.2 j).filter Sum.isLeft).length

/-- The number of insertions of `w P` of a leg: the power of `w`. -/
def legIns {ι : Type*} {k : ℕ} (ω : LegData ι k) : ℕ :=
  (ω.2.1.filter Sum.isRight).length + ∑ j, ((ω.2.2 j).filter Sum.isRight).length

theorem legCoef_snoc {ι : Type*} (u' u : ℝ) {k : ℕ} (ω : LegData ι k) (c : List (Ev ι)) :
    legCoef u' u ((ω.1, ω.2.1, Fin.snoc ω.2.2 c) : LegData ι (k + 1)) = legCoef u' u ω * ivCoef u c := by
  simp only [legCoef, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

theorem legCoef_zero {ι : Type*} (u' u : ℝ) (ω : LegData ι 0) :
    legCoef u' u ω = (u' : ℂ) ^ ω.1 * ivCoef u' ω.2.1 := by
  simp [legCoef]

theorem norm_ivCoef {ι : Type*} (t : ℝ) (c : List (Ev ι)) :
    ‖ivCoef t c‖ = |IntervalDyson.coef TermLabels.eventDeg t c| := by
  rw [ivCoef, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Adding a full interval at the end. -/
def snocEquiv (ι : Type*) (k : ℕ) : LegData ι k × List (Ev ι) ≃ LegData ι (k + 1) where
  toFun p := (p.1.1, p.1.2.1, Fin.snoc p.1.2.2 p.2)
  invFun ω := ((ω.1, ω.2.1, Fin.init ω.2.2), ω.2.2 (Fin.last k))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv ω := by simp [Fin.snoc_init_self]

/-- The legs without full intervals. -/
def zeroEquiv (ι : Type*) : List (Ev ι) × ℕ ≃ LegData ι 0 where
  toFun p := (p.2, p.1, Fin.elim0)
  invFun ω := (ω.2.1, ω.1)
  left_inv p := rfl
  right_inv ω := by
    obtain ⟨a, c, f⟩ := ω
    simp only [Prod.mk.injEq, true_and]
    funext j; exact j.elim0

/-- A sum over pairs from the sums over the fibers, for absolutely summable families. -/
theorem hasSum_of_fiberwise {α β E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : α × β → E} {g : α → E}
    {s : E} (hf : Summable fun p => ‖f p‖) (hg : ∀ a, HasSum (fun b => f (a, b)) (g a)) (hs : HasSum g s) :
    HasSum f s := by
  have h1 := hf.of_norm.hasSum
  have h2 := h1.prod_fiberwise hg
  rwa [h2.unique hs] at h1

end Leg

namespace TermLabels

open Leg

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} (G : TermLabels V ι Λ)

section Defs
variable (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q) (w : ℝ)

/-- The conjugation by one step `u` of the product formula. -/
def fconj (u : ℝ) (X : Op V q) : Op V q := (G.frame h (suzuki Λ kS) u)ᴴ * X * G.frame h (suzuki Λ kS) u

/-- The words of one interval applied to an operator: nested commutators of the events, the earliest one outermost. -/
def driftWord (c : List (Ev ι)) (X : Op V q) : Op V q := nestedComm (c.map (G.eventOp h kS Z P w)).reverse X

/-- **The operator of a leg**: the Taylor coefficient of the partial frame on `P`, the events of the partial interval,
and then for every full interval the conjugation by the frame and its events. -/
def legOp {k : ℕ} (u : ℝ) (ω : LegData ι k) : Op V q :=
  (List.ofFn ω.2.2).foldl (fun X c => G.driftWord h kS Z P w c (G.fconj h kS u X))
    (G.driftWord h kS Z P w ω.2.1 (G.frameCoeff h (suzuki Λ kS) Z P ω.1))

end Defs

section Bound
variable (kS : ℕ) (Z : Finset V)

/-- The support bound after one event, in the order of application. `none` means that an event was not linked. -/
def evBound : Option (Finset V) → Ev ι → Option (Finset V)
  | none, _ => none
  | some B, Sum.inl e => if Disjoint (G.reach (suzuki Λ kS) (G.supp e.1)) B then none
      else some (B ∪ G.reach (suzuki Λ kS) (G.supp e.1))
  | some B, Sum.inr _ => some B

/-- The support bound after the events of one interval (applied from the latest one). -/
def ivBound (B : Option (Finset V)) (c : List (Ev ι)) : Option (Finset V) := c.reverse.foldl (G.evBound kS) B

/-- **The support bound of a leg**: `none` if some residual event is not linked. It does not depend on the terms. -/
def legBound {k : ℕ} (ω : LegData ι k) : Option (Finset V) :=
  (List.ofFn ω.2.2).foldl (fun B c => G.ivBound kS (B.map (G.reach (suzuki Λ kS))) c)
    (G.ivBound kS (some (G.reach (suzuki Λ kS) Z)) ω.2.1)

end Bound

section Algebra
variable (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q) (w : ℝ)

theorem driftWord_add (c : List (Ev ι)) (X Y : Op V q) :
    G.driftWord h kS Z P w c (X + Y) = G.driftWord h kS Z P w c X + G.driftWord h kS Z P w c Y :=
  nestedComm_add _ _ _

theorem driftWord_smul (c : List (Ev ι)) (z : ℂ) (X : Op V q) :
    G.driftWord h kS Z P w c (z • X) = z • G.driftWord h kS Z P w c X := nestedComm_smul _ _ _

@[simp] theorem driftWord_zero (c : List (Ev ι)) : G.driftWord h kS Z P w c 0 = 0 := nestedComm_zero _

/-- The words of an interval as a linear map. -/
def driftLin (c : List (Ev ι)) : Op V q →ₗ[ℂ] Op V q where
  toFun := G.driftWord h kS Z P w c
  map_add' := G.driftWord_add h kS Z P w c
  map_smul' z X := G.driftWord_smul h kS Z P w c z X

theorem continuous_driftWord (c : List (Ev ι)) : Continuous (G.driftWord h kS Z P w c) :=
  (G.driftLin h kS Z P w c).continuous_of_finiteDimensional

theorem norm_driftWord_le (c : List (Ev ι)) (X : Op V q) :
    ‖G.driftWord h kS Z P w c X‖ ≤ (c.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod * ‖X‖ := by
  refine (DriftDyson.norm_nestedComm_le _ X).trans (le_of_eq ?_)
  rw [List.map_reverse, List.prod_reverse, List.map_map]
  rfl

@[simp] theorem fconj_zero (u : ℝ) : G.fconj h kS u (0 : Op V q) = 0 := by simp [fconj]

theorem fconj_add (u : ℝ) (X Y : Op V q) : G.fconj h kS u (X + Y) = G.fconj h kS u X + G.fconj h kS u Y := by
  simp only [fconj, Matrix.mul_add, Matrix.add_mul]

theorem fconj_smul (u : ℝ) (z : ℂ) (X : Op V q) : G.fconj h kS u (z • X) = z • G.fconj h kS u X := by
  simp only [fconj, Matrix.mul_smul, Matrix.smul_mul]

theorem legOp_snoc (u : ℝ) {k : ℕ} (ω : LegData ι k) (c : List (Ev ι)) :
    G.legOp h kS Z P w u ((ω.1, ω.2.1, Fin.snoc ω.2.2 c) : LegData ι (k + 1)) =
      G.driftWord h kS Z P w c (G.fconj h kS u (G.legOp h kS Z P w u ω)) := by
  simp only [legOp, IntervalDyson.ofFn_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem legOp_zero (u : ℝ) (ω : LegData ι 0) :
    G.legOp h kS Z P w u ω = G.driftWord h kS Z P w ω.2.1 (G.frameCoeff h (suzuki Λ kS) Z P ω.1) := by
  simp [legOp]

end Algebra

variable {G} {h h' : ι → Op V q} {b b' : ℝ} {kS : ℕ} {Z : Finset V} {P : Op V q} {w : ℝ}

/-- The Taylor series of the partial frame converges absolutely. -/
theorem Terms.summable_frameCoeff_norm (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (Z : Finset V) (P : Op V q)
    (t : ℝ) : Summable fun m => |t| ^ m * ‖G.frameCoeff h (suzuki Λ kS) Z P m‖ := by
  set x := 2 * (suzuki Λ kS).total * #(G.reach (suzuki Λ kS) Z) * b
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    ((Real.summable_pow_div_factorial (|t| * x)).mul_left ‖P‖)
  have h1 := hh.norm_frameCoeff_le hb (le_refl #(G.reach (suzuki Λ kS) Z)) P m
  calc |t| ^ m * ‖G.frameCoeff h (suzuki Λ kS) Z P m‖ ≤ |t| ^ m * (‖P‖ * (x ^ m / m.factorial)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The majorants of the words of one interval are summable. -/
theorem Terms.summable_iv (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P) (w t : ℝ) :
    Summable fun c : List (Ev ι) => ‖ivCoef t c‖ * (c.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod := by
  have hℓ : ∀ e, 0 ≤ 2 * ‖G.eventOp h kS Z P w e‖ := fun e => by positivity
  have hs : ∀ ρ : ℝ, Summable fun e => 2 * ‖G.eventOp h kS Z P w e‖ * ρ ^ eventDeg e := fun ρ =>
    ((hh.summable_eventOp hb kS hPZ w ρ).mul_left 2).congr fun e => by ring
  have hp : ∀ c : List (Ev ι), 0 ≤ (c.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod := fun c =>
    List.prod_nonneg fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      exact hℓ e
  obtain ⟨h1, -⟩ := IntervalDyson.norm_all_words (F := ℝ) hℓ hs
    (v := fun c => (c.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod) (C := 1)
    (fun c => by rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (hp c)]) t
  refine h1.congr fun c => ?_
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_ivCoef, abs_of_nonneg (hp c)]

/-- The expansion together with the absolute convergence, by induction on the number of full steps. -/
theorem Terms.hasSum_evo_legs_aux (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P)
    (hP : P.IsHermitian) (w u u' : ℝ) (k : ℕ) :
    HasSum (fun ω : LegData ι k => legCoef u' u ω • G.legOp h kS Z P w u ω)
      (evo (∑ i, h i + (w : ℂ) • P) (-(k * u + u')) P) ∧
    Summable fun ω : LegData ι k => ‖legCoef u' u ω‖ * ‖G.legOp h kS Z P w u ω‖ := by
  have hℓ : ∀ c : List (Ev ι), 0 ≤ (c.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod := fun c =>
    List.prod_nonneg fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      positivity
  induction k with
  | zero =>
    let f : List (Ev ι) × ℕ → Op V q := fun p =>
      ((u' : ℂ) ^ p.2 * ivCoef u' p.1) • G.driftWord h kS Z P w p.1 (G.frameCoeff h (suzuki Λ kS) Z P p.2)
    have hmaj : ∀ p : List (Ev ι) × ℕ, ‖f p‖ ≤ (‖ivCoef u' p.1‖ *
        (p.1.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod) *
        (|u'| ^ p.2 * ‖G.frameCoeff h (suzuki Λ kS) Z P p.2‖) := fun p => by
      have h1 := G.norm_driftWord_le h kS Z P w p.1 (G.frameCoeff h (suzuki Λ kS) Z P p.2)
      simp only [f]
      rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc |u'| ^ p.2 * ‖ivCoef u' p.1‖ *
            ‖G.driftWord h kS Z P w p.1 (G.frameCoeff h (suzuki Λ kS) Z P p.2)‖
          ≤ |u'| ^ p.2 * ‖ivCoef u' p.1‖ * ((p.1.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod *
            ‖G.frameCoeff h (suzuki Λ kS) Z P p.2‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hsum := (hh.summable_iv hb kS hPZ w u').mul_of_nonneg (hh.summable_frameCoeff_norm hb kS Z P u')
      (fun c => mul_nonneg (norm_nonneg _) (hℓ c)) (fun m => by positivity)
    have hf : Summable fun p => ‖f p‖ := Summable.of_nonneg_of_le (fun p => norm_nonneg _) hmaj hsum
    have hfib : ∀ c : List (Ev ι), HasSum (fun m => f (c, m))
        (ivCoef u' c • G.driftWord h kS Z P w c (G.fconj h kS u' P)) := fun c => by
      have h1 := ((hh.hasSum_frameCoeff (suzuki Λ kS) hPZ u').map (G.driftLin h kS Z P w c)
        (G.continuous_driftWord h kS Z P w c)).const_smul (ivCoef u' c)
      refine h1.congr_fun fun m => ?_
      simp only [f, Function.comp_apply, driftLin, LinearMap.coe_mk, AddHom.coe_mk, driftWord_smul, smul_smul,
        mul_comm]
    have hpair := hasSum_of_fiberwise hf hfib (hh.hasSum_evo_neg hb kS hPZ hP w u' P)
    have e1 : ∀ p : List (Ev ι) × ℕ, legCoef u' u (zeroEquiv ι p) • G.legOp h kS Z P w u (zeroEquiv ι p) = f p :=
      fun p => by rw [legCoef_zero, legOp_zero]; rfl
    have e2 : ∀ p : List (Ev ι) × ℕ, ‖legCoef u' u (zeroEquiv ι p)‖ * ‖G.legOp h kS Z P w u (zeroEquiv ι p)‖ =
        ‖f p‖ := fun p => by rw [← norm_smul, e1]
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero, zero_mul, zero_add]
      rw [← (zeroEquiv ι).hasSum_iff]
      exact hpair.congr_fun fun p => e1 p
    · rw [← (zeroEquiv ι).summable_iff]
      exact hf.congr fun p => (e2 p).symm
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    let f : LegData ι k × List (Ev ι) → Op V q := fun p =>
      (legCoef u' u p.1 * ivCoef u p.2) • G.driftWord h kS Z P w p.2 (G.fconj h kS u (G.legOp h kS Z P w u p.1))
    have hmaj : ∀ p : LegData ι k × List (Ev ι), ‖f p‖ ≤ (‖legCoef u' u p.1‖ * ‖G.legOp h kS Z P w u p.1‖) *
        (‖ivCoef u p.2‖ * (p.2.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod) := fun p => by
      have h1 := G.norm_driftWord_le h kS Z P w p.2 (G.fconj h kS u (G.legOp h kS Z P w u p.1))
      have h2 := hh.norm_conj_le (suzuki Λ kS) (G.legOp h kS Z P w u p.1) u
      simp only [f]
      rw [norm_smul, norm_mul]
      calc ‖legCoef u' u p.1‖ * ‖ivCoef u p.2‖ *
            ‖G.driftWord h kS Z P w p.2 (G.fconj h kS u (G.legOp h kS Z P w u p.1))‖
          ≤ ‖legCoef u' u p.1‖ * ‖ivCoef u p.2‖ * ((p.2.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod *
            ‖G.legOp h kS Z P w u p.1‖) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (hℓ _))) (by positivity)
        _ = _ := by ring
    have hsum := ih2.mul_of_nonneg (hh.summable_iv hb kS hPZ w u) (fun _ => by positivity)
      (fun c => mul_nonneg (norm_nonneg _) (hℓ c))
    have hf : Summable fun p => ‖f p‖ := Summable.of_nonneg_of_le (fun p => norm_nonneg _) hmaj hsum
    have hfib : ∀ ω : LegData ι k, HasSum (fun c => f (ω, c))
        (legCoef u' u ω • evo (∑ i, h i + (w : ℂ) • P) (-u) (G.legOp h kS Z P w u ω)) := fun ω => by
      have h1 := (hh.hasSum_evo_neg hb kS hPZ hP w u (G.legOp h kS Z P w u ω)).const_smul (legCoef u' u ω)
      refine h1.congr_fun fun c => ?_
      simp only [f, smul_smul]
      rfl
    have hω : HasSum (fun ω : LegData ι k => legCoef u' u ω • evo (∑ i, h i + (w : ℂ) • P) (-u)
        (G.legOp h kS Z P w u ω)) (evo (∑ i, h i + (w : ℂ) • P) (-u)
          (evo (∑ i, h i + (w : ℂ) • P) (-(k * u + u')) P)) := by
      have h1 := ih1.map (evoLin (∑ i, h i + (w : ℂ) • P) (-u))
        (evoLin (∑ i, h i + (w : ℂ) • P) (-u)).continuous_of_finiteDimensional
      refine h1.congr_fun fun ω => ?_
      simp only [Function.comp_apply, evoLin_apply, evo_smul]
    have hpair := hasSum_of_fiberwise hf hfib hω
    have e1 : ∀ p : LegData ι k × List (Ev ι),
        legCoef u' u (snocEquiv ι k p) • G.legOp h kS Z P w u (snocEquiv ι k p) = f p := fun p => by
      change legCoef u' u ((p.1.1, p.1.2.1, Fin.snoc p.1.2.2 p.2) : LegData ι (k + 1)) •
        G.legOp h kS Z P w u ((p.1.1, p.1.2.1, Fin.snoc p.1.2.2 p.2) : LegData ι (k + 1)) = f p
      rw [legCoef_snoc, legOp_snoc]
    have e2 : ∀ p : LegData ι k × List (Ev ι), ‖legCoef u' u (snocEquiv ι k p)‖ *
        ‖G.legOp h kS Z P w u (snocEquiv ι k p)‖ = ‖f p‖ := fun p => by rw [← norm_smul, e1]
    refine ⟨?_, ?_⟩
    · rw [← (snocEquiv ι k).hasSum_iff]
      have e3 : evo (∑ i, h i + (w : ℂ) • P) (-u) (evo (∑ i, h i + (w : ℂ) • P) (-(k * u + u')) P) =
          evo (∑ i, h i + (w : ℂ) • P) (-(((k + 1 : ℕ) : ℝ) * u + u')) P := by
        rw [evo_evo]
        congr 1
        push_cast
        ring
      rw [← e3]
      exact hpair.congr_fun fun p => e1 p
    · rw [← (snocEquiv ι k).summable_iff]
      exact hf.congr fun p => (e2 p).symm

/-- **The expansion of a leg.** For every number `k` of full steps, the evolution of the slope for the time
`-(k u + u')` is the sum over all legs with `k` full steps, absolutely. -/
theorem Terms.hasSum_evo_legs (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P)
    (hP : P.IsHermitian) (w u u' : ℝ) (k : ℕ) :
    HasSum (fun ω : LegData ι k => legCoef u' u ω • G.legOp h kS Z P w u ω)
      (evo (∑ i, h i + (w : ℂ) • P) (-(k * u + u')) P) :=
  (hh.hasSum_evo_legs_aux hb kS hPZ hP w u u' k).1

/-- The legs are absolutely summable. -/
theorem Terms.summable_legs (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P)
    (hP : P.IsHermitian) (w u u' : ℝ) (k : ℕ) :
    Summable fun ω : LegData ι k => ‖legCoef u' u ω‖ * ‖G.legOp h kS Z P w u ω‖ :=
  (hh.hasSum_evo_legs_aux hb kS hPZ hP w u u' k).2

/-! ### The rule and the locality -/

section Rule
variable (G) (kS : ℕ) (Z : Finset V)

/-- The invariant along a leg: no bound means the operator vanishes; a bound contains the cone of the slope and the
support of the operator. -/
def LegInv (oB : Option (Finset V)) (X : Op V q) : Prop :=
  match oB with
  | none => X = 0
  | some B => G.reach (suzuki Λ kS) Z ⊆ B ∧ SupportedOn B X

theorem legInv_some {B : Finset V} {X : Op V q} :
    G.LegInv kS Z (some B) X ↔ G.reach (suzuki Λ kS) Z ⊆ B ∧ SupportedOn B X := Iff.rfl

theorem foldl_evBound_none (d : List (Ev ι)) : d.foldl (G.evBound kS) none = none := by
  induction d with
  | nil => rfl
  | cons e d ih => exact ih

theorem evBound_mono {B B' : Finset V} {e : Ev ι} (h : G.evBound kS (some B) e = some B') : B ⊆ B' := by
  rcases e with ⟨i, m⟩ | m
  · by_cases h1 : Disjoint (G.reach (suzuki Λ kS) (G.supp i)) B
    · simp [evBound, h1] at h
    · simp only [evBound, h1, if_false, Option.some.injEq] at h
      rw [← h]; exact subset_union_left
  · simp only [evBound, Option.some.injEq] at h
    rw [h]

theorem foldl_evBound_mono {B B' : Finset V} {d : List (Ev ι)} (h : d.foldl (G.evBound kS) (some B) = some B') :
    B ⊆ B' := by
  induction d generalizing B with
  | nil => simp only [List.foldl_nil, Option.some.injEq] at h; rw [h]
  | cons e d ih =>
    rw [List.foldl_cons] at h
    cases h₁ : G.evBound kS (some B) e with
    | none => rw [h₁, foldl_evBound_none] at h; exact absurd h (by simp)
    | some B₁ => rw [h₁] at h; exact (G.evBound_mono kS h₁).trans (ih h)

theorem ivBound_none (c : List (Ev ι)) : G.ivBound kS none c = none := G.foldl_evBound_none kS c.reverse

theorem ivBound_mono {B B' : Finset V} {c : List (Ev ι)} (h : G.ivBound kS (some B) c = some B') : B ⊆ B' :=
  G.foldl_evBound_mono kS h

theorem foldl_full_none (cl : List (List (Ev ι))) :
    cl.foldl (fun B c => G.ivBound kS (B.map (G.reach (suzuki Λ kS))) c) none = none := by
  induction cl with
  | nil => rfl
  | cons c cl ih => simpa [List.foldl_cons, ivBound_none] using ih

theorem foldl_full_mono {B B' : Finset V} {cl : List (List (Ev ι))}
    (h : cl.foldl (fun B c => G.ivBound kS (B.map (G.reach (suzuki Λ kS))) c) (some B) = some B') : B ⊆ B' := by
  induction cl generalizing B with
  | nil => simp only [List.foldl_nil, Option.some.injEq] at h; rw [h]
  | cons c cl ih =>
    rw [List.foldl_cons, Option.map_some] at h
    cases h₁ : G.ivBound kS (some (G.reach (suzuki Λ kS) B)) c with
    | none => rw [h₁, foldl_full_none] at h; exact absurd h (by simp)
    | some B₁ =>
      rw [h₁] at h
      exact (G.subset_reach _ _).trans ((G.ivBound_mono kS h₁).trans (ih h))

end Rule

theorem Terms.legInv_event (hh : G.Terms h b) (hPZ : SupportedOn Z P) (kS : ℕ) (w : ℝ) {oB : Option (Finset V)}
    {X : Op V q} (hX : G.LegInv kS Z oB X) (e : Ev ι) :
    G.LegInv kS Z (G.evBound kS oB e) (G.eventOp h kS Z P w e * X - X * G.eventOp h kS Z P w e) := by
  rcases oB with _ | B
  · change X = 0 at hX
    simp [evBound, LegInv, hX]
  · obtain ⟨hZB, hXB⟩ := hX
    rcases e with ⟨i, m⟩ | m
    · have hE : SupportedOn (G.reach (suzuki Λ kS) (G.supp i)) (G.eventOp h kS Z P w (Sum.inl (i, m))) :=
        hh.supportedOn_resid kS i m
      by_cases hd : Disjoint (G.reach (suzuki Λ kS) (G.supp i)) B
      · simp only [evBound, if_pos hd, LegInv]
        rw [(hE.commute hXB hd).eq, sub_self]
      · simp only [evBound, if_neg hd, LegInv]
        refine ⟨hZB.trans subset_union_left, ?_⟩
        exact ((hE.mono subset_union_right).mul (hXB.mono subset_union_left)).sub
          ((hXB.mono subset_union_left).mul (hE.mono subset_union_right))
    · have hE : SupportedOn B (G.eventOp h kS Z P w (Sum.inr m)) :=
        ((hh.supportedOn_frameCoeff (suzuki Λ kS) hPZ m).smul (w : ℂ)).mono hZB
      exact ⟨hZB, (hE.mul hXB).sub (hXB.mul hE)⟩

theorem Terms.legInv_driftWord (hh : G.Terms h b) (hPZ : SupportedOn Z P) (kS : ℕ) (w : ℝ)
    {oB : Option (Finset V)} {X : Op V q} (hX : G.LegInv kS Z oB X) (c : List (Ev ι)) :
    G.LegInv kS Z (G.ivBound kS oB c) (G.driftWord h kS Z P w c X) := by
  rw [ivBound, driftWord, ← List.map_reverse]
  generalize c.reverse = d
  induction d generalizing oB X with
  | nil => exact hX
  | cons e d ih =>
    rw [List.map_cons, nestedComm_cons, List.foldl_cons]
    exact ih (hh.legInv_event hPZ kS w hX e)

theorem Terms.legInv_fconj (hh : G.Terms h b) (kS : ℕ) {oB : Option (Finset V)} {X : Op V q}
    (hX : G.LegInv kS Z oB X) (u : ℝ) :
    G.LegInv kS Z (oB.map (G.reach (suzuki Λ kS))) (G.fconj h kS u X) := by
  rcases oB with _ | B
  · change X = 0 at hX
    simp [LegInv, hX]
  · obtain ⟨hZB, hXB⟩ := hX
    exact ⟨hZB.trans (G.subset_reach _ _), hh.supportedOn_conj (suzuki Λ kS) hXB u⟩

theorem Terms.legInv_legOp (hh : G.Terms h b) (hPZ : SupportedOn Z P) (kS : ℕ) (w u : ℝ) {k : ℕ}
    (ω : LegData ι k) : G.LegInv kS Z (G.legBound kS Z ω) (G.legOp h kS Z P w u ω) := by
  have h0 : G.LegInv kS Z (some (G.reach (suzuki Λ kS) Z)) (G.frameCoeff h (suzuki Λ kS) Z P ω.1) :=
    ⟨subset_refl _, hh.supportedOn_frameCoeff (suzuki Λ kS) hPZ ω.1⟩
  have h1 := hh.legInv_driftWord hPZ kS w h0 ω.2.1
  rw [legBound, legOp]
  generalize G.ivBound kS (some (G.reach (suzuki Λ kS) Z)) ω.2.1 = oB at h1 ⊢
  generalize G.driftWord h kS Z P w ω.2.1 (G.frameCoeff h (suzuki Λ kS) Z P ω.1) = X at h1 ⊢
  generalize List.ofFn ω.2.2 = cl
  induction cl generalizing oB X with
  | nil => exact h1
  | cons c cl ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (hh.legInv_driftWord hPZ kS w (hh.legInv_fconj kS h1 u) c)

/-- **The rule.** A leg with an event that is not linked vanishes. -/
theorem Terms.legOp_eq_zero (hh : G.Terms h b) (hPZ : SupportedOn Z P) {k : ℕ} {ω : LegData ι k}
    (hω : G.legBound kS Z ω = none) (u : ℝ) : G.legOp h kS Z P w u ω = 0 := by
  have h1 := hh.legInv_legOp hPZ kS w u ω
  rw [hω] at h1
  exact h1

/-- The other legs live on their bound. -/
theorem Terms.supportedOn_legOp (hh : G.Terms h b) (hPZ : SupportedOn Z P) {k : ℕ} {ω : LegData ι k} {B : Finset V}
    (hω : G.legBound kS Z ω = some B) (u : ℝ) : SupportedOn B (G.legOp h kS Z P w u ω) := by
  have h1 := hh.legInv_legOp hPZ kS w u ω
  rw [hω] at h1
  exact h1.2

/-- The events of an interval are the same for two families that agree inside the final bound. -/
theorem events_congr (kS : ℕ) (P : Op V q) (w : ℝ) {Bf : Finset V} (H : ∀ j, G.supp j ⊆ Bf → h j = h' j) :
    ∀ (d : List (Ev ι)) (B : Finset V) (X : Op V q), G.reach (suzuki Λ kS) Z ⊆ B →
      d.foldl (G.evBound kS) (some B) = some Bf →
      nestedComm (d.map (G.eventOp h kS Z P w)) X = nestedComm (d.map (G.eventOp h' kS Z P w)) X := by
  intro d
  induction d with
  | nil => intro B X _ _; simp only [List.map_nil, nestedComm_nil]
  | cons e d ih =>
    intro B X hZB hd
    rw [List.foldl_cons] at hd
    cases h₁ : G.evBound kS (some B) e with
    | none => rw [h₁, G.foldl_evBound_none kS] at hd; exact absurd hd (by simp)
    | some B₁ =>
      rw [h₁] at hd
      have hB₁ := G.foldl_evBound_mono kS hd
      have hBB₁ := G.evBound_mono kS h₁
      have he : G.eventOp h kS Z P w e = G.eventOp h' kS Z P w e := by
        rcases e with ⟨i, m⟩ | m
        · have hi : G.reach (suzuki Λ kS) (G.supp i) ⊆ B₁ := by
            by_cases h2 : Disjoint (G.reach (suzuki Λ kS) (G.supp i)) B
            · simp [evBound, h2] at h₁
            · simp only [evBound, h2, if_false, Option.some.injEq] at h₁
              rw [← h₁]; exact subset_union_right
          exact resid_congr (fun j hj => H j (hj.trans (hi.trans hB₁))) m
        · change (w : ℂ) • G.frameCoeff h (suzuki Λ kS) Z P m = (w : ℂ) • G.frameCoeff h' (suzuki Λ kS) Z P m
          rw [frameCoeff_congr (fun j hj => H j (hj.trans (hZB.trans (hBB₁.trans hB₁)))) P m]
      rw [List.map_cons, List.map_cons, nestedComm_cons, nestedComm_cons, he]
      exact ih B₁ _ (hZB.trans hBB₁) hd

theorem driftWord_congr (kS : ℕ) (P : Op V q) (w : ℝ) {Bf : Finset V} (H : ∀ j, G.supp j ⊆ Bf → h j = h' j)
    (c : List (Ev ι)) {B : Finset V} (X : Op V q) (hZB : G.reach (suzuki Λ kS) Z ⊆ B)
    (hc : G.ivBound kS (some B) c = some Bf) :
    G.driftWord h kS Z P w c X = G.driftWord h' kS Z P w c X := by
  simp only [driftWord, ← List.map_reverse]
  exact events_congr kS P w H c.reverse B X hZB hc

theorem Terms.foldl_full_congr (hh : G.Terms h b) (hh' : G.Terms h' b') (hPZ : SupportedOn Z P) (kS : ℕ) (w u : ℝ)
    {B : Finset V} (H : ∀ j, G.supp j ⊆ B → h j = h' j) :
    ∀ (cl : List (List (Ev ι))) (B₀ : Finset V) (X : Op V q), G.LegInv kS Z (some B₀) X →
      cl.foldl (fun oB c => G.ivBound kS (oB.map (G.reach (suzuki Λ kS))) c) (some B₀) = some B →
      cl.foldl (fun X c => G.driftWord h kS Z P w c (G.fconj h kS u X)) X =
        cl.foldl (fun X c => G.driftWord h' kS Z P w c (G.fconj h' kS u X)) X := by
  intro cl
  induction cl with
  | nil => intro B₀ X _ _; simp only [List.foldl_nil]
  | cons c cl ih =>
    intro B₀ X hinv hω
    simp only [List.foldl_cons]
    rw [List.foldl_cons, Option.map_some] at hω
    cases h₁ : G.ivBound kS (some (G.reach (suzuki Λ kS) B₀)) c with
    | none => rw [h₁, foldl_full_none] at hω; exact absurd hω (by simp)
    | some B₁ =>
      rw [h₁] at hω
      have hB₁ := G.foldl_full_mono kS hω
      have hR := G.ivBound_mono kS h₁
      obtain ⟨hZB₀, hXB₀⟩ := hinv
      have hf : G.fconj h kS u X = G.fconj h' kS u X :=
        hh.conj_congr hh' (fun j hj => H j (hj.trans (hR.trans hB₁))) hXB₀ u
      have hd := driftWord_congr kS P w (fun j hj => H j (hj.trans hB₁)) c (G.fconj h kS u X)
        (hZB₀.trans (G.subset_reach _ _)) h₁
      rw [← hf, ← hd]
      have hinv' := hh.legInv_driftWord hPZ kS w (hh.legInv_fconj kS ((G.legInv_some kS Z).mpr ⟨hZB₀, hXB₀⟩) u) c
      rw [Option.map_some, h₁] at hinv'
      exact ih B₁ _ hinv' hω

/-- **Locality.** Two families of terms on the same labels that agree on all labels inside the bound of a leg give the same
operator. -/
theorem Terms.legOp_congr (hh : G.Terms h b) (hh' : G.Terms h' b') (hPZ : SupportedOn Z P) {k : ℕ}
    {ω : LegData ι k} {B : Finset V} (hω : G.legBound kS Z ω = some B) (H : ∀ j, G.supp j ⊆ B → h j = h' j)
    (u : ℝ) : G.legOp h kS Z P w u ω = G.legOp h' kS Z P w u ω := by
  rw [legBound] at hω
  rw [legOp, legOp]
  cases h₀ : G.ivBound kS (some (G.reach (suzuki Λ kS) Z)) ω.2.1 with
  | none => rw [h₀, foldl_full_none] at hω; exact absurd hω (by simp)
  | some B₀ =>
    rw [h₀] at hω
    have hB₀ := G.foldl_full_mono kS hω
    have hZ₀ := G.ivBound_mono kS h₀
    have hfc : G.frameCoeff h (suzuki Λ kS) Z P ω.1 = G.frameCoeff h' (suzuki Λ kS) Z P ω.1 :=
      frameCoeff_congr (fun j hj => H j (hj.trans (hZ₀.trans hB₀))) P ω.1
    have hd0 := driftWord_congr kS P w (fun j hj => H j (hj.trans hB₀)) ω.2.1
      (G.frameCoeff h (suzuki Λ kS) Z P ω.1) (subset_refl _) h₀
    rw [← hfc, ← hd0]
    have hinv := hh.legInv_driftWord hPZ kS w ((G.legInv_some kS Z).mpr
      ⟨subset_refl _, hh.supportedOn_frameCoeff (suzuki Λ kS) hPZ ω.1⟩) ω.2.1
    rw [h₀] at hinv
    exact hh.foldl_full_congr hh' hPZ kS w u H _ B₀ _ hinv hω

end TermLabels

end GibbsDepth
