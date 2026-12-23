import GibbsDepth.LegWords

/-!
# Weights of the legs and the integral over the kernel

The sums over the legs of `LegWords.lean` with a weight `θ` for every residual event and `η` for every
insertion, and the generator of a restoration step as a sum over legs.

* `Terms.weight_legs_le`: the weight of all legs with `k` full steps. `eventMass` is the mass of the events of
  one step, and `Terms.two_mul_eventMass_le` is an explicit bound for it.
* `Terms.hasSum_flowGen_legs`: the generator `flowGen` as a sum over the signs of the time, the numbers `k`
  and the legs. Every leg has a moment of the tail of the kernel.
* `Terms.flowWeight_le`: the total weight of the legs with at least `k₀` full steps. The growth in `k` is
  absorbed by the kernel, and the long legs are suppressed by `exp (-e^{k₀ a} / 5)`.
* `legOp_eq_pow`: every insertion gives one factor `w`. So the generator of a step is an entire function of
  `w`: `Terms.hasSum_stepGen_legs`, `Terms.stepGen_eq_gen`. The coefficients are the operators `stepLeg`,
  with the bounds `Terms.stepLeg_weight_le` and `Terms.summable_stepLeg`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

namespace LegWeights
open Leg

/-! ### Sums over families of words -/

theorem hasSum_mul_of_nonneg {β γ : Type*} {f : β → ℝ} {g : γ → ℝ} {s t : ℝ} (hf : HasSum f s)
    (hg : HasSum g t) (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) :
    HasSum (fun x : β × γ => f x.1 * g x.2) (s * t) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf' hg')

/-- The sum over all functions on `Fin k` of a product is a power of the sum. -/
theorem hasSum_pi_prod {β : Type*} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) {s : ℝ} (h : HasSum f s) (k : ℕ) :
    HasSum (fun x : Fin k → β => ∏ j, f (x j)) (s ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (Fin.snocEquiv fun _ => β).hasSum_iff.mp ?_
    rw [pow_succ']
    refine (hasSum_mul_of_nonneg h ih hf fun x => prod_nonneg fun j _ => hf _).congr_fun fun p => ?_
    simp only [Function.comp_apply, Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
    exact (mul_comm _ _).symm

open IntervalDyson in
/-- **The sum of the majorants over all words** is the exponential of the mass. -/
theorem hasSum_words_majorant {α : Type*} [Countable α] {deg : α → ℕ} {ℓ : α → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a)
    (h : ∀ ρ : ℝ, Summable fun a => ℓ a * ρ ^ deg a) (t : ℝ) :
    HasSum (fun l : List α => coef deg |t| l * (l.map ℓ).prod) (Real.exp (mass deg ℓ |t|)) := by
  have h1 := (norm_all_words (F := ℝ) hℓ h (v := fun l => (l.map ℓ).prod) (C := 1) (fun l => by
    rw [mul_one, Real.norm_of_nonneg (List.prod_nonneg fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      exact hℓ a)]) |t|).1
  refine hasSum_list (g := fun k => mass deg ℓ |t| ^ k / k.factorial)
    (fun k => hasSum_coef_mul_prod hℓ h k |t|) ?_ h1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial _).hasSum

/-! ### The weight of a leg -/

section Weight
variable {ι : Type*}

theorem norm_ivCoef (t : ℝ) (c : List (Ev ι)) :
    ‖ivCoef t c‖ = IntervalDyson.coef TermLabels.eventDeg |t| c := by
  rw [ivCoef, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, IntervalDyson.abs_coef]

theorem norm_legCoef {k : ℕ} (u' u : ℝ) (ω : LegData ι k) : ‖legCoef u' u ω‖ =
    |u'| ^ ω.1 * IntervalDyson.coef TermLabels.eventDeg |u'| ω.2.1 *
      ∏ j, IntervalDyson.coef TermLabels.eventDeg |u| (ω.2.2 j) := by
  rw [legCoef, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_ivCoef, norm_prod]
  simp only [norm_ivCoef]

/-- The weight of an event: `θ` for the residual generator, `η` for an insertion. -/
def evWeight (θ η : ℝ) : Ev ι → ℝ := Sum.elim (fun _ => θ) fun _ => η

theorem evWeight_nonneg {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η) (e : Ev ι) : 0 ≤ evWeight θ η e := by
  rcases e with e | m
  · exact hθ
  · exact hη

theorem pow_mul_pow_eq_prod (θ η : ℝ) (c : List (Ev ι)) :
    θ ^ (c.filter Sum.isLeft).length * η ^ (c.filter Sum.isRight).length = (c.map (evWeight θ η)).prod := by
  induction c with
  | nil => simp
  | cons e c ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    rcases e with e | m
    · simp [evWeight, pow_succ]
      ring
    · simp [evWeight, pow_succ]
      ring

theorem pow_legRes_mul_pow_legIns {k : ℕ} (θ η : ℝ) (ω : LegData ι k) : θ ^ legRes ω * η ^ legIns ω =
    (ω.2.1.map (evWeight θ η)).prod * ∏ j, ((ω.2.2 j).map (evWeight θ η)).prod := by
  simp only [← pow_mul_pow_eq_prod]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, legRes, legIns, pow_add, pow_add]
  ring

end Weight

open TermLabels

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} {G : TermLabels V ι Λ}
  {h : ι → Op V q} {b : ℝ} {kS : ℕ} {Z : Finset V} {P : Op V q} {w : ℝ}

theorem norm_driftWord_le (c : List (Ev ι)) (X : Op V q) :
    ‖G.driftWord h kS Z P w c X‖ ≤ (c.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod * ‖X‖ := by
  refine (DriftDyson.norm_nestedComm_le _ X).trans (le_of_eq ?_)
  rw [List.map_reverse, List.prod_reverse, List.map_map]
  rfl

theorem norm_legOp_le (hh : G.Terms h b) {k : ℕ} (u : ℝ) (ω : LegData ι k) :
    ‖G.legOp h kS Z P w u ω‖ ≤ ‖G.frameCoeff h (suzuki Λ kS) Z P ω.1‖ *
      ((ω.2.1.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod *
        ∏ j, ((ω.2.2 j).map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod) := by
  have h0 (c : List (Ev ι)) : 0 ≤ (c.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod :=
    List.prod_nonneg fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      positivity
  have h1 (L : List (List (Ev ι))) (X : Op V q) :
      ‖L.foldl (fun X c => G.driftWord h kS Z P w c (G.fconj h kS u X)) X‖ ≤
        (L.map fun c => (c.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod).prod * ‖X‖ := by
    induction L generalizing X with
    | nil => simp
    | cons c L ih =>
      rw [List.foldl_cons, List.map_cons, List.prod_cons]
      have h2 : 0 ≤ (L.map fun c => (c.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod).prod :=
        List.prod_nonneg fun x hx => by
          obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
          exact h0 c
      refine (ih _).trans ((mul_le_mul_of_nonneg_left ((norm_driftWord_le c _).trans
        (mul_le_mul_of_nonneg_left (hh.norm_conj_le (suzuki Λ kS) X u) (h0 c))) h2).trans (le_of_eq ?_))
      ring
  refine (h1 _ _).trans ?_
  rw [List.map_ofFn, List.prod_ofFn]
  refine (mul_le_mul_of_nonneg_left (norm_driftWord_le _ _) (prod_nonneg fun j _ => h0 _)).trans (le_of_eq ?_)
  ring

end LegWeights

namespace TermLabels
open Leg LegWeights

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} {G : TermLabels V ι Λ}
  {h : ι → Op V q} {b : ℝ} {kS : ℕ} {Z : Finset V} {P : Op V q} {w : ℝ}

/-- The mass of the events of an interval of length `t`, with the weights `θ` and `η`. -/
def eventMass (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q)
    (w θ η t : ℝ) : ℝ :=
  IntervalDyson.mass eventDeg (fun e => Sum.elim (fun _ => θ) (fun _ => η) e * ‖G.eventOp h kS Z P w e‖) t

/-- **The weights of the legs with `k` full steps.** -/
theorem Terms.weight_legs_le (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P) (w : ℝ) {N : ℕ}
    (hZ : #(G.reach (suzuki Λ kS) Z) ≤ N) {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η) (u u' : ℝ) (k : ℕ) :
    Summable (fun ω : LegData ι k =>
      ‖legCoef u' u ω‖ * ‖G.legOp h kS Z P w u ω‖ * θ ^ legRes ω * η ^ legIns ω) ∧
    ∑' ω : LegData ι k, ‖legCoef u' u ω‖ * ‖G.legOp h kS Z P w u ω‖ * θ ^ legRes ω * η ^ legIns ω ≤
      ‖P‖ * Real.exp (2 * (suzuki Λ kS).total * N * b * |u'|) *
        Real.exp (2 * G.eventMass h kS Z P w θ η |u'|) *
          Real.exp (2 * G.eventMass h kS Z P w θ η |u|) ^ k := by
  set ℓ : Ev ι → ℝ := fun e => 2 * (evWeight θ η e * ‖G.eventOp h kS Z P w e‖) with hℓdef
  have hℓ : ∀ e, 0 ≤ ℓ e := fun e =>
    mul_nonneg zero_le_two (mul_nonneg (evWeight_nonneg hθ hη e) (norm_nonneg _))
  have hs : ∀ ρ : ℝ, Summable fun e => ℓ e * ρ ^ eventDeg e := fun ρ => by
    have h1 := (hh.summable_eventOp hb kS hPZ w |ρ|).mul_left (2 * max θ η)
    refine Summable.of_norm_bounded h1 fun e => ?_
    have h2 : evWeight θ η e ≤ max θ η := by
      rcases e with e | m
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (hℓ e), Real.norm_eq_abs, hℓdef]
    have h3 := norm_nonneg (G.eventOp h kS Z P w e)
    have h4 := pow_nonneg (abs_nonneg ρ) (eventDeg e)
    calc 2 * (evWeight θ η e * ‖G.eventOp h kS Z P w e‖) * |ρ| ^ eventDeg e
        ≤ 2 * (max θ η * ‖G.eventOp h kS Z P w e‖) * |ρ| ^ eventDeg e := by gcongr
      _ = _ := by ring
  have hm (t : ℝ) : IntervalDyson.mass eventDeg ℓ t = 2 * G.eventMass h kS Z P w θ η t := by
    rw [eventMass, IntervalDyson.mass, IntervalDyson.mass, ← tsum_mul_left]
    exact tsum_congr fun e => mul_assoc _ _ _
  have hW (t : ℝ) := hasSum_words_majorant hℓ hs t
  simp only [hm] at hW
  have hW0 (t : ℝ) (c : List (Ev ι)) : 0 ≤ IntervalDyson.coef eventDeg |t| c * (c.map ℓ).prod :=
    mul_nonneg (IntervalDyson.coef_nonneg (abs_nonneg t) c) (List.prod_nonneg fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      exact hℓ e)
  set x := 2 * (suzuki Λ kS).total * N * b * |u'| with hx
  have hx0 : 0 ≤ x := by
    have := (suzuki Λ kS).total_nonneg
    positivity
  have hO : HasSum (fun m : ℕ => ‖P‖ * (x ^ m / m.factorial)) (‖P‖ * Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial x).hasSum.mul_left _
  -- the majorant of all legs
  have hmaj := hasSum_mul_of_nonneg hO (hasSum_mul_of_nonneg (hW u') (hasSum_pi_prod (hW0 u) (hW u) k)
    (hW0 u') fun cs => prod_nonneg fun j _ => hW0 u _) (fun m => by positivity) fun p => mul_nonneg (hW0 u' _)
      (prod_nonneg fun j _ => hW0 u _)
  have hle (ω : LegData ι k) : ‖legCoef u' u ω‖ * ‖G.legOp h kS Z P w u ω‖ * θ ^ legRes ω * η ^ legIns ω ≤
      ‖P‖ * (x ^ ω.1 / ω.1.factorial) * (IntervalDyson.coef eventDeg |u'| ω.2.1 * (ω.2.1.map ℓ).prod *
        ∏ j, (IntervalDyson.coef eventDeg |u| (ω.2.2 j) * ((ω.2.2 j).map ℓ).prod)) := by
    have hp (c : List (Ev ι)) : (c.map ℓ).prod =
        (c.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod * (c.map (evWeight θ η)).prod := by
      rw [← List.prod_map_mul]
      exact congrArg List.prod (List.map_congr_left fun e _ => by rw [hℓdef]; ring)
    have hc (t : ℝ) (c : List (Ev ι)) := IntervalDyson.coef_nonneg (deg := eventDeg) (abs_nonneg t) c
    have hw0 (c : List (Ev ι)) : 0 ≤ (c.map (evWeight θ η)).prod := List.prod_nonneg fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      exact evWeight_nonneg hθ hη e
    have hop (c : List (Ev ι)) : 0 ≤ (c.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod :=
      List.prod_nonneg fun x hx => by
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
        positivity
    have h1 : |u'| ^ ω.1 * ‖G.frameCoeff h (suzuki Λ kS) Z P ω.1‖ ≤ ‖P‖ * (x ^ ω.1 / ω.1.factorial) := by
      refine (mul_le_mul_of_nonneg_left (hh.norm_frameCoeff_le hb hZ P ω.1) (by positivity)).trans
        (le_of_eq ?_)
      rw [hx, mul_pow _ |u'|]
      ring
    rw [mul_assoc, pow_legRes_mul_pow_legIns, norm_legCoef]
    calc _ ≤ |u'| ^ ω.1 * IntervalDyson.coef eventDeg |u'| ω.2.1 *
          (∏ j, IntervalDyson.coef eventDeg |u| (ω.2.2 j)) *
          (‖G.frameCoeff h (suzuki Λ kS) Z P ω.1‖ * ((ω.2.1.map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod *
            ∏ j, ((ω.2.2 j).map fun e => 2 * ‖G.eventOp h kS Z P w e‖).prod)) *
          ((ω.2.1.map (evWeight θ η)).prod * ∏ j, ((ω.2.2 j).map (evWeight θ η)).prod) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_legOp_le hh u ω) ?_) ?_
          · exact mul_nonneg (mul_nonneg (by positivity) (hc _ _)) (prod_nonneg fun j _ => hc _ _)
          · exact mul_nonneg (hw0 _) (prod_nonneg fun j _ => hw0 _)
      _ = |u'| ^ ω.1 * ‖G.frameCoeff h (suzuki Λ kS) Z P ω.1‖ * (IntervalDyson.coef eventDeg |u'| ω.2.1 *
          (ω.2.1.map ℓ).prod *
            ∏ j, (IntervalDyson.coef eventDeg |u| (ω.2.2 j) * ((ω.2.2 j).map ℓ).prod)) := by
          simp only [hp, prod_mul_distrib]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hW0 u' _) (prod_nonneg fun j _ => hW0 u _))
  have h0 (ω : LegData ι k) :
      0 ≤ ‖legCoef u' u ω‖ * ‖G.legOp h kS Z P w u ω‖ * θ ^ legRes ω * η ^ legIns ω := by
    positivity
  have hsum := Summable.of_nonneg_of_le h0 hle hmaj.summable
  refine ⟨hsum, (hasSum_le hle hsum.hasSum hmaj).trans (le_of_eq ?_)⟩
  ring

end TermLabels

/-! ### The integral over the kernel -/

namespace LegWeights
open Leg TermLabels

section Kernel
variable {ι : Type*}

theorem coef_neg_mul (s v : ℝ) (c : List (Ev ι)) : IntervalDyson.coef eventDeg (-(s * v)) c =
    (-1) ^ (c.length + (c.map eventDeg).sum) * (s * v) ^ (c.length + (c.map eventDeg).sum) *
      simplexWeight (c.map eventDeg) := by
  rw [IntervalDyson.coef, neg_pow]

/-- **The power of the partial time.** The coefficient of a leg is a monomial in the time `v` of the partial
step. -/
theorem legCoef_eq {k : ℕ} (σ : Bool) (a v : ℝ) (ω : LegData ι k) :
    legCoef (-(timeSign σ * v)) (-(timeSign σ * a)) ω =
      (((timeSign σ * v) ^ legDeg ω / (legDeg ω).factorial : ℝ) : ℂ) * legCoef' σ a ω := by
  have h1 : ((legDeg ω).factorial : ℂ) ≠ 0 := by exact_mod_cast (legDeg ω).factorial_ne_zero
  rw [legCoef, legCoef', ivCoef, coef_neg_mul]
  push_cast
  rw [neg_pow (_ : ℂ) ω.1]
  have h2 : (timeSign σ * v : ℂ) ^ legDeg ω = (timeSign σ * v : ℂ) ^ ω.1 *
      (timeSign σ * v : ℂ) ^ (ω.2.1.length + (ω.2.1.map eventDeg).sum) := by
    rw [← pow_add, legDeg, add_assoc]
  have h3 : (-1 : ℂ) ^ legDeg ω = (-1) ^ ω.1 * (-1) ^ (ω.2.1.length + (ω.2.1.map eventDeg).sum) := by
    rw [← pow_add, legDeg, add_assoc]
  rw [h2, h3]
  field_simp

/-- The weight of a moment and of a coefficient, in terms of the coefficient for a full partial step. -/
theorem momentWeight_mul_le {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (σ : Bool) (ω : LegData ι k) :
    momentWeight a k (legDeg ω) * ‖legCoef' σ a ω‖ ≤
      a * Real.exp (-(2 / 5) * Real.exp (k * a)) * ‖legCoef (-(timeSign σ * a)) (-(timeSign σ * a)) ω‖ := by
  set N := legDeg ω with hN
  have h1 : ‖legCoef (-(timeSign σ * a)) (-(timeSign σ * a)) ω‖ = a ^ N / N.factorial * ‖legCoef' σ a ω‖ := by
    rw [legCoef_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_timeSign,
      one_mul, abs_of_nonneg ha, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [h1, momentWeight]
  have h2 : a ^ (N + 1) / (N + 1).factorial ≤ a * (a ^ N / N.factorial) := by
    rw [pow_succ', mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) ha
    exact_mod_cast Nat.factorial_le (Nat.le_succ N)
  calc a ^ (N + 1) / (N + 1).factorial * Real.exp (-(2 / 5) * Real.exp (k * a)) * ‖legCoef' σ a ω‖
      ≤ a * (a ^ N / N.factorial) * Real.exp (-(2 / 5) * Real.exp (k * a)) * ‖legCoef' σ a ω‖ := by gcongr
    _ = _ := by ring

/-- Sums over a sigma type from bounds for the fibers. -/
theorem summable_sigma_le {β : ℕ → Type*} {f : (Σ k, β k) → ℝ} (hf : ∀ p, 0 ≤ f p) {B : ℕ → ℝ}
    (hB : Summable B) (h1 : ∀ k, Summable fun x : β k => f ⟨k, x⟩) (h2 : ∀ k, ∑' x : β k, f ⟨k, x⟩ ≤ B k) :
    Summable f ∧ ∑' p, f p ≤ ∑' k, B k := by
  have h3 : Summable fun k => ∑' x : β k, f ⟨k, x⟩ :=
    Summable.of_nonneg_of_le (fun k => tsum_nonneg fun x => hf _) h2 hB
  have h4 : Summable f := (summable_sigma_of_nonneg hf).mpr ⟨h1, h3⟩
  exact ⟨h4, by rw [h4.tsum_sigma]; exact h3.tsum_le_tsum h2 hB⟩

/-- Sums over both signs of the time. -/
theorem summable_bool_le {β : Type*} {f : Bool × β → ℝ} (hf : ∀ p, 0 ≤ f p) {B : ℝ}
    (h1 : ∀ σ, Summable fun x => f (σ, x)) (h2 : ∀ σ, ∑' x, f (σ, x) ≤ B) :
    Summable f ∧ ∑' p, f p ≤ 2 * B := by
  have h3 : Summable f := (summable_prod_of_nonneg hf).mpr ⟨h1, Summable.of_finite⟩
  refine ⟨h3, ?_⟩
  rw [h3.tsum_prod, tsum_fintype, Fintype.sum_bool]
  linarith [h2 true, h2 false]

end Kernel
end LegWeights

namespace TermLabels
open Leg LegWeights

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} {G : TermLabels V ι Λ}
  {h : ι → Op V q} {b : ℝ} {kS : ℕ} {Z : Finset V} {P : Op V q} {w : ℝ}

/-- The weight of a leg in the integral, with a factor `θ` for every residual event and `η` for every
insertion. -/
def flowWeight (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q) (w θ η a : ℝ)
    (p : Bool × Σ k : ℕ, LegData ι k) : ℝ :=
  momentWeight a p.2.1 (legDeg p.2.2) * ‖legCoef' p.1 a p.2.2‖ *
    ‖G.legOp h kS Z P w (-(timeSign p.1 * a)) p.2.2‖ * θ ^ legRes p.2.2 * η ^ legIns p.2.2

theorem flowWeight_nonneg {θ η a : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (p : Bool × Σ k : ℕ, LegData ι k) : 0 ≤ G.flowWeight h kS Z P w θ η a p := by
  have := momentWeight_nonneg ha p.2.1 (legDeg p.2.2)
  rw [flowWeight]
  positivity

/-- **The total weight of the legs with at least `k₀` full steps.** Let `β a` be a bound for twice the mass of
the events of one step. The long legs are suppressed by `exp (-e^{k₀ a} / 5)`. -/
theorem Terms.flowWeight_le (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P) (w : ℝ) {N : ℕ}
    (hZ : #(G.reach (suzuki Λ kS) Z) ≤ N) {θ η a β : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η) (ha : 0 < a) (hβ : 0 ≤ β)
    (hm : 2 * G.eventMass h kS Z P w θ η a ≤ β * a) (k₀ : ℕ) :
    Summable (fun p : Bool × Σ k : ℕ, LegData ι k =>
      if k₀ ≤ p.2.1 then G.flowWeight h kS Z P w θ η a p else 0) ∧
    ∑' p : Bool × Σ k : ℕ, LegData ι k, (if k₀ ≤ p.2.1 then G.flowWeight h kS Z P w θ η a p else 0) ≤
      2 * (a + 5) * ‖P‖ * Real.exp (2 * (suzuki Λ kS).total * N * b * a + β * a + β * Real.log (5 * β + 1)) *
        Real.exp (-(1 / 5) * Real.exp (k₀ * a)) := by
  set x := 2 * (suzuki Λ kS).total * N * b * a with hx
  set T := Real.log (5 * β + 1) with hT
  have hT' : 5 * β ≤ Real.exp T := by rw [hT, Real.exp_log (by linarith)]; linarith
  -- the bound for the legs with `k` steps
  set K := a * (‖P‖ * Real.exp (x + β * a + β * T)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hfib (σ : Bool) (k : ℕ) : Summable (fun ω : LegData ι k => G.flowWeight h kS Z P w θ η a (σ, ⟨k, ω⟩)) ∧
      ∑' ω : LegData ι k, G.flowWeight h kS Z P w θ η a (σ, ⟨k, ω⟩) ≤
        K * Real.exp (-(1 / 5) * Real.exp (k * a)) := by
    obtain ⟨h1, h2⟩ := hh.weight_legs_le hb kS hPZ w hZ hθ hη (-(timeSign σ * a)) (-(timeSign σ * a)) k
    have ea : |-(timeSign σ * a)| = a := by rw [abs_neg, abs_mul, abs_timeSign, one_mul, abs_of_pos ha]
    rw [ea] at h2
    have h3 (ω : LegData ι k) : G.flowWeight h kS Z P w θ η a (σ, ⟨k, ω⟩) ≤
        a * Real.exp (-(2 / 5) * Real.exp (k * a)) * (‖legCoef (-(timeSign σ * a)) (-(timeSign σ * a)) ω‖ *
          ‖G.legOp h kS Z P w (-(timeSign σ * a)) ω‖ * θ ^ legRes ω * η ^ legIns ω) := by
      have h4 := mul_le_mul_of_nonneg_right (momentWeight_mul_le ha.le σ ω)
        (by positivity : 0 ≤ ‖G.legOp h kS Z P w (-(timeSign σ * a)) ω‖ * θ ^ legRes ω * η ^ legIns ω)
      refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
      · rw [flowWeight]; ring
      · ring
    have h5 := h1.mul_left (a * Real.exp (-(2 / 5) * Real.exp (k * a)))
    have h6 := Summable.of_nonneg_of_le (fun ω => flowWeight_nonneg hθ hη ha.le (σ, ⟨k, ω⟩)) h3 h5
    refine ⟨h6, (h6.tsum_le_tsum h3 h5).trans ?_⟩
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    -- the growth in `k` is absorbed
    have h7 : Real.exp (2 * G.eventMass h kS Z P w θ η a) ≤ Real.exp (β * a) := Real.exp_le_exp.mpr hm
    have h8 : Real.exp (2 * G.eventMass h kS Z P w θ η a) ^ k ≤
        Real.exp (β * T) * Real.exp (1 / 5 * Real.exp (k * a)) := by
      rw [← Real.exp_add]
      refine (pow_le_pow_left₀ (Real.exp_pos _).le h7 k).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ((le_of_eq (by ring)).trans (KernelMoments.mul_le_add_exp hβ hT' (k * a)))
    calc a * Real.exp (-(2 / 5) * Real.exp (k * a)) * (‖P‖ * Real.exp x *
          Real.exp (2 * G.eventMass h kS Z P w θ η a) * Real.exp (2 * G.eventMass h kS Z P w θ η a) ^ k)
        ≤ a * Real.exp (-(2 / 5) * Real.exp (k * a)) * (‖P‖ * Real.exp x * Real.exp (β * a) *
          (Real.exp (β * T) * Real.exp (1 / 5 * Real.exp (k * a)))) := by gcongr
      _ = K * (Real.exp (-(2 / 5) * Real.exp (k * a)) * Real.exp (1 / 5 * Real.exp (k * a))) := by
          rw [hK, Real.exp_add, Real.exp_add]; ring
      _ = _ := by
          rw [← Real.exp_add]
          congr 2
          ring
  -- the sum over the number of the steps
  obtain ⟨c1, c2⟩ := KernelMoments.summable_cells ha k₀
  have hσ (σ : Bool) := summable_sigma_le (β := fun k => LegData ι k)
    (f := fun p => if k₀ ≤ p.1 then G.flowWeight h kS Z P w θ η a (σ, p) else 0)
    (B := fun k => K * if k₀ ≤ k then Real.exp (-(1 / 5) * Real.exp (k * a)) else 0) (fun p => by
      beta_reduce
      split_ifs
      · exact flowWeight_nonneg hθ hη ha.le _
      · exact le_rfl) (c1.mul_left K) (fun k => by
      by_cases hk : k₀ ≤ k
      · simpa only [if_pos hk] using (hfib σ k).1
      · simpa only [if_neg hk] using summable_zero) fun k => by
      by_cases hk : k₀ ≤ k
      · simpa only [if_pos hk] using (hfib σ k).2
      · simp only [if_neg hk, tsum_zero, mul_zero, le_refl]
  obtain ⟨d1, d2⟩ := summable_bool_le (f := fun p : Bool × Σ k : ℕ, LegData ι k =>
    if k₀ ≤ p.2.1 then G.flowWeight h kS Z P w θ η a p else 0) (fun p => by
      beta_reduce
      split_ifs
      · exact flowWeight_nonneg hθ hη ha.le _
      · exact le_rfl) (fun σ => (hσ σ).1) fun σ => (hσ σ).2
  refine ⟨d1, d2.trans ?_⟩
  rw [tsum_mul_left]
  have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c2 hK0) (by norm_num : (0 : ℝ) ≤ 2)
  refine h9.trans (le_of_eq ?_)
  rw [hK]
  field_simp

/-- **The generator of a step as a sum over legs.** Every leg has a moment of the tail of the kernel, which
depends only on the sign of the time, on the number of the full steps and on the power of the partial time. -/
theorem Terms.hasSum_flowGen_legs (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P)
    (hP : P.IsHermitian) {ν : ℝ → ℂ} (hν : RapidKernel ν) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    HasSum (fun p : Bool × Σ k : ℕ, LegData ι k => kernelMoment ν a p.1 p.2.1 (legDeg p.2.2) •
      (legCoef' p.1 a p.2.2 • G.legOp h kS Z P w (-(timeSign p.1 * a)) p.2.2))
      (Complex.I • flowGen ν (∑ i, h i + (w : ℂ) • P) P) := by
  have hK := hh.isHermitian_sum_add hP w
  have e : Complex.I • flowGen ν (∑ i, h i + (w : ℂ) • P) P =
      ∫ t, kernelTail ν t • evo (∑ i, h i + (w : ℂ) • P) t P := by
    rw [flowGen_eq_integral hν hK, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [e]
  refine hasSum_kernelMoment_words hν ha (fun p : Bool × Σ k : ℕ, LegData ι k => p.1) (fun p => p.2.1)
    (fun p => legDeg p.2.2)
    (c := fun p => legCoef' p.1 a p.2.2 • G.legOp h kS Z P w (-(timeSign p.1 * a)) p.2.2)
    (fun σ k v _ => ?_) ?_
  · -- the expansion on one cell
    have h1 := hh.hasSum_evo_legs hb kS hPZ hP w (-(timeSign σ * a)) (-(timeSign σ * v)) k
    have h2 : -((k : ℝ) * -(timeSign σ * a) + -(timeSign σ * v)) = timeSign σ * (k * a + v) := by ring
    rw [h2] at h1
    rw [← h1.tsum_eq]
    let e₁ : LegData ι k ≃ {p : Bool × Σ k : ℕ, LegData ι k // p.1 = σ ∧ p.2.1 = k} :=
      { toFun := fun ω => ⟨(σ, ⟨k, ω⟩), rfl, rfl⟩
        invFun := fun p => p.2.2 ▸ p.1.2.2
        left_inv := fun ω => rfl
        right_inv := by
          rintro ⟨⟨s, l, ω⟩, h3, h4⟩
          simp only at h3 h4
          subst h3; subst h4
          rfl }
    rw [← e₁.tsum_eq]
    refine tsum_congr fun ω => ?_
    change _ = (((timeSign σ * v) ^ legDeg ω / (legDeg ω).factorial : ℝ) : ℂ) •
      (legCoef' σ a ω • G.legOp h kS Z P w (-(timeSign σ * a)) ω)
    rw [smul_smul, legCoef_eq]
  · -- absolute convergence
    have h1 := (hh.flowWeight_le hb kS hPZ w le_rfl (θ := 1) (η := 1) zero_le_one zero_le_one ha
      (β := |2 * G.eventMass h kS Z P w 1 1 a / a|) (abs_nonneg _) (by
        calc 2 * G.eventMass h kS Z P w 1 1 a = 2 * G.eventMass h kS Z P w 1 1 a / a * a := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) ha.le) 0).1
    refine h1.congr fun p => ?_
    rw [if_pos (Nat.zero_le _), flowWeight, one_pow, one_pow, mul_one, mul_one, norm_smul, mul_assoc]

/-! ### The power of the coupling `w` -/

theorem nestedComm_map_mul {α : Type*} (c : α → ℂ) (g : α → Op V q) (l : List α) (X : Op V q) :
    nestedComm (l.map fun a => c a • g a) X = (l.map c).prod • nestedComm (l.map g) X := by
  induction l generalizing X with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, nestedComm_cons, nestedComm_cons, List.prod_cons, ih,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, nestedComm_smul, smul_smul, mul_comm]

theorem driftWord_eq_pow (w : ℝ) (c : List (Ev ι)) (X : Op V q) : G.driftWord h kS Z P w c X =
    (w : ℂ) ^ (c.filter Sum.isRight).length • G.driftWord h kS Z P 1 c X := by
  have h1 (e : Ev ι) : G.eventOp h kS Z P w e =
      (Sum.elim (fun _ => 1) (fun _ => (w : ℂ)) e : ℂ) • G.eventOp h kS Z P 1 e := by
    rcases e with e | m
    · rw [Sum.elim_inl, one_smul]; rfl
    · rw [Sum.elim_inr, eventOp_inr, eventOp_inr, Complex.ofReal_one, one_smul]
  have h2 (l : List (Ev ι)) : (l.map (Sum.elim (fun _ => 1) fun _ => (w : ℂ))).prod =
      (w : ℂ) ^ (l.filter Sum.isRight).length := by
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.map_cons, List.prod_cons, ih]
      rcases e with e | m
      · simp
      · simp [pow_succ']
  rw [driftWord, driftWord, ← List.map_reverse, ← List.map_reverse, funext h1, nestedComm_map_mul, h2,
    List.filter_reverse, List.length_reverse]

/-- **The coupling of a leg.** Every insertion gives one factor `w`. -/
theorem legOp_eq_pow (w : ℝ) {k : ℕ} (u : ℝ) (ω : LegData ι k) :
    G.legOp h kS Z P w u ω = (w : ℂ) ^ legIns ω • G.legOp h kS Z P 1 u ω := by
  have h1 (L : List (List (Ev ι))) (z : ℂ) (X : Op V q) :
      L.foldl (fun X c => G.driftWord h kS Z P w c (G.fconj h kS u X)) (z • X) =
        (z * (w : ℂ) ^ (L.map fun c => (c.filter Sum.isRight).length).sum) •
          L.foldl (fun X c => G.driftWord h kS Z P 1 c (G.fconj h kS u X)) X := by
    induction L generalizing z X with
    | nil => simp
    | cons c L ih =>
      have h2 : G.driftWord h kS Z P w c (G.fconj h kS u (z • X)) =
          (z * (w : ℂ) ^ (c.filter Sum.isRight).length) • G.driftWord h kS Z P 1 c (G.fconj h kS u X) := by
        have h3 : G.fconj h kS u (z • X) = z • G.fconj h kS u X := by
          rw [fconj, Matrix.mul_smul, Matrix.smul_mul]; rfl
        rw [driftWord_eq_pow, h3, driftWord, driftWord, nestedComm_smul, smul_smul, mul_comm]
      rw [List.foldl_cons, List.foldl_cons, h2, ih, List.map_cons, List.sum_cons, pow_add, mul_assoc]
  rw [legOp, legOp, driftWord_eq_pow, h1, legIns, pow_add]
  congr 3
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- **The operator of a leg in the generator of a step**, without the power of the coupling `w`. -/
def stepLeg (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q) (ν : ℝ → ℂ) (a : ℝ)
    (p : Bool × Σ k : ℕ, LegData ι k) : Op V q :=
  (-Complex.I * kernelMoment ν a p.1 p.2.1 (legDeg p.2.2) * legCoef' p.1 a p.2.2) •
    G.legOp h kS Z P 1 (-(timeSign p.1 * a)) p.2.2

/-- **The generator of a step is an entire function of the coupling**, as a sum over legs. The degree of a leg
is the number of its insertions. -/
theorem Terms.hasSum_stepGen_legs (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P)
    (hP : P.IsHermitian) {ν : ℝ → ℂ} (hν : RapidKernel ν) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    HasSum (fun p : Bool × Σ k : ℕ, LegData ι k => (w : ℂ) ^ legIns p.2.2 • G.stepLeg h kS Z P ν a p)
      (stepGen ν (∑ i, h i) P w) := by
  have h1 := (hh.hasSum_flowGen_legs hb kS hPZ hP hν ha w).const_smul (-Complex.I)
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h1
  refine h1.congr_fun fun p => ?_
  rw [stepLeg, legOp_eq_pow w, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- **The weights of the legs in the generator of a step.** Let `β a` be a bound for twice the mass of the
events of one step at the coupling one. -/
theorem Terms.stepLeg_weight_le (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P) {N : ℕ}
    (hZ : #(G.reach (suzuki Λ kS) Z) ≤ N) {ν : ℝ → ℂ} (hν : RapidKernel ν) {θ η a β : ℝ} (hθ : 0 ≤ θ)
    (hη : 0 ≤ η) (ha : 0 < a) (hβ : 0 ≤ β) (hm : 2 * G.eventMass h kS Z P 1 θ η a ≤ β * a) (k₀ : ℕ) :
    Summable (fun p : Bool × Σ k : ℕ, LegData ι k =>
      if k₀ ≤ p.2.1 then ‖G.stepLeg h kS Z P ν a p‖ * θ ^ legRes p.2.2 * η ^ legIns p.2.2 else 0) ∧
    ∑' p : Bool × Σ k : ℕ, LegData ι k,
      (if k₀ ≤ p.2.1 then ‖G.stepLeg h kS Z P ν a p‖ * θ ^ legRes p.2.2 * η ^ legIns p.2.2 else 0) ≤
      tailConst * (2 * (a + 5) * ‖P‖ *
        Real.exp (2 * (suzuki Λ kS).total * N * b * a + β * a + β * Real.log (5 * β + 1)) *
          Real.exp (-(1 / 5) * Real.exp (k₀ * a))) := by
  obtain ⟨h1, h2⟩ := hh.flowWeight_le hb kS hPZ 1 hZ hθ hη ha hβ hm k₀
  have h3 (p : Bool × Σ k : ℕ, LegData ι k) :
      ‖G.stepLeg h kS Z P ν a p‖ * θ ^ legRes p.2.2 * η ^ legIns p.2.2 ≤
        tailConst * G.flowWeight h kS Z P 1 θ η a p := by
    have h4 : ‖G.stepLeg h kS Z P ν a p‖ ≤ tailConst * momentWeight a p.2.1 (legDeg p.2.2) *
        (‖legCoef' p.1 a p.2.2‖ * ‖G.legOp h kS Z P 1 (-(timeSign p.1 * a)) p.2.2‖) := by
      rw [stepLeg, norm_smul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_kernelMoment_le_strong hν ha.le _ _ _) (by positivity)
    calc _ ≤ tailConst * momentWeight a p.2.1 (legDeg p.2.2) *
          (‖legCoef' p.1 a p.2.2‖ * ‖G.legOp h kS Z P 1 (-(timeSign p.1 * a)) p.2.2‖) *
            θ ^ legRes p.2.2 * η ^ legIns p.2.2 := by gcongr
      _ = _ := by rw [flowWeight]; ring
  have h5 := h1.mul_left tailConst
  have h6 (p : Bool × Σ k : ℕ, LegData ι k) :
      (if k₀ ≤ p.2.1 then ‖G.stepLeg h kS Z P ν a p‖ * θ ^ legRes p.2.2 * η ^ legIns p.2.2 else 0) ≤
        tailConst * if k₀ ≤ p.2.1 then G.flowWeight h kS Z P 1 θ η a p else 0 := by
    split_ifs
    · exact h3 p
    · rw [mul_zero]
  have h7 := Summable.of_nonneg_of_le (fun p => by
    split_ifs
    · positivity
    · exact le_rfl) h6 h5
  refine ⟨h7, (h7.tsum_le_tsum h6 h5).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h2 tailConst_pos.le

/-- The legs are absolutely summable for every radius of the coupling. This is the hypothesis for the Dyson
series of the step. -/
theorem Terms.summable_stepLeg (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P) {ν : ℝ → ℂ}
    (hν : RapidKernel ν) {a : ℝ} (ha : 0 < a) (ρ : ℝ) :
    Summable fun p : Bool × Σ k : ℕ, LegData ι k => ‖G.stepLeg h kS Z P ν a p‖ * ρ ^ legIns p.2.2 := by
  have h1 := (hh.stepLeg_weight_le hb kS hPZ le_rfl hν (θ := 1) (η := |ρ|) zero_le_one (abs_nonneg ρ) ha
    (β := |2 * G.eventMass h kS Z P 1 1 |ρ| a / a|) (abs_nonneg _) (by
      calc 2 * G.eventMass h kS Z P 1 1 |ρ| a = 2 * G.eventMass h kS Z P 1 1 |ρ| a / a * a := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) ha.le) 0).1
  refine Summable.of_norm (h1.congr fun p => ?_)
  rw [if_pos (Nat.zero_le _), one_pow, mul_one, norm_mul, norm_norm, norm_pow, Real.norm_eq_abs]

/-- The generator of a step in the form of `IntervalDyson.lean`. -/
theorem Terms.stepGen_eq_gen (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P)
    (hP : P.IsHermitian) {ν : ℝ → ℂ} (hν : RapidKernel ν) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    stepGen ν (∑ i, h i) P w = IntervalDyson.gen
      (fun p : Bool × Σ k : ℕ, LegData ι k => legIns p.2.2) (G.stepLeg h kS Z P ν a) w := by
  rw [← (hh.hasSum_stepGen_legs hb kS hPZ hP hν ha w).tsum_eq, IntervalDyson.gen]
  refine tsum_congr fun p => ?_
  rw [← Complex.ofReal_pow]
  exact Complex.coe_smul _ _

/-- **The mass of the events, explicit.** With `x = 2 σ N b a` it is at most `β a / 2` for
`β = 2 e^x (θ (∑ ‖h_i‖) (1 + σ) x ^ (2 k + 2) + η |w| ‖P‖)`. -/
theorem Terms.two_mul_eventMass_le (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (w : ℝ) {N : ℕ}
    (hN : ∀ i, #(G.reach (suzuki Λ kS) (G.supp i)) ≤ N) (hZ : #(G.reach (suzuki Λ kS) Z) ≤ N) {θ η a x : ℝ}
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hx : 2 * (suzuki Λ kS).total * N * b * a = x) :
    2 * G.eventMass h kS Z P w θ η a ≤ 2 * Real.exp x * (θ * ((∑ i, ‖h i‖) * (1 + (suzuki Λ kS).total)) *
      x ^ (2 * kS + 2) + η * (|w| * ‖P‖)) * a := by
  have h1 := hh.mass_events_le hb kS (P := P) w hN hZ hθ hη ha hx
  rw [eventMass]
  linarith

end TermLabels

end GibbsDepth
