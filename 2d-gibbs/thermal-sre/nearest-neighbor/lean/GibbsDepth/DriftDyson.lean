import GibbsDepth.IntervalDyson
import GibbsDepth.FrameSteps
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The conjugation by the drift as a sum over words of events

Let `W' = i G(s) W` and `W(0) = 1` with a Hermitian generator `G(s) = ∑_a s ^ deg a G_a`. The conjugations by
`W(t)` are sums of nested commutators over all words of letters, with the coefficients of
`IntervalDyson.lean`.

* `DriftDyson.hasSum_conj_backward`: `W(t)† Y W(t)`, where the earliest letter is outermost. The proof uses
  the superoperators `Y ↦ W(s)† Y W(s)`. They solve an equation with the generator `-i [G(s), ·]` on the
  right (`DriftDyson.hasSum_mul_right`).
* `DriftDyson.hasSum_conj_forward`: `W(t) Y W(t)†`, where the latest letter is outermost.
* `DriftDyson.norm_conj_words`: the sum of the norms is at most `exp (2 ∫ ∑ ‖G_a‖ s ^ deg a) ‖Y‖`.
* `TermLabels.Terms.hasSum_drift_conj`: the words of events for the drift of `ResidualGenerator.lean`, and
  `TermLabels.Terms.hasSum_evo_neg`: one step of the evolution. `TermLabels.Terms.norm_drift_words` bounds
  the norms, and `TermLabels.Terms.mass_events_le` bounds the mass of the events.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Topology

namespace GibbsDepth


namespace DriftDyson
open IntervalDyson

/-! ### Right multiplication -/

section Right
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] {α : Type*} {deg : α → ℕ} {D : α → 𝔹}

theorem act_mul_right (l : List α) (x : 𝔹) :
    act (fun a => (ContinuousLinearMap.mul ℝ 𝔹).flip (D a)) l x = x * (l.map D).prod := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [act_concat, ih, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ← mul_assoc]
    rfl

/-- **The solution of `X' = X D(s)`** in a Banach algebra as a sum over words, the earliest letter first. -/
theorem hasSum_mul_right [CompleteSpace 𝔹] [Countable α] (hD : ∀ ρ : ℝ, Summable fun a => ‖D a‖ * ρ ^ deg a)
    {X : ℝ → 𝔹} (hX : ∀ s, HasDerivAt X (X s * gen deg D s) s) (t : ℝ) :
    HasSum (fun l : List α => coef deg t l • (X 0 * (l.map D).prod)) (X t) := by
  have h1 := hasSum_words (summable_map hD (ContinuousLinearMap.mul ℝ 𝔹).flip) (X := X) (fun s => by
    rw [map_gen hD (ContinuousLinearMap.mul ℝ 𝔹).flip s]
    exact hX s) t
  simpa only [act_mul_right] using h1

end Right

/-! ### The equation in the space of the superoperators -/

section Algebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The commutator `Y ↦ [A, Y]`, as a continuous linear map of `A`. -/
def adR : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip

theorem adR_apply (A Y : 𝔸) : adR A Y = A * Y - Y * A := rfl

variable {α : Type*} {deg : α → ℕ} {D : α → 𝔸}

/-- The product of the commutators of a word. The first letter is outermost. -/
theorem prod_adR (l : List α) (Y : 𝔸) :
    (l.map fun a => adR (D a)).prod Y = nestedComm (l.map D).reverse Y := by
  induction l using List.reverseRecOn generalizing Y with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ContinuousLinearMap.mul_apply, ih, adR_apply, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, nestedComm_cons]

/-- The maps `Y ↦ V(s) Y W(s)` for `V' = V A` and `W' = -A W`. -/
theorem hasDerivAt_conj {V W : ℝ → 𝔸} {A : 𝔸} {s : ℝ} (hV : HasDerivAt V (V s * A) s)
    (hW : HasDerivAt W (-(A * W s)) s) :
    HasDerivAt (fun s => ContinuousLinearMap.mulLeftRight ℝ 𝔸 (V s) (W s))
      (ContinuousLinearMap.mulLeftRight ℝ 𝔸 (V s) (W s) * adR A) s := by
  have h2 := (ContinuousLinearMap.mulLeftRight ℝ 𝔸).hasDerivAt_of_bilinear (fun _ => hV) fun _ => hW
  have h3 : ContinuousLinearMap.mulLeftRight ℝ 𝔸 (V s) (-(A * W s)) +
      ContinuousLinearMap.mulLeftRight ℝ 𝔸 (V s * A) (W s) =
      ContinuousLinearMap.mulLeftRight ℝ 𝔸 (V s) (W s) * adR A := by
    refine ContinuousLinearMap.ext fun Y => ?_
    change V s * Y * -(A * W s) + V s * A * Y * W s = V s * (A * Y - Y * A) * W s
    noncomm_ring
  exact h3 ▸ h2

variable [CompleteSpace 𝔸] [Countable α]

/-- **The conjugation by the solutions of `V' = V D(s)` and `W' = -D(s) W`** is a sum of nested commutators
over all words. The earliest letter of a word is outermost. -/
theorem hasSum_conj (hD : ∀ ρ : ℝ, Summable fun a => ‖D a‖ * ρ ^ deg a) {V W : ℝ → 𝔸} (hV0 : V 0 = 1)
    (hW0 : W 0 = 1) (hV : ∀ s, HasDerivAt V (V s * gen deg D s) s)
    (hW : ∀ s, HasDerivAt W (-(gen deg D s * W s)) s) (t : ℝ) (Y : 𝔸) :
    HasSum (fun l : List α => coef deg t l • nestedComm (l.map D).reverse Y) (V t * Y * W t) := by
  have h1 : ∀ s, HasDerivAt (fun s => ContinuousLinearMap.mulLeftRight ℝ 𝔸 (V s) (W s))
      (ContinuousLinearMap.mulLeftRight ℝ 𝔸 (V s) (W s) * gen deg (fun a => adR (D a)) s) s := fun s => by
    rw [map_gen hD adR s]
    exact hasDerivAt_conj (hV s) (hW s)
  have h2 := hasSum_mul_right (summable_map hD adR) h1 t
  have h3 := (ContinuousLinearMap.apply ℝ 𝔸 Y).hasSum h2
  refine h3.congr_fun fun l => ?_
  change _ = coef deg t l •
    (ContinuousLinearMap.mulLeftRight ℝ 𝔸 (V 0) (W 0)) ((l.map fun a => adR (D a)).prod Y)
  rw [prod_adR, ContinuousLinearMap.mulLeftRight_apply, hV0, hW0, one_mul, mul_one]

/-- The other order: `U(t) Y V(t)` for `U' = D(s) U` and `V' = -V D(s)`. The latest letter is outermost. -/
theorem hasSum_conj' (hD : ∀ ρ : ℝ, Summable fun a => ‖D a‖ * ρ ^ deg a) {U V : ℝ → 𝔸} (hU0 : U 0 = 1)
    (hV0 : V 0 = 1) (hU : ∀ s, HasDerivAt U (gen deg D s * U s) s)
    (hV : ∀ s, HasDerivAt V (-(V s * gen deg D s)) s) (t : ℝ) (Y : 𝔸) :
    HasSum (fun l : List α => coef deg t l • nestedComm (l.map D) Y) (U t * Y * V t) := by
  have h1 : ∀ s, HasDerivAt (fun s => U s * Y * V s)
      (gen deg (fun a => adR (D a)) s (U s * Y * V s)) s := fun s => by
    rw [map_gen hD adR s]
    refine (((hU s).mul_const Y).mul (hV s)).congr_deriv ?_
    change gen deg D s * U s * Y * V s + U s * Y * -(V s * gen deg D s) =
      gen deg D s * (U s * Y * V s) - U s * Y * V s * gen deg D s
    noncomm_ring
  have h2 := hasSum_words (summable_map hD adR) h1 t
  have h3 (l : List α) (x : 𝔸) : act (fun a => adR (D a)) l x = nestedComm (l.map D) x := by
    induction l generalizing x with
    | nil => rfl
    | cons a l ih => exact ih _
  simpa only [h3, hU0, hV0, one_mul, mul_one] using h2

end Algebra

/-! ### Matrices with Hermitian generators -/

section Matrices
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The norm of a nested commutator. -/
theorem norm_nestedComm_le (l : List (Matrix n n ℂ)) (Y : Matrix n n ℂ) :
    ‖nestedComm l Y‖ ≤ (l.map fun g => 2 * ‖g‖).prod * ‖Y‖ := by
  induction l generalizing Y with
  | nil => simp
  | cons g l ih =>
    have h0 : 0 ≤ (l.map fun g => 2 * ‖g‖).prod := List.prod_nonneg fun x hx => by
      obtain ⟨g', -, rfl⟩ := List.mem_map.mp hx
      positivity
    have h1 : ‖g * Y - Y * g‖ ≤ 2 * ‖g‖ * ‖Y‖ := by
      calc ‖g * Y - Y * g‖ ≤ ‖g * Y‖ + ‖Y * g‖ := norm_sub_le _ _
        _ ≤ ‖g‖ * ‖Y‖ + ‖Y‖ * ‖g‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = _ := by ring
    rw [nestedComm_cons, List.map_cons, List.prod_cons]
    exact (ih _).trans ((mul_le_mul_of_nonneg_left h1 h0).trans_eq (by ring))

theorem nestedComm_map_smul (c : ℂ) (l : List (Matrix n n ℂ)) (Y : Matrix n n ℂ) :
    nestedComm (l.map (c • ·)) Y = c ^ l.length • nestedComm l Y := by
  induction l generalizing Y with
  | nil => simp
  | cons g l ih =>
    rw [List.map_cons, nestedComm_cons, ih, nestedComm_cons, List.length_cons, pow_succ, ← smul_smul,
      ← nestedComm_smul (c := c), Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]

variable {α : Type*} {deg : α → ℕ} {G : α → Matrix n n ℂ}

theorem gen_isHermitian (hH : ∀ a, (G a).IsHermitian) (s : ℝ) : (gen deg G s).IsHermitian := by
  rw [IsHermitian, gen, conjTranspose_tsum]
  refine tsum_congr fun a => ?_
  rw [← Complex.coe_smul, conjTranspose_smul, (hH a).eq, Complex.star_def, Complex.conj_ofReal]

/-- The generator in the complex form. -/
theorem gen_eq_tsum (s : ℝ) : gen deg G s = ∑' a, ((s ^ deg a : ℝ) : ℂ) • G a :=
  tsum_congr fun _ => (Complex.coe_smul _ _).symm

theorem gen_smul (hG : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) (c : ℂ) (s : ℝ) :
    gen deg (fun a => c • G a) s = c • gen deg G s := by
  refine ((hasSum_gen hG s).const_smul c).tsum_eq.symm ▸ tsum_congr fun _ => ?_
  exact smul_comm _ _ _

variable [Countable α]

/-- **The conjugation by the rest, the latest event first.** Let `W' = i G(s) W` and `W(0) = 1` with a
Hermitian generator `G(s) = ∑_a s ^ deg a G_a`. Then `W(t)† Y W(t)` is the sum of the nested commutators of
all words. The letters of a word are ordered by the time, and the earliest letter is outermost. -/
theorem hasSum_conj_backward (deg : α → ℕ) (G : α → Matrix n n ℂ)
    (hG : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) (hH : ∀ a, (G a).IsHermitian) {W : ℝ → Matrix n n ℂ}
    (hW0 : W 0 = 1)
    (hW : ∀ s, HasDerivAt W (Complex.I • ((∑' a, ((s ^ deg a : ℝ) : ℂ) • G a) * W s)) s) (t : ℝ)
    (Y : Matrix n n ℂ) :
    HasSum (fun l : List α => ((-Complex.I) ^ l.length * (coef deg t l : ℂ)) • nestedComm (l.map G).reverse Y)
      ((W t)ᴴ * Y * W t) := by
  have hD : ∀ ρ : ℝ, Summable fun a => ‖(-Complex.I) • G a‖ * ρ ^ deg a := fun ρ => (hG ρ).congr fun a => by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h1 := hasSum_conj (V := fun s => (W s)ᴴ) (W := W) hD (by simp only [hW0, conjTranspose_one]) hW0
    (fun s => by
    have h2 := (hW s).star
    rw [← gen_eq_tsum, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_mul,
      (gen_isHermitian hH s).eq, Complex.star_def, Complex.conj_I, ← Matrix.mul_smul] at h2
    rw [gen_smul hG]
    exact h2) (fun s => by
    have h2 := hW s
    rw [← gen_eq_tsum] at h2
    refine h2.congr_deriv ?_
    rw [gen_smul hG, Matrix.smul_mul, neg_smul]
    exact (neg_neg _).symm) t Y
  refine h1.congr_fun fun l => ?_
  have h3 : (l.map fun a => (-Complex.I) • G a).reverse = (l.map G).reverse.map ((-Complex.I) • ·) := by
    rw [List.map_reverse, List.map_map]
    rfl
  rw [h3, nestedComm_map_smul, List.length_reverse, List.length_map, mul_comm, ← smul_smul, Complex.coe_smul]

/-- **The conjugation in the other order**, `W(t) Y W(t)†`. The latest letter is outermost. -/
theorem hasSum_conj_forward (deg : α → ℕ) (G : α → Matrix n n ℂ)
    (hG : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) (hH : ∀ a, (G a).IsHermitian) {W : ℝ → Matrix n n ℂ}
    (hW0 : W 0 = 1)
    (hW : ∀ s, HasDerivAt W (Complex.I • ((∑' a, ((s ^ deg a : ℝ) : ℂ) • G a) * W s)) s) (t : ℝ)
    (Y : Matrix n n ℂ) :
    HasSum (fun l : List α => (Complex.I ^ l.length * (coef deg t l : ℂ)) • nestedComm (l.map G) Y)
      (W t * Y * (W t)ᴴ) := by
  have hD : ∀ ρ : ℝ, Summable fun a => ‖Complex.I • G a‖ * ρ ^ deg a := fun ρ => (hG ρ).congr fun a => by
    rw [norm_smul, Complex.norm_I, one_mul]
  have h1 := hasSum_conj' (U := W) (V := fun s => (W s)ᴴ) hD hW0 (by simp only [hW0, conjTranspose_one])
    (fun s => by
    have h2 := hW s
    rw [← gen_eq_tsum] at h2
    rw [gen_smul hG, Matrix.smul_mul]
    exact h2) (fun s => by
    have h2 := (hW s).star
    rw [← gen_eq_tsum, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_mul,
      (gen_isHermitian hH s).eq, Complex.star_def, Complex.conj_I, neg_smul, ← Matrix.mul_smul] at h2
    rw [gen_smul hG]
    exact h2) t Y
  refine h1.congr_fun fun l => ?_
  have h3 : (l.map fun a => Complex.I • G a) = (l.map G).map (Complex.I • ·) := by
    rw [List.map_map]
    rfl
  rw [h3, nestedComm_map_smul, List.length_map, mul_comm, ← smul_smul, Complex.coe_smul]

/-- **The sum of the norms of all words**, with either order of the letters. -/
theorem norm_conj_words (hG : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) {c : ℂ} (hc : ‖c‖ = 1)
    (r : Bool) (t : ℝ) (Y : Matrix n n ℂ) :
    Summable (fun l : List α => ‖(c ^ l.length * (coef deg t l : ℂ)) •
      nestedComm (if r then (l.map G).reverse else l.map G) Y‖) ∧
    ∑' l : List α, ‖(c ^ l.length * (coef deg t l : ℂ)) •
      nestedComm (if r then (l.map G).reverse else l.map G) Y‖ ≤
        Real.exp (2 * mass deg (fun a => ‖G a‖) |t|) * ‖Y‖ := by
  have h1 := norm_all_words (deg := deg) (ℓ := fun a => 2 * ‖G a‖)
    (v := fun l : List α => c ^ l.length • nestedComm (if r then (l.map G).reverse else l.map G) Y) (C := ‖Y‖)
    (fun a => by positivity) (fun ρ => ((hG ρ).mul_left 2).congr fun a => (mul_assoc _ _ _).symm) (fun l => by
      rw [norm_smul, norm_pow, hc, one_pow, one_mul]
      refine (norm_nestedComm_le _ Y).trans (le_of_eq ?_)
      cases r
      · simp only [Bool.false_eq_true, if_false, List.map_map]
        rfl
      · simp only [if_true, List.map_reverse, List.prod_reverse, List.map_map]
        rfl) t
  have h2 : mass deg (fun a => 2 * ‖G a‖) |t| = 2 * mass deg (fun a => ‖G a‖) |t| := by
    rw [mass, mass, ← tsum_mul_left]
    exact tsum_congr fun a => mul_assoc _ _ _
  rw [h2] at h1
  have h3 (l : List α) : (c ^ l.length * (coef deg t l : ℂ)) •
      nestedComm (if r then (l.map G).reverse else l.map G) Y =
      coef deg t l • c ^ l.length • nestedComm (if r then (l.map G).reverse else l.map G) Y := by
    rw [mul_comm, ← smul_smul, Complex.coe_smul]
    rfl
  simpa only [h3] using h1

end Matrices
end DriftDyson

/-! ### The drift of the frame -/

namespace TermLabels
open IntervalDyson DriftDyson

section Drift
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} {G : TermLabels V ι Λ}
  {h : ι → Op V q} {b : ℝ} {Z : Finset V} {P : Op V q}

/-- **The drift as a sum over words of events.** For `K = ∑_i h_i + w P` and the rest
`W(t) = S(t)† exp (i t K)` of the product formula, `W(t)† Y W(t)` is the sum of the nested commutators of `Y`
with the events of all words. The events of a word are ordered by the time, and the earliest event is
outermost. -/
theorem Terms.hasSum_drift_conj (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (hP : SupportedOn Z P)
    (hP' : P.IsHermitian) (w t : ℝ) (Y : Op V q) :
    HasSum (fun l : List ((ι × ℕ) ⊕ ℕ) => ((-Complex.I) ^ l.length * (coef eventDeg t l : ℂ)) •
        nestedComm (l.map (G.eventOp h k Z P w)).reverse Y)
      ((G.drift h (suzuki Λ k) (∑ i, h i + (w : ℂ) • P) t)ᴴ * Y *
        G.drift h (suzuki Λ k) (∑ i, h i + (w : ℂ) • P) t) := by
  refine DriftDyson.hasSum_conj_backward eventDeg (G.eventOp h k Z P w) (hh.summable_eventOp hb k hP w)
    (hh.isHermitian_eventOp k Z hP' w) (hh.drift_zero _ _) (fun s => ?_) t Y
  have h1 := hh.hasDerivAt_drift_eventGen hb k hP w s
  simpa only [eventGen, Complex.ofReal_pow] using h1

/-- **One step of the evolution**: the conjugation by the product formula, and then the words of events. -/
theorem Terms.hasSum_evo_neg (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (hP : SupportedOn Z P)
    (hP' : P.IsHermitian) (w t : ℝ) (Y : Op V q) :
    HasSum (fun l : List ((ι × ℕ) ⊕ ℕ) => ((-Complex.I) ^ l.length * (coef eventDeg t l : ℂ)) •
        nestedComm (l.map (G.eventOp h k Z P w)).reverse
          ((G.frame h (suzuki Λ k) t)ᴴ * Y * G.frame h (suzuki Λ k) t))
      (evo (∑ i, h i + (w : ℂ) • P) (-t) Y) := by
  rw [hh.evo_neg_eq_add (suzuki Λ k) hP' w t Y]
  exact hh.hasSum_drift_conj hb k hP hP' w t _

/-- The sum of the norms of the words of events. -/
theorem Terms.norm_drift_words (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (hP : SupportedOn Z P) (w t : ℝ)
    (Y : Op V q) :
    Summable (fun l : List ((ι × ℕ) ⊕ ℕ) => ‖((-Complex.I) ^ l.length * (coef eventDeg t l : ℂ)) •
      nestedComm (l.map (G.eventOp h k Z P w)).reverse Y‖) ∧
    ∑' l : List ((ι × ℕ) ⊕ ℕ), ‖((-Complex.I) ^ l.length * (coef eventDeg t l : ℂ)) •
      nestedComm (l.map (G.eventOp h k Z P w)).reverse Y‖ ≤
        Real.exp (2 * mass eventDeg (fun e => ‖G.eventOp h k Z P w e‖) |t|) * ‖Y‖ :=
  norm_conj_words (hh.summable_eventOp hb k hP w) (by rw [norm_neg, Complex.norm_I]) true t Y

/-- The tail of the exponential series from the order `p` on. -/
theorem hasSum_exp_tail (x : ℝ) (p : ℕ) :
    HasSum (fun m => if m < p then 0 else x ^ p * (x ^ (m - p) / (m - p).factorial))
      (x ^ p * Real.exp x) := by
  have h1 : HasSum (fun m : ℕ => x ^ p * (x ^ m / m.factorial)) (x ^ p * Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial x).hasSum.mul_left _
  refine (hasSum_nat_add_iff' p).mp ?_
  rw [sum_eq_zero fun m hm => if_pos (mem_range.mp hm), sub_zero]
  refine h1.congr_fun fun m => ?_
  rw [if_neg (by omega), Nat.add_sub_cancel]

theorem pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) {p m : ℕ} (h : p ≤ m) :
    x ^ m / m.factorial ≤ x ^ p * (x ^ (m - p) / (m - p).factorial) := by
  rw [← mul_div_assoc, ← pow_add, Nat.add_sub_cancel' h]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (Nat.sub_le m p))

/-- **The mass of the events in one step** of length `a`, with a weight `θ` for every event of the residual
generator and a weight `η` for every insertion of `w P`. With `x = C b a` it is at most
`a e^x (θ C' x ^ p ∑ ‖h_i‖ + η |w| ‖P‖)` for the order `p = 2 k + 2`. -/
theorem Terms.mass_events_le (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (w : ℝ) {N : ℕ}
    (hN : ∀ i, #(G.reach (suzuki Λ k) (G.supp i)) ≤ N) (hZ : #(G.reach (suzuki Λ k) Z) ≤ N) {θ η a x : ℝ}
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hx : 2 * (suzuki Λ k).total * N * b * a = x) :
    mass eventDeg (fun e => Sum.elim (fun _ => θ) (fun _ => η) e * ‖G.eventOp h k Z P w e‖) a ≤
      a * Real.exp x *
        (θ * ((∑ i, ‖h i‖) * (1 + (suzuki Λ k).total)) * x ^ (2 * k + 2) + η * (|w| * ‖P‖)) := by
  set σ := (suzuki Λ k).total with hσ
  have hσ0 : 0 ≤ σ := (suzuki Λ k).total_nonneg
  have hx0 : 0 ≤ x := by rw [← hx]; positivity
  have hpow (m : ℕ) : (2 * σ * N * b) ^ m / m.factorial * (a ^ (m + 1) / (m + 1)) ≤
      a * (x ^ m / m.factorial) := by
    calc (2 * σ * N * b) ^ m / m.factorial * (a ^ (m + 1) / (m + 1))
        ≤ (2 * σ * N * b) ^ m / m.factorial * a ^ (m + 1) := by
          refine mul_le_mul_of_nonneg_left (div_le_self (by positivity) ?_) (by positivity)
          linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      _ = _ := by rw [← hx, mul_pow, pow_succ]; ring
  -- the majorant
  let g : (ι × ℕ) ⊕ ℕ → ℝ := Sum.elim
    (fun e => θ * (‖h e.1‖ * (1 + σ)) * a *
      if e.2 < 2 * k + 2 then 0 else
        x ^ (2 * k + 2) * (x ^ (e.2 - (2 * k + 2)) / (e.2 - (2 * k + 2)).factorial))
    fun m => η * (|w| * ‖P‖) * a * (x ^ m / m.factorial)
  have hg1 : HasSum (g ∘ Sum.inl) (∑ i, θ * (‖h i‖ * (1 + σ)) * a * (x ^ (2 * k + 2) * Real.exp x)) := by
    have h1 (i : ι) := (hasSum_exp_tail x (2 * k + 2)).mul_left (θ * (‖h i‖ * (1 + σ)) * a)
    have h2 : Summable (g ∘ Sum.inl) := (summable_prod_of_nonneg fun e => by
      change 0 ≤ θ * (‖h e.1‖ * (1 + σ)) * a * _
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact le_rfl
      · positivity).mpr ⟨fun i => (h1 i).summable, Summable.of_finite⟩
    have h3 := h2.hasSum
    rw [h2.tsum_prod, tsum_fintype] at h3
    have e : ∑ i, ∑' m, (g ∘ Sum.inl) (i, m) =
        ∑ i, θ * (‖h i‖ * (1 + σ)) * a * (x ^ (2 * k + 2) * Real.exp x) :=
      sum_congr rfl fun i _ => (h1 i).tsum_eq
    rwa [e] at h3
  have hg2 : HasSum (g ∘ Sum.inr) (η * (|w| * ‖P‖) * a * Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial x).hasSum.mul_left _
  have hg := HasSum.sum hg1 hg2
  -- the comparison
  have hle (e : (ι × ℕ) ⊕ ℕ) : 0 ≤ Sum.elim (fun _ => θ) (fun _ => η) e * ‖G.eventOp h k Z P w e‖ *
      (a ^ (eventDeg e + 1) / (eventDeg e + 1)) ∧
      Sum.elim (fun _ => θ) (fun _ => η) e * ‖G.eventOp h k Z P w e‖ *
        (a ^ (eventDeg e + 1) / (eventDeg e + 1)) ≤ g e := by
    rcases e with ⟨i, m⟩ | m
    · refine ⟨by simp only [Sum.elim_inl]; positivity, ?_⟩
      simp only [Sum.elim_inl, eventOp_inl, eventDeg_inl, g]
      split_ifs with hm
      · rw [resid_of_lt hm, norm_zero, mul_zero, zero_mul, mul_zero]
      · calc θ * ‖G.resid h k i m‖ * (a ^ (m + 1) / (m + 1))
            ≤ θ * (‖h i‖ * (1 + σ) * ((2 * σ * N * b) ^ m / m.factorial)) * (a ^ (m + 1) / (m + 1)) := by
              gcongr
              exact hh.norm_resid_le hb (hN i) m
          _ = θ * (‖h i‖ * (1 + σ)) * ((2 * σ * N * b) ^ m / m.factorial * (a ^ (m + 1) / (m + 1))) := by ring
          _ ≤ θ * (‖h i‖ * (1 + σ)) * (a * (x ^ (2 * k + 2) *
              (x ^ (m - (2 * k + 2)) / (m - (2 * k + 2)).factorial))) := by
              refine mul_le_mul_of_nonneg_left ((hpow m).trans ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left (pow_div_factorial_le hx0 (not_lt.mp hm)) ha
          _ = _ := by ring
    · refine ⟨by simp only [Sum.elim_inr]; positivity, ?_⟩
      simp only [Sum.elim_inr, eventOp_inr, eventDeg_inr, g]
      calc η * ‖(w : ℂ) • G.frameCoeff h (suzuki Λ k) Z P m‖ * (a ^ (m + 1) / (m + 1))
          ≤ η * (|w| * (‖P‖ * ((2 * σ * N * b) ^ m / m.factorial))) * (a ^ (m + 1) / (m + 1)) := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            gcongr
            exact hh.norm_frameCoeff_le hb hZ P m
        _ = η * (|w| * ‖P‖) * ((2 * σ * N * b) ^ m / m.factorial * (a ^ (m + 1) / (m + 1))) := by ring
        _ ≤ η * (|w| * ‖P‖) * (a * (x ^ m / m.factorial)) :=
            mul_le_mul_of_nonneg_left (hpow m) (by positivity)
        _ = _ := by ring
  have hs : Summable fun e => Sum.elim (fun _ => θ) (fun _ => η) e * ‖G.eventOp h k Z P w e‖ *
      (a ^ (eventDeg e + 1) / (eventDeg e + 1)) :=
    Summable.of_nonneg_of_le (fun e => (hle e).1) (fun e => (hle e).2) hg.summable
  refine (hasSum_le (fun e => (hle e).2) hs.hasSum hg).trans (le_of_eq ?_)
  rw [← sum_mul, ← sum_mul, ← mul_sum, ← sum_mul]
  ring

end Drift
end TermLabels
end GibbsDepth
