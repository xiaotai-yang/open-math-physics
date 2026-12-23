import LocalExpectations.RandomChoices

/-!
# Lemma 3 with a lower bound for the probabilities

The random numbers of Lemma 3 come from independent choices of letters from a finite alphabet with a law `p`.
RandomChoices.lean shows that all probabilities are positive. The explicit temperature dependence of Theorem 1
needs a quantitative version: every probability is at least `exp (-(d + l + 10)^8)`. This file proves it. So
the number of letters is at most `exp ((d + l + 10)^8)`, `card_letters_le`.

* `random_choices_vertices_sized`, `random_choices_edges_sized`: Lemma 3 with this bound. The bound does not
  depend on the mean `lam` of the random numbers.
* `exists_boxChoices_sized`: the general version, for a finite set `T` of positions at every vertex and any
  separation `W`. Every probability is at least `signBase #T W ^ (#T (12 (d + W))^3)`.
* `separated_signs_width_sized`: Lemma 14 of `GibbsDepth` with a lower bound for the weights.

**The proof.** In the proof of Lemma 14 a letter is a pair of a collection `P` of separated groups of
positions and of signs `s`. Its weight is the product of three factors:
* the coefficient of the collection in the polymer expansion. It is at least `(3 λ / 4)^n` for `n` positions,
  where `λ = 1 / (1000 (κ + 1) (2 W + 1)^2)`. The reason is that one more position multiplies the sum over the
  collections by at least `3/4` (`polymerCoef_ge`);
* the uniform weight `2^(-n)` of the signs;
* one factor `1 + v_S ∏ s_i` for every group `S`. The biases `v_S` are at most `e / 4 < 7/10`
  (`bias_le_of_nonempty`), so each factor is at least `3/10`.

Hence no weight is zero, and all weights are at least `(λ / 9)^n` (`weight_ge`). The law `p` is a product of
such laws, one for every torus of a size up to `12 (d + W)`.
-/

noncomputable section
open Finset GibbsDepth GibbsDepth.Assembly

namespace LocalExpectations
namespace RandomChoices

/-! ### Lower bounds for the weights of the signs -/

section Weights
open SeparatedSigns
variable {I : Type*} [Fintype I] [DecidableEq I] {G : SimpleGraph I} [DecidableRel G.Adj]

/-- The coefficient of a collection of separated groups is at least `(3 λ / 4)^n` for `n` positions. -/
theorem polymerCoef_ge {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1 / (1000 * d)) {P : Finset (Finset I)} (hP : Compatible G P) :
    (lam * (3 / 4)) ^ Fintype.card I ≤ polymerCoef G lam univ P := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam1 : lam ≤ 1 := h1.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  rw [polymerCoef, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (prod_nonneg fun S _ => pow_nonneg h0.le _)
  · -- the groups are disjoint
    have h2 : ∏ S ∈ P, lam ^ #S = lam ^ #(P.biUnion id) := by
      rw [prod_pow_eq_pow_sum, card_biUnion (t := id) fun S hS T hT hne => (hP.2 S hS T hT hne).1]
      rfl
    rw [h2]
    exact pow_le_pow_of_le_one h0.le hlam1 (card_le_univ _)
  · -- the sum over the collections, position by position
    have ha : ∀ S : Finset I, |-lam ^ #S| ≤ lam ^ #S := fun S => by
      rw [abs_neg, abs_of_nonneg (pow_nonneg h0.le _)]
    have hq : (3 / 4 : ℝ) ≤ 1 - 1 / (2 * d) := by
      have h3 : 1 / (2 * (d : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have h4 := pow_mul_le_of_erase (Z := polymerSum G fun S => -lam ^ #S) (q := 3 / 4) (by norm_num)
      (empty_subset (univ \ closedNbhd G (P.biUnion id))) fun F _ v hv =>
        (mul_le_mul_of_nonneg_right hq (polymerSum_pos_and hd hdeg h0 h1 ha (F.erase v)).1.le).trans
          ((polymerSum_pos_and hd hdeg h0 h1 ha F).2 v hv)
    rw [sdiff_empty, polymerSum_empty, mul_one] at h4
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_univ _)).trans h4

omit [Fintype I] in
/-- The biases of the signs are at most `7/10`. This is the proof of `SeparatedSigns.bias_le`, with the factor
`e / 4` for one position of the group. -/
theorem bias_le_of_nonempty {ζ lam : ℝ} (hζ : 0 < ζ) (hlam : 0 < lam) {ε : I → ℝ} (hε0 : ∀ i, 0 ≤ ε i)
    (hε1 : ∀ i, ε i ≤ lam * (1 / 4)) {W D : ℕ} (hW : 1 ≤ W) (hD : 2 * W * Real.log (1 / ζ) ≤ D)
    {S M : Finset I} (hS : S.Nonempty) (hM : D * #(S ∩ M) ≤ 2 * W * #S) :
    (lam ^ #S)⁻¹ * ∏ i ∈ S, ε i ≤ 7 / 10 * ∏ i ∈ S, if i ∈ M then ζ else 1 := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have h1 : ∏ i ∈ S, ε i ≤ lam ^ #S * (1 / 4) ^ #S := by
    rw [← mul_pow, ← prod_const]
    exact prod_le_prod (fun i _ => hε0 i) fun i _ => hε1 i
  have h2 : (∏ i ∈ S, if i ∈ M then ζ else 1) = ζ ^ #(S ∩ M) := by
    rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter]
  have h3 : (#(S ∩ M) : ℝ) * Real.log (1 / ζ) ≤ #S := by
    have h4 : (D : ℝ) * #(S ∩ M) ≤ 2 * W * #S := by exact_mod_cast hM
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * W)
    calc (2 * W : ℝ) * (#(S ∩ M) * Real.log (1 / ζ)) = 2 * W * Real.log (1 / ζ) * #(S ∩ M) := by ring
      _ ≤ D * #(S ∩ M) := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)
      _ ≤ _ := h4
  have h5 : Real.exp (-(#S : ℝ)) ≤ ζ ^ #(S ∩ M) := by
    have h6 : ζ ^ #(S ∩ M) = Real.exp (-(#(S ∩ M) * Real.log (1 / ζ))) := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hζ]
    rw [h6]
    exact Real.exp_le_exp.mpr (neg_le_neg h3)
  have h7 : (1 / 4 : ℝ) ^ #S ≤ 7 / 10 * Real.exp (-(#S : ℝ)) := by
    have h8 : (1 / 4 : ℝ) ^ #S = (1 / 4 * Real.exp 1) ^ #S * Real.exp (-(#S : ℝ)) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one]
    have h9 : 1 / 4 * Real.exp 1 ≤ 7 / 10 := by linarith [Real.exp_one_lt_d9]
    rw [h8]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (pow_le_of_le_one (by positivity) (h9.trans (by norm_num)) hS.card_pos.ne').trans h9
  rw [h2, inv_mul_le_iff₀ (pow_pos hlam _)]
  exact h1.trans (mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left h5 (by norm_num)))
    (pow_nonneg hlam.le _))

/-- **No weight is zero**: every weight is at least `(λ / 9)^n` for `n` positions. -/
theorem weight_ge {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1 / (1000 * d)) {v : Finset I → ℝ} (hv0 : ∀ S, 0 ≤ v S) (hv1 : ∀ S, S.Nonempty → v S ≤ 7 / 10)
    {P : Finset (Finset I)} (hP : Compatible G P) (s : I → Bool) :
    (lam / 9) ^ Fintype.card I ≤ weight G lam v P s := by
  have hne : ∀ S ∈ P, S.Nonempty := fun S hS => (hP.1 S hS).1
  -- the factors of the groups
  have h2 : (3 / 10 : ℝ) ^ Fintype.card I ≤ ∏ S ∈ P, (1 + v S * ∏ i ∈ S, sgn (s i)) := by
    have hcard : #P ≤ Fintype.card I := by
      calc #P = ∑ _S ∈ P, 1 := (card_eq_sum_ones P)
        _ ≤ ∑ S ∈ P, #S := sum_le_sum fun S hS => (hne S hS).card_pos
        _ = #(P.biUnion id) := (card_biUnion (t := id) fun S hS T hT h => (hP.2 S hS T hT h).1).symm
        _ ≤ _ := card_le_univ _
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard).trans ?_
    rw [← prod_const]
    refine prod_le_prod (fun _ _ => by norm_num) fun S hS => ?_
    have h3 : |v S * ∏ i ∈ S, sgn (s i)| ≤ 7 / 10 := by
      rw [abs_mul, abs_prod, prod_congr rfl fun i _ => abs_sgn (s i), prod_const_one, mul_one,
        abs_of_nonneg (hv0 S)]
      exact hv1 S (hne S hS)
    linarith [(abs_le.mp h3).1]
  rw [weight]
  calc (lam / 9) ^ Fintype.card I ≤ (lam * (3 / 4) * 2⁻¹ * (3 / 10)) ^ Fintype.card I :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (lam * (3 / 4)) ^ Fintype.card I * (2 ^ Fintype.card I)⁻¹ * (3 / 10) ^ Fintype.card I := by
        rw [mul_pow, mul_pow, inv_pow]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (polymerCoef_ge hd hdeg h0 h1 hP) (by positivity)) h2
        (by positivity) (mul_nonneg (polymerCoef_pos G hd hdeg h0 h1 univ P).le (by positivity))

end Weights

/-- The lower bound for the weight of a letter, per position. Here `κ` bounds the number of positions at one
vertex, and `W` is the separation of the groups. -/
def signBase (κ W : ℕ) : ℝ := 1 / (9000 * ((κ + 1) * (2 * W + 1) ^ 2))

theorem signBase_pos (κ W : ℕ) : 0 < signBase κ W := by unfold signBase; positivity

theorem signBase_le_one (κ W : ℕ) : signBase κ W ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (by positivity)
  have h1 : (1 : ℝ) ≤ κ + 1 := by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
  have h2 : (1 : ℝ) ≤ (2 * W + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg W : (0 : ℝ) ≤ W)])
  linarith [one_le_mul_of_one_le_of_one_le h1 h2]

section Signs
open SeparatedSigns
variable {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {I : Type*} [Fintype I] [DecidableEq I]

/-- **Lemma 14 of `GibbsDepth` with a lower bound for the weights.** This is `separated_signs_width`, and the
law is the same. For `n` positions, at most `κ` at one vertex, every weight is at least `signBase κ W ^ n`. -/
theorem separated_signs_width_sized {κ W : ℕ} (hW : 1 ≤ W) (pos : I → ZMod N₁ × ZMod N₂)
    (hκ : ∀ p, #{i | pos i = p} ≤ κ) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {ε : I → ℝ} (hε0 : ∀ i, 0 ≤ ε i)
    (hε1 : ∀ i, ε i ≤ 1 / (4000 * ((κ + 1) * (2 * W + 1) ^ 2))) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (t : Fin n → I → ℝ), (∀ j, signBase κ W ^ Fintype.card I ≤ w j) ∧
      (∀ j i, |t j i| ≤ 1) ∧ (∀ A : Finset I, ∑ j, w j * ∏ i ∈ A, t j i = ∏ i ∈ A, ε i) ∧
      ∀ j, ∃ g : I → ℕ, ∀ i i', ζ < |t j i| → ζ < |t j i'| →
        (g i = g i' → supDist (pos i) (pos i') ≤ 2 * ⌈2 * W * Real.log (1 / ζ)⌉₊) ∧
        (g i ≠ g i' → W < supDist (pos i) (pos i')) := by
  classical
  -- the graph and the constants
  set G := proximity pos W with hG
  set d : ℕ := (κ + 1) * (2 * W + 1) ^ 2 with hd
  have hd2 : 2 ≤ d := by
    have h1 : 9 ≤ (2 * W + 1) ^ 2 := by nlinarith
    calc 2 ≤ 1 * 9 := by norm_num
      _ ≤ (κ + 1) * (2 * W + 1) ^ 2 := Nat.mul_le_mul (by omega) h1
  have hdeg : ∀ i, G.degree i ≤ d := fun i =>
    (proximity_degree_le pos hκ W i).trans (Nat.mul_le_mul_right _ (Nat.le_succ κ))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set lam : ℝ := 1 / (1000 * d) with hlam
  have hlam0 : 0 < lam := by positivity
  have hbase : signBase κ W = lam / 9 := by
    rw [signBase, hlam, hd]; push_cast; field_simp; norm_num
  have hεlam : ∀ i, ε i ≤ lam * (1 / 4) := by
    intro i
    refine (hε1 i).trans_eq ?_
    rw [hlam, hd]; push_cast; field_simp; norm_num
  have hlog : 0 < Real.log (1 / ζ) := Real.log_pos (by rw [lt_div_iff₀ hζ0]; linarith)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  set D : ℕ := ⌈2 * W * Real.log (1 / ζ)⌉₊ with hD
  have hD0 : 0 < D := Nat.ceil_pos.mpr (by positivity)
  -- the grid, the sizes and the bias of a component `S`
  choose M b hM hb using fun S : Finset I => exists_grid W hD0 pos S
  set a : Finset I → I → ℝ := fun S i => if i ∈ M S then ζ else 1 with ha
  have ha0 : ∀ S i, 0 < a S i := fun S i => by simp only [ha]; split_ifs <;> linarith
  have ha1 : ∀ S i, a S i ≤ 1 := fun S i => by simp only [ha]; split_ifs <;> linarith
  have haS : ∀ S, 0 < ∏ i ∈ S, a S i := fun S => prod_pos fun i _ => ha0 S i
  set v : Finset I → ℝ := fun S => (lam ^ #S)⁻¹ * (∏ i ∈ S, ε i) / ∏ i ∈ S, a S i with hv
  have hv0 : ∀ S, 0 ≤ v S := fun S => div_nonneg
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg hlam0.le _)) (prod_nonneg fun i _ => hε0 i)) (haS S).le
  have hv1 : ∀ S : Finset I, S.Nonempty → v S ≤ 7 / 10 := fun S hS =>
    (div_le_iff₀ (haS S)).mpr (bias_le_of_nonempty hζ0 hlam0 hε0 hεlam hW (Nat.le_ceil _) hS (hM S))
  set amp : Finset (Finset I) → I → ℝ := fun P i =>
    if i ∈ groupOf P i then a (groupOf P i) i else 0 with hamp
  have hamp1 : ∀ P i, |amp P i| ≤ 1 := by
    intro P i
    simp only [hamp]
    split_ifs
    · rw [abs_of_pos (ha0 _ _)]; exact ha1 _ _
    · simp
  have hampS : ∀ P, Compatible G P → ∀ S ∈ P, v S * ∏ i ∈ S, amp P i = (lam ^ #S)⁻¹ * ∏ i ∈ S, ε i := by
    intro P hP S hS
    have h1 : ∏ i ∈ S, amp P i = ∏ i ∈ S, a S i := by
      refine prod_congr rfl fun i hi => ?_
      simp only [hamp]
      rw [groupOf_eq hP hS hi, if_pos hi]
    rw [h1]
    exact div_mul_cancel₀ _ (haS S).ne'
  -- the measure is indexed by a retained collection and signs
  let J := {P // P ∈ polymers G (univ : Finset I)} × (I → Bool)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let w : J → ℝ := fun j => weight G lam v j.1.1 j.2
  let t : J → I → ℝ := fun j i => sgn (j.2 i) * amp j.1.1 i
  have habs : ∀ j i, |t j i| = |amp j.1.1 i| := fun j i => by
    simp only [t]; rw [abs_mul, abs_sgn, one_mul]
  refine ⟨Fintype.card J, w ∘ e, t ∘ e, fun j => ?_, fun j i => ?_, fun A => ?_, fun j => ?_⟩
  · rw [hbase]
    exact weight_ge hd2 hdeg hlam0 le_rfl hv0 hv1 (mem_polymers.mp (e j).1.2).2 _
  · exact (habs _ _).trans_le (hamp1 _ _)
  · rw [← sum_weight_mul hlam0.ne' hampS A, ← sum_coe_sort (polymers G univ)]
    exact (e.sum_comp fun j => w j * ∏ i ∈ A, t j i).trans (Fintype.sum_prod_type _)
  · -- the exceptional indices are unmarked members of retained components
    obtain ⟨code, hcode⟩ := Countable.exists_injective_nat (Finset I × ℕ × ℕ)
    set P := (e j).1.1
    have hP : Compatible G P := (mem_polymers.mp (e j).1.2).2
    have hexc : ∀ i, ζ < |(t ∘ e) j i| → i ∈ groupOf P i ∧ i ∉ M (groupOf P i) := by
      intro i hi
      have h1 : ζ < |amp P i| := hi.trans_eq (habs (e j) i)
      simp only [hamp] at h1
      split_ifs at h1 with h2
      · refine ⟨h2, fun h3 => ?_⟩
        simp only [ha] at h1
        rw [if_pos h3, abs_of_pos hζ0] at h1
        exact lt_irrefl _ h1
      · rw [abs_zero] at h1
        exact absurd h1 (not_lt.mpr hζ0.le)
    refine ⟨fun i => code (groupOf P i, b (groupOf P i) i), fun i i' hi hi' => ?_⟩
    obtain ⟨h1, h2⟩ := hexc i hi
    obtain ⟨h3, h4⟩ := hexc i' hi'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h5, h6⟩ := Prod.mk.inj (hcode h)
      rw [← h5] at h4 h6
      exact (hb (groupOf P i) i h2 i' h4).1 h6
    · by_cases h5 : groupOf P i = groupOf P i'
      · -- one component, different boxes
        rw [← h5] at h4
        refine (hb (groupOf P i) i h2 i' h4).2 fun h6 => h ?_
        simp only [← h5, h6]
      · -- different components are not adjacent
        have h6 := hP.2 _ (groupOf_mem hP h1) _ (groupOf_mem hP h3) h5
        by_contra h7
        refine h6.2 i h1 i' h3 ⟨fun h8 => ?_, not_lt.mp h7⟩
        exact disjoint_left.mp h6.1 h1 (h8 ▸ h3)

end Signs

/-! ### The law for all small tori -/

section Law
variable {T : Type*} [Fintype T] [DecidableEq T] {W d : ℕ} {ζ ε : ℝ}

/-- `exists_signLaw` with a lower bound for the probabilities. -/
theorem exists_signLaw_sized (hW : 1 ≤ W) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / (4000 * ((Fintype.card T + 1) * (2 * W + 1) ^ 2)))
    (hd : 2 * ⌈2 * W * Real.log (1 / ζ)⌉₊ ≤ d) (m : ℕ) [NeZero m] :
    ∃ (N : ℕ) (p : Fin N → ℝ) (t : Fin N → Vtx m × T → ℝ),
      (∀ c, signBase (Fintype.card T) W ^ (m ^ 2 * Fintype.card T) ≤ p c) ∧ IsSignLaw p t ε ζ d W := by
  have hκ : ∀ x : ZMod m × ZMod m, #{i : Vtx m × T | i.1 = x} ≤ Fintype.card T := fun x => by
    refine (card_le_card_of_injOn (t := (univ : Finset T)) Prod.snd (fun _ _ => mem_univ _)
      fun i hi j hj h => ?_).trans card_univ.le
    exact Prod.ext (((mem_filter_univ i).mp hi).trans ((mem_filter_univ j).mp hj).symm) h
  obtain ⟨n, w, t, hw, ht, hmom, hg⟩ := separated_signs_width_sized hW (fun i : Vtx m × T => i.1) hκ hζ0 hζ1
    (ε := fun _ => ε) (fun _ => hε0) fun _ => hε1
  have hcard : Fintype.card (Vtx m × T) = m ^ 2 * Fintype.card T := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, sq]
  rw [hcard] at hw
  refine ⟨n, w, t, hw, ht, fun J => by rw [hmom J, prod_const], fun c => ?_⟩
  obtain ⟨g, hg⟩ := hg c
  exact ⟨g, fun i i' hi hi' => ⟨fun h => ((hg i i' hi hi').1 h).trans hd, (hg i i' hi hi').2⟩⟩

/-- `exists_common_law` with a lower bound for the probabilities: one law for the tori of all sizes up to `M`,
which have at most `#T M^3` positions together. -/
theorem exists_common_law_sized (hW : 1 ≤ W) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / (4000 * ((Fintype.card T + 1) * (2 * W + 1) ^ 2)))
    (hd : 2 * ⌈2 * W * Real.log (1 / ζ)⌉₊ ≤ d) (M : ℕ) :
    ∃ (N : ℕ) (p : Fin N → ℝ), (∀ c, signBase (Fintype.card T) W ^ (Fintype.card T * M ^ 3) ≤ p c) ∧
      ∑ c, p c = 1 ∧ ∀ (m : ℕ) [NeZero m], m ≤ M → ∃ t : Fin N → Vtx m × T → ℝ, IsSignLaw p t ε ζ d W := by
  choose N p t hp h using fun k : Fin M => exists_signLaw_sized (T := T) hW hζ0 hζ1 hε0 hε1 hd (k + 1)
  have hp1 : ∀ k, ∑ c, p k c = 1 := fun k => by simpa using (h k).moment ∅
  have hb0 := signBase_pos (Fintype.card T) W
  have hp' : ∀ k c, signBase (Fintype.card T) W ^ (M ^ 2 * Fintype.card T) ≤ p k c := fun k c =>
    (pow_le_pow_of_le_one hb0.le (signBase_le_one _ _)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left k.isLt 2))).trans (hp k c)
  let e : Fin (Fintype.card (∀ k, Fin (N k))) ≃ ∀ k, Fin (N k) := (Fintype.equivFin _).symm
  refine ⟨_, fun c => ∏ k, p k (e c k), fun c => ?_, ?_, fun m _ hm => ?_⟩
  · calc signBase (Fintype.card T) W ^ (Fintype.card T * M ^ 3)
        = ∏ _k : Fin M, signBase (Fintype.card T) W ^ (M ^ 2 * Fintype.card T) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
          congr 1
          ring
      _ ≤ _ := prod_le_prod (fun _ _ => (pow_pos hb0 _).le) fun k _ => hp' k _
  · rw [e.sum_comp fun x : ∀ k, Fin (N k) => ∏ k, p k (x k), ← Fintype.prod_sum]
    exact prod_eq_one fun k _ => hp1 k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    refine ⟨fun c => t ⟨k, hm⟩ (e c ⟨k, hm⟩), fun c i => (h ⟨k, hm⟩).abs_le _ i, fun J => ?_,
      fun c => (h ⟨k, hm⟩).groups (e c ⟨k, hm⟩)⟩
    rw [← (h ⟨k, hm⟩).moment J, ← sum_prod_mul p hp1 ⟨k, hm⟩ fun c => ∏ i ∈ J, t ⟨k, hm⟩ c i]
    exact e.sum_comp fun x : ∀ k, Fin (N k) => (∏ k, p k (x k)) * ∏ i ∈ J, t ⟨k, hm⟩ (x ⟨k, hm⟩) i

end Law

/-! ### The numerical bound -/

/-- The lower bound in terms of the sum of all lengths. -/
theorem exp_neg_le_signBase_pow {κ W d l : ℕ} (hκ : κ ≤ 2) (hW : W ≤ 4 * l + 6) (h : 60 ≤ d + l + 10) :
    Real.exp (-(((d + l + 10 : ℕ) : ℝ) ^ 8)) ≤ signBase κ W ^ (κ * (12 * (d + W)) ^ 3) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = d + l + 10 := ⟨_, rfl⟩
  rw [← hY]
  have hy : (60 : ℝ) ≤ Y := by exact_mod_cast hY ▸ h
  -- the base
  have h1 : (9000 * ((κ + 1) * (2 * W + 1) ^ 2) : ℝ) ≤ (Y : ℝ) ^ 6 := by
    have h2 : (κ : ℝ) + 1 ≤ 3 := by exact_mod_cast Nat.succ_le_succ hκ
    have h3 : (2 * W + 1 : ℝ) ≤ 8 * Y := by exact_mod_cast (by omega : 2 * W + 1 ≤ 8 * Y)
    calc (9000 * ((κ + 1) * (2 * W + 1) ^ 2) : ℝ) ≤ 9000 * (3 * (8 * Y) ^ 2) := by gcongr
      _ = 480 * 60 ^ 2 * (Y : ℝ) ^ 2 := by ring
      _ ≤ (Y : ℝ) ^ 2 * (Y : ℝ) ^ 2 * (Y : ℝ) ^ 2 := by
          have h4 : (60 : ℝ) ^ 2 ≤ (Y : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
          gcongr
          linarith
      _ = _ := by ring
  have h5 : Real.exp (-(6 * (Y : ℝ))) ≤ signBase κ W := by
    rw [Real.exp_neg, signBase, one_div]
    refine inv_anti₀ (by positivity) (h1.trans ?_)
    have h6 : (Y : ℝ) ≤ Real.exp Y := by linarith [Real.add_one_le_exp (Y : ℝ)]
    calc (Y : ℝ) ^ 6 ≤ Real.exp Y ^ 6 := pow_le_pow_left₀ (by positivity) h6 6
      _ = Real.exp (6 * Y) := by rw [← Real.exp_nat_mul]; norm_num
  -- the exponent
  have h7 : ((κ * (12 * (d + W)) ^ 3 : ℕ) : ℝ) ≤ 221184 * (Y : ℝ) ^ 3 := by
    have h8 : κ * (12 * (d + W)) ^ 3 ≤ 2 * (48 * Y) ^ 3 :=
      Nat.mul_le_mul hκ (Nat.pow_le_pow_left (by omega) 3)
    calc ((κ * (12 * (d + W)) ^ 3 : ℕ) : ℝ) ≤ ((2 * (48 * Y) ^ 3 : ℕ) : ℝ) := by exact_mod_cast h8
      _ = _ := by push_cast; ring
  calc Real.exp (-((Y : ℝ) ^ 8)) ≤ Real.exp (((κ * (12 * (d + W)) ^ 3 : ℕ) : ℝ) * -(6 * (Y : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        rw [mul_neg, neg_le_neg_iff]
        calc ((κ * (12 * (d + W)) ^ 3 : ℕ) : ℝ) * (6 * (Y : ℝ)) ≤ 221184 * (Y : ℝ) ^ 3 * (6 * Y) := by gcongr
          _ = 1327104 * (Y : ℝ) ^ 4 := by ring
          _ ≤ (Y : ℝ) ^ 4 * (Y : ℝ) ^ 4 := by
              have h9 : (60 : ℝ) ^ 4 ≤ (Y : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hy 4
              gcongr
              linarith
          _ = _ := by ring
    _ = Real.exp (-(6 * (Y : ℝ))) ^ (κ * (12 * (d + W)) ^ 3) := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h5 _

end RandomChoices

open RandomChoices

/-- **Lemma 3 with a lower bound for the probabilities**, for a finite set `T` of positions at every vertex
and a general separation `W`. This is `exists_boxChoices` with the same law. -/
theorem exists_boxChoices_sized (T : Type*) [Fintype T] [DecidableEq T] {W d : ℕ} (hW : 1 ≤ W) {ζ lam : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (h₀ : 0 ≤ lam)
    (h₁ : 2 * lam ≤ 1 / (4000 * ((Fintype.card T + 1) * (2 * W + 1) ^ 2)))
    (hd : 2 * ⌈2 * W * Real.log (1 / ζ)⌉₊ ≤ d) :
    ∃ (N : ℕ) (p : Fin N → ℝ),
      (∀ c, signBase (Fintype.card T) W ^ (Fintype.card T * (12 * (d + W)) ^ 3) ≤ p c) ∧ ∑ c, p c = 1 ∧
      ∀ (n : ℕ) [NeZero n], ∃ C : BoxChoices (Prod.fst : Vtx n × T → Vtx n) p lam (6 * (d + W)),
        ∀ ω, Clustered Prod.fst {i | ζ < |C.number ω i|} d W := by
  obtain ⟨N, p, hp, hp1, h⟩ := exists_common_law_sized (T := T) hW hζ0 hζ1 (by positivity : 0 ≤ 2 * lam) h₁ hd
    (12 * (d + W))
  have h₂ : lam ≤ 1 / 2 := by
    have h₃ : 1 / (4000 * (((Fintype.card T : ℕ) + 1 : ℝ) * (2 * W + 1) ^ 2)) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      have h₄ : (1 : ℝ) ≤ (Fintype.card T : ℕ) + 1 := by
        linarith [(Nat.cast_nonneg (Fintype.card T) : (0 : ℝ) ≤ _)]
      have h₅ : (1 : ℝ) ≤ (2 * W + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg W : (0 : ℝ) ≤ _)])
      linarith [one_le_mul_of_one_le_of_one_le h₄ h₅]
    linarith
  refine ⟨N, p, hp, hp1, fun n _ => ?_⟩
  rcases le_total n (12 * (d + W)) with hn | hn
  · obtain ⟨t, ht⟩ := h n hn
    exact exists_small ht h₀ h₂ hn
  · haveI : NeZero (12 * (d + W)) := ⟨by omega⟩
    obtain ⟨t, ht⟩ := h (12 * (d + W)) le_rfl
    exact exists_large hW ht h₀ h₂ hn

/-- **The number of letters.** If every probability is at least `e^{-r}`, then there are at most `e^r`
letters. -/
theorem card_letters_le {N : ℕ} {p : Fin N → ℝ} {r : ℝ} (hp : ∀ c, Real.exp (-r) ≤ p c) (hp1 : ∑ c, p c = 1) :
    (N : ℝ) ≤ Real.exp r := by
  have h1 : (N : ℝ) * Real.exp (-r) ≤ 1 := by
    calc (N : ℝ) * Real.exp (-r) = ∑ _c : Fin N, Real.exp (-r) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ c, p c := sum_le_sum fun c _ => hp c
      _ = 1 := hp1
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos r)] at h1

/-- The lengths in Lemma 3 are at least `60` together. -/
theorem RandomChoices.sixty_le {l d : ℕ} (hl : 2 ≤ l) {ζ c : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hc : 24 ≤ c)
    (hd : c * l * (1 + Real.log (1 / ζ)) ≤ d) : 60 ≤ d + l + 10 := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hlog : 0 < Real.log (1 / ζ) := Real.log_pos (by rw [lt_div_iff₀ hζ0]; linarith)
  have h1 : (48 : ℝ) ≤ d := by
    refine le_trans ?_ hd
    have h2 : 48 ≤ c * l := by nlinarith
    nlinarith
  have h3 : 48 ≤ d := by exact_mod_cast h1
  omega

/-- **Lemma 3 with a lower bound for the probabilities**, for random numbers at the vertices of the mesh. This
is `random_choices_vertices`, and every letter has a probability of at least `exp (-(d + l + 10)^8)`. The
bound does not depend on `lam`. By `card_letters_le` there are at most `exp ((d + l + 10)^8)` letters. -/
theorem random_choices_vertices_sized {l d : ℕ} (hl : 2 ≤ l) {ζ lam : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (h₀ : 0 < lam) (h₁ : lam ≤ 1 / (4 * 10 ^ 6) / l ^ 2) (hd : 24 * l * (1 + Real.log (1 / ζ)) ≤ d) :
    ∃ (N : ℕ) (p : Fin N → ℝ), (∀ c, Real.exp (-(((d + l + 10 : ℕ) : ℝ) ^ 8)) ≤ p c) ∧ ∑ c, p c = 1 ∧
      ∀ (n : ℕ) [NeZero n], ∃ C : BoxChoices (id : Vtx n → Vtx n) p lam (6 * (d + (4 * l + 4))),
        ∀ ω, Clustered id {v | ζ < |C.number ω v|} d (4 * l + 4) := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨N, p, hp, hp1, h⟩ := exists_boxChoices_sized Unit (W := 4 * l + 4) (d := d) (by omega) hζ0 hζ1 h₀.le
    (size_le hl (by omega) (h₁.trans_eq (by rw [Fintype.card_unit]; norm_num)))
    (diam_le hζ0 hζ1 (by push_cast; linarith) (by linarith) hd)
  refine ⟨N, p, fun c => (exp_neg_le_signBase_pow (by rw [Fintype.card_unit]; norm_num) (by omega)
    (sixty_le hl hζ0 hζ1 le_rfl hd)).trans (hp c), hp1, fun n _ => ?_⟩
  obtain ⟨C, hC⟩ := h n
  let e : Vtx n ↪ Vtx n × Unit := ⟨fun v => (v, ()), fun v v' h => congrArg Prod.fst h⟩
  refine ⟨C.comap e, fun ω => clustered_comap (hC ω) e fun v hv => ?_⟩
  exact (mem_filter_univ _).mpr (((mem_filter_univ v).mp hv).trans_eq (congrArg abs (C.comap_number e ω v)))

/-- **Lemma 3 with a lower bound for the probabilities**, for random numbers on the edges of the mesh. This is
`random_choices_edges`, and every letter has a probability of at least `exp (-(d + l + 10)^8)`. The bound does
not depend on `lam`. -/
theorem random_choices_edges_sized {l d : ℕ} (hl : 2 ≤ l) {ζ lam : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (h₀ : 0 < lam) (h₁ : lam ≤ 1 / (6 * 10 ^ 6) / l ^ 2) (hd : 28 * l * (1 + Real.log (1 / ζ)) ≤ d) :
    ∃ (N : ℕ) (p : Fin N → ℝ), (∀ c, Real.exp (-(((d + l + 10 : ℕ) : ℝ) ^ 8)) ≤ p c) ∧ ∑ c, p c = 1 ∧
      ∀ (n : ℕ) [NeZero n], ∃ C : BoxChoices (Prod.fst : Edg n → Vtx n) p lam (6 * (d + (4 * l + 6))),
        ∀ ω, Clustered Prod.fst {e | ζ < |C.number ω e|} d (4 * l + 6) := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨N, p, hp, hp1, h⟩ := exists_boxChoices_sized Bool (W := 4 * l + 6) (d := d) (by omega) hζ0 hζ1 h₀.le
    (size_le hl le_rfl (h₁.trans_eq (by rw [Fintype.card_bool]; norm_num)))
    (diam_le hζ0 hζ1 (by push_cast; linarith) (by linarith) hd)
  exact ⟨N, p, fun c => (exp_neg_le_signBase_pow (by rw [Fintype.card_bool]) le_rfl
    (sixty_le hl hζ0 hζ1 (by norm_num) hd)).trans (hp c), hp1, h⟩

end LocalExpectations
