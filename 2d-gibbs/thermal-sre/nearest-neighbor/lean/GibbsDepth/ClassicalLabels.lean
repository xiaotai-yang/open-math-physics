import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Short classical labels

Lemma 28. Sites carry letters in `Fin q × Fin q` with the laws of Eq. (442). The labels are

  `shortLabel M a l s i = pickLabel (a i) (M i *ᵥ l + s i)`,

where `l` is a seed of `t` digits in `ℤ/q`, `s i` is a shift of `m + 2` digits at the site `i`, the
matrices `M i` over `ℤ/q` are fixed, and `pickLabel` is the decision rule.

* `average_shortLabel_seed`: for fixed shifts and a uniform seed, the labels on any `k` sites have the
  product law, if `M` is `SmallUniform k`.
* `average_shortLabel_shift`: for a fixed seed and uniform shifts, all labels have the product law.
* `exists_smallUniform`: a random `M` works if `((N + 1) q ^ (m + 2)) ^ k < 2 ^ t`.
* `short_labels` is Lemma 28, with a seed of `t = O_q(k (log N + m))` digits.

The argument works over the ring `ℤ/q` for composite `q`. A map over `ℤ/q` is onto if and only if no
nontrivial character vanishes on its image, and a nonzero linear form over `ℤ/q` takes each value
with probability at most one half.
-/

noncomputable section
open Finset Matrix

namespace GibbsDepth
namespace ClassicalLabels

/-! ### Uniform laws and surjective maps -/

section Uniform
variable {A Y E : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup Y] [Fintype Y]
  [AddCommGroup E] [Module ℝ E]

/-- A surjective homomorphism of finite groups pushes the uniform law to the uniform law. -/
theorem average_surjective (φ : A →+ Y) (h : Function.Surjective φ) (F : Y → E) :
    (Fintype.card A : ℝ)⁻¹ • ∑ a, F (φ a) = (Fintype.card Y : ℝ)⁻¹ • ∑ y, F y := by
  classical
  have hc : ∀ y, #{a | φ a = y} = #{a | φ a = 0} := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range φ (h y) (h 0)
  have h1 : ∑ a, F (φ a) = (#{a | φ a = 0} : ℝ) • ∑ y, F y := by
    rw [← sum_fiberwise' univ φ, smul_sum]
    exact sum_congr rfl fun y _ => by rw [sum_const, hc, Nat.cast_smul_eq_nsmul]
  have h2 : Fintype.card A = Fintype.card Y * #{a | φ a = 0} := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := φ) (t := univ) fun _ _ => mem_univ _,
      sum_congr rfl fun y _ => hc y, sum_const, card_univ, smul_eq_mul]
  have h3 : (#{a | φ a = 0} : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 =>
    Fintype.card_ne_zero (α := A) (by rw [h2, h0, mul_zero])
  rw [h1, h2, Nat.cast_mul, mul_inv, smul_smul, inv_mul_cancel_right₀ h3]

end Uniform

section Duality
variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {q : ℕ} [NeZero q]

/-- Every complex character of `(ℤ/q)^R` is `v ↦ exp(2πi (c ⬝ v) / q)` for some `c`. -/
theorem exists_dot_of_addChar (ψ : AddChar (R → ZMod q) ℂ) :
    ∃ c : R → ZMod q, ∀ v, ψ v = ZMod.stdAddChar (c ⬝ᵥ v) := by
  -- on one coordinate, both groups have `q` elements
  have h1 : ∀ χ : AddChar (ZMod q) ℂ, ∃ a : ZMod q, ∀ x, χ x = ZMod.stdAddChar (a * x) := by
    intro χ
    have h : Function.Bijective fun a : ZMod q => ZMod.stdAddChar.mulShift a :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar q),
          AddChar.card_eq.symm⟩
    obtain ⟨a, rfl⟩ := h.2 χ
    exact ⟨a, fun x => rfl⟩
  choose c hc using fun r : R => h1 (ψ.compAddMonoidHom (AddMonoidHom.single (fun _ => ZMod q) r))
  refine ⟨c, fun v => ?_⟩
  let dot : (R → ZMod q) →+ ZMod q :=
    ⟨⟨fun v => c ⬝ᵥ v, dotProduct_zero c⟩, fun v w => dotProduct_add c v w⟩
  have h2 : ψ.toAddMonoidHom = (ZMod.stdAddChar.compAddMonoidHom dot).toAddMonoidHom :=
    AddMonoidHom.functions_ext _ _ _ fun r x => by
      have := hc r x
      simp only [AddChar.compAddMonoidHom_apply, AddMonoidHom.single_apply] at this
      simp [this, dot]
  exact congrArg Additive.toMul (DFunLike.congr_fun h2 v)

/-- A matrix over `ℤ/q` whose transpose is injective on the vectors supported on `T` maps onto
every assignment of values to the coordinates in `T`. -/
theorem exists_mulVec_eq (M : Matrix R C (ZMod q)) (T : Finset R)
    (h : ∀ c : R → ZMod q, (∀ i ∉ T, c i = 0) → c ᵥ* M = 0 → c = 0) (y : R → ZMod q) :
    ∃ l, ∀ i ∈ T, (M *ᵥ l) i = y i := by
  -- the image of `M` and the vectors that vanish on `T` span a subgroup `H`
  let φ : (C → ZMod q) × {v : R → ZMod q // ∀ i ∈ T, v i = 0} → R → ZMod q :=
    fun p => M *ᵥ p.1 + p.2.1
  let H : AddSubgroup (R → ZMod q) :=
    { carrier := Set.range φ
      zero_mem' := ⟨(0, ⟨0, fun _ _ => rfl⟩), by simp [φ]⟩
      add_mem' := by
        rintro _ _ ⟨⟨a, b⟩, rfl⟩ ⟨⟨a', b'⟩, rfl⟩
        refine ⟨(a + a', ⟨b.1 + b'.1, fun i hi => by simp [b.2 i hi, b'.2 i hi]⟩), ?_⟩
        simp only [φ, mulVec_add]
        abel
      neg_mem' := by
        rintro _ ⟨⟨a, b⟩, rfl⟩
        refine ⟨(-a, ⟨-b.1, fun i hi => by simp [b.2 i hi]⟩), ?_⟩
        simp only [φ, mulVec_neg]
        abel }
  have hH : y ∈ H := by
    -- otherwise a nontrivial character vanishes on `H`
    by_contra hy
    have h0 : (QuotientAddGroup.mk y : (R → ZMod q) ⧸ H) ≠ 0 :=
      fun h0 => hy ((QuotientAddGroup.eq_zero_iff y).mp h0)
    obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr h0
    obtain ⟨c, hc⟩ := exists_dot_of_addChar (ψ.compAddMonoidHom (QuotientAddGroup.mk' H))
    have h1 : ∀ v ∈ H, c ⬝ᵥ v = 0 := fun v hv => by
      have h2 := hc v
      rw [AddChar.compAddMonoidHom_apply, QuotientAddGroup.mk'_apply,
        (QuotientAddGroup.eq_zero_iff v).mpr hv, AddChar.map_zero_eq_one] at h2
      exact ZMod.injective_stdAddChar (by rw [← h2, AddChar.map_zero_eq_one])
    have h2 : c = 0 := by
      refine h c (fun i hi => ?_) (funext fun j => ?_)
      · have := h1 (Pi.single i 1) ⟨(0, ⟨Pi.single i 1, fun j hj =>
          Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi) _⟩), by simp [φ]⟩
        simpa using this
      · have := h1 (M *ᵥ Pi.single j 1) ⟨(Pi.single j 1, ⟨0, fun _ _ => rfl⟩), by simp [φ]⟩
        rw [dotProduct_mulVec] at this
        simpa using this
    refine hψ ?_
    have h3 := hc y
    rw [h2, zero_dotProduct, AddChar.map_zero_eq_one] at h3
    exact h3
  obtain ⟨⟨l, b⟩, hl⟩ := hH
  exact ⟨l, fun i hi => by rw [← hl]; simp [φ, b.2 i hi]⟩

end Duality

/-! ### Counting matrices and words -/

section Counting
variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {q : ℕ} [NeZero q]

/-- A nonzero linear form on `(ℤ/q)^C` takes each value on at most half of the vectors. -/
theorem two_mul_card_dot_le {y : C → ZMod q} (hy : y ≠ 0) (w : ZMod q) :
    2 * #{v : C → ZMod q | v ⬝ᵥ y = w} ≤ q ^ Fintype.card C := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  set S : Finset (C → ZMod q) := {v | v ⬝ᵥ y = w}
  -- a translate of the solution set is disjoint from it
  have hd : Disjoint S (S.map (Equiv.addRight (Pi.single j 1)).toEmbedding) := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hv'
    simp only [S, mem_filter, mem_univ, true_and] at hv hu
    simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, add_dotProduct, hu,
      single_dotProduct, one_mul] at hv
    exact hj (by simpa using hv)
  have h := card_le_univ (S ∪ S.map (Equiv.addRight (Pi.single j 1)).toEmbedding)
  rw [card_union_of_disjoint hd, card_map] at h
  simpa [two_mul] using h

/-- For a fixed nonzero vector `y`, prescribing `#T` coordinates of `M y` leaves at most a fraction
`2 ^ (-#T)` of the matrices. -/
theorem two_pow_mul_card_le {y : C → ZMod q} (hy : y ≠ 0) (T : Finset R) (w : R → ZMod q) :
    2 ^ #T * #{M : Matrix R C (ZMod q) | ∀ i ∈ T, (M *ᵥ y) i = w i} ≤
      Fintype.card (Matrix R C (ZMod q)) := by
  have h1 : #{M : Matrix R C (ZMod q) | ∀ i ∈ T, (M *ᵥ y) i = w i} =
      ∏ i, #{v : C → ZMod q | i ∈ T → v ⬝ᵥ y = w i} := by
    rw [← Fintype.card_piFinset]
    refine congrArg card (Finset.ext fun M => ?_)
    refine Iff.trans ?_ (Fintype.mem_piFinset (f := M)).symm
    simp [mulVec]
  have h2 : (2 : ℕ) ^ #T = ∏ i, if i ∈ T then 2 else 1 := by simp
  have h3 : Fintype.card (Matrix R C (ZMod q)) = ∏ _i : R, q ^ Fintype.card C := by
    have : Fintype.card (Matrix R C (ZMod q)) = Fintype.card (R → C → ZMod q) :=
      Fintype.card_congr (Equiv.refl _)
    rw [this]
    simp
  rw [h1, h2, h3, ← prod_mul_distrib]
  refine prod_le_prod' fun i _ => ?_
  by_cases hi : i ∈ T
  · simpa [hi] using two_mul_card_dot_le hy (w i)
  · simp [hi]

end Counting

/-- The union bound, for events of relative size at most `1 / K`. -/
theorem mul_card_biUnion_lt {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {S : Finset ι}
    {bad : ι → Finset Ω} {K a : ℕ} (h : ∀ i ∈ S, K * #(bad i) ≤ Fintype.card Ω)
    (hS : a * #S < K) : a * #(S.biUnion bad) < Fintype.card Ω := by
  refine lt_of_mul_lt_mul_left (a := K) ?_ (Nat.zero_le _)
  calc K * (a * #(S.biUnion bad)) ≤ K * (a * ∑ i ∈ S, #(bad i)) := by
        gcongr; exact card_biUnion_le
    _ = a * ∑ i ∈ S, K * #(bad i) := by rw [← mul_sum]; ring
    _ ≤ a * ∑ _i ∈ S, Fintype.card Ω := by gcongr with i hi; exact h i hi
    _ = a * #S * Fintype.card Ω := by rw [sum_const, smul_eq_mul, mul_assoc]
    _ < K * Fintype.card Ω := Nat.mul_lt_mul_of_pos_right hS Fintype.card_pos

/-- The number of words with at most `k` nonzero letters. -/
theorem card_hammingNorm_le {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Zero D] (k : ℕ) :
    #{c : I → D | hammingNorm c ≤ k} ≤ ((Fintype.card I + 1) * Fintype.card D) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, card_le_one]
    intro a ha b hb
    simp only [Nat.le_zero, hammingNorm_eq_zero, mem_filter, mem_univ, true_and] at ha hb
    rw [ha, hb]
  | succ k ih =>
    -- a word of weight at most `k + 1` arises from one of weight at most `k` by at most one change
    let f : (Option I × D) × (I → D) → I → D := fun p =>
      p.1.1.elim p.2 fun i => Function.update p.2 i p.1.2
    have hsub : ({c | hammingNorm c ≤ k + 1} : Finset (I → D)) ⊆
        ((univ : Finset (Option I × D)) ×ˢ ({c | hammingNorm c ≤ k} : Finset (I → D))).image f := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      simp only [mem_image, mem_product, mem_univ, true_and, mem_filter]
      by_cases h0 : c = 0
      · exact ⟨((none, 0), c), by simp [h0], rfl⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
        refine ⟨((some i, c i), Function.update c i 0), ?_, by simp [f]⟩
        have h1 : ({j | Function.update c i 0 j ≠ 0} : Finset I) ⊂ ({j | c j ≠ 0} : Finset I) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun h => ?_⟩
          · simp only [mem_filter, mem_univ, true_and] at hj ⊢
            by_cases hji : j = i
            · subst hji; simp at hj
            · rwa [Function.update_of_ne hji] at hj
          · have : i ∈ ({j | c j ≠ 0} : Finset I) := by simpa using hi
            rw [← h] at this
            simp at this
        have h2 := card_lt_card h1
        exact Nat.lt_succ_iff.mp (h2.trans_le hc)
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, pow_succ, mul_comm]
    refine Nat.mul_le_mul ih ?_
    simp

end ClassicalLabels

/-! ### The one-site law and the decision rule -/

/-- The one-site law of Eq. (442) with `θ = q ^ (-m)`: the preferred letter `a` with probability
`1 - θ`, and otherwise a uniform letter. -/
def labelLaw (q m : ℕ) (a z : Fin q × Fin q) : ℝ :=
  (1 - ((q : ℝ) ^ m)⁻¹) * (if z = a then 1 else 0) + ((q : ℝ) ^ m)⁻¹ / (q : ℝ) ^ 2

/-- The decision rule of Lemma 28 on `m + 2` digits: the preferred letter `a`, unless the first `m`
digits vanish. In that event the last two digits are the letter. -/
def pickLabel {q m : ℕ} [NeZero q] (a : Fin q × Fin q) (w : Fin (m + 2) → ZMod q) : Fin q × Fin q :=
  if ∀ j : Fin m, w (Fin.castAdd 2 j) = 0 then
    ((ZMod.finEquiv q).symm (w (Fin.natAdd m 0)), (ZMod.finEquiv q).symm (w (Fin.natAdd m 1)))
  else a

section LabelLaw
variable {q m : ℕ} [NeZero q]

/-- Every letter has probability at least `θ / q²`. -/
theorem le_labelLaw (a z : Fin q × Fin q) : ((q : ℝ) ^ m)⁻¹ / (q : ℝ) ^ 2 ≤ labelLaw q m a z := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h := inv_le_one_of_one_le₀ (one_le_pow₀ hq (n := m))
  refine le_add_of_nonneg_left (mul_nonneg (by linarith) ?_)
  split_ifs <;> norm_num

theorem labelLaw_pos (a z : Fin q × Fin q) : 0 < labelLaw q m a z := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  exact lt_of_lt_of_le (by positivity) (le_labelLaw a z)

theorem sum_labelLaw (a : Fin q × Fin q) : ∑ z, labelLaw q m a z = 1 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [labelLaw, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true, sum_const,
    card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp
  ring

end LabelLaw

namespace ClassicalLabels
variable {J E : Type*} [Fintype J] [DecidableEq J] {q m : ℕ} [NeZero q] [AddCommGroup E]
  [Module ℝ E]

/-- One word of digits starts with `m` zeros and ends with the letter `z`. -/
theorem card_first_zero (z : Fin q × Fin q) :
    #{w : Fin (m + 2) → ZMod q | (∀ j : Fin m, w (Fin.castAdd 2 j) = 0) ∧
      ((ZMod.finEquiv q).symm (w (Fin.natAdd m 0)), (ZMod.finEquiv q).symm (w (Fin.natAdd m 1))) = z}
      = 1 := by
  rw [card_eq_one]
  refine ⟨Fin.append 0 ![ZMod.finEquiv q z.1, ZMod.finEquiv q z.2], ?_⟩
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h, rfl⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [h j]
    · fin_cases j <;> simp
  · rintro rfl
    exact ⟨fun j => by simp, by simp⟩

/-- The decision rule turns uniform digits into the law (442). -/
theorem card_pickLabel (a z : Fin q × Fin q) :
    (#{w : Fin (m + 2) → ZMod q | pickLabel a w = z} : ℝ) =
      (q : ℝ) ^ (m + 2) * labelLaw q m a z := by
  classical
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let P : (Fin (m + 2) → ZMod q) → Prop := fun w => ∀ j : Fin m, w (Fin.castAdd 2 j) = 0
  let last : (Fin (m + 2) → ZMod q) → Fin q × Fin q := fun w =>
    ((ZMod.finEquiv q).symm (w (Fin.natAdd m 0)), (ZMod.finEquiv q).symm (w (Fin.natAdd m 1)))
  have hP : #{w | P w} = q ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := last) (t := univ) fun _ _ => mem_univ _]
    simp only [filter_filter]
    rw [sum_congr rfl fun z _ => card_first_zero z]
    simp [sq]
  have hnP : (#{w | ¬ P w} : ℝ) = (q : ℝ) ^ (m + 2) - (q : ℝ) ^ 2 := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (m + 2) → ZMod q))) P
    rw [hP, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast h
  have h1 : #{w : Fin (m + 2) → ZMod q | pickLabel a w = z} =
      #{w | P w ∧ last w = z} + #{w | ¬ P w ∧ a = z} := by
    rw [← card_union_of_disjoint]
    · refine congrArg card (Finset.ext fun w => ?_)
      simp only [mem_filter, mem_univ, true_and, mem_union]
      by_cases h : P w
      · have : pickLabel a w = last w := if_pos h
        simp [this, h]
      · have : pickLabel a w = a := if_neg h
        simp [this, h]
    · rw [disjoint_left]
      intro w hw hw'
      simp only [mem_filter, mem_univ, true_and] at hw hw'
      exact hw'.1 hw.1
  have h2 : #{w | P w ∧ last w = z} = 1 := card_first_zero z
  rw [h1, h2, labelLaw]
  by_cases h : z = a
  · subst h
    simp only [and_true, if_true]
    push_cast
    rw [hnP]
    field_simp
    ring
  · have : #{w | ¬ P w ∧ a = z} = 0 := by simp [Ne.symm h]
    rw [this, if_neg h]
    push_cast
    field_simp
    ring

/-- Uniform digits at every site of `J` give the product of the laws (442). -/
theorem average_pickLabel (a : J → Fin q × Fin q) (f : (J → Fin q × Fin q) → E) :
    (Fintype.card (J → Fin (m + 2) → ZMod q) : ℝ)⁻¹ •
        ∑ w : J → Fin (m + 2) → ZMod q, f (fun i => pickLabel (a i) (w i)) =
      ∑ y : J → Fin q × Fin q, (∏ i, labelLaw q m (a i) (y i)) • f y := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [← sum_fiberwise' univ (fun w : J → Fin (m + 2) → ZMod q => fun i => pickLabel (a i) (w i)),
    smul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have h1 : #{w : J → Fin (m + 2) → ZMod q | (fun i => pickLabel (a i) (w i)) = y} =
      ∏ i, #{v : Fin (m + 2) → ZMod q | pickLabel (a i) v = y i} := by
    rw [← Fintype.card_piFinset]
    exact congrArg card (by ext w; simp [Fintype.mem_piFinset, funext_iff])
  have h2 : (Fintype.card (J → Fin (m + 2) → ZMod q) : ℝ) = ∏ _i : J, (q : ℝ) ^ (m + 2) := by
    simp
  rw [h1, h2]
  push_cast
  rw [← prod_inv_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    rw [card_pickLabel, inv_mul_cancel_left₀ (pow_ne_zero _ hq)]

end ClassicalLabels

/-! ### Lemma 28 -/

section Lemma28
variable {I S E : Type*} [Fintype S] {q m k : ℕ} [NeZero q] [AddCommGroup E] [Module ℝ E]

/-- The labels of Lemma 28: `z(l, s) i = g_i (M_i l + s_i)` for a seed `l`, a shift `s_i` at each
site, fixed matrices `M_i` over `ℤ/q` and the decision rule `g_i = pickLabel (a i)`. -/
def shortLabel (M : I → Matrix (Fin (m + 2)) S (ZMod q)) (a : I → Fin q × Fin q) (l : S → ZMod q)
    (s : I → Fin (m + 2) → ZMod q) (i : I) : Fin q × Fin q := pickLabel (a i) (M i *ᵥ l + s i)

/-- The digits `M_i l` can be prescribed on any `k` sites. Equivalently, a uniform seed gives
independent uniform digits on any `k` sites. -/
def SmallUniform (k : ℕ) (M : I → Matrix (Fin (m + 2)) S (ZMod q)) : Prop :=
  ∀ T : Finset I, #T ≤ k → ∀ y : I → Fin (m + 2) → ZMod q, ∃ l : S → ZMod q, ∀ i ∈ T, M i *ᵥ l = y i

/-- Lemma 28(1): for fixed shifts and a uniform seed, the labels on at most `k` sites have the
product law. -/
theorem average_shortLabel_seed [DecidableEq I] [DecidableEq S] {M : I → Matrix (Fin (m + 2)) S (ZMod q)}
    (hM : SmallUniform k M) (a : I → Fin q × Fin q) (s : I → Fin (m + 2) → ZMod q) {T : Finset I}
    (hT : #T ≤ k) (f : (T → Fin q × Fin q) → E) :
    ((q : ℝ) ^ Fintype.card S)⁻¹ • ∑ l : S → ZMod q, f (T.restrict (shortLabel M a l s)) =
      ∑ y : T → Fin q × Fin q, (∏ i : T, labelLaw q m (a i) (y i)) • f y := by
  let φ : (S → ZMod q) →+ T → Fin (m + 2) → ZMod q :=
    ⟨⟨fun l i => M i *ᵥ l, funext fun i => mulVec_zero _⟩,
      fun l l' => funext fun i => mulVec_add _ _ _⟩
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨l, hl⟩ := hM T hT fun i => if h : i ∈ T then y ⟨i, h⟩ else 0
    exact ⟨l, funext fun i => by simpa using hl i i.2⟩
  have h := ClassicalLabels.average_surjective φ hφ fun w => f fun i => pickLabel (a i) (w i + s i)
  rw [← ClassicalLabels.average_pickLabel (fun i : T => a i) f,
    ← Equiv.sum_comp (Equiv.addRight fun i : T => s i)]
  simpa using h

/-- Lemma 28(2): for a fixed seed and uniform shifts, all labels have the product law. -/
theorem average_shortLabel_shift [Fintype I] [DecidableEq I] (M : I → Matrix (Fin (m + 2)) S (ZMod q))
    (a : I → Fin q × Fin q) (l : S → ZMod q) (f : (I → Fin q × Fin q) → E) :
    (((q : ℝ) ^ (m + 2)) ^ Fintype.card I)⁻¹ •
        ∑ s : I → Fin (m + 2) → ZMod q, f (shortLabel M a l s) =
      ∑ y : I → Fin q × Fin q, (∏ i, labelLaw q m (a i) (y i)) • f y := by
  rw [← ClassicalLabels.average_pickLabel a f,
    ← Equiv.sum_comp (Equiv.addLeft fun i : I => M i *ᵥ l) fun w => f fun i => pickLabel (a i) (w i)]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  rfl

/-- Eq. (450): a random choice of the matrices works if the seed is long enough. -/
theorem exists_smallUniform [Fintype I] [DecidableEq I] [DecidableEq S]
    (h : ((Fintype.card I + 1) * q ^ (m + 2)) ^ k < 2 ^ Fintype.card S) :
    ∃ M : I → Matrix (Fin (m + 2)) S (ZMod q), SmallUniform k M := by
  -- the coefficients of a bad linear relation, supported on at most `k` sites
  let rel : Finset (I → Fin (m + 2) → ZMod q) := {c | hammingNorm c ≤ k ∧ c ≠ 0}
  let bad : (I → Fin (m + 2) → ZMod q) → Finset (Matrix S (I × Fin (m + 2)) (ZMod q)) := fun c =>
    {N | ∀ b ∈ univ, (N *ᵥ fun x => c x.1 x.2) b = (0 : S → ZMod q) b}
  have h1 : ∀ c ∈ rel, 2 ^ Fintype.card S * #(bad c) ≤
      Fintype.card (Matrix S (I × Fin (m + 2)) (ZMod q)) := fun c hc => by
    refine ClassicalLabels.two_pow_mul_card_le (fun h0 => ?_) univ 0
    exact (mem_filter.mp hc).2.2 (funext fun i => funext fun j => congrFun h0 (i, j))
  have h2 : 1 * #rel < 2 ^ Fintype.card S := by
    rw [one_mul]
    refine lt_of_le_of_lt ((card_le_card fun c hc => ?_).trans
      (ClassicalLabels.card_hammingNorm_le (I := I) (D := Fin (m + 2) → ZMod q) k)) (by simpa using h)
    simp only [rel, mem_filter, mem_univ, true_and] at hc ⊢
    exact hc.1
  have h3 := ClassicalLabels.mul_card_biUnion_lt h1 h2
  rw [one_mul] at h3
  obtain ⟨N, hN⟩ : ∃ N, N ∉ rel.biUnion bad := by
    by_contra! hall
    exact h3.ne (by rw [eq_univ_iff_forall.mpr hall, card_univ])
  refine ⟨fun i => of fun j b => N b (i, j), fun T hT y => ?_⟩
  have h4 : ∀ c : I × Fin (m + 2) → ZMod q, (∀ x ∉ T ×ˢ (univ : Finset (Fin (m + 2))), c x = 0) →
      c ᵥ* Nᵀ = 0 → c = 0 := fun c hc h0 => by
    by_contra hne
    refine hN (mem_biUnion.mpr ⟨fun i j => c (i, j), ?_, ?_⟩)
    · simp only [rel, mem_filter, mem_univ, true_and]
      refine ⟨(card_le_card fun i hi => ?_).trans hT, fun h => hne (funext fun x => ?_)⟩
      · by_contra hiT
        exact (mem_filter.mp hi).2 (funext fun j => hc (i, j) (by simp [hiT]))
      · exact congrFun (congrFun h x.1) x.2
    · simp only [bad, mem_filter, mem_univ, true_and, true_imp_iff]
      intro b
      rw [vecMul_transpose] at h0
      exact congrFun h0 b
  obtain ⟨l, hl⟩ := ClassicalLabels.exists_mulVec_eq Nᵀ (T ×ˢ univ) h4 fun x => y x.1 x.2
  exact ⟨l, fun i hi => funext fun j => hl (i, j) (by simp [hi])⟩

end Lemma28

/-- The seed length: `O_q(k (log N + m))` digits satisfy the condition of Eq. (450). The proof gives
the constant `C = (1 + 3 log q) / log 2`. -/
theorem exists_seed_length (q : ℕ) (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ N k m : ℕ, 1 ≤ k → 1 ≤ m →
    ∃ t : ℕ, (t : ℝ) ≤ C * (k * (Real.log N + m)) + C ∧ ((N + 1) * q ^ (m + 2)) ^ k < 2 ^ t := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  refine ⟨(1 + 3 * Real.log q) / Real.log 2, by positivity, fun N k m hk hm => ?_⟩
  set X : ℕ := ((N + 1) * q ^ (m + 2)) ^ k with hX
  have hX0 : X ≠ 0 := by positivity
  refine ⟨Nat.log 2 X + 1, ?_, Nat.lt_pow_succ_log_self one_lt_two X⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hN : Real.log (N + 1) ≤ Real.log N + 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      calc Real.log (N + 1) ≤ Real.log (N * 2) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log N + Real.log 2 := Real.log_mul (by positivity) two_ne_zero
        _ ≤ Real.log N + 1 := by linarith
  have h1 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hX0)
  have h2 : Real.log X = k * (Real.log (N + 1) + (m + 2) * Real.log q) := by
    rw [hX]
    push_cast
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h3 : Real.log X ≤ (1 + 3 * Real.log q) * (k * (Real.log N + m)) := by
    rw [h2, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_nonneg hlq hN0, mul_nonneg hlq (sub_nonneg.mpr hm')]
  have h4 : (Nat.log 2 X : ℝ) ≤ (1 + 3 * Real.log q) / Real.log 2 * (k * (Real.log N + m)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact h1.trans h3
  have h5 : 1 ≤ (1 + 3 * Real.log q) / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    linarith
  push_cast
  linarith

/-- **Lemma 28 (short classical labels).** For a constant `C` that depends only on `q`, there are
matrices `M_i` over `ℤ/q` with a seed of `t ≤ C k (log N + m) + C` digits, such that the labels
`z(l, s) i = pickLabel (a i) (M_i l + s_i)` satisfy the following for all preferred letters `a`.
1. For fixed shifts and a uniform seed, the labels on any set of at most `k` sites have the product
   law with the one-site laws of Eq. (442).
2. For a fixed seed and uniform shifts, the labels on all sites have the product law. -/
theorem short_labels (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧
    ∀ {I : Type*} [Fintype I] [DecidableEq I] (k m : ℕ), 1 ≤ k → 1 ≤ m →
    ∃ t : ℕ, (t : ℝ) ≤ C * (k * (Real.log (Fintype.card I) + m)) + C ∧
    ∃ M : I → Matrix (Fin (m + 2)) (Fin t) (ZMod q), SmallUniform k M ∧
    ∀ a : I → Fin q × Fin q,
      (∀ (s : I → Fin (m + 2) → ZMod q) (T : Finset I), #T ≤ k →
        ∀ f : (T → Fin q × Fin q) → ℂ,
          ((q : ℝ) ^ t)⁻¹ • ∑ l : Fin t → ZMod q, f (T.restrict (shortLabel M a l s)) =
            ∑ y : T → Fin q × Fin q, (∏ i : T, labelLaw q m (a i) (y i)) • f y) ∧
      ∀ (l : Fin t → ZMod q) (f : (I → Fin q × Fin q) → ℂ),
        (((q : ℝ) ^ (m + 2)) ^ Fintype.card I)⁻¹ •
            ∑ s : I → Fin (m + 2) → ZMod q, f (shortLabel M a l s) =
          ∑ y : I → Fin q × Fin q, (∏ i, labelLaw q m (a i) (y i)) • f y := by
  obtain ⟨C, hC, h⟩ := exists_seed_length q hq
  refine ⟨C, hC, fun {I} _ _ k m hk hm => ?_⟩
  obtain ⟨t, ht, ht'⟩ := h (Fintype.card I) k m hk hm
  obtain ⟨M, hM⟩ := exists_smallUniform (I := I) (S := Fin t) (q := q) (m := m) (k := k)
    (by simpa using ht')
  refine ⟨t, ht, M, hM, fun a => ⟨fun s T hT f => ?_, fun l f => average_shortLabel_shift M a l f⟩⟩
  have h := average_shortLabel_seed hM a s hT f
  rwa [Fintype.card_fin] at h

end GibbsDepth
