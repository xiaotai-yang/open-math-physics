import GibbsDepth.StepWords

/-!
# Ordered products of absolutely convergent sums

General tools for the expansion of a thermal correction (`ThermalExpansions`, NOT proved yet). A correction is
`(∏ V_t⁻¹) (∏ V'_t - ∏ V_t)` with factors `V_t = (1 + F_t) U_t` for dense factors `U_t` and rare factors `F_t`
that are absolutely convergent sums over words of letters.

* `hasSum_prod_ofFn`, `hasSum_prod_ofFn_reverse`: the ordered product of finitely many absolutely convergent
  sums is an absolutely convergent sum over the choices of one term of every factor.
* `prod_ofFn_sub`, `map_prod_sub`: **telescoping** of a difference of two products, over the factors and over
  the letters of a word. `hasSum_mark` writes the difference of two sums over words as a sum over marked words,
  where the letters before the mark are old and those after it are new. The coefficients only need a majorant
  that is submultiplicative at a letter.
* `hasSum_slots`: **the expansion.** The product of the inverses times the difference of two products, all
  factors conjugated by continuous linear maps, as an absolutely convergent sum over the choices of the terms
  of all factors, of the marked factor and of the marked letter.
* `interaction_prod`, `interaction_prod_reverse`, `interaction_sub`: **the interaction picture.** With
  `D_{≥k} = U_k U_{k+1} ⋯` one has `∏ Y_t U_t = D_{≥0} ∏ D_{≥k}⁻¹ Y_k D_{≥k}`, and the dense factors cancel in
  the product of the inverses times the difference.
* `hasSum_option`, `hasSum_neumann`: the sums of the factors `1 + F` and `(1 + F)⁻¹ = ∑ (-F) ^ m`.
* `words_mul_inverse`: the sums over the words of a propagator and of its inverse are inverse to each other.
-/

noncomputable section
open Finset

namespace GibbsDepth

namespace GateSums

/-! ### 1. Ordered products -/

section Lists
variable {𝔸 : Type*}

theorem ofFn_reverse {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn fun i => f (Fin.rev i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  congr 1
  ext
  simp only [List.length_ofFn, Fin.val_rev]
  omega

theorem norm_prod_ofFn_le [NormedRing 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) {n : ℕ} (A : Fin n → 𝔸) :
    ‖(List.ofFn A).prod‖ ≤ ∏ k, ‖A k‖ := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))

/-- Scalars can be pulled out of an ordered product. -/
theorem prod_ofFn_smul [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {n : ℕ} (s : Fin n → ℝ) (A : Fin n → 𝔸) :
    (List.ofFn fun k => s k • A k).prod = (∏ k, s k) • (List.ofFn A).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.prod_univ_succ, ih,
      smul_mul_smul_comm]

theorem prod_ofFn_smul_reverse [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {n : ℕ} (s : Fin n → ℝ) (A : Fin n → 𝔸) :
    (List.ofFn fun k => s k • A k).reverse.prod = (∏ k, s k) • (List.ofFn A).reverse.prod := by
  rw [ofFn_reverse, ofFn_reverse, prod_ofFn_smul]
  congr 1
  exact Fintype.prod_equiv Fin.revPerm _ _ fun k => rfl

end Lists

/-! ### 2. Products of absolutely convergent sums -/

section Sums
variable {𝔸 : Type*} [NormedRing 𝔸] [CompleteSpace 𝔸]

/-- **An ordered product of absolutely convergent sums.** -/
theorem hasSum_prod_ofFn {X : Type*} {n : ℕ} {F : Fin n → X → 𝔸} {V : Fin n → 𝔸}
    (hF : ∀ k, HasSum (F k) (V k)) (hF' : ∀ k, Summable fun x => ‖F k x‖) :
    HasSum (fun y : Fin n → X => (List.ofFn fun k => F k (y k)).prod) (List.ofFn V).prod ∧
      Summable fun y : Fin n → X => ‖(List.ofFn fun k => F k (y k)).prod‖ := by
  induction n with
  | zero =>
    have h3 := hasSum_fintype (fun y : Fin 0 → X => ‖(List.ofFn fun k => F k (y k)).prod‖)
    exact ⟨by simp, h3.summable⟩
  | succ n ih =>
    obtain ⟨h2, h3⟩ := ih (F := fun k => F k.succ) (V := fun k => V k.succ) (fun k => hF _) fun k => hF' _
    obtain ⟨h4, h5⟩ := StepWords.hasSum_mul_norm (hF 0) h2 (hF' 0) h3
    have e : ∀ p : X × (Fin n → X), (List.ofFn fun k => F k ((Fin.consEquiv fun _ => X) p k)).prod =
        F 0 p.1 * (List.ofFn fun k => F k.succ (p.2 k)).prod := fun p => by
      simp [Fin.consEquiv, List.ofFn_succ]
    rw [List.ofFn_succ, List.prod_cons]
    exact ⟨(Fin.consEquiv fun _ => X).hasSum_iff.mp (h4.congr_fun e),
      (Fin.consEquiv fun _ => X).summable_iff.mp (h5.congr fun p => by rw [Function.comp_apply, e p])⟩

/-- The same for the reversed product. -/
theorem hasSum_prod_ofFn_reverse {X : Type*} {n : ℕ} {F : Fin n → X → 𝔸} {V : Fin n → 𝔸} (hF : ∀ k, HasSum (F k) (V k)) (hF' : ∀ k, Summable fun x => ‖F k x‖) :
    HasSum (fun y : Fin n → X => (List.ofFn fun k => F k (y k)).reverse.prod) (List.ofFn V).reverse.prod ∧
      Summable fun y : Fin n → X => ‖(List.ofFn fun k => F k (y k)).reverse.prod‖ := by
  obtain ⟨h2, h3⟩ := hasSum_prod_ofFn (F := fun k => F (Fin.rev k)) (V := fun k => V (Fin.rev k))
    (fun k => hF _) fun k => hF' _
  let e : (Fin n → X) ≃ (Fin n → X) := Equiv.arrowCongr Fin.revPerm (Equiv.refl X)
  have e1 : ∀ y : Fin n → X, (List.ofFn fun k => F k (y k)).reverse.prod =
      (List.ofFn fun k => F (Fin.rev k) (e y k)).prod := fun y => by
    rw [ofFn_reverse]; rfl
  rw [ofFn_reverse]
  exact ⟨(e.hasSum_iff.mpr h2).congr_fun e1, (e.summable_iff.mpr h3).congr fun y => by
    rw [Function.comp_apply, e1 y]⟩

/-- Sums over a finite first index. -/
theorem hasSum_prod_fintype {β γ E : Type*} [Fintype β] [NormedAddCommGroup E] [CompleteSpace E]
    {f : β × γ → E} {g : β → E} (h : ∀ b, HasSum (fun c => f (b, c)) (g b))
    (h' : ∀ b, Summable fun c => ‖f (b, c)‖) :
    HasSum f (∑ b, g b) ∧ Summable fun x => ‖f x‖ := by
  have h2 : Summable fun x => ‖f x‖ :=
    (summable_prod_of_nonneg fun x => norm_nonneg _).mpr ⟨h', Summable.of_finite⟩
  have h3 := h2.of_norm.hasSum
  have h4 := (h3.prod_fiberwise h).unique (hasSum_fintype g)
  exact ⟨h4 ▸ h3, h2⟩

end Sums

/-! ### 3. Telescoping -/

section Telescoping
variable {R : Type*} [Ring R]

/-- **Telescoping over the factors**: new factors before the place `m`, old ones after it. -/
theorem prod_ofFn_sub {n : ℕ} (f g : Fin n → R) :
    (List.ofFn f).prod - (List.ofFn g).prod = ∑ m : Fin n,
      (List.ofFn fun k => if k = m then f k - g k else if k < m then f k else g k).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (List.ofFn fun k : Fin (n + 1) => if k = 0 then f k - g k else if k < 0 then f k else g k) =
        (f 0 - g 0) :: List.ofFn fun k : Fin n => g k.succ := by
      rw [List.ofFn_succ]
      simp [Fin.succ_ne_zero]
    have hs : ∀ m : Fin n, (List.ofFn fun k : Fin (n + 1) =>
        if k = m.succ then f k - g k else if k < m.succ then f k else g k) = f 0 ::
          List.ofFn fun k : Fin n => if k = m then f k.succ - g k.succ else if k < m then f k.succ else
            g k.succ := by
      intro m
      rw [List.ofFn_succ]
      simp [(Fin.succ_ne_zero m).symm, Fin.succ_inj, Fin.succ_lt_succ_iff]
    rw [Fin.sum_univ_succ, h0, sum_congr rfl fun m _ => by rw [hs m, List.prod_cons], ← mul_sum,
      ← ih (fun k => f k.succ) fun k => g k.succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons,
      List.prod_cons, List.prod_cons]
    noncomm_ring

/-- **Telescoping over the letters of a word**: old letters before the place `p`, new ones after it. -/
theorem map_prod_sub {α : Type*} (f g : α → R) (w : List α) :
    (w.map f).prod - (w.map g).prod = ∑ p ∈ range w.length, ((w.take p).map g).prod *
      (((w.drop p).take 1).map fun a => f a - g a).prod * ((w.drop (p + 1)).map f).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.take_succ_cons, List.drop_succ_cons, List.map_cons, List.prod_cons, mul_assoc,
      List.take_zero, List.drop_zero, List.map_nil, List.prod_nil, one_mul, mul_one]
    rw [← mul_sum]
    simp only [← mul_assoc]
    rw [← ih]
    noncomm_ring

end Telescoping

/-! ### 4. Marked words -/

section Marked
variable {𝔸 α : Type*}

/-- **A marked word**: the old letters `L false` before the place `p`, the letter at the place `p` from `L b`, and
the new letters `L true` after it. -/
def markWord [Monoid 𝔸] (L : Bool → α → 𝔸) (w : List α) (p : ℕ) (b : Bool) : 𝔸 :=
  ((w.take p).map (L false)).prod * (((w.drop p).take 1).map (L b)).prod *
    ((w.drop (p + 1)).map (L true)).prod

open Classical in
/-- The sign of a marked letter: it has to exist and to be long; new letters have the sign `1`, old ones `-1`. -/
def markSign (long : α → Prop) (w : List α) (p : ℕ) (b : Bool) : ℝ :=
  if ∃ a, w[p]? = some a ∧ long a then if b then 1 else -1 else 0

theorem markSign_eq_zero {long : α → Prop} {w : List α} {p : ℕ} (hp : w.length ≤ p) (b : Bool) :
    markSign long w p b = 0 := by
  rw [markSign, if_neg]
  rintro ⟨a, ha, -⟩
  rw [List.getElem?_eq_none hp] at ha
  simp at ha

theorem abs_markSign_le (long : α → Prop) (w : List α) (p : ℕ) (b : Bool) : |markSign long w p b| ≤ 1 := by
  rw [markSign]
  split_ifs <;> simp

/-- The marked words of one word give the difference of the new and of the old word. -/
theorem sum_markWord [Ring 𝔸] [Module ℝ 𝔸] [IsScalarTower ℝ 𝔸 𝔸] [SMulCommClass ℝ 𝔸 𝔸] {L : Bool → α → 𝔸}
    {long : α → Prop} (hlong : ∀ a, ¬ long a → L true a = L false a) (w : List α) :
    ∑ p ∈ range w.length, ∑ b : Bool, markSign long w p b • markWord L w p b =
      (w.map (L true)).prod - (w.map (L false)).prod := by
  rw [map_prod_sub]
  refine sum_congr rfl fun p hp => ?_
  have hp' := mem_range.mp hp
  have e1 : w[p]? = some w[p] := List.getElem?_eq_getElem hp'
  have e2 : (w.drop p).take 1 = [w[p]] := by
    rw [List.drop_eq_getElem_cons hp', List.take_succ_cons, List.take_zero]
  rw [Fintype.sum_bool, markWord, markWord, e2]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  by_cases h : long w[p]
  · have h2 : ∃ a, w[p]? = some a ∧ long a := ⟨_, e1, h⟩
    rw [markSign, markSign, if_pos h2, if_pos h2]
    simp only [if_true, if_false, Bool.false_eq_true, one_smul, neg_smul]
    noncomm_ring
  · have h2 : ¬ ∃ a, w[p]? = some a ∧ long a := by
      rintro ⟨a, ha, h3⟩
      rw [e1, Option.some.injEq] at ha
      exact h (ha ▸ h3)
    rw [markSign, markSign, if_neg h2, if_neg h2, zero_smul, zero_smul, add_zero, hlong _ h, sub_self,
      mul_zero, zero_mul]

variable [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {c m : List α → ℝ} {L : Bool → α → 𝔸}

/-- The marked words are absolutely summable if the coefficients have a majorant `m` that is submultiplicative at a
letter and absolutely summable with the norms of the new and of the old letters. -/
theorem summable_mark (h1 : ‖(1 : 𝔸)‖ ≤ 1) (hcm : ∀ w, |c w| ≤ m w)
    (hm : ∀ w₁ a w₂, m (w₁ ++ a :: w₂) ≤ m w₁ * m [a] * m w₂)
    (hL : ∀ b, Summable fun w : List α => m w * (w.map fun a => ‖L b a‖).prod) (long : α → Prop) :
    Summable fun y : List α × ℕ × Bool =>
      ‖(markSign long y.1 y.2.1 y.2.2 * c y.1) • markWord L y.1 y.2.1 y.2.2‖ := by
  have hm0 : ∀ w, 0 ≤ m w := fun w => (abs_nonneg _).trans (hcm w)
  let ψ : (List α × α × List α) × Bool → List α × ℕ × Bool :=
    fun x => (x.1.1 ++ x.1.2.1 :: x.1.2.2, x.1.1.length, x.2)
  have hψ : Function.Injective ψ := by
    rintro ⟨⟨w₁, a, w₂⟩, b⟩ ⟨⟨w₁', a', w₂'⟩, b'⟩ h
    simp only [ψ, Prod.mk.injEq] at h
    obtain ⟨h2, h3, h4⟩ := h
    obtain ⟨h5, h6⟩ := List.append_inj h2 h3
    rw [List.cons.injEq] at h6
    simp only [Prod.mk.injEq]
    exact ⟨⟨h5, h6⟩, h4⟩
  have hoff : ∀ y ∉ Set.range ψ,
      ‖(markSign long y.1 y.2.1 y.2.2 * c y.1) • markWord L y.1 y.2.1 y.2.2‖ = 0 := by
    rintro ⟨w, p, b⟩ hy
    rcases Nat.lt_or_ge p w.length with hp | hp
    · refine absurd ⟨⟨⟨w.take p, w[p], w.drop (p + 1)⟩, b⟩, ?_⟩ hy
      simp only [ψ, Prod.mk.injEq, List.length_take, min_eq_left hp.le, and_true]
      rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]
    · rw [markSign_eq_zero hp, zero_mul, zero_smul, norm_zero]
  refine (hψ.summable_iff hoff).mp ?_
  have hsing : ∀ b, Summable fun a : α => m [a] * ‖L b a‖ := fun b =>
    ((hL b).comp_injective (i := fun a : α => [a]) fun a a' h => by simpa using h).congr fun a => by
      simp
  have hG : Summable fun a : α => m [a] * ‖L true a‖ + m [a] * ‖L false a‖ := (hsing true).add (hsing false)
  have hnn : ∀ b (w : List α), 0 ≤ m w * (w.map fun a => ‖L b a‖).prod := fun b w =>
    mul_nonneg (hm0 _) (List.prod_nonneg fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
  have hGnn : ∀ a : α, 0 ≤ m [a] * ‖L true a‖ + m [a] * ‖L false a‖ := fun a =>
    add_nonneg (mul_nonneg (hm0 _) (norm_nonneg _)) (mul_nonneg (hm0 _) (norm_nonneg _))
  have h2 := ((hL false).mul_of_nonneg (hG.mul_of_nonneg (hL true) hGnn (hnn true)) (hnn false) fun x =>
    mul_nonneg (hGnn _) (hnn true _)).mul_of_nonneg (Summable.of_finite (f := fun _ : Bool => (1 : ℝ)))
    (fun x => mul_nonneg (hnn false _) (mul_nonneg (hGnn _) (hnn true _))) fun _ => zero_le_one
  refine Summable.of_nonneg_of_le (fun x => norm_nonneg _) ?_ h2
  rintro ⟨⟨w₁, a, w₂⟩, b⟩
  simp only [ψ, Function.comp_apply]
  have e1 : (w₁ ++ a :: w₂).take w₁.length = w₁ := List.take_left' rfl
  have e2 : (w₁ ++ a :: w₂).drop w₁.length = a :: w₂ := List.drop_left' rfl
  have e3 : (w₁ ++ a :: w₂).drop (w₁.length + 1) = w₂ := by
    rw [← List.drop_drop, e2, List.drop_succ_cons, List.drop_zero]
  rw [markWord, e1, e2, e3, norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  have h3 : ‖L b a‖ ≤ ‖L true a‖ + ‖L false a‖ := by
    cases b
    · exact le_add_of_nonneg_left (norm_nonneg _)
    · exact le_add_of_nonneg_right (norm_nonneg _)
  have h4 := StepWords.norm_list_prod_le h1 (L false) w₁
  have h5 := StepWords.norm_list_prod_le h1 (L true) w₂
  have h6 := abs_markSign_le long (w₁ ++ a :: w₂) w₁.length b
  have h7 := (hcm (w₁ ++ a :: w₂)).trans (hm w₁ a w₂)
  set A := (w₁.map fun a => ‖L false a‖).prod
  set B := (w₂.map fun a => ‖L true a‖).prod
  have hA0 : 0 ≤ A := List.prod_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _
  have hB0 : 0 ≤ B := List.prod_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _
  have hm₁ := hm0 w₁
  have hm₂ := hm0 w₂
  have hma := hm0 [a]
  calc |markSign long (w₁ ++ a :: w₂) w₁.length b| * |c (w₁ ++ a :: w₂)| *
        ‖(w₁.map (L false)).prod * L b a * (w₂.map (L true)).prod‖
      ≤ 1 * (m w₁ * m [a] * m w₂) * (A * (‖L true a‖ + ‖L false a‖) * B) := by
        refine mul_le_mul (mul_le_mul h6 h7 (abs_nonneg _) zero_le_one) ?_ (norm_nonneg _) (by positivity)
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h4 h3
          (norm_nonneg _) hA0)) h5 (norm_nonneg _) (by positivity))
    _ = m w₁ * A * ((m [a] * ‖L true a‖ + m [a] * ‖L false a‖) * (m w₂ * B)) := by ring

/-- **The difference of two sums over words as a sum over marked words.** -/
theorem hasSum_mark [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (hcm : ∀ w, |c w| ≤ m w)
    (hm : ∀ w₁ a w₂, m (w₁ ++ a :: w₂) ≤ m w₁ * m [a] * m w₂)
    (hL : ∀ b, Summable fun w : List α => m w * (w.map fun a => ‖L b a‖).prod) {long : α → Prop}
    (hlong : ∀ a, ¬ long a → L true a = L false a) :
    HasSum (fun y : List α × ℕ × Bool =>
        (markSign long y.1 y.2.1 y.2.2 * c y.1) • markWord L y.1 y.2.1 y.2.2)
      (∑' w : List α, c w • ((w.map (L true)).prod - (w.map (L false)).prod)) := by
  have hs := (summable_mark h1 hcm hm hL long).of_norm.hasSum
  have h2 := hs.prod_fiberwise (g := fun w : List α => c w • ((w.map (L true)).prod - (w.map (L false)).prod))
    fun w => by
      have h3 : HasSum (fun q : ℕ × Bool => (markSign long w q.1 q.2 * c w) • markWord L w q.1 q.2)
          (∑ q ∈ range w.length ×ˢ (univ : Finset Bool),
            (markSign long w q.1 q.2 * c w) • markWord L w q.1 q.2) :=
        hasSum_sum_of_ne_finset_zero fun q hq => by
          have hq' : w.length ≤ q.1 := by simpa using hq
          rw [markSign_eq_zero hq', zero_mul, zero_smul]
      convert h3 using 1
      dsimp only
      rw [sum_product, ← sum_markWord hlong, smul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [smul_sum]
      exact sum_congr rfl fun b _ => by rw [smul_smul, mul_comm (c w)]
  exact h2.tsum_eq ▸ hs

/-- Words with absolutely summable weights are summable. -/
theorem summable_words (h1 : ‖(1 : 𝔸)‖ ≤ 1) (hcm : ∀ w, |c w| ≤ m w) {f : α → 𝔸}
    (hf : Summable fun w : List α => m w * (w.map fun a => ‖f a‖).prod) :
    Summable fun w : List α => ‖c w • (w.map f).prod‖ :=
  hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun w => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hcm w) (StepWords.norm_list_prod_le h1 f w) (norm_nonneg _) ((abs_nonneg _).trans (hcm w))

theorem summable_words_reverse (h1 : ‖(1 : 𝔸)‖ ≤ 1) (hcm : ∀ w, |c w| ≤ m w) {f : α → 𝔸}
    (hf : Summable fun w : List α => m w * (w.map fun a => ‖f a‖).prod) :
    Summable fun w : List α => ‖c w • (w.map f).reverse.prod‖ :=
  hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun w => by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul (hcm w) ?_ (norm_nonneg _) ((abs_nonneg _).trans (hcm w))
    rw [← List.map_reverse]
    refine (StepWords.norm_list_prod_le h1 f w.reverse).trans (le_of_eq ?_)
    rw [List.map_reverse, List.prod_reverse]

theorem tsum_mark_eq [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (hcm : ∀ w, |c w| ≤ m w)
    (hL : ∀ b, Summable fun w : List α => m w * (w.map fun a => ‖L b a‖).prod) :
    ∑' w : List α, c w • ((w.map (L true)).prod - (w.map (L false)).prod) =
      (∑' w : List α, c w • (w.map (L true)).prod) - ∑' w : List α, c w • (w.map (L false)).prod := by
  rw [← (summable_words h1 hcm (hL true)).of_norm.tsum_sub (summable_words h1 hcm (hL false)).of_norm]
  exact tsum_congr fun w => smul_sub _ _ _

end Marked

/-! ### 5. The expansion over slots -/

section Slots
variable {𝔸 I J : Type*} {n : ℕ}

/-- The term of the forward factor `k` if the factor `m.1` is marked with the data `m.2`: new factors before the
marked one, old factors after it, and the marked factor at the place `m.1`. -/
def slotTerm (f : Bool → Fin n → J → 𝔸) (g : Fin n → J × ℕ × Bool → 𝔸) (m : Fin n × ℕ × Bool) (k : Fin n)
    (y : J) : 𝔸 :=
  if k = m.1 then g k (y, m.2.1, m.2.2) else if k < m.1 then f true k y else f false k y

variable [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem summable_norm_clm {β : Type*} (C : 𝔸 →L[ℝ] 𝔸) {f : β → 𝔸} (hf : Summable fun b => ‖f b‖) :
    Summable fun b => ‖C (f b)‖ :=
  (hf.mul_left ‖C‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => C.le_opNorm _

variable [CompleteSpace 𝔸] {f : Bool → Fin n → J → 𝔸} {V : Bool → Fin n → 𝔸} {g : Fin n → J × ℕ × Bool → 𝔸}

/-- A product with one marked factor, where the marked factor is the difference of the new and of the old one. -/
theorem hasSum_marked_slots (C : Fin n → 𝔸 →L[ℝ] 𝔸) (hf : ∀ b k, HasSum (f b k) (V b k))
    (hf' : ∀ b k, Summable fun y => ‖f b k y‖) (hg : ∀ k, HasSum (g k) (V true k - V false k))
    (hg' : ∀ k, Summable fun y => ‖g k y‖) (m : Fin n) :
    HasSum (fun y : (ℕ × Bool) × (Fin n → J) =>
        (List.ofFn fun k => C k (slotTerm f g (m, y.1) k (y.2 k))).prod)
      (List.ofFn fun k => if k = m then C k (V true k) - C k (V false k) else
        if k < m then C k (V true k) else C k (V false k)).prod ∧
    Summable fun y : (ℕ × Bool) × (Fin n → J) =>
      ‖(List.ofFn fun k => C k (slotTerm f g (m, y.1) k (y.2 k))).prod‖ := by
  -- the factors as sums over their terms together with the data of the mark
  let H : Fin n → J × ℕ × Bool → 𝔸 := fun k y =>
    if k = m then C k (g k y)
    else if y.2 = (0, false) then C k (f (decide (k < m)) k y.1) else 0
  let ι : J → J × ℕ × Bool := fun y => (y, (0, false))
  have hι : Function.Injective ι := fun y y' h => (Prod.mk.inj h).1
  have hoff : ∀ k, k ≠ m → ∀ y ∉ Set.range ι, H k y = 0 := fun k hk y hy => by
    simp only [H, if_neg hk]
    rw [if_neg]
    exact fun h => hy ⟨y.1, Prod.ext rfl h.symm⟩
  have hHι : ∀ k, k ≠ m → ∀ y, H k (ι y) = C k (f (decide (k < m)) k y) := fun k hk y => by
    simp only [H, ι, if_neg hk, if_true]
  have hH : ∀ k, HasSum (H k) (if k = m then C k (V true k) - C k (V false k) else
      if k < m then C k (V true k) else C k (V false k)) := by
    intro k
    by_cases hk : k = m
    · subst hk
      rw [if_pos rfl]
      have h2 := (C k).hasSum (hg k)
      rw [map_sub] at h2
      exact h2.congr_fun fun y => by simp only [H, if_true]
    · rw [if_neg hk]
      refine (hι.hasSum_iff (hoff k hk)).mp ((((C k).hasSum (hf (decide (k < m)) k)).congr_fun
        fun y => hHι k hk y).trans_eq ?_)
      by_cases h2 : k < m <;> simp [h2]
  have hHs : ∀ k, Summable fun y => ‖H k y‖ := by
    intro k
    by_cases hk : k = m
    · subst hk
      exact (summable_norm_clm (C k) (hg' k)).congr fun y => by simp only [H, if_true]
    · refine (hι.summable_iff fun y hy => by rw [hoff k hk y hy, norm_zero]).mp ?_
      exact (summable_norm_clm (C k) (hf' (decide (k < m)) k)).congr fun y => by
        rw [Function.comp_apply, hHι k hk y]
  obtain ⟨h2, h3⟩ := hasSum_prod_ofFn hH hHs
  -- the data of the mark belong to the marked factor
  let φ : (ℕ × Bool) × (Fin n → J) → Fin n → J × ℕ × Bool :=
    fun y k => (y.2 k, if k = m then y.1 else (0, false))
  have hφ : Function.Injective φ := by
    intro y y' h
    refine Prod.ext ?_ (funext fun k => congrArg Prod.fst (congrFun h k))
    have h4 := congrArg Prod.snd (congrFun h m)
    simpa [φ] using h4
  have hoff' : ∀ z ∉ Set.range φ, (List.ofFn fun k => H k (z k)).prod = 0 := by
    intro z hz
    by_contra h4
    refine hz ⟨((z m).2, fun k => (z k).1), funext fun k => ?_⟩
    simp only [φ]
    by_cases hk : k = m
    · subst hk; rw [if_pos rfl]
    · rw [if_neg hk]
      by_contra h5
      refine h4 (List.prod_eq_zero (List.mem_ofFn.mpr ⟨k, ?_⟩))
      refine hoff k hk (z k) fun ⟨w, hw⟩ => h5 ?_
      rw [← hw]
  have hφH : ∀ y : (ℕ × Bool) × (Fin n → J), (List.ofFn fun k => H k (φ y k)).prod =
      (List.ofFn fun k => C k (slotTerm f g (m, y.1) k (y.2 k))).prod := by
    intro y
    congr 1
    refine congrArg List.ofFn (funext fun k => ?_)
    by_cases hk : k = m
    · subst hk
      simp only [H, φ, slotTerm, if_true]
    · simp only [H, φ, slotTerm, if_neg hk, if_true]
      by_cases h5 : k < m <;> simp [h5]
  refine ⟨((hφ.hasSum_iff hoff').mpr h2).congr_fun fun y => (hφH y).symm,
    ((hφ.summable_iff fun z hz => by rw [hoff' z hz, norm_zero]).mpr h3).congr fun y => ?_⟩
  rw [Function.comp_apply, hφH y]

/-- **The expansion of `(∏ G_k) (∏ V'_k - ∏ V_k)`.** The factors `G_k`, `V_k = V false k` and `V'_k = V true k` are
absolutely convergent sums, and so are the differences `V'_k - V_k` with the terms `g k`. With the conjugations `C k`
the product is an absolutely convergent sum over the terms of all factors `G_k` (in reversed order), of all forward
factors, and over the marked factor with its data. -/
theorem hasSum_slots (C : Fin n → 𝔸 →L[ℝ] 𝔸) {fi : Fin n → I → 𝔸} {Vi : Fin n → 𝔸}
    (hfi : ∀ k, HasSum (fi k) (Vi k)) (hfi' : ∀ k, Summable fun y => ‖fi k y‖)
    (hf : ∀ b k, HasSum (f b k) (V b k)) (hf' : ∀ b k, Summable fun y => ‖f b k y‖)
    (hg : ∀ k, HasSum (g k) (V true k - V false k)) (hg' : ∀ k, Summable fun y => ‖g k y‖) :
    HasSum (fun x : (Fin n × ℕ × Bool) × (Fin n → I) × (Fin n → J) =>
        (List.ofFn fun k => C k (fi k (x.2.1 k))).reverse.prod *
          (List.ofFn fun k => C k (slotTerm f g x.1 k (x.2.2 k))).prod)
      ((List.ofFn fun k => C k (Vi k)).reverse.prod *
        ((List.ofFn fun k => C k (V true k)).prod - (List.ofFn fun k => C k (V false k)).prod)) ∧
    Summable fun x : (Fin n × ℕ × Bool) × (Fin n → I) × (Fin n → J) =>
      ‖(List.ofFn fun k => C k (fi k (x.2.1 k))).reverse.prod *
        (List.ofFn fun k => C k (slotTerm f g x.1 k (x.2.2 k))).prod‖ := by
  obtain ⟨h2, h3⟩ := hasSum_prod_ofFn_reverse (F := fun k y => C k (fi k y))
    (fun k => (C k).hasSum (hfi k)) fun k => summable_norm_clm (C k) (hfi' k)
  obtain ⟨h4, h5⟩ := hasSum_prod_fintype (f := fun x : Fin n × (ℕ × Bool) × (Fin n → J) =>
      (List.ofFn fun k => C k (slotTerm f g (x.1, x.2.1) k (x.2.2 k))).prod)
    (fun m => (hasSum_marked_slots C hf hf' hg hg' m).1)
    fun m => (hasSum_marked_slots C hf hf' hg hg' m).2
  rw [← prod_ofFn_sub (fun k => C k (V true k)) fun k => C k (V false k)] at h4
  obtain ⟨h6, h7⟩ := StepWords.hasSum_mul_norm h2 h4 h3 h5
  let e : (Fin n × ℕ × Bool) × (Fin n → I) × (Fin n → J) ≃
      (Fin n → I) × Fin n × (ℕ × Bool) × (Fin n → J) :=
    { toFun := fun x => (x.2.1, x.1.1, x.1.2, x.2.2)
      invFun := fun p => ((p.2.1, p.2.2.1), p.1, p.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e1 : (fun x : (Fin n × ℕ × Bool) × (Fin n → I) × (Fin n → J) =>
      (List.ofFn fun k => C k (fi k (x.2.1 k))).reverse.prod *
        (List.ofFn fun k => C k (slotTerm f g x.1 k (x.2.2 k))).prod) =
      (fun p : (Fin n → I) × Fin n × (ℕ × Bool) × (Fin n → J) =>
        (List.ofFn fun k => C k (fi k (p.1 k))).reverse.prod *
          (List.ofFn fun k => C k (slotTerm f g (p.2.1, p.2.2.1) k (p.2.2.2 k))).prod) ∘ e := rfl
  rw [e1]
  refine ⟨e.hasSum_iff.mpr h6, ?_⟩
  exact (e.summable_iff.mpr h7).congr fun x => rfl

end Slots

/-! ### 6. The factors `1 + F` and their inverses -/

section Neumann
variable {𝔸 X : Type*} [NormedRing 𝔸] [CompleteSpace 𝔸]

omit [NormedRing 𝔸] [CompleteSpace 𝔸] in
theorem hasSum_option_aux {E : Type*} [NormedAddCommGroup E] {f : Option X → E} {s : E}
    (hf : HasSum (fun x => f (some x)) s) : HasSum f (f none + s) := by
  have h1 : HasSum (fun o : Option X => if o = none then f none else 0) (f none) :=
    hasSum_ite_eq none (f none)
  have h2 : HasSum (fun o : Option X => o.elim 0 fun x => f (some x)) s := by
    refine ((Option.some_injective X).hasSum_iff ?_).mp hf
    rintro o ho
    cases o with
    | none => rfl
    | some x => exact absurd ⟨x, rfl⟩ ho
  refine (h1.add h2).congr_fun fun o => ?_
  cases o <;> simp

omit [NormedRing 𝔸] [CompleteSpace 𝔸] in
/-- The factor `1 + F` as a sum over the empty choice and the terms of `F`. -/
theorem hasSum_option {E : Type*} [NormedAddCommGroup E] {f : Option X → E} {s : E}
    (hf : HasSum (fun x => f (some x)) s) (hf' : Summable fun x => ‖f (some x)‖) :
    HasSum f (f none + s) ∧ Summable fun o => ‖f o‖ :=
  ⟨hasSum_option_aux hf, (hasSum_option_aux (f := fun o => ‖f o‖) hf'.hasSum).summable⟩

/-- **The Neumann series** of `(1 + F)⁻¹`, as a sum over the lists of terms of `F` with the sign of the length. -/
theorem hasSum_neumann (h1 : ‖(1 : 𝔸)‖ ≤ 1) {f : X → 𝔸} {F : 𝔸} (hf : HasSum f F)
    (hf' : Summable fun x => ‖f x‖) (hF : ∑' x, ‖f x‖ < 1) :
    HasSum (fun l : List X => (-1 : 𝔸) ^ l.length * (l.map f).prod) (∑' m : ℕ, (-F) ^ m) ∧
      (Summable fun l : List X => ‖(-1 : 𝔸) ^ l.length * (l.map f).prod‖) ∧
      (1 + F) * ∑' m : ℕ, (-F) ^ m = 1 ∧ (∑' m : ℕ, (-F) ^ m) * (1 + F) = 1 := by
  have e : ∀ l : List X, (l.map fun x => -f x).prod = (-1 : 𝔸) ^ l.length * (l.map f).prod := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      have hc := ((Commute.neg_one_left (f x)).pow_left l.length).eq
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons, pow_succ,
        mul_neg_one, neg_mul, neg_mul, ← mul_assoc, ← hc, mul_assoc]
  obtain ⟨h2, h3⟩ := StepWords.hasSum_list_prod h1 hf.neg (by simpa only [norm_neg] using hf')
    (by simpa only [norm_neg] using hF)
  have hn : ‖-F‖ < 1 := by
    rw [norm_neg, ← hf.tsum_eq]
    exact (norm_tsum_le_tsum_norm hf').trans_lt hF
  refine ⟨h2.congr_fun fun l => (e l).symm, h3.congr fun l => by rw [e l], ?_, ?_⟩
  · have := mul_neg_geom_series (-F) hn
    rwa [sub_neg_eq_add] at this
  · have := geom_series_mul_neg (-F) hn
    rwa [sub_neg_eq_add] at this

end Neumann

/-! ### 7. The interaction picture -/

section Interaction
variable {R ι : Type*}

theorem prod_mul_prod_reverse_inv [Monoid R] {u ui : ι → R} {l : List ι} (h : ∀ t ∈ l, u t * ui t = 1) :
    (l.map u).prod * (l.reverse.map ui).prod = 1 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    calc u t * (l.map u).prod * ((l.reverse.map ui).prod * ui t)
        = u t * ((l.map u).prod * (l.reverse.map ui).prod) * ui t := by simp only [mul_assoc]
      _ = 1 := by rw [ih fun s hs => h s (List.mem_cons_of_mem t hs), mul_one, h t List.mem_cons_self]

theorem prod_reverse_inv_mul_prod [Monoid R] {u ui : ι → R} {l : List ι} (h : ∀ t ∈ l, ui t * u t = 1) :
    (l.reverse.map ui).prod * (l.map u).prod = 1 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    calc (l.reverse.map ui).prod * ui t * (u t * (l.map u).prod)
        = (l.reverse.map ui).prod * (ui t * u t) * (l.map u).prod := by simp only [mul_assoc]
      _ = 1 := by rw [h t List.mem_cons_self, mul_one, ih fun s hs => h s (List.mem_cons_of_mem t hs)]

/-- The conjugation by the factors from the place `k` on: `D_{≥k}⁻¹ X D_{≥k}` with `D_{≥k} = U_k U_{k+1} ⋯`. -/
def conjFrom [Monoid R] (u ui : ι → R) (l : List ι) (k : ℕ) (X : R) : R :=
  ((l.drop k).reverse.map ui).prod * X * ((l.drop k).map u).prod

theorem conjFrom_cons_zero [Monoid R] (u ui : ι → R) (t : ι) (l : List ι) (X : R) :
    conjFrom u ui (t :: l) 0 X = (l.reverse.map ui).prod * ui t * X * (u t * (l.map u).prod) := by
  rw [conjFrom, List.drop_zero, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, List.map_cons, List.prod_cons]

theorem conjFrom_cons_succ [Monoid R] (u ui : ι → R) (t : ι) (l : List ι) (k : ℕ) (X : R) :
    conjFrom u ui (t :: l) (k + 1) X = conjFrom u ui l k X := by
  rw [conjFrom, conjFrom, List.drop_succ_cons]

/-- **The interaction picture**: `∏ Y_t U_t = D_{≥0} ∏ D_{≥k}⁻¹ Y_k D_{≥k}`. -/
theorem interaction_prod [Monoid R] {u ui : ι → R} {l : List ι} (h : ∀ t ∈ l, u t * ui t = 1) (y : ι → R)
    (d : ι) : (l.map fun t => y t * u t).prod =
      (l.map u).prod * ((List.range l.length).map fun k => conjFrom u ui l k (y (l.getD k d))).prod := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h1 := prod_mul_prod_reverse_inv (u := u) (ui := ui) (l := l) fun s hs => h s (List.mem_cons_of_mem t hs)
    have h2 := h t List.mem_cons_self
    have e : ((List.range (l.length + 1)).map fun k => conjFrom u ui (t :: l) k (y ((t :: l).getD k d))).prod =
        (l.reverse.map ui).prod * ui t * y t * (u t * (l.map u).prod) *
          ((List.range l.length).map fun k => conjFrom u ui l k (y (l.getD k d))).prod := by
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def, Nat.succ_eq_add_one,
        conjFrom_cons_succ, List.getD_cons_succ, List.getD_cons_zero, conjFrom_cons_zero]
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons, e,
      ih fun s hs => h s (List.mem_cons_of_mem t hs)]
    set D := (l.map u).prod
    set Di := (l.reverse.map ui).prod
    set P := ((List.range l.length).map fun k => conjFrom u ui l k (y (l.getD k d))).prod
    calc y t * u t * (D * P) = (u t * ui t) * y t * u t * D * P := by rw [h2, one_mul]; simp only [mul_assoc]
      _ = u t * (D * Di) * ui t * y t * u t * D * P := by rw [h1, mul_one]
      _ = u t * D * (Di * ui t * y t * (u t * D) * P) := by simp only [mul_assoc]

/-- **The interaction picture for the product of inverses**:
`(∏ Y_t U_t)⁻¹ = (∏ D_{≥k}⁻¹ Y_k⁻¹ D_{≥k}) D_{≥0}⁻¹`, in reversed order. -/
theorem interaction_prod_reverse [Monoid R] {u ui : ι → R} {l : List ι} (h : ∀ t ∈ l, u t * ui t = 1)
    (yi : ι → R) (d : ι) : (l.reverse.map fun t => ui t * yi t).prod =
      ((List.range l.length).reverse.map fun k => conjFrom u ui l k (yi (l.getD k d))).prod *
        (l.reverse.map ui).prod := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h1 := prod_mul_prod_reverse_inv (u := u) (ui := ui) (l := l) fun s hs => h s (List.mem_cons_of_mem t hs)
    have h2 := h t List.mem_cons_self
    have e : ((List.range (l.length + 1)).reverse.map fun k =>
        conjFrom u ui (t :: l) k (yi ((t :: l).getD k d))).prod =
        ((List.range l.length).reverse.map fun k => conjFrom u ui l k (yi (l.getD k d))).prod *
          ((l.reverse.map ui).prod * ui t * yi t * (u t * (l.map u).prod)) := by
      rw [List.range_succ_eq_map, List.reverse_cons, ← List.map_reverse, List.map_append, List.prod_append]
      simp only [List.map_map, List.map_singleton, List.prod_singleton, Function.comp_def, Nat.succ_eq_add_one,
        conjFrom_cons_succ, List.getD_cons_succ, List.getD_cons_zero, conjFrom_cons_zero]
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, List.length_cons, e,
      ih fun s hs => h s (List.mem_cons_of_mem t hs)]
    set D := (l.map u).prod
    set Di := (l.reverse.map ui).prod
    set P := ((List.range l.length).reverse.map fun k => conjFrom u ui l k (yi (l.getD k d))).prod
    calc P * Di * (ui t * yi t) = P * Di * ui t * yi t * (u t * ui t) := by
          rw [h2, mul_one]; simp only [mul_assoc]
      _ = P * Di * ui t * yi t * (u t * (D * Di) * ui t) := by rw [h1, mul_one]
      _ = P * (Di * ui t * yi t * (u t * D)) * (Di * ui t) := by simp only [mul_assoc]

/-- **The interaction picture of a correction.** The dense factors cancel in the product of the inverses times the
difference of two products with the same dense factors. -/
theorem interaction_sub [Ring R] {u ui : ι → R} {l : List ι} (h : ∀ t ∈ l, u t * ui t = 1)
    (h' : ∀ t ∈ l, ui t * u t = 1) (y y' yi : ι → R) (d : ι) :
    (l.reverse.map fun t => ui t * yi t).prod *
        ((l.map fun t => y' t * u t).prod - (l.map fun t => y t * u t).prod) =
      ((List.range l.length).reverse.map fun k => conjFrom u ui l k (yi (l.getD k d))).prod *
        (((List.range l.length).map fun k => conjFrom u ui l k (y' (l.getD k d))).prod -
          ((List.range l.length).map fun k => conjFrom u ui l k (y (l.getD k d))).prod) := by
  rw [interaction_prod_reverse h yi d, interaction_prod h y' d, interaction_prod h y d, ← mul_sub, mul_assoc,
    ← mul_assoc (l.reverse.map ui).prod, prod_reverse_inv_mul_prod h', one_mul]

end Interaction

/-! ### 8. The words of a propagator and of its inverse -/

section Words
open scoped Matrix.Norms.L2Operator
variable {V α : Type*} [Fintype V] [DecidableEq V] [Countable α] {q : ℕ}

/-- **The words of a propagator and of its inverse.** If the letters are absolutely summable at the radius `τ`, the sum
of the words with the Dyson coefficients at `τ` is the propagator of the generator `∑ s ^ deg x • D x` at the time `τ`,
and the sum of the reversed words with the sign of the length is its inverse. -/
theorem words_mul_inverse {deg : α → ℕ} {D : α → Op V q} {τ : ℝ} (hτ : 0 ≤ τ)
    (hD : Summable fun x => ‖D x‖ * τ ^ deg x) :
    (∑' w : List α, IntervalDyson.coef deg τ w • (w.map D).prod) *
        (∑' w : List α, ((-1 : ℝ) ^ w.length * IntervalDyson.coef deg τ w) • (w.map D).reverse.prod) = 1 ∧
      (∑' w : List α, ((-1 : ℝ) ^ w.length * IntervalDyson.coef deg τ w) • (w.map D).reverse.prod) *
        (∑' w : List α, IntervalDyson.coef deg τ w • (w.map D).prod) = 1 := by
  -- the generator, frozen outside of the interval of the radius
  set p : ℝ → ℝ := fun s => max (-τ) (min τ s) with hp
  have hpc : Continuous p := by fun_prop
  have hpm : ∀ s, p s ∈ Set.Icc (-τ) τ := fun s =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hpid : ∀ s, |s| ≤ τ → p s = s := fun s hs => by
    obtain ⟨h1, h2⟩ := abs_le.mp hs
    simp only [hp, min_eq_right h2, max_eq_right h1]
  have hgc : ContinuousOn (IntervalDyson.gen deg D) (Set.Icc (-τ) τ) := by
    refine continuousOn_tsum (fun a => ((continuous_pow (deg a)).smul continuous_const).continuousOn) hD
      fun a s hs => ?_
    rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) _) (norm_nonneg _)
  set A : ℝ → Op V q := fun s => IntervalDyson.gen deg D (p s) with hA
  have hAc : Continuous A := hgc.comp_continuous hpc hpm
  have hA' : ∀ s, |s| ≤ τ → A s = IntervalDyson.gen deg D s := fun s hs => by rw [hA]; simp only [hpid s hs]
  have h1 := IntervalDyson.hasSum_mul_right_le hD (X := prop A) (fun s hs => by
    rw [← hA' s hs]; exact hasDerivAt_prop hAc s) (t := τ) (abs_of_nonneg hτ).le
  have h2 := IntervalDyson.hasSum_neg_mul_left_le hD (X := propInv A) (fun s hs => by
    rw [← hA' s hs]; exact hasDerivAt_propInv hAc s) (t := τ) (abs_of_nonneg hτ).le
  simp only [prop_zero, propInv_zero, one_mul, mul_one] at h1 h2
  have e1 : (∑' w : List α, IntervalDyson.coef deg τ w • (w.map D).prod) = prop A τ := h1.tsum_eq
  have e2 : (∑' w : List α, ((-1 : ℝ) ^ w.length * IntervalDyson.coef deg τ w) •
      (w.map D).reverse.prod) = propInv A τ := h2.tsum_eq
  rw [e1, e2]
  exact ⟨prop_mul_propInv hAc τ, propInv_mul_prop hAc τ⟩

end Words

end GateSums

end GibbsDepth
