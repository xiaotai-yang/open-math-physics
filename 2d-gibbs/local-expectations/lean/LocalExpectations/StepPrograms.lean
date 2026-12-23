import LocalExpectations.RandomPrograms
import LocalExpectations.Implementation

/-!
# Programs for a step of the chain and for a query

The definition `Implementation` in Implementation.lean asks for a program `step` that realizes the
transition law `P_cl` on the labels, and for a program `query` whose result has a given mean. This file
reduces both to circuits.

* `exists_step_routine`: suppose that for every digit `i` of the label there is a circuit of size `s` that
  computes the conditional probability of this digit, given the other digits, up to an error `δ`. The
  circuits can read different addresses for different `i`. Then there is a routine for a step of the chain,
  with an error of `δ + d / 2^{r₁}` in total variation. Its cost is `s` times a polynomial in the logarithms
  of the sizes.
* `exists_query_program`: a circuit with random bits for the result gives the program for a query. The mean
  of the result is the average over the random bits.
* `Routine.law_init_append`, `Routine.mem_ok_of_run`, `Routine.mem_ok_of_eq`: how to use two routines
  together.
-/

noncomputable section
open Finset
open scoped ENNReal

namespace LocalExpectations
open Source Program

/-! ### Several routines -/

section Pair
variable {B : ℕ}

/-- The tables of a second routine are above everything that the first routine can touch. -/
theorem Routine.mem_ok_of_run (R₁ : Routine B) (R₂ : Routine R₁.top) {m t : Mem} (hm : m ∈ R₂.ok)
    (ht : t ∈ (R₁.run.law m).support) : t ∈ R₂.ok :=
  R₂.ok_congr m hm t fun _ ha _ => eq_of_mem_support R₁.reach_run ht ha

/-- The tables of the first routine remain correct if the second one does not change them. -/
theorem Routine.mem_ok_of_eq (R₁ : Routine B) {N₁ : ℕ} (hN₁ : N₁ ≤ B) {m t : Mem} (hm : m ∈ R₁.ok)
    (ht : ∀ a, N₁ ≤ a → a < R₁.top → t a = m a) : t ∈ R₁.ok :=
  R₁.ok_congr m hm t fun a ha ha' => ht a (hN₁.trans ha) ha'

/-- Write the tables of both routines. -/
theorem Routine.law_init_append (R₁ : Routine B) (R₂ : Routine R₁.top) (m : Mem) :
    ∃ m', m' ∈ R₁.ok ∧ m' ∈ R₂.ok ∧ (R₁.init ++ R₂.init).law m = PMF.pure m' ∧ ∀ a < B, m' a = m a := by
  obtain ⟨m₁, h1, h2, h3⟩ := R₁.law_init m
  obtain ⟨m₂, h4, h5, h6⟩ := R₂.law_init m₁
  exact ⟨m₂, R₁.ok_congr m₁ h1 m₂ fun a _ ha => h6 a ha, h4, by rw [law_append, h2, PMF.pure_bind, h5],
    fun a ha => (h6 a (ha.trans_le R₁.le_top)).trans (h3 a ha)⟩

end Pair

/-! ### A step of the chain -/

section Step

/-- The probability that a random number with `b` digits is below `q`. -/
theorem uniform_lt {b q : ℕ} (hq : q ≤ 2 ^ b) : (((PMF.uniformOfFintype (Fin b → Bool)).map
    fun ω => if decide (ofDigits ω < q) then (1 : Fin 2) else 0) 1).toReal = q / 2 ^ b := by
  have h3 : #{ω : Fin b → Bool | ofDigits ω < q} = q := by
    refine (card_bij (t := range q) (fun ω _ => ofDigits ω) (fun ω hω => ?_) (fun ω _ ω' _ h => ?_)
      fun a ha => ?_).trans (card_range q)
    · rw [mem_range]
      exact (mem_filter_univ ω).mp hω
    · funext j
      have h4 := congrArg (fun n => Nat.testBit n j) h
      simpa [testBit_ofDigits] using h4
    · have h4 := (mem_range.mp ha).trans_le hq
      exact ⟨fun j => a.testBit j, (mem_filter_univ _).mpr
        (by rw [ofDigits_testBit h4]; exact mem_range.mp ha), ofDigits_testBit h4⟩
  classical
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, ← Set.toFinset_card]
  congr 2
  refine Eq.trans (congrArg card ?_) h3
  ext ω
  simp

/-- The total variation distance of two laws on two letters. -/
theorem tv_fin_two (p q : PMF (Fin 2)) : tv p q ≤ |(p 1).toReal - (q 1).toReal| := by
  refine (tv_le_half_sum p q).trans ?_
  have h (p : PMF (Fin 2)) : (p 0).toReal = 1 - (p 1).toReal := by
    have h1 := TV.tsum_toReal p
    rw [tsum_fintype, Fin.sum_univ_two] at h1
    linarith
  have h1 : 1 - (p 1).toReal - (1 - (q 1).toReal) = -((p 1).toReal - (q 1).toReal) := by ring
  rw [Fin.sum_univ_two, h p, h q, h1, abs_neg]
  linarith

variable {d : ℕ}

/-- The label in the memory: the digit number `i` is at the address `label i`. -/
def labelAt (label : Fin d → ℕ) (m : Mem) : Fin d → Fin 2 := fun i => if m (label i) then 1 else 0

theorem Implementation.labelOf_eq {L R k w : ℕ} (𝓘 : Implementation L R k w) (m : Mem) :
    𝓘.labelOf m = labelAt 𝓘.label m := rfl

theorem labelAt_congr {label : Fin d → ℕ} {m m' : Mem} (h : ∀ i, m (label i) = m' (label i)) :
    labelAt label m = labelAt label m' := funext fun i => by rw [labelAt, labelAt, h]

/-- **A step of the chain.** Suppose that for every digit `i` of the label there is a circuit of size `s`
that computes a number `p i m ≤ 2^b` from the memory below `N`. The addresses that it reads can depend on
`i`. Then there is a routine that chooses a digit `i` at random and replaces it by `1` with probability `p i
m / 2^b`, and by `0` otherwise. If these probabilities are within `δ` of the conditional probabilities of
the weights `π`, then the law of the new label is within `δ + d / 2^{r₁}` of the transition law `P_cl`. -/
theorem exists_step_routine [Nonempty (Fin d)] {b N N₁ B s w l r₁ : ℕ} {label : Fin d → ℕ}
    (hlabel : Function.Injective label) (hN : ∀ i, label i < N) {p : Fin d → Mem → ℕ}
    (hp : ∀ i, NatSize (Source.mem N) s (p i)) (hpb : ∀ i m, p i m ≤ 2 ^ b) (hN₁ : N + s + 7 * b + 10 ≤ N₁)
    (hw : N₁ ≤ 2 ^ w) (hB : N₁ ≤ B) (hl : d ≤ 2 ^ l) (hl' : N + l ≤ N₁) :
    ∃ R : Routine B, R.init.cost ≤ (s + 7 * b + 11) * (w + 3) ^ 2 * 2 ^ l ∧
      R.run.cost ≤ (s + 7 * b + 11) * (8 * (w + 3) ^ 2 * (l + 1)) + r₁ * (14 * (l + 2) + 1) + 4 * l + 4 ∧
      ∀ m ∈ R.ok,
        (∀ t ∈ (R.run.law m).support, (∀ a < N, (∀ i, a ≠ label i) → t a = m a) ∧
          ∀ a, N₁ ≤ a → a < B → t a = m a) ∧
        ∀ {π : (Fin d → Fin 2) → ℝ} (hπ : ∀ z, 0 < π z) {δ : ℝ},
          (∀ i, |(p i m : ℝ) / 2 ^ b - heatBath π i (labelAt label m) 1| ≤ δ) →
            tv ((R.run.law m).map (labelAt label)) (gibbsLaw hπ (labelAt label m)) ≤ δ + d / 2 ^ r₁ := by
  -- the new digit
  let F : Fin d → (Fin b → Bool) → Mem → Unit → Bool := fun i ω m _ => decide (ofDigits ω < p i m)
  have hF (i : Fin d) : HasSize (Source.withCoins b N) (s + 6 * b + 7) fun x => F i x.1 x.2 := by
    have h1 := NatSize.lt (w := b + 1) (NatSize.coins b N) ((hp i).withCoins b)
      (fun x => (ofDigits_lt x.1).trans (by rw [pow_succ]; have := Nat.two_pow_pos b; omega))
      fun x => (hpb i x.2).trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos b; omega)
    have h2 : HasSize (Source.withCoins b N) (∑ _ : Unit, (0 + s + 6 * (b + 1) + 1)) fun x (_ : Unit) =>
        F i x.1 x.2 () :=
      HasSize.of_bits fun _ => h1
    exact h2.mono (by simp; omega)
  obtain ⟨R, h1, h2, h3⟩ := exists_select_random (F := F) (out := fun i _ => label i) hF (fun _ _ _ _ => rfl)
    (fun i _ => hN i) (N₁ := N₁) (by rw [Fintype.card_unit]; omega) hw hB hl hl' (r₁ := r₁)
  have hsize : selectSize Unit b (s + 6 * b + 7) = s + 7 * b + 11 := by
    rw [selectSize, Fintype.card_unit]
    ring
  rw [hsize] at h1 h2
  refine ⟨R, h1, h2, fun m hm => ?_⟩
  obtain ⟨h4, h5⟩ := h3 m hm
  refine ⟨fun t ht => ⟨fun a ha hne => ?_, (h5 t ht).2⟩, fun {π} hπ {δ} hδ => ?_⟩
  · obtain ⟨i, ω, h6⟩ := (h5 t ht).1
    have h7 := congrFun h6 a
    rw [low_of_lt ha, low_of_lt ha, Function.extend_apply' _ _ _ fun ⟨_, h⟩ => hne i h.symm] at h7
    exact h7
  · set z := labelAt label m with hz
    -- the label only depends on the memory below `N`
    have hlow (t : Mem) : labelAt label (low N t) = labelAt label t := labelAt_congr fun i => low_of_lt (hN i)
    have hmap (q : PMF Mem) : (q.map (low N)).map (labelAt label) = q.map (labelAt label) := by
      rw [PMF.map_comp]
      exact congrArg (fun f => PMF.map f _) (funext hlow)
    have hnew (i : Fin d) (ω : Fin b → Bool) :
        labelAt label (low N (Function.extend (fun _ => label i) (F i ω m) m)) =
          Function.update z i (if decide (ofDigits ω < p i m) then 1 else 0) := by
      rw [hlow]
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, labelAt, Function.Injective.extend_apply (fun _ _ _ => rfl) _ _ ()]
      · rw [Function.update_of_ne hj, labelAt, Function.extend_apply' _ _ _ fun ⟨_, h⟩ => hj (hlabel h).symm]
        rfl
    have h6 := (tv_map_le _ _ (labelAt label)).trans h4
    rw [hmap, PMF.map_bind] at h6
    refine (tv_triangle _ _ _).trans
      ((add_le_add h6 (tv_bind_right_le (η := δ) fun i _ => ?_)).trans (add_comm _ _).le)
    -- one digit
    have h7 : ((PMF.uniformOfFintype (Fin b → Bool)).map fun ω =>
        low N (Function.extend (fun _ => label i) (F i ω m) m)).map (labelAt label) =
          ((PMF.uniformOfFintype (Fin b → Bool)).map fun ω =>
            if decide (ofDigits ω < p i m) then (1 : Fin 2) else 0).map (Function.update z i) := by
      rw [PMF.map_comp, PMF.map_comp]
      exact congrArg (fun f => PMF.map f _) (funext fun ω => hnew i ω)
    rw [h7]
    refine (tv_map_le _ _ _).trans ((tv_fin_two _ _).trans ?_)
    rw [uniform_lt (hpb i m), heatBathLaw, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (heatBath_nonneg hπ i z 1)]
    exact hδ i

end Step

/-! ### A query -/

/-- **A query.** Let `q ω m < 2^{#result}` be a number that is computed from `r` random bits and from the
memory below `N` by a circuit of size `s`. The circuit can read the memory at computed addresses. There is a
program that writes this number to the addresses `result`. The mean of the result is the average over all
random bits. -/
theorem exists_query_program {r N s : ℕ} {q : (Fin r → Bool) → Mem → ℕ}
    (hq : NatSize (Source.withCoins r N) s fun x => q x.1 x.2) {result : List ℕ} (hres : result.Nodup)
    (hN : ∀ a ∈ result, a < N) (hlt : ∀ ω m, q ω m < 2 ^ result.length) :
    ∃ P : Program, P.cost ≤ r + s + 2 * result.length + 2 ∧ P.reach ≤ N + r + s + result.length + 2 ∧
      ∀ m, (∀ t ∈ (P.law m).support, ∀ a < N, a ∉ result → t a = m a) ∧
        ∀ digits, expect (P.law m) (fun t => t.fixed digits result) =
          (∑ ω, ((q ω m : ℝ) - 2 ^ (result.length - 1)) / 2 ^ digits) / 2 ^ r := by
  have hinj : Function.Injective fun k : Fin result.length => result.get k :=
    List.nodup_iff_injective_get.mp hres
  have hget (k : Fin result.length) : result.get k < N := hN _ (List.get_mem result k)
  obtain ⟨P, h1, h2, h3⟩ := HasSize.exists_random_program
    (F := fun ω m (k : Fin result.length) => (q ω m).testBit k)
    (hq.wire fun k : Fin result.length => (k : ℕ)) hinj hget
  rw [Fintype.card_fin] at h1 h2
  refine ⟨P, h1, h2, fun m => ⟨fun t ht a ha hne => ?_, fun digits => ?_⟩⟩
  · have h4 : low N t ∈ ((P.law m).map (low N)).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
    rw [h3] at h4
    obtain ⟨ω, -, h5⟩ := (PMF.mem_support_map_iff _ _ _).mp h4
    rw [← low_of_lt (m := t) ha, ← h5, low_of_lt ha,
      Function.extend_apply' _ _ _ fun ⟨k, h⟩ => hne (h ▸ List.get_mem result k)]
  · set X : Mem → ℝ := fun t => t.fixed digits result with hX
    have hXlow (t : Mem) : X (low N t) = X t := Mem.fixed_congr digits fun a ha => low_of_lt (hN a ha)
    have hbound (t : Mem) :
        |X t| ≤ 2 ^ result.length / 2 ^ digits + 2 ^ (result.length - 1) / 2 ^ digits := by
      have h4 : (t.nat result : ℝ) ≤ 2 ^ result.length := by exact_mod_cast (t.nat_lt result).le
      have h5 : X t = (t.nat result : ℝ) / 2 ^ digits - 2 ^ (result.length - 1) / 2 ^ digits := by
        rw [hX, ← sub_div]; rfl
      rw [h5]
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_nonneg (by positivity)).le)
      rw [abs_of_nonneg (by positivity)]
      gcongr
    have hval (ω : Fin r → Bool) : X (low N (Function.extend (fun k : Fin result.length => result.get k)
        (fun k => (q ω m).testBit k) m)) = ((q ω m : ℝ) - 2 ^ (result.length - 1)) / 2 ^ digits := by
      rw [hXlow, hX]
      change ((Mem.nat _ result : ℝ) - _) / _ = _
      rw [Mem.nat_eq_of_testBit (a := q ω m) (hlt ω m) fun i hi => hinj.extend_apply _ _ ⟨i, hi⟩]
    have h4 : expect (P.law m) X = expect ((P.law m).map (low N)) X := by
      rw [expect_map (X := X) (B := 2 ^ result.length / 2 ^ digits + 2 ^ (result.length - 1) / 2 ^ digits)
        fun t _ => hbound _]
      exact expect_congr fun t _ => (hXlow t).symm
    rw [h4, h3, expect_map (X := X)
      (B := 2 ^ result.length / 2 ^ digits + 2 ^ (result.length - 1) / 2 ^ digits) fun t _ => hbound _,
      expect_eq_sum (S := univ) fun _ _ => mem_univ _, sum_div]
    refine sum_congr rfl fun ω _ => ?_
    rw [hval, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, inv_mul_eq_div]

end LocalExpectations
