import LocalExpectations.Processes

/-!
# One acceptance rule (Section 7.1, Eq. (57))

Draw `g` from a law `D` and accept it with probability `a g`. If it is rejected, try again.

* `attempt D a f` is one attempt. The result is `f g`, or `none` if the attempt is rejected.
* `retry A b₀ N` makes at most `N` attempts, with the fixed answer `b₀` if all of them are rejected.
* `exists_accepted`: the conditional law of the result, given acceptance. The weights are multiplied by `a`
  and normalized.
* `expect_retry`: the exact mean of a function of the result. `tv_retry_le`: if an attempt is rejected with
  probability at most `r`, the result has the conditional law up to `r ^ N` in total variation.

**Eq. (57).** Here `1 / 2 ≤ Y ≤ 3 / 2`, and the draw is accepted with probability `Y / 2`. So `r = 3 / 4`.
* `updateLaw κ D Y i₀ N`: the index `i` is proposed with the weights `a i`, and it is the result.
  `tv_updateLaw_le`: the law is `a_i E Y_i / ∑ j, a_j E Y_j` up to `(3 / 4) ^ N`.
* `queryLaw D X Y N`: the result is the quotient `X / Y`. `abs_le_of_mem_queryLaw`: it is bounded by `2 C`
  if `|X| ≤ C`. `abs_expect_queryLaw_sub_le`: the mean is `E X / E Y` up to `2 C (3 / 4) ^ N`.
  `exists_tv_queryLaw_le`: the conditional law given acceptance has exactly this mean, and the law of the
  result is within `(3 / 4) ^ N` of it.
* `abs_expect_queryLaw_sub_div_le`: the same if the means of `X` and `Y` are known up to an error.

The conditions on `X` and `Y` are needed on the support of the draws only.
-/

noncomputable section
open scoped ENNReal

namespace LocalExpectations
open TV

variable {α β γ σ ι : Type*}

/-! ### Repeated attempts -/

/-- A coin that shows `true` with probability `p`, for `0 ≤ p ≤ 1`. -/
def coin (p : ℝ) : PMF Bool := PMF.bernoulli (min p.toNNReal 1) (min_le_right _ _)

theorem expect_coin {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (X : Bool → ℝ) :
    expect (coin p) X = p * X true + (1 - p) * X false := by
  have h : min p.toNNReal 1 = p.toNNReal := min_eq_left (Real.toNNReal_le_one.mpr h1)
  rw [expect, tsum_bool, coin, PMF.bernoulli_apply, PMF.bernoulli_apply, h]
  change ((1 - p.toNNReal : NNReal) : ℝ) * X false + (p.toNNReal : ℝ) * X true = _
  rw [NNReal.coe_sub (Real.toNNReal_le_one.mpr h1), Real.coe_toNNReal p h0, NNReal.coe_one, add_comm]

/-- **One attempt**: draw `g` from the law `D`, and accept it with probability `a g`. The result is `f g`,
or `none` if the attempt is rejected. -/
def attempt (D : PMF γ) (a : γ → ℝ) (f : γ → β) : PMF (Option β) :=
  D.bind fun g => (coin (a g)).map fun c => if c then some (f g) else none

/-- **At most `N` attempts**, with the fixed answer `b₀` if all of them are rejected. -/
def retry (A : PMF (Option β)) (b₀ : β) : ℕ → PMF β
  | 0 => PMF.pure b₀
  | N + 1 => A.bind fun o => o.elim (retry A b₀ N) PMF.pure

/-- The attempts as a process that stops at the first accepted result. -/
theorem retry_eq_processLaw (A : PMF (Option β)) (b₀ : β) (N : ℕ) :
    (processLaw N (fun _ (o : Option β) => o.elim A fun b => PMF.pure (some b)) none).map
      (fun o => o.getD b₀) = retry A b₀ N := by
  have h (b : β) (N : ℕ) :
      processLaw N (fun _ (o : Option β) => o.elim A fun b => PMF.pure (some b)) (some b) =
        PMF.pure (some b) := by
    induction N with
    | zero => rfl
    | succ N ih => exact (PMF.pure_bind _ _).trans ih
  induction N with
  | zero => exact PMF.pure_map _ _
  | succ N ih =>
    rw [retry]
    refine (PMF.map_bind _ _ _).trans (congrArg _ (funext fun o => ?_))
    cases o with
    | none => exact ih
    | some b => exact (congrArg _ (h b N)).trans (PMF.pure_map _ _)

section Retry
variable {D : PMF γ} {a : γ → ℝ} {f : γ → β} {b₀ : β} {N : ℕ}

theorem mem_support_retry {b : β} (h : b ∈ (retry (attempt D a f) b₀ N).support) :
    b = b₀ ∨ ∃ g ∈ D.support, b = f g := by
  induction N with
  | zero => exact Or.inl ((PMF.mem_support_pure_iff _ _).mp h)
  | succ N ih =>
    rw [retry, PMF.mem_support_bind_iff] at h
    obtain ⟨o, ho, h⟩ := h
    cases o with
    | none => exact ih h
    | some b' =>
      rw [attempt, PMF.mem_support_bind_iff] at ho
      obtain ⟨g, hg, ho⟩ := ho
      obtain ⟨c, -, ho⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
      have hb : b = b' := (PMF.mem_support_pure_iff _ _).mp h
      cases c with
      | false => exact absurd ho (by simp)
      | true => exact Or.inr ⟨g, hg, by rw [hb]; exact (Option.some.inj ho).symm⟩

/-- **The exact law of the result.** The mean of a function `X` of the result differs from its conditional
mean `E [a X] / E a`, given acceptance, by the factor `(1 - E a) ^ N` times the difference for the fixed
answer. -/
theorem expect_retry {X : β → ℝ} {B : ℝ} (ha : ∀ g ∈ D.support, 0 ≤ a g ∧ a g ≤ 1) (h0 : 0 < expect D a)
    (hX : ∀ b, |X b| ≤ B) (N : ℕ) :
    expect (retry (attempt D a f) b₀ N) X = expect D (fun g => a g * X (f g)) / expect D a +
      (1 - expect D a) ^ N * (X b₀ - expect D (fun g => a g * X (f g)) / expect D a) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hX b₀)
  have ha1 : ∀ g ∈ D.support, |a g| ≤ 1 := fun g hg => abs_le.mpr ⟨by linarith [(ha g hg).1], (ha g hg).2⟩
  have hax : ∀ g ∈ D.support, |a g * X (f g)| ≤ B := fun g hg => by
    rw [abs_mul]
    calc |a g| * |X (f g)| ≤ 1 * B := mul_le_mul (ha1 g hg) (hX _) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  induction N with
  | zero => rw [retry, expect_pure]; ring
  | succ N ih =>
    set e := expect (retry (attempt D a f) b₀ N) X with he
    have h1 : expect (retry (attempt D a f) b₀ (N + 1)) X =
        expect D (fun g => a g * X (f g)) + (1 - expect D a) * e := by
      -- the mean after one attempt with the result `o`
      let Φ : Option β → ℝ := fun o => expect (o.elim (retry (attempt D a f) b₀ N) PMF.pure) X
      have hel : ∀ o, |Φ o| ≤ B := fun o => abs_expect_le fun b _ => hX b
      have h5 : expect (attempt D a f) Φ =
          expect D fun g => expect ((coin (a g)).map fun c => if c then some (f g) else none) Φ :=
        expect_bind (B := B) fun _ _ o _ => hel o
      have h2 : ∀ g ∈ D.support, expect ((coin (a g)).map fun c => if c then some (f g) else none) Φ =
          a g * X (f g) + (1 + -a g) * e := fun g hg => by
        rw [expect_map (X := Φ) (B := B) fun _ _ => hel _, expect_coin (ha g hg).1 (ha g hg).2,
          ← sub_eq_add_neg]
        have e1 : Φ (some (f g)) = X (f g) := expect_pure (f g) X
        exact congrArg₂ (fun u v => a g * u + (1 - a g) * v) e1 rfl
      have h6 : expect (retry (attempt D a f) b₀ (N + 1)) X = expect (attempt D a f) Φ :=
        expect_bind (B := B) fun _ _ b _ => hX b
      rw [h6, h5]
      have h3 : ∀ g ∈ D.support, |(1 + -a g) * e| ≤ B := fun g hg => by
        rw [abs_mul]
        calc |1 + -a g| * |e| ≤ 1 * B := mul_le_mul
              (abs_le.mpr ⟨by linarith [(ha g hg).2], by linarith [(ha g hg).1]⟩)
              (abs_expect_le fun b _ => hX b) (abs_nonneg _) zero_le_one
          _ = B := one_mul B
      have h4 : expect D (fun g => (1 + -a g) * e) = (1 - expect D a) * e := by
        have e1 : (fun g => (1 + -a g) * e) = fun g => e * (1 + -1 * a g) := funext fun g => by ring
        rw [e1, expect_const_mul, expect_add (B := 1) (B' := 1) (fun _ _ => by rw [abs_one]) fun g hg => by
          rw [neg_one_mul, abs_neg]; exact ha1 g hg, expect_const, expect_const_mul]
        ring
      rw [expect_congr h2, expect_add hax h3, h4]
    rw [h1, ih]
    have h0' := h0.ne'
    field_simp
    ring

/-- **The conditional law of the result, given acceptance**: the weights of `D` are multiplied by `a` and
normalized. -/
theorem exists_accepted (ha : ∀ g ∈ D.support, 0 ≤ a g ∧ a g ≤ 1) (h0 : 0 < expect D a) (f : γ → β) :
    ∃ q : PMF β,
      (∀ S : Set β, prob q S = expect D (fun g => a g * S.indicator (fun _ => 1) (f g)) / expect D a) ∧
      (∀ b ∈ q.support, ∃ g ∈ D.support, b = f g) ∧
      ∀ (X : β → ℝ) (B : ℝ), (∀ b, |X b| ≤ B) →
        expect q X = expect D (fun g => a g * X (f g)) / expect D a := by
  have hs : ∑' g, D g * ENNReal.ofReal (a g) = ENNReal.ofReal (expect D a) := by
    have h1 := emean_ofReal_nonneg (p := D) (X := fun g => max (a g) 0) (b := 1) (fun g => le_max_right _ _)
      fun g hg => by
        change |max (a g) 0| ≤ 1
        rw [max_eq_left (ha g hg).1, abs_of_nonneg (ha g hg).1]
        exact (ha g hg).2
    rw [expect_congr (Y := a) fun g hg => max_eq_left (ha g hg).1] at h1
    rw [← h1]
    refine emean_congr fun g hg => ?_
    change ENNReal.ofReal (a g) = ENNReal.ofReal (max (a g) 0)
    rw [max_eq_left (ha g hg).1]
  let T : PMF γ := PMF.normalize (fun g => D g * ENNReal.ofReal (a g)) (by
    rw [hs]; exact (ENNReal.ofReal_pos.mpr h0).ne') (by rw [hs]; exact ENNReal.ofReal_ne_top)
  have hT : ∀ g, (T g).toReal = (D g).toReal * a g / expect D a := fun g => by
    rw [PMF.normalize_apply, hs, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal h0.le, div_eq_mul_inv]
    by_cases hg : D g = 0
    · rw [hg, ENNReal.toReal_zero]
      ring
    · rw [ENNReal.toReal_ofReal (ha g hg).1]
  have hTD : ∀ g ∈ T.support, g ∈ D.support := fun g hg hD =>
    ((PMF.mem_support_normalize_iff _ _ g).mp hg) (by rw [hD, zero_mul])
  have hmean : ∀ (X : β → ℝ) (B : ℝ), (∀ b, |X b| ≤ B) →
      expect (T.map f) X = expect D (fun g => a g * X (f g)) / expect D a := fun X B hX => by
    rw [expect_map (B := B) fun g _ => hX _, expect, expect, ← tsum_div_const]
    exact tsum_congr fun g => by rw [hT g]; ring
  refine ⟨T.map f, fun S => ?_, fun b hb => ?_, hmean⟩
  · rw [prob_eq_expect, hmean _ 1 (abs_indicator_le S)]
  · obtain ⟨g, hg, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact ⟨g, hTD g hg, rfl⟩

/-- **The bounded number of attempts.** Let `q` be the conditional law of the result, given acceptance: the
law of `f g`, with the weights of `D` multiplied by `a` and normalized. If every attempt is accepted with
probability at least `1 - r`, then at most `N` attempts give the law `q` up to `r ^ N` in total variation.
-/
theorem tv_retry_le {q : PMF β} {r : ℝ} (ha : ∀ g ∈ D.support, 0 ≤ a g ∧ a g ≤ 1) (hr : 1 - r ≤ expect D a)
    (hr1 : r < 1)
    (hq : ∀ S : Set β, prob q S = expect D (fun g => a g * S.indicator (fun _ => 1) (f g)) / expect D a) :
    tv (retry (attempt D a f) b₀ N) q ≤ r ^ N := tv_le fun S => by
  have h0 : 0 < expect D a := by linarith
  have h1 : expect D a ≤ 1 := (abs_le.mp (abs_expect_le fun g hg =>
    abs_le.mpr ⟨by linarith [(ha g hg).1], (ha g hg).2⟩)).2
  rw [prob_eq_expect, expect_retry ha h0 (abs_indicator_le S), ← hq]
  have h2 : S.indicator (fun _ => (1 : ℝ)) b₀ - prob q S ≤ 1 := by
    linarith [(abs_le.mp (abs_indicator_le S b₀)).2, prob_nonneg q S]
  have h3 : (1 - expect D a) ^ N ≤ r ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
  have h4 : 0 ≤ (1 - expect D a) ^ N := pow_nonneg (by linarith) N
  nlinarith

end Retry

/-! ### Eq. (57) -/

section Rule
variable {D : PMF γ} {X Y : γ → ℝ} {C : ℝ} {N : ℕ}

/-- **The draw for an observable query.** Draw `g` from the law `D`, accept with probability `Y g / 2`, and
return the quotient `X g / Y g`. The fixed answer is zero. -/
def queryLaw (D : PMF γ) (X Y : γ → ℝ) (N : ℕ) : PMF ℝ :=
  retry (attempt D (fun g => Y g / 2) fun g => X g / Y g) 0 N

/-- **The draw for an update.** The index `i` is proposed with the law `κ`. Then `g` is drawn from the law
`D i`, and it is accepted with probability `Y i g / 2`. The result is the index. The fixed answer is `i₀`.
-/
def updateLaw (κ : PMF ι) (D : ι → PMF γ) (Y : ι → γ → ℝ) (i₀ : ι) (N : ℕ) : PMF ι :=
  retry (attempt (κ.bind fun i => (D i).map (Prod.mk i)) (fun x => Y x.1 x.2 / 2) Prod.fst) i₀ N

theorem TV.expect_half (D : PMF γ) (Y : γ → ℝ) : expect D (fun g => Y g / 2) = expect D Y / 2 := by
  have e : (fun g => Y g / 2) = fun g => (1 / 2) * Y g := funext fun g => by ring
  rw [e, expect_const_mul]
  ring

theorem TV.half_range (hY : ∀ g ∈ D.support, 1 / 2 ≤ Y g ∧ Y g ≤ 3 / 2) (g : γ) (hg : g ∈ D.support) :
    0 ≤ Y g / 2 ∧ Y g / 2 ≤ 1 := ⟨by linarith [(hY g hg).1], by linarith [(hY g hg).2]⟩

theorem TV.expect_range (hY : ∀ g ∈ D.support, 1 / 2 ≤ Y g ∧ Y g ≤ 3 / 2) :
    1 / 2 ≤ expect D Y ∧ expect D Y ≤ 3 / 2 := by
  have h1 : ∀ g ∈ D.support, |Y g| ≤ 3 / 2 := fun g hg => abs_le.mpr ⟨by linarith [(hY g hg).1], (hY g hg).2⟩
  have hc : ∀ c : ℝ, |c| ≤ 2 → ∀ g ∈ D.support, |(fun _ => c : γ → ℝ) g| ≤ 2 := fun c hc _ _ => hc
  have h2 := expect_mono (hc (1 / 2) (by norm_num [abs_of_pos])) h1 fun g hg => (hY g hg).1
  have h3 := expect_mono h1 (hc (3 / 2) (by norm_num [abs_of_pos])) fun g hg => (hY g hg).2
  rw [expect_const] at h2 h3
  exact ⟨h2, h3⟩

theorem TV.abs_div_le (hY : ∀ g ∈ D.support, 1 / 2 ≤ Y g ∧ Y g ≤ 3 / 2)
    (hX : ∀ g ∈ D.support, |X g| ≤ C) (g : γ) (hg : g ∈ D.support) : |X g / Y g| ≤ 2 * C := by
  have h1 : 0 < Y g := by linarith [(hY g hg).1]
  rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]
  nlinarith [hX g hg, (hY g hg).1, abs_nonneg (X g)]

/-- **Eq. (57) for a query.** The result is at most `2 C` in modulus, if `|X| ≤ C`. -/
theorem abs_le_of_mem_queryLaw (hY : ∀ g ∈ D.support, 1 / 2 ≤ Y g ∧ Y g ≤ 3 / 2)
    (hX : ∀ g ∈ D.support, |X g| ≤ C) {x : ℝ} (h : x ∈ (queryLaw D X Y N).support) : |x| ≤ 2 * C := by
  obtain ⟨g₀, hg₀⟩ := D.support_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hX g₀ hg₀)
  rcases mem_support_retry h with rfl | ⟨g, hg, rfl⟩
  · rw [abs_zero]; linarith
  · exact abs_div_le hY hX g hg

/-- The mean of a bounded function of the quotient, given acceptance. -/
theorem TV.expect_quotient (hY : ∀ g ∈ D.support, 1 / 2 ≤ Y g ∧ Y g ≤ 3 / 2) (hX : ∀ g ∈ D.support, |X g| ≤ C)
    {T : ℝ → ℝ} (hT : ∀ x, |x| ≤ 2 * C → T x = x) :
    expect D (fun g => Y g / 2 * T (X g / Y g)) / expect D (fun g => Y g / 2) = expect D X / expect D Y := by
  have h3 : expect D (fun g => Y g / 2 * T (X g / Y g)) = expect D X / 2 := by
    rw [← expect_half]
    refine expect_congr fun g hg => ?_
    have h1 : Y g ≠ 0 := by linarith [(hY g hg).1]
    rw [hT _ (abs_div_le hY hX g hg)]
    field_simp
  rw [h3, expect_half]
  exact div_div_div_cancel_right₀ two_ne_zero _ _

/-- The identity function, cut off at `± c`. -/
def TV.clip (c x : ℝ) : ℝ := max (-c) (min c x)

theorem TV.abs_clip_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |clip c x| ≤ c :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem TV.clip_eq {c x : ℝ} (h : |x| ≤ c) : clip c x = x := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

/-- **Eq. (57) for a query.** The mean of the result of at most `N` attempts is `E X / E Y`, up to the
factor `1 - r ^ N` with `r = 1 - E Y / 2 ≤ 3 / 4`. -/
theorem expect_queryLaw (hY : ∀ g ∈ D.support, 1 / 2 ≤ Y g ∧ Y g ≤ 3 / 2) (hX : ∀ g ∈ D.support, |X g| ≤ C) :
    expect (queryLaw D X Y N) (fun x => x) = (1 - (1 - expect D Y / 2) ^ N) * (expect D X / expect D Y) := by
  obtain ⟨g₀, hg₀⟩ := D.support_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hX g₀ hg₀)
  obtain ⟨h1, h2⟩ := expect_range hY
  rw [expect_congr (Y := clip (2 * C)) fun x hx => (clip_eq (abs_le_of_mem_queryLaw hY hX hx)).symm, queryLaw,
    expect_retry (half_range hY) (by rw [expect_half]; linarith) (abs_clip_le (by linarith)),
    expect_quotient hY hX fun x hx => clip_eq hx, clip_eq (by rw [abs_zero]; linarith), expect_half]
  ring

/-- **Eq. (57) for a query.** The mean of the result of at most `N` attempts is within `2 C (3 / 4) ^ N` of
`E X / E Y`. -/
theorem abs_expect_queryLaw_sub_le (hY : ∀ g ∈ D.support, 1 / 2 ≤ Y g ∧ Y g ≤ 3 / 2)
    (hX : ∀ g ∈ D.support, |X g| ≤ C) :
    |expect (queryLaw D X Y N) (fun x => x) - expect D X / expect D Y| ≤ 2 * C * (3 / 4) ^ N := by
  obtain ⟨g₀, hg₀⟩ := D.support_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hX g₀ hg₀)
  obtain ⟨h1, h2⟩ := expect_range hY
  have h3 : |expect D X| ≤ C := abs_expect_le hX
  have h4 : |expect D X / expect D Y| ≤ 2 * C := by
    rw [abs_div, abs_of_pos (by linarith : 0 < expect D Y), div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (expect D X)]
  have h5 : (1 - expect D Y / 2) ^ N ≤ (3 / 4) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
  have h6 : 0 ≤ (1 - expect D Y / 2) ^ N := pow_nonneg (by linarith) N
  rw [expect_queryLaw hY hX, show (1 - (1 - expect D Y / 2) ^ N) * (expect D X / expect D Y) -
    expect D X / expect D Y = -((1 - expect D Y / 2) ^ N * (expect D X / expect D Y)) by ring, abs_neg,
    abs_mul, abs_of_nonneg h6, mul_comm (2 * C)]
  exact mul_le_mul h5 h4 (abs_nonneg _) (by positivity)

/-- **Eq. (57) for a query, in total variation.** The conditional law `p` of the quotient `X / Y`, given
acceptance, has the mean `E X / E Y`. At most `N` attempts give this law up to `(3 / 4) ^ N`. -/
theorem exists_tv_queryLaw_le (hY : ∀ g ∈ D.support, 1 / 2 ≤ Y g ∧ Y g ≤ 3 / 2)
    (hX : ∀ g ∈ D.support, |X g| ≤ C) : ∃ p : PMF ℝ,
      (∀ S : Set ℝ, prob p S = expect D (fun g => Y g * S.indicator (fun _ => 1) (X g / Y g)) / expect D Y) ∧
      (∀ x ∈ p.support, |x| ≤ 2 * C) ∧ expect p (fun x => x) = expect D X / expect D Y ∧
      ∀ N, tv (queryLaw D X Y N) p ≤ (3 / 4) ^ N := by
  obtain ⟨g₀, hg₀⟩ := D.support_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hX g₀ hg₀)
  obtain ⟨h1, h2⟩ := expect_range hY
  have h0 : 0 < expect D fun g => Y g / 2 := by rw [expect_half]; linarith
  obtain ⟨p, hp, hsupp, hmean⟩ := exists_accepted (half_range hY) h0 fun g => X g / Y g
  have hb : ∀ x ∈ p.support, |x| ≤ 2 * C := fun x hx => by
    obtain ⟨g, hg, rfl⟩ := hsupp x hx
    exact abs_div_le hY hX g hg
  refine ⟨p, fun S => ?_, hb, ?_, fun N => tv_retry_le (half_range hY) (by rw [expect_half]; linarith)
    (by norm_num) hp⟩
  · have e : (fun g => Y g / 2 * S.indicator (fun _ => (1 : ℝ)) (X g / Y g)) =
        fun g => (1 / 2) * (Y g * S.indicator (fun _ => 1) (X g / Y g)) := funext fun g => by ring
    rw [hp, e, expect_const_mul, expect_half, one_div_mul_eq_div]
    exact div_div_div_cancel_right₀ two_ne_zero _ _
  · rw [expect_congr (Y := clip (2 * C)) fun x hx => (clip_eq (hb x hx)).symm,
      hmean (clip (2 * C)) (2 * C) (abs_clip_le (by linarith)), expect_quotient hY hX fun x hx => clip_eq hx]

/-- **Eq. (57) for an update.** The proposal has the weights `a i`. The conditional law of the index, given
acceptance, is `a_i E Y_i / ∑ j, a_j E Y_j`. At most `N` attempts give this law up to `(3 / 4) ^ N` in total
variation. -/
theorem tv_updateLaw_le [Fintype ι] {κ : PMF ι} {D : ι → PMF γ} {Y : ι → γ → ℝ} {i₀ : ι} {a : ι → ℝ}
    {p : PMF ι}
    (hY : ∀ i, ∀ g ∈ (D i).support, 1 / 2 ≤ Y i g ∧ Y i g ≤ 3 / 2) (hκ : ∀ i, (κ i).toReal = a i / ∑ j, a j)
    (hp : ∀ i, (p i).toReal = a i * expect (D i) (Y i) / ∑ j, a j * expect (D j) (Y j)) :
    tv (updateLaw κ D Y i₀ N) p ≤ (3 / 4) ^ N := by
  classical
  set E := κ.bind fun i => (D i).map (Prod.mk i) with hE
  have hmem : ∀ x ∈ E.support, x.2 ∈ (D x.1).support := fun x hx => by
    obtain ⟨i, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    obtain ⟨g, hg, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact hg
  have hY' : ∀ x ∈ E.support, 1 / 2 ≤ Y x.1 x.2 ∧ Y x.1 x.2 ≤ 3 / 2 := fun x hx => hY x.1 x.2 (hmem x hx)
  -- means under the law of the proposal
  have h1 (F : ι → γ → ℝ) (B : ℝ) (hF : ∀ i, ∀ g ∈ (D i).support, |F i g| ≤ B) :
      expect E (fun x => F x.1 x.2) = ∑ i, (κ i).toReal * expect (D i) (F i) := by
    rw [hE, expect_bind (B := B) fun i _ x hx => by
      obtain ⟨g, hg, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact hF i g hg]
    refine (tsum_fintype _).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg _ (expect_map (X := fun x : ι × γ => F x.1 x.2) (B := B) fun g hg => hF i g hg)
  have hYb : ∀ i, ∀ g ∈ (D i).support, |Y i g / 2| ≤ 1 := fun i g hg => abs_le.mpr
    ⟨by linarith [(half_range (hY i) g hg).1], (half_range (hY i) g hg).2⟩
  have hs : ∑ j, a j ≠ 0 := fun h => by
    have h2 : ∑ i, (κ i).toReal = 1 := (tsum_fintype _).symm.trans (tsum_toReal κ)
    rw [Finset.sum_congr rfl fun i _ => by rw [hκ i, h, div_zero]] at h2
    simp at h2
  have h2 := h1 (fun i g => Y i g / 2) 1 hYb
  simp only [expect_half] at h2
  have h3 : expect E (fun x => Y x.1 x.2 / 2) = (∑ j, a j * expect (D j) (Y j)) / (2 * ∑ j, a j) := by
    refine (expect_half E fun x => Y x.1 x.2).trans (h2.trans ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hκ i]
    field_simp
  have h4 := expect_range hY'
  refine tv_retry_le (half_range hY') (by rw [expect_half]; linarith) (by norm_num) fun S => ?_
  have h5 := h1 (fun i g => Y i g / 2 * S.indicator (fun _ => 1) i) 1 fun i g hg => by
    rw [abs_mul]
    exact mul_le_one₀ (hYb i g hg) (abs_nonneg _) (abs_indicator_le S i)
  have h6 : expect E (fun x => Y x.1 x.2 / 2 * S.indicator (fun _ => 1) x.1) =
      (∑ i, a i * expect (D i) (Y i) * S.indicator (fun _ => 1) i) / (2 * ∑ j, a j) := by
    rw [h5, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (fun g => Y i g / 2 * S.indicator (fun _ => 1) i) =
        fun g => (S.indicator (fun _ => 1) i / 2) * Y i g := funext fun g => by ring
    change (κ i).toReal * expect (D i) (fun g => Y i g / 2 * S.indicator (fun _ => 1) i) = _
    rw [e, expect_const_mul, hκ i]
    field_simp
  have h7 : ∑ j, a j * expect (D j) (Y j) ≠ 0 := fun h => by
    rw [h, zero_div, expect_half] at h3
    linarith
  rw [h6, h3, prob_eq_expect]
  refine (tsum_fintype _).trans ?_
  rw [div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero hs), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp i]
  ring

end Rule

/-- **The acceptance rule for a query**, Section 7.1. The means of `X` and `Y` are within `δ` of `x` and
`y`, with `|x| ≤ y`. Then the mean of the result of at most `N` attempts is within `2 C (3 / 4) ^ N + 4 δ`
of `x / y`. -/
theorem abs_expect_queryLaw_sub_div_le {D : PMF γ} {X Y : γ → ℝ} {C x y δ : ℝ} {N : ℕ}
    (hY : ∀ g ∈ D.support, 1 / 2 ≤ Y g ∧ Y g ≤ 3 / 2) (hX : ∀ g ∈ D.support, |X g| ≤ C)
    (hx : |expect D X - x| ≤ δ)
    (hy : |expect D Y - y| ≤ δ) (hy0 : 0 < y) (hxy : |x| ≤ y) :
    |expect (queryLaw D X Y N) (fun t => t) - x / y| ≤ 2 * C * (3 / 4) ^ N + 4 * δ := by
  have h1 := abs_expect_queryLaw_sub_le (N := N) hY hX
  obtain ⟨h2, -⟩ := expect_range hY
  have h3 : 0 < expect D Y := by linarith
  have h4 : |expect D X / expect D Y - x / y| ≤ 4 * δ := by
    have h5 : expect D X / expect D Y - x / y =
        ((expect D X - x) + x / y * (y - expect D Y)) / expect D Y := by
      field_simp
      ring
    have h6 : |x / y| ≤ 1 := by rwa [abs_div, abs_of_pos hy0, div_le_one hy0]
    have h7 : |x / y * (y - expect D Y)| ≤ 1 * δ := by
      rw [abs_mul, abs_sub_comm y]
      exact mul_le_mul h6 hy (abs_nonneg _) zero_le_one
    have h8 := abs_add_le (expect D X - x) (x / y * (y - expect D Y))
    rw [h5, abs_div, abs_of_pos h3, div_le_iff₀ h3]
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hx
    nlinarith
  have h5 := abs_add_le (expect (queryLaw D X Y N) (fun t => t) - expect D X / expect D Y)
    (expect D X / expect D Y - x / y)
  rw [sub_add_sub_cancel] at h5
  linarith

end LocalExpectations
