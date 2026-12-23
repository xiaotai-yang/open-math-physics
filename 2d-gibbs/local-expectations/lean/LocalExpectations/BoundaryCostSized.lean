import LocalExpectations.BoxRecursion
import LocalExpectations.CutWeights
import LocalExpectations.MeasurementInfluence

/-!
# Lemma 6 with an explicit temperature dependence, for the labels of the measurement

`exists_boundaryCost`: the conditional variance over all labels in a ball of radius `ℓ`, for given labels off
the ball, is at most `exp (a (1 + b) ℓ + m^{e'})` times a sum of conditional variances over single labels.
Here `b` bounds the strength of the interaction, `m` is the pitch of the mesh, and `a` depends only on the
range and on the numbers of the colors. This is Eq. (43) of the paper, where `L_β = m^{e'}` and
`C Δ = a (1 + b)`. The version at fixed temperature is in `BoundaryCost.lean`. There the coefficient of `ℓ`
is exponential in a power of `m`.

The proof is the long proof in Section 5.3 of the paper. Its parts:
* `AmplitudeCut.lean`: the thermal amplitude can be cut at the boundary of a region, Eq. (44).
* `CutWeights.lean`: so the labels on the two sides of a region are almost independent (`RegionCuts`).
* `BoxRecursion.lean`: from this the variance over a box is bounded by recursion.
* `MeasurementInfluence.lean`: the constants of Lemma 5 for the measurement.
* This file: `regionCuts_measurement`, the criterion for the labels of the measurement, and
  `exists_box_numbers`, the choice of the width `h` of the strips as a power of `m`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
open LocalMeasurement

/-! ### The criterion for the labels of the measurement -/

/-- **The labels of the measurement on the two sides of every box are almost independent**, `RegionCuts`. The
coefficient of the length is `κ (1 + b)`, where `κ` depends only on the range. -/
theorem regionCuts_measurement (R : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 1 ≤ κ ∧
    ∀ (𝒩 : MeasurementNumbers) (b : ℝ), 0 ≤ b → C₀ * (1 + b) ≤ Real.log 𝒩.s →
      ∀ {L : ℕ} [NeZero L] (S : MeasurementSetup 𝒩 R b L) (H₀ H H' : Interaction L 2 R b) {T C₁ C : ℝ},
        0 ≤ T → LocalInfluence₃ (fun i : flags L S.n 𝒩.k => S.pos H₀ i) T C₁ C
          ((S.instrument H₀ H').weight (inputMat S.G H (wireCopy L S.n 𝒩.k))) → ∀ h : ℕ,
        770 * 10000 ^ 2 * 𝒩.s + 4 * 10000 * 𝒩.s + (stepRounds 𝒩.D₁ 𝒩.D₂ + 2) * 𝒩.radius ≤ h →
          RegionCuts (fun i : flags L S.n 𝒩.k => S.pos H₀ i)
            ((S.instrument H₀ H').weight (inputMat S.G H (wireCopy L S.n 𝒩.k))) h (κ * (1 + b))
            (κ * (1 + b) * 𝒩.s) (4 * T * (5 * 𝒩.k + 3 : ℕ)) (2 * C₁) C := by
  obtain ⟨C₀, κ, hC₀, hκ, hcut⟩ := exists_amplitudeCut_box R 10000
  refine ⟨C₀, 16 * max κ 1, hC₀, by linarith [le_max_right κ 1], ?_⟩
  intro 𝒩 b hb hs L _ S H₀ H H' T C₁ C hT hinf h hh
  have hκ' : κ ≤ max κ 1 := le_max_left _ _
  have hN₀ : ∀ x, #{i : flags L S.n 𝒩.k | S.pos H₀ i = x} ≤ 5 * 𝒩.k + 3 := fun x =>
    InstrumentComparison.card_flags_le (S.card_pos_le H₀) (flags L S.n 𝒩.k) x
  have key := (S.instrument H₀ H').regionCuts (copy := wireCopy L S.n 𝒩.k) (fun _ => rfl)
    (S.copy_notMem_blank H₀ H') S.G H hN₀ hT hinf (ρ := 770 * 10000 ^ 2 * 𝒩.s) (t := 4 * 10000 * 𝒩.s)
    (h := h) (a := max κ 1 * (1 + b)) (e := max κ 1 * (1 + b) * 𝒩.s) (fun x y n₁ n₂ h₁ h₁' h₂ h₂' => by
      obtain ⟨Ω, hΩ, hΩ', ⟨cut⟩⟩ :=
        hcut H S.G S.scale_M (by rw [S.scale_s]; exact hs) x y n₁ n₂ h₁ h₁' h₂ h₂'
      rw [S.scale_s] at hΩ' cut
      refine ⟨Ω, hΩ, hΩ', ⟨cut.mono Subset.rfl ?_⟩⟩
      have h3 : κ * (1 + b) * (n₁ + n₂ + 𝒩.s) ≤ max κ 1 * (1 + b) * (n₁ + n₂ + 𝒩.s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ' (by linarith)) (by positivity)
      linarith)
    (by rw [S.length_rounds]; exact hh)
  have e₁ : 16 * (max κ 1 * (1 + b)) = 16 * max κ 1 * (1 + b) := by ring
  have e₂ : 16 * (max κ 1 * (1 + b) * 𝒩.s) = 16 * max κ 1 * (1 + b) * 𝒩.s := by ring
  rwa [e₁, e₂] at key

/-! ### The width of the strips and the additive constant -/

/-- A width `h` of the strips that beats the prefactor of the mixed differences. -/
theorem prefactor_mul_exp_le {C₁ C X h : ℝ} (hC₁ : 0 ≤ C₁) (hC : 0 < C) (hX : 0 ≤ X) {Y : ℝ}
    (hY : Real.log C₁ ≤ Y) (hh : 2 * C * (1 + Y + X) ≤ h) : 2 * C₁ * X * Real.exp (-(h / (2 * C))) ≤ 1 := by
  have h2C : 0 < 2 * C := by linarith
  have h1 : 1 + Y + X ≤ h / (2 * C) := by rwa [le_div_iff₀ h2C, mul_comm]
  have h2 : Real.exp (-(h / (2 * C))) ≤ Real.exp (-1) * (Real.exp (-Y) * Real.exp (-X)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 : C₁ * Real.exp (-Y) ≤ 1 := by
    rcases hC₁.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact zero_le_one
    · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact (Real.log_le_iff_le_exp h0).mp hY
  have h4 : X * Real.exp (-X) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp X]
  have h5 : 2 * Real.exp (-1) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have p3 : 0 ≤ C₁ * Real.exp (-Y) := mul_nonneg hC₁ (Real.exp_pos _).le
  have p4 : 0 ≤ X * Real.exp (-X) := mul_nonneg hX (Real.exp_pos _).le
  calc 2 * C₁ * X * Real.exp (-(h / (2 * C)))
      ≤ 2 * C₁ * X * (Real.exp (-1) * (Real.exp (-Y) * Real.exp (-X))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * Real.exp (-1) * ((C₁ * Real.exp (-Y)) * (X * Real.exp (-X))) := by ring
    _ ≤ 1 * (1 * 1) := mul_le_mul h5 (mul_le_mul h3 h4 p4 zero_le_one) (mul_nonneg p3 p4) zero_le_one
    _ = 1 := by norm_num

/-- **The numbers for the recursion over boxes.** There are exponents `e₁` and `e₂` such that the width
`h = m^{e₁}` of the strips is large enough, and the additive constant is at most `m^{e₂}`, for all numbers of
a measurement that are powers of the pitch `m` with the exponent `e`. -/
theorem exists_box_numbers (Q e₀ e : ℕ) {κ₀ : ℝ} (hQ : 1 ≤ Q) (hκ₀ : 1 ≤ κ₀) : ∃ e₁ e₂ : ℕ,
    ∀ (𝒩 : MeasurementNumbers) (b : ℝ), 0 ≤ b → 1 + b ≤ Real.log 𝒩.s → 𝒩.κ ≤ 1 → 1 ≤ 𝒩.ρ → 𝒩.Sized e →
      770 * 10000 ^ 2 * 𝒩.s + 4 * 10000 * 𝒩.s + (stepRounds 𝒩.D₁ 𝒩.D₂ + 2) * 𝒩.radius ≤ 𝒩.m ^ e₁ ∧
      2 * 𝒩.C₁ (2 * (Q * 𝒩.ρ ^ 9) : ℕ) * (5 * 𝒩.k + 3 : ℕ) ^ 2 *
          (32 * (1 + 2 * ((2 * (Q * 𝒩.ρ ^ 9) : ℕ) : ℝ)) ^ 3) *
        Real.exp (-((𝒩.m ^ e₁ : ℕ) / (2 * ((2 * (Q * 𝒩.ρ ^ 9) : ℕ) : ℝ)))) ≤ 1 ∧
      (2 + κ₀ * (1 + b) + κ₀ * (1 + b) * 𝒩.s + 𝒩.T + 4 * 𝒩.T * (5 * 𝒩.k + 3 : ℕ) + (5 * 𝒩.k + 3 : ℕ) +
        (𝒩.m ^ e₁ : ℕ)) ^ e₀ ≤ (𝒩.m : ℝ) ^ e₂ := by
  obtain ⟨a, ha⟩ := exists_measurement_exponent Q e
  obtain ⟨a', ha'⟩ := exists_influence_exponent Q e hQ
  -- all numbers as families over the measurements
  let ι := {p : MeasurementNumbers × ℝ // 0 ≤ p.2 ∧ 1 + p.2 ≤ Real.log p.1.s ∧ p.1.κ ≤ 1 ∧ 1 ≤ p.1.ρ ∧
    p.1.Sized e}
  let m : ι → ℕ := fun i => i.1.1.m
  have hS : ∀ i : ι, i.1.1.Sized e := fun i => i.2.2.2.2.2
  have hm : ∀ i : ι, 2 ≤ m i := fun i => (hS i).two_le
  have cast : ∀ {x : ι → ℕ}, (∀ i, x i ≤ m i ^ a) → PowerLE m fun i => (x i : ℝ) := fun h =>
    ⟨a, fun i => (Nat.cast_le.mpr (h i)).trans_eq (Nat.cast_pow _ _)⟩
  have pK : PowerLE m fun i : ι => (stepRounds i.1.1.D₁ i.1.1.D₂ : ℝ) := cast fun i => (ha _ (hS i)).2.1
  have pr : PowerLE m fun i : ι => (i.1.1.radius : ℝ) := cast fun i => (ha _ (hS i)).2.2.1
  have pN : PowerLE m fun i : ι => ((5 * i.1.1.k + 3 : ℕ) : ℝ) := cast fun i => (ha _ (hS i)).2.2.2.1
  have pC : PowerLE m fun i : ι => ((2 * (Q * i.1.1.ρ ^ 9) : ℕ) : ℝ) :=
    cast fun i => (ha _ (hS i)).2.2.2.2.1
  have ps : PowerLE m fun i : ι => (i.1.1.s : ℝ) := cast fun i => (ha _ (hS i)).2.2.2.2.2
  have hinf := fun i : ι => ha' i.1.1 (hS i) i.2.2.2.1 i.2.2.2.2.1
  have pT : PowerLE m fun i : ι => i.1.1.T := ⟨a', fun i => (hinf i).2.1⟩
  have pb : PowerLE m fun i : ι => 1 + i.1.2 := ps.mono fun i =>
    i.2.2.1.trans (Real.log_le_self (Nat.cast_nonneg _))
  have hC1 : ∀ i : ι, (1 : ℝ) ≤ ((2 * (Q * i.1.1.ρ ^ 9) : ℕ) : ℝ) := fun i => by
    have h : 1 ≤ Q * i.1.1.ρ ^ 9 := Nat.mul_pos hQ (Nat.pow_pos i.2.2.2.2.1)
    exact_mod_cast (by omega : 1 ≤ 2 * (Q * i.1.1.ρ ^ 9))
  -- the width of the strips
  let X : ι → ℝ := fun i =>
    ((5 * i.1.1.k + 3 : ℕ) : ℝ) ^ 2 * (32 * (1 + 2 * ((2 * (Q * i.1.1.ρ ^ 9) : ℕ) : ℝ)) ^ 3)
  have hX0 : ∀ i, 0 ≤ X i := fun i => by positivity
  have pX : PowerLE m X := (pN.pow (fun _ => Nat.cast_nonneg _) 2).mul (PowerLE.const_mul hm 32
    (((PowerLE.const hm 1).add hm (PowerLE.const_mul hm 2 pC fun _ => Nat.cast_nonneg _)).pow
      (fun i => by positivity) 3) fun i => by positivity) (fun i => by positivity) fun i => by positivity
  have pW : PowerLE m fun i : ι => 2 * ((2 * (Q * i.1.1.ρ ^ 9) : ℕ) : ℝ) * (1 + (m i : ℝ) ^ a' + X i) :=
    (PowerLE.const_mul hm 2 pC fun _ => Nat.cast_nonneg _).mul (((PowerLE.const hm 1).add hm
      (PowerLE.power _)).add hm pX) (fun i => by positivity) fun i => by have := hX0 i; positivity
  have pV : PowerLE m fun i : ι => (770 * 10000 ^ 2 * (i.1.1.s : ℝ) + 4 * 10000 * i.1.1.s +
      (stepRounds i.1.1.D₁ i.1.1.D₂ + 2) * i.1.1.radius) :=
    ((PowerLE.const_mul hm (770 * 10000 ^ 2) ps fun _ => Nat.cast_nonneg _).add hm
      (PowerLE.const_mul hm (4 * 10000) ps fun _ => Nat.cast_nonneg _)).add hm
        ((pK.add hm (PowerLE.const hm 2)).mul pr (fun i => by positivity) fun i => Nat.cast_nonneg _)
  obtain ⟨e₁, he₁⟩ := pV.common hm pW
  -- the additive constant
  have pE : PowerLE m fun i : ι => (2 + κ₀ * (1 + i.1.2) + κ₀ * (1 + i.1.2) * i.1.1.s + i.1.1.T +
      4 * i.1.1.T * (5 * i.1.1.k + 3 : ℕ) + (5 * i.1.1.k + 3 : ℕ) + (i.1.1.m ^ e₁ : ℕ)) ^ e₀ := by
    have p1 : ∀ i : ι, 0 ≤ 1 + i.1.2 := fun i => by linarith [i.2.1]
    have pA := PowerLE.const_mul hm κ₀ pb p1
    have pA0 : ∀ i : ι, 0 ≤ κ₀ * (1 + i.1.2) := fun i => mul_nonneg (by linarith) (p1 i)
    have pT0 : ∀ i : ι, 0 ≤ i.1.1.T := fun i => (hinf i).1
    refine PowerLE.pow (((((((PowerLE.const hm 2).add hm pA).add hm (pA.mul ps pA0 fun _ =>
      Nat.cast_nonneg _)).add hm pT).add hm ((PowerLE.const_mul hm 4 pT pT0).mul pN
        (fun i => mul_nonneg (by norm_num) (pT0 i)) fun _ => Nat.cast_nonneg _)).add hm pN).add hm
          ((PowerLE.power (m := m) e₁).mono fun i => by push_cast; exact le_rfl)) (fun i => ?_) e₀
    have h1 := pA0 i
    have h2 := pT0 i
    have h3 : 0 ≤ κ₀ * (1 + i.1.2) * i.1.1.s := mul_nonneg h1 (Nat.cast_nonneg _)
    positivity
  obtain ⟨e₂, he₂⟩ := pE
  refine ⟨e₁, e₂, fun 𝒩 b hb hbs hκ1 hρ hsize => ?_⟩
  let i : ι := ⟨(𝒩, b), hb, hbs, hκ1, hρ, hsize⟩
  refine ⟨?_, ?_, he₂ i⟩
  · have h := (he₁ i).1
    exact_mod_cast h
  · have h := prefactor_mul_exp_le (C₁ := 𝒩.C₁ (2 * (Q * 𝒩.ρ ^ 9) : ℕ)) (X := X i)
      (h := ((𝒩.m ^ e₁ : ℕ) : ℝ)) (hinf i).2.2.1 (zero_lt_one.trans_le (hC1 i)) (hX0 i) (hinf i).2.2.2
      (by have h := (he₁ i).2; push_cast at h ⊢; exact h)
    rw [mul_assoc (2 * 𝒩.C₁ _)]
    exact h

/-! ### Lemma 6 -/

/-- A larger additive constant. -/
theorem BoundaryCost.mono {L : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {pos : I → Site L}
    {π : (I → Fin 2) → ℝ} {a E₀ E₀' : ℝ} (h : BoundaryCost pos π a E₀) (hπ : ∀ z, 0 < π z) (hE : E₀ ≤ E₀') :
    BoundaryCost pos π a E₀' := fun x ℓ f => (h x ℓ f).trans (mul_le_mul_of_nonneg_right
  (Real.exp_le_exp.mpr (by linarith)) (sum_nonneg fun i _ => condVar_nonneg hπ _ f))

/-- The recursion over boxes with an exponent that is not written out. The tactics expand a power with an
explicit exponent. -/
theorem exists_exponent_of_regionCuts : ∃ e₀ : ℕ, ∀ {L : ℕ} [NeZero L] {I : Type*} [Fintype I] [DecidableEq I]
    {pos : I → Site L} {π : (I → Fin 2) → ℝ} {N₀ h : ℕ}, (∀ x, #{i | pos i = x} ≤ N₀) → (∀ z, 0 < π z) →
    ∀ {T A E T' C₁ C : ℝ}, (∀ i z a, |Real.log (π (Function.update z i a)) - Real.log (π z)| ≤ T) →
    1 ≤ A → 0 ≤ E → 0 ≤ T' → 0 ≤ C₁ → 1 ≤ C → RegionCuts pos π h A E T' C₁ C →
    C₁ * N₀ ^ 2 * (32 * (1 + 2 * C) ^ 3) * Real.exp (-(h / (2 * C))) ≤ 1 →
      BoundaryCost pos π (120 * A) ((2 + A + E + T + T' + N₀ + h) ^ e₀) :=
  ⟨15, fun hN hπ _ _ _ _ _ _ hT hA hE hT' hC₁ hC hr hh =>
    boundaryCost_of_regionCuts hN hπ hT hA hE hT' hC₁ hC hr hh⟩

/-- **Lemma 6, Eq. (43), with the coefficient `a (1 + b)`**, for the labels of the measurement. The
conditional variance over the labels in a ball of radius `ℓ` is at most `e^{a (1 + b) ℓ + m^{e'}}` times the
sum of the conditional variances over single labels in a larger ball. The number `a` depends only on the
range and on the numbers of the colors, and `m` is the pitch of the mesh. -/
theorem exists_boundaryCost (R c₁ c₂ : ℕ) : ∃ (Q : ℕ) (C c a : ℝ), 1 ≤ Q ∧ 0 < c ∧ 0 ≤ a ∧ ∀ e : ℕ, ∃ e' : ℕ,
    ∀ (𝒩 : MeasurementNumbers) (b : ℝ), 0 ≤ b → 𝒩.c₁ = c₁ → 𝒩.c₂ = c₂ → 𝒩.Small b Q 9 C c → 𝒩.Sized e →
      ∃ ε₀ : ℝ, Real.exp (-(𝒩.m : ℝ) ^ e') ≤ ε₀ ∧ ∀ {L : ℕ} [NeZero L] (S : MeasurementSetup 𝒩 R b L)
        (H₀ H H' : Interaction L 2 R b), (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
          BoundaryCost (fun i : flags L S.n 𝒩.k => S.pos H₀ i)
            ((S.instrument H₀ H').weight (inputMat S.G H (wireCopy L S.n 𝒩.k))) (a * (1 + b))
              ((𝒩.m : ℝ) ^ e') := by
  obtain ⟨Q, j, C₀, c, hQ, hC₀, hc, hinf⟩ := exists_influence_sized R c₁ c₂
  obtain ⟨C₀', κ₀, hC₀', hκ₀, hreg⟩ := regionCuts_measurement R
  obtain ⟨e₀, hbox⟩ := exists_exponent_of_regionCuts
  refine ⟨Q, max C₀ C₀', c, 120 * κ₀, hQ, hc, by linarith, fun e => ?_⟩
  obtain ⟨e₁, e₂, hnum⟩ := exists_box_numbers Q e₀ e hQ hκ₀
  obtain ⟨e₃, hconst⟩ := exists_influence_exponent Q e hQ
  refine ⟨max (e * j) e₂, fun 𝒩 b hb h₁ h₂ h𝒩 hsize => ?_⟩
  have hb1 : 0 ≤ 1 + b := by linarith
  have hs : max C₀ C₀' * (1 + b) ≤ Real.log 𝒩.s := h𝒩.s_large
  have hs₀ : C₀ * (1 + b) ≤ Real.log 𝒩.s := (mul_le_mul_of_nonneg_right (le_max_left _ _) hb1).trans hs
  have hs₁ : C₀' * (1 + b) ≤ Real.log 𝒩.s := (mul_le_mul_of_nonneg_right (le_max_right _ _) hb1).trans hs
  have hs₂ : 1 + b ≤ Real.log 𝒩.s := (le_mul_of_one_le_left hb1 hC₀).trans hs₀
  obtain ⟨ε₀, hε₀, hinf⟩ := hinf 𝒩 b h₁ h₂ { h𝒩 with s_large := hs₀ }
  have hm1 : (1 : ℝ) ≤ 𝒩.m := by exact_mod_cast (one_le_two.trans hsize.two_le)
  obtain ⟨n₁, n₂, n₃⟩ := hnum 𝒩 b hb hs₂ h𝒩.κ_le h𝒩.one_le_ρ hsize
  obtain ⟨hT0, -, hC₁0, -⟩ := hconst 𝒩 hsize h𝒩.κ_le h𝒩.one_le_ρ
  have hQρ : 1 ≤ Q * 𝒩.ρ ^ 9 := Nat.mul_pos hQ (Nat.pow_pos h𝒩.one_le_ρ)
  have hCc : (1 : ℝ) ≤ ((2 * (Q * 𝒩.ρ ^ 9) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * (Q * 𝒩.ρ ^ 9))
  refine ⟨ε₀, le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) hε₀, fun {L} _ S H₀ H H' hH => ?_⟩
  · have h1 : (𝒩.s : ℝ) ≤ (𝒩.m : ℝ) ^ e := by
      exact_mod_cast (by have := hsize.lengths_le; omega : 𝒩.s ≤ 𝒩.m ^ e)
    calc (𝒩.s : ℝ) ^ j ≤ ((𝒩.m : ℝ) ^ e) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 j
      _ = (𝒩.m : ℝ) ^ (e * j) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hm1 (le_max_left _ _)
  have hloc := hinf S H₀ H H' hH
  have hN₀ : ∀ x, #{i : flags L S.n 𝒩.k | S.pos H₀ i = x} ≤ 5 * 𝒩.k + 3 := fun x =>
    InstrumentComparison.card_flags_le (S.card_pos_le H₀) (flags L S.n 𝒩.k) x
  have key := hbox hN₀ hloc.weight_pos hloc.single (A := κ₀ * (1 + b))
    (E := κ₀ * (1 + b) * 𝒩.s) (T' := 4 * 𝒩.T * (5 * 𝒩.k + 3 : ℕ)) (C₁ := 2 * 𝒩.C₁ (2 * (Q * 𝒩.ρ ^ 9) : ℕ))
    (one_le_mul_of_one_le_of_one_le hκ₀ (by linarith)) (by positivity) (by positivity) (by positivity) hCc
    (hreg 𝒩 b hb hs₁ S H₀ H H' hT0 hloc (𝒩.m ^ e₁) n₁) n₂
  have e₄ : 120 * (κ₀ * (1 + b)) = 120 * κ₀ * (1 + b) := by ring
  rw [e₄] at key
  exact key.mono hloc.weight_pos (n₃.trans (pow_le_pow_right₀ hm1 (le_max_right _ _)))

end LocalExpectations
