import LocalExpectations.AssemblyNumbersProof
import LocalExpectations.BranchLocalMeans
import LocalExpectations.LongGates
import LocalExpectations.PropositionOne
import LocalExpectations.PropositionTwoProof
import LocalExpectations.SmallRules
import LocalExpectations.TheoremOneProof

/-!
# Proposition 2 and Theorem 1 at a fixed temperature

This file puts the parts together.
* On a large torus the measurement of Section 4.3 (MeasurementSetup.lean) is good for every Hamiltonian in
  the input, with the instrument of the rounded Hamiltonian (PropositionOne.lean).
* The means of local operators in its branches are local computations (BranchLocalMeans.lean,
  LongGates.lean), so updates and queries are local rules (LocalRulesProof.lean).
* The numbers can be chosen such that the circuits have at most `C Q^ξ` gates (AssemblyNumbersProof.lean).
* `localAnalysis`: these are the rules that the programs need (Rules.lean). Tori of bounded size are in
  SmallRules.lean.
* `propositionTwo`, `localEstimation`: Proposition 2 and Theorem 1 at every fixed temperature.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
open LocalMeasurement InputShape

/-! ### The numbers of the measurement -/

/-- The conditions with smaller constants are weaker. -/
theorem MeasurementNumbers.Small.mono {𝒩 : MeasurementNumbers} {b : ℝ} {Q Q' g g' : ℕ} {C C' c c' : ℝ}
    (h : 𝒩.Small b Q g C c) (hb : 0 ≤ b) (hQ : Q' ≤ Q) (hg : g' ≤ g) (hC : C' ≤ C) (hc : c ≤ c') :
    𝒩.Small b Q' g' C' c' where
  s_large := (mul_le_mul_of_nonneg_right hC (by linarith)).trans h.s_large
  one_le_ρ := h.one_le_ρ
  passes := ParameterChoice.mul_le_one hQ hg h.one_le_ρ (by have := h.η_pos; positivity) h.passes
  tail := by
    refine ParameterChoice.mul_le_one hQ hg h.one_le_ρ (Real.exp_pos _).le (le_trans ?_ h.tail)
    have h1 : 0 ≤ (𝒩.s : ℝ) * Real.log 𝒩.s := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    gcongr
  boxes₁ := ParameterChoice.mul_le_one hQ hg h.one_le_ρ (by have := h.ζ₁_pos; positivity) h.boxes₁
  boxes₂ := ParameterChoice.mul_le_one hQ hg h.one_le_ρ (by have := h.ζ₂_pos; positivity) h.boxes₂
  κ_pos := h.κ_pos
  κ_le := h.κ_le
  η_pos := h.η_pos
  ζ₁_pos := h.ζ₁_pos
  ζ₂_pos := h.ζ₂_pos

/-! ### The rules on a large torus -/

/-- The number of registers near a digit. -/
theorem card_nearRegs_le {L : ℕ} [NeZero L] (y : Site L) (R : ℕ) : #(nearRegs y R) ≤ 3 * (2 * R + 1) ^ 2 := by
  rw [nearRegs, card_map]
  have h1 : ({w : Reg L | Site.dist w.1 y ≤ R} : Finset (Reg L)) ⊆ nbhd {y} R ×ˢ univ := fun w hw =>
    mem_product.mpr ⟨mem_nbhd_singleton.mpr (by rw [Site.dist_comm]; exact (mem_filter.mp hw).2), mem_univ _⟩
  refine (card_le_card h1).trans ?_
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left 3 (card_nbhd_singleton_le y R)

namespace MeasurementSetup
variable {𝒩 : MeasurementNumbers} {R k p : ℕ} {b : ℝ} {L : ℕ} [NeZero L]
  (S : MeasurementSetup 𝒩 R (inputBound R b) L) (H₀ : Interaction L 2 R (inputBound R b))

/-- **The shape of the input**: the digits of the measurement are the label, numbered by `equivFin`. -/
def shape (p₀ p₁ p₂ : ℕ) (h₁ : ballCard R + 2 ≤ p₀) (h₂ : p₀ ≤ p₁) (h₃ : p₂ ≤ p₁) : InputShape L R b p where
  d := #(flags L S.n 𝒩.k)
  posLabel i := S.pos H₀ ((flags L S.n 𝒩.k).equivFin.symm i)
  p₀ := p₀
  p₁ := p₁
  p₂ := p₂
  le_p₀ := h₁
  p₀_le := h₂
  p₂_le := h₃

end MeasurementSetup

/-- The precision of the rounded Hamiltonian: `2^(ballCard R + 1) / 2^p₀` is at most a given number. -/
theorem exists_rounding_digits (R : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ p₀ : ℕ, ballCard R + 2 ≤ p₀ ∧
    (2 : ℝ) ^ (ballCard R + 1) / 2 ^ p₀ ≤ ε ∧ (p₀ : ℝ) ≤ ballCard R + 3 + max 0 (Real.logb 2 (1 / ε)) := by
  have h2 : (1 : ℝ) < 2 := one_lt_two
  set a : ℕ := ⌈max 0 (Real.logb 2 (1 / ε))⌉₊ with ha
  have ha1 : max 0 (Real.logb 2 (1 / ε)) ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) ≤ max 0 (Real.logb 2 (1 / ε)) + 1 := (Nat.ceil_lt_add_one (le_max_left _ _)).le
  refine ⟨ballCard R + 2 + a, by omega, ?_, by push_cast; linarith⟩
  have h3 : 1 / ε ≤ 2 ^ a := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow h2 (by positivity)]
    exact (le_max_right _ _).trans ha1
  rw [div_le_iff₀ hε] at h3
  have e : (2 : ℝ) ^ (ballCard R + 2 + a) = 2 ^ (ballCard R + 1) * (2 * 2 ^ a) := by
    rw [show ballCard R + 2 + a = ballCard R + 1 + (a + 1) by ring, pow_add, pow_succ _ a]; ring
  rw [div_le_iff₀ (by positivity), e]
  nlinarith [pow_pos (two_pos (α := ℝ)) (ballCard R + 1)]

/-- **The rules on one torus.** Let the measurement be good for all pairs of a Hamiltonian and a rounding with
precision `ε₁`, with decay in all branches (Proposition 1). Let the means in the branches be local
computations with the numbers `𝔫`, and let the numbers `𝔭` of the programs fit. Then there are rules for the
programs, and their sizes are given by these numbers. -/
theorem exists_rules {R k p : ℕ} {b η : ℝ} {𝒩 : MeasurementNumbers} {L : ℕ} [NeZero L]
    (S : MeasurementSetup 𝒩 R (inputBound R b) L) (H₀ : Interaction L 2 R (inputBound R b)) (hκ : 0 < 𝒩.κ)
    (hκ1 : 𝒩.κ ≤ 1) {ε₁ Λ Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀)
    (hgood : ∀ H H' : Interaction L 2 R (inputBound R b), (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₁) →
      GoodMeasurement H Λ (S.measurement H₀ H H') ∧
        ∀ z, Decays ((S.measurement H₀ H H').branch (gibbsOf H) z) Λ₀)
    {𝔫 : LocalNumbers} {𝔭 : ProgramNumbers} {p₀ : ℕ} (hp₀ : ballCard R + 2 ≤ p₀)
    (hp₀' : (2 : ℝ) ^ (ballCard R + 1) / 2 ^ p₀ ≤ ε₁) (hη : η ≤ 1) (hΛ1 : 1 < 𝔫.Λ) (hμ : 0 < 𝔫.μ)
    (hμ1 : 𝔫.μ ≤ 1) (hA' : 1 ≤ 𝔫.A')
    (h𝔭 : 𝔭.Fits 𝔫 R k (readRadius 𝒩.ρ 𝒩.D₁ 𝒩.D₂ (stepColors 𝒩.D₁ 𝒩.D₂) (4 * 𝒩.m)) p₀ (5 * 𝒩.k + 3) b
      (𝒩.κ ^ nearCount 𝒩.D₁ 𝒩.D₂ (stepColors 𝒩.D₁ 𝒩.D₂) (4 * 𝒩.m) 𝒩.k) Λ₀ p η)
    (hx₀ : max k (3 * (2 * readRadius 𝒩.ρ 𝒩.D₁ 𝒩.D₂ (stepColors 𝒩.D₁ 𝒩.D₂) (4 * 𝒩.m) + 1) ^ 2) ≤ 𝔫.x₀)
    (hmeans : ∀ (𝒮 : InputShape L R b p) (e : flags L S.n 𝒩.k ≃ Fin 𝒮.d),
      (∀ f, 𝒮.posLabel (e f) = digitPos (S.F.P H₀).D.x₀ 𝒩.k f) → 𝒮.p₀ = p₀ → 𝒮.p₂ = 𝔭.p₂ →
      ∀ (X₀ : Finset (Site L)) (hs : ∀ x, (S.F.design S.ch S.hδ₁ S.hδ₂ S.hB H₀ (𝒮.rounded x)).SmallGroups
          (𝒮.branchDigits e (S.F.stepsNear S.ch H₀ (4 * 𝒩.m) X₀) x) (S.F.stepsNear S.ch H₀ (4 * 𝒩.m) X₀)ᶜ 𝒩.ρ)
        (X : Finset (Spins L)), #X ≤ 𝔫.x₀ →
        LocalMeans 𝒮.bits Spins.pos (S.F.branchPsi 𝒮 S.ch S.hδ₁ S.hδ₂ S.hB H₀ S.G e X₀ hs) X 𝔫.ρ₀ 𝔫.A₀ 𝔫.Λ
          𝔫.μ (4 * 𝔫.w) (𝔫.A' ^ 𝔫.Nw) 𝔫.m 𝔫.Nw 𝔫.ε 𝔫.ε') :
    ∃ 𝓡 : Rules L R k b p Λ η, 𝓡.d ≤ (5 * 𝒩.k + 3) * L ^ 2 ∧
      𝓡.cost = localCost 𝔫.m 𝔫.Nw 𝔭.tableBits 𝔭.lowDigits 𝔭.order 𝔭.l 2 𝔭.q ∧ 𝓡.D = 𝔭.D := by
  set 𝒮 : InputShape L R b p := S.shape H₀ p₀ 𝔭.p₁ 𝔭.p₂ hp₀ h𝔭.p₀_le h𝔭.p₂_le with h𝒮
  let e : flags L S.n 𝒩.k ≃ Fin 𝒮.d := (flags L S.n 𝒩.k).equivFin
  have he : ∀ f, 𝒮.posLabel (e f) = digitPos (S.F.P H₀).D.x₀ 𝒩.k f := fun f =>
    congrArg (fun i : flags L S.n 𝒩.k => S.pos H₀ i) (e.symm_apply_apply f)
  -- the exact and the rounded Hamiltonian are close
  have hclose : ∀ (x : 𝒮.bits.Cfg) (Z : Finset (Site L)),
      ‖(𝒮.ham.H x).term Z - (𝒮.rounded x).term Z‖ ≤ ε₁ := fun x Z => by
    rw [norm_sub_rev]
    exact (𝒮.norm_rounded_sub_le x Z).trans hp₀'
  have hg := fun x : 𝒮.bits.Cfg => hgood (𝒮.ham.H x) (𝒮.rounded x) (hclose x)
  -- the local means
  have hs : ∀ (X₀ : Finset (Site L)), #X₀ ≤ 1 → ∀ x,
      (S.F.design S.ch S.hδ₁ S.hδ₂ S.hB H₀ (𝒮.rounded x)).SmallGroups
        (𝒮.branchDigits e (S.F.stepsNear S.ch H₀ (4 * 𝒩.m) X₀) x) (S.F.stepsNear S.ch H₀ (4 * 𝒩.m) X₀)ᶜ 𝒩.ρ :=
    fun X₀ hX₀ x => S.small H₀ _ (hX₀.trans one_le_two) _
  have hloc := fun (X₀ : Finset (Site L)) (hX₀ : #X₀ ≤ 1) (X : Finset (Spins L)) (hX : #X ≤ 𝔫.x₀) =>
    hmeans 𝒮 e he rfl rfl X₀ (hs X₀ hX₀) X hX
  have hrules := S.F.localRules (k := k) 𝒮 S.ch S.hδ₁ S.hδ₂ S.hB H₀ (S.lower H₀) S.dist hκ hκ1 S.G e he hs
    h𝔭.ρ₀_ge h𝔭.A₀_ge (one_le_pow₀ hA' : 1 ≤ 𝔫.A' ^ 𝔫.Nw) hΛ1.le hμ.le hμ1 h𝔭.ε_nonneg
    (fun i => hloc _ (card_singleton _).le _
      ((card_nearRegs_le _ _).trans ((le_max_right _ _).trans hx₀)))
    (D := 𝔭.D) (fun T hT _ => hloc ∅ (Nat.zero_le 1) _ (by
      rw [card_map]; exact hT.trans ((le_max_left _ _).trans hx₀)))
    hΛ₀ (fun x _ => (hg x).2 _) hη h𝔭.small h𝔭.far
  -- the numbers of digits
  have hlab : ∀ y, #{f | 𝒮.posLabel f = y} ≤ 5 * 𝒩.k + 3 := fun y => by
    refine le_trans ?_ (S.card_pos_le H₀ y)
    refine card_le_card_of_injOn (fun f => ((e.symm f : flags L S.n 𝒩.k) : Wires L S.n 𝒩.k)) (fun f hf => ?_)
      fun f _ g _ h => e.symm.injective (Subtype.ext h)
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hf)).2⟩)
  have hcell : ∀ T : Finset (Site L), DiamLE T (4 * 𝔫.w) → #T ≤ (8 * 𝔫.w + 1) ^ 2 := fun T hT => by
    refine (Rounding.card_le_of_diamLE hT).trans (le_of_eq ?_)
    rw [ballCard]; ring
  have hflags : 0 < #(flags L S.n 𝒩.k) :=
    card_pos.mpr ⟨Sum.inr (Step.disk 0, ⟨0, S.ch.k_pos⟩), mem_flags _⟩
  let 𝓡 : Rules L R k b p Λ η :=
    { toInputShape := 𝒮
      d_pos := hflags
      measurement := S.F.digitMeasurement 𝒮 S.ch S.hδ₁ S.hδ₂ S.hB H₀ (S.lower H₀) S.dist S.G e
      good := fun x _ => (hg x).1
      D := 𝔭.D, ρ := 4 * 𝔫.w, m := 𝔫.m, N := 𝔫.Nw, A := 𝔫.A' ^ 𝔫.Nw
      P := 8 * 𝔫.Λ ^ (k + 1) / 𝒩.κ ^ nearCount 𝒩.D₁ 𝒩.D₂ (stepColors 𝒩.D₁ 𝒩.D₂) (4 * 𝒩.m) 𝒩.k
      rules := hrules
      tableBits := 𝔭.tableBits, lowDigits := 𝔭.lowDigits, order := 𝔭.order, l := 𝔭.l
      ϱ := 𝔭.p₁ + 1 - 𝔭.p₂, q := 𝔭.q
      sizes :=
        { bits := fun T hT =>
            (𝒮.card_bitsAt_le hlab T).trans ((Nat.mul_le_mul_right _ (hcell T hT)).trans h𝔭.bits)
          digits := fun T hT =>
            (𝒮.card_digitsAt_le T).trans ((Nat.mul_le_mul_right _ (hcell T hT)).trans h𝔭.digits)
          A_le := h𝔭.A_le, P_le := h𝔭.P_le, m_le := h𝔭.m_le, N_lt := h𝔭.N_lt, b_lt := h𝔭.digits_lt
          weight := 𝒮.two_pow_le_weight, order := h𝔭.order_ge }
      accuracy := h𝔭.accuracy }
  refine ⟨𝓡, ?_, rfl, rfl⟩
  change #(flags L S.n 𝒩.k) ≤ _
  rw [flags, card_map, card_univ]
  exact card_digits_le (S.F.P H₀).D 𝒩.k

/-- **The hypothesis of Proposition 2 holds**: rules for all local computations. -/
theorem localAnalysis (R k : ℕ) (b : ℝ) : LocalAnalysis R k b := by
  set b' := inputBound R b with hb'
  have hb0 : 0 ≤ b' := by rw [hb', inputBound]; positivity
  -- the constants of the branches, as functions of the numbers of colours
  choose Q₁ C₁ c₁ hQ₁ hc₁ hgood using exists_good R
  obtain ⟨Q₂, K, C₂, c₂, hQ₂, hmeans⟩ := exists_branch_localMeans R
  obtain ⟨𝒩, h𝒩, hS⟩ := exists_measurementSetup R hb0 11 (fun a a' => Q₁ a a' + Q₂ a a' ^ 2 * 22 ^ 11)
    (fun a a' => max (C₁ a a') (C₂ a a')) (fun a a' => min (c₁ a a') (c₂ a a'))
    (fun a a' => lt_min (hc₁ a a') (hQ₂ a a').2)
  have h𝒩₁ : 𝒩.Small b' (Q₁ 𝒩.c₁ 𝒩.c₂) 9 (C₁ 𝒩.c₁ 𝒩.c₂) (c₁ 𝒩.c₁ 𝒩.c₂) :=
    h𝒩.mono hb0 (Nat.le_add_right _ _) (by norm_num) (le_max_left _ _) (min_le_left _ _)
  have h𝒩₂ : 𝒩.Small b' (Q₂ 𝒩.c₁ 𝒩.c₂ ^ 2 * 22 ^ 11) 11 (C₂ 𝒩.c₁ 𝒩.c₂) (c₂ 𝒩.c₁ 𝒩.c₂) :=
    h𝒩.mono hb0 (Nat.le_add_left _ _) le_rfl (le_max_right _ _) (min_le_right _ _)
  obtain ⟨ε₁, Λ₁, hε₁, hΛ₁, hgood⟩ := hgood 𝒩.c₁ 𝒩.c₂ 𝒩 b' rfl rfl h𝒩₁
  obtain ⟨ε₂, hε₂, hmeans⟩ := hmeans h𝒩₂
  obtain ⟨p₀, hp₀, hp₀', -⟩ := exists_rounding_digits R (lt_min hε₁ hε₂)
  obtain ⟨Cw, hCw, hlong⟩ := exists_longGateWords R 10000 hb0 zero_le_one
  -- the other constants
  set Rr := readRadius 𝒩.ρ 𝒩.D₁ 𝒩.D₂ (stepColors 𝒩.D₁ 𝒩.D₂) (4 * 𝒩.m) with hRr
  have hΛ₀ : (0 : ℝ) < (Q₁ 𝒩.c₁ 𝒩.c₂ * 𝒩.ρ ^ 9 : ℕ) := by
    exact_mod_cast Nat.mul_pos (hQ₁ _ _) (Nat.pow_pos h𝒩.one_le_ρ)
  obtain ⟨L₁, hnum⟩ := exists_programNumbers R k (max k (3 * (2 * Rr + 1) ^ 2)) Rr p₀ (5 * 𝒩.k + 3) hb0 𝒩
    h𝒩.one_le_ρ (hQ₂ 𝒩.c₁ 𝒩.c₂).1 (K 𝒩.c₁ 𝒩.c₂) b (hQ₂ 𝒩.c₁ 𝒩.c₂).2 hCw (pow_pos h𝒩.κ_pos _)
    (pow_le_one₀ h𝒩.κ_pos.le h𝒩.κ_le) hΛ₀
  refine localAnalysis_of_large ⟨Λ₁, fun ξ hξ => ?_⟩
  obtain ⟨C, hnum⟩ := hnum ξ hξ
  refine ⟨max 𝒩.L₀ L₁, max C (5 * 𝒩.k + 3), fun L _ hL p η hη hη' => ?_⟩
  obtain ⟨S⟩ := hS L ((le_max_left _ _).trans hL.le)
  obtain ⟨𝔫, 𝔭, hx₀, h𝔫, h𝔭, hcost, hD⟩ :=
    hnum S.G ((le_max_right _ _).trans hL.le) S.scale_M S.scale_s p η hη hη'
  obtain ⟨𝓡, h1, h2, h3⟩ := exists_rules S (zeroInteraction L 2 R hb0) h𝒩.κ_pos h𝒩.κ_le hΛ₀
    (fun H H' hH => (hgood S _ H H' hH).2) hp₀ (hp₀'.trans (min_le_left _ _)) (hη'.trans (by norm_num))
    h𝔫.one_lt_Λ h𝔫.μ_pos h𝔫.μ_le_one h𝔫.one_le_A' h𝔭 hx₀.ge fun 𝒮 e he e₁ e₂ X₀ hs X hX =>
      hmeans hlong 𝒮 S _ e he (by rw [e₁]; exact hp₀'.trans (min_le_right _ _)) (by rw [e₂]; exact h𝔫)
        X₀ hs X hX
  -- the bounds
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hQ : 1 ≤ (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ := by
    refine Real.one_le_rpow ?_ hξ.le
    have := (AssemblyNumbers.inputNumber_bounds (p := p) hL1 hη hη').1
    rw [AssemblyNumbers.inputNumber] at this
    linarith
  have hL2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  refine ⟨𝓡, ?_, ?_, ?_⟩
  · calc (𝓡.d : ℝ) ≤ (5 * 𝒩.k + 3) * (L : ℝ) ^ 2 := by exact_mod_cast h1
      _ ≤ max C (5 * 𝒩.k + 3) * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hL2
      _ ≤ max C (5 * 𝒩.k + 3) * (L : ℝ) ^ 2 * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ :=
        le_mul_of_one_le_right (mul_nonneg (le_trans (by positivity) (le_max_right _ _)) hL2) hQ
  · rw [h2]
    exact hcost.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · rw [h3]
    exact hD.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))

/-- **Proposition 2 at a fixed temperature**, for the measurement of Proposition 1. -/
theorem propositionTwo (R k : ℕ) (b : ℝ) : PropositionTwo R k b :=
  propositionTwo_of_rules (localAnalysis R k b)

/-- **Theorem 1 at a fixed temperature.** For fixed `β J`, range `R`, support size `k` and `ξ > 0`, a thermal
mean of a local observable is estimated up to `ε` with `C (n³ (1 + T) / ε²) (2 n (1 + T) / ε)^ξ` bit
operations, where `T` bounds the time in which the observable relaxes under the Gibbs dynamics. -/
theorem localEstimationAt (R k : ℕ) (b : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : LocalEstimationAt R k b ξ :=
  localEstimationAt_of_propositionTwo (propositionTwo R k (b + 1)) hξ

/-- **Theorem 1 at every fixed temperature.** -/
theorem localEstimation : LocalEstimation := fun R k b _ hξ => localEstimationAt R k b hξ

end LocalExpectations
