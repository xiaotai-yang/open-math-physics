import LocalExpectations.BranchMeans
import LocalExpectations.BranchTables
import LocalExpectations.UniformPasses
import LocalExpectations.RandomChoices
import LocalExpectations.ParameterChoice

/-!
# The measurement for all Hamiltonians on a torus

This file fixes the numbers of the measurement (`MeasurementNumbers`) and shows that every large torus has a
mesh, a family of passes and random choices with these numbers (`MeasurementSetup`). The mesh, the regions and
the random choices are the same for all Hamiltonians. The steps of the measurement are built from a
Hamiltonian `H'`, the frame and the Gibbs state from a Hamiltonian `H` that is close to `H'`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
open LocalMeasurement

/-- **The numbers of the measurement**. They depend only on the range and on the strength of the interaction.
-/
structure MeasurementNumbers where
  (c₁ c₂ s m L₀ N₁ N₂ ρ M₁ M₂ D₁ D₂ k : ℕ)
  (δ₁ Λ₁ δ₂ Λ₂ η B κ ζ₁ ζ₂ : ℝ)
  (p₁ : Fin M₁ → ℝ) (p₂ : Fin M₂ → ℝ)

/-- The radius of a step of the measurement. -/
abbrev MeasurementNumbers.radius (𝒩 : MeasurementNumbers) : ℕ := stepRadius 𝒩.D₁ 𝒩.D₂ (4 * 𝒩.m)

/-- **The measurement on one torus**: the scales, the mesh, the passes of all Hamiltonians and the random
choices. -/
structure MeasurementSetup (𝒩 : MeasurementNumbers) (R : ℕ) (b : ℝ) (L : ℕ) [NeZero L] where
  G : Scales L R
  n : ℕ
  [neZero_n : NeZero n]
  sq : Site L → Vtx n
  F : PassFamily 2 R b sq 𝒩.δ₁ 𝒩.Λ₁ 𝒩.δ₂ 𝒩.Λ₂ 𝒩.η 𝒩.c₁ 𝒩.c₂ 𝒩.ρ 𝒩.B 𝒩.N₁ 𝒩.N₂
  ch : StepChoices 2 n 𝒩.p₁ 𝒩.p₂ 𝒩.D₁ 𝒩.D₂ 𝒩.k (stepColors 𝒩.D₁ 𝒩.D₂) 𝒩.N₁ 𝒩.N₂
  hδ₁ : 𝒩.δ₁ ≤ ch.lam₁ ^ 4
  hδ₂ : 𝒩.δ₂ ≤ ch.lam₂ ^ 4
  hB : 1 ≤ 𝒩.B
  hζ₁ : ch.ζ₁ = 𝒩.ζ₁
  hζ₂ : ch.ζ₂ = 𝒩.ζ₂
  scale_M : G.M = 10000
  scale_s : G.s = 𝒩.s
  amp : ∀ H, (F.P H).D.A = G.tiltAmp H
  dist : ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * (4 * 𝒩.m)
  table_le : PassFamily.tableRadius 𝒩.ρ G.zw 𝒩.D₁ 𝒩.D₂ (4 * 𝒩.m) ≤ 11 * 𝒩.ρ
  lower : ∀ H₀ H, (F.design ch hδ₁ hδ₂ hB H₀ H).Lower 𝒩.κ
  small : ∀ H₀ H, ∀ {X₀ : Finset (Site L)}, #X₀ ≤ 2 → ∀ y, (F.design ch hδ₁ hδ₂ hB H₀ H).SmallGroups y
    (ch.nearSteps (geometryOf (F.P H₀)) 𝒩.radius X₀)ᶜ 𝒩.ρ

namespace MeasurementSetup

attribute [instance] MeasurementSetup.neZero_n

variable {𝒩 : MeasurementNumbers} {R : ℕ} {b : ℝ} {L : ℕ} [NeZero L] (S : MeasurementSetup 𝒩 R b L)
  (H₀ H' : Interaction L 2 R b)

/-- The geometry of the measurement. It does not depend on the Hamiltonian, so take it from `H₀`. -/
abbrev geometry : MeshRegions L S.n := geometryOf (S.F.P H₀)

/-- The design of the measurement for the Hamiltonian `H'`. -/
abbrev design : Design 2 (S.geometry H₀) 𝒩.p₁ 𝒩.p₂ 𝒩.D₁ 𝒩.D₂ 𝒩.k (stepColors 𝒩.D₁ 𝒩.D₂) 𝒩.N₁ 𝒩.N₂
    ((𝒩.N₁ : ℝ)⁻¹ * 𝒩.B⁻¹ ^ 3) := S.F.design S.ch S.hδ₁ S.hδ₂ S.hB H₀ H'

/-- The positions of the registers of the measurement. -/
abbrev pos : Wires L S.n 𝒩.k → Site L := digitPos (S.geometry H₀).x₀ 𝒩.k

/-- **The instrument for the Hamiltonian `H'`.** -/
def instrument : Instrument (Wires L S.n 𝒩.k) 2 (S.pos H₀) (flags L S.n 𝒩.k) 𝒩.κ 𝒩.radius :=
  (S.design H₀ H').instrument (S.lower H₀ H') S.dist

theorem length_rounds : (S.instrument H₀ H').rounds.length = stepRounds 𝒩.D₁ 𝒩.D₂ := by
  change ((List.range (4 * stepColors 𝒩.D₁ 𝒩.D₂)).reverse.map _).length = _
  rw [List.length_map, List.length_reverse, List.length_range, stepRounds]

theorem copy_notMem_blank :
    ∀ p ∈ (S.instrument H₀ H').rounds.flatten, ∀ x, wireCopy L S.n 𝒩.k x ∉ p.blank := by
  intro s hs x hx
  obtain ⟨l, hl, hs⟩ := List.mem_flatten.mp hs
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hs
  have a₁ := inl_mem_stepSupport.mp hx
  rcases p with v | v | v | e
  · exact notMem_empty _ a₁
  · exact (mem_both_reg.mp a₁).2 rfl
  · exact notMem_empty _ a₁
  · exact notMem_empty _ a₁

theorem card_pos_le (x : Site L) : #{w | S.pos H₀ w = x} ≤ 5 * 𝒩.k + 3 := card_wirePos_le (S.F.P H₀).D 𝒩.k x

/-- **The pattern of a branch without the steps near `X₀`.** -/
def pattern {X₀ : Finset (Site L)} (hX₀ : #X₀ ≤ 2) (y : Step S.n → Fin 𝒩.k → Fin 2) :=
  (S.design H₀ H').pattern (S.F.realizes_design S.ch S.hδ₁ S.hδ₂ S.hB H₀ H') y
    (S.ch.nearSteps (S.geometry H₀) 𝒩.radius X₀)ᶜ (S.small H₀ H' hX₀ y).diam

/-- **The branches of the measurement** are given by the patterns. -/
theorem hasOperations {X₀ : Finset (Site L)} (hX₀ : #X₀ ≤ 2) (z : flags L S.n 𝒩.k → Fin 2) :
    HasOperations (S.instrument H₀ H') X₀ z
      (S.pattern H₀ H' hX₀ fun p a => farDigits (S.instrument H₀ H') X₀ z (p, a)).operations where
  other z' hz' := (S.design H₀ H').branch_eq_zero (S.lower H₀ H') S.dist X₀ z' hz'
  eq := (S.design H₀ H').branch_eq_pattern (S.lower H₀ H')
    (S.F.realizes_design S.ch S.hδ₁ S.hδ₂ S.hB H₀ H') S.dist X₀
    (farDigits (S.instrument H₀ H') X₀ z) (fun _ hf => if_neg hf) _

end MeasurementSetup

/-! ### The numbers exist -/

/-- The interaction without terms. -/
def zeroInteraction (L q R : ℕ) [NeZero L] {b : ℝ} (hb : 0 ≤ b) : Interaction L q R b where
  term _ := 0
  hermitian _ := isHermitian_zero
  support _ := supportedOn_zero _
  range _ h := absurd rfl h
  strength _ := by simpa using hb

/-- The radius of the patterns is a power of the numbers of the box choices. -/
theorem instrument_radius_le {m d₁ l₂ d₂ : ℕ} (hm : 2 ≤ m) (D₁ D₂ : ℕ) (hD₁ : D₁ = 6 * (d₁ + (4 * 2 + 4)))
    (hD₂ : D₂ = 6 * (d₂ + (4 * l₂ + 6))) :
    4 * (stepRounds D₁ D₂ * stepRadius D₁ D₂ (4 * m)) + (3 * (2 * d₁ + d₂ + 6) + groupReach D₁ D₂) * (4 * m) ≤
      (m + d₁ + l₂ + d₂ + 2) ^ 24 := by
  obtain ⟨X, hX⟩ : ∃ X, X = m + d₁ + l₂ + d₂ + 2 := ⟨_, rfl⟩
  have hX4 : 4 ≤ X := by omega
  have h1 : stepReach D₁ D₂ ≤ 128 * X := by rw [stepReach, hD₁, hD₂]; omega
  have h2 : stepColors D₁ D₂ ≤ 2 ^ 21 * X ^ 2 := by
    rw [stepColors]
    calc 5 * (2 * (2 * stepReach D₁ D₂) + 1) ^ 2 + 1 ≤ 5 * (2 * (2 * (128 * X)) + X) ^ 2 + X ^ 2 := by
          gcongr
          · omega
          · nlinarith
      _ = (5 * 513 ^ 2 + 1) * X ^ 2 := by ring
      _ ≤ 2 ^ 21 * X ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
  have h3 : stepRadius D₁ D₂ (4 * m) ≤ 2 ^ 11 * X ^ 2 := by
    rw [stepRadius]
    calc (2 * stepReach D₁ D₂ + 3) * (4 * m) ≤ (2 * (128 * X) + X) * (4 * X) := by gcongr <;> omega
      _ = 1028 * X ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  have h4 : (3 * (2 * d₁ + d₂ + 6) + groupReach D₁ D₂) * (4 * m) ≤ 2 ^ 12 * X ^ 2 := by
    rw [groupReach]
    calc (3 * (2 * d₁ + d₂ + 6) + (4 * stepReach D₁ D₂ + 13)) * (4 * m)
        ≤ (3 * (4 * X) + (4 * (128 * X) + 4 * X)) * (4 * X) := by gcongr <;> omega
      _ = 2112 * X ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  rw [← hX]
  have h5 : 2 ^ 38 ≤ X ^ 20 := by
    calc 2 ^ 38 ≤ 4 ^ 20 := by norm_num
      _ ≤ X ^ 20 := Nat.pow_le_pow_left hX4 20
  calc 4 * (stepRounds D₁ D₂ * stepRadius D₁ D₂ (4 * m)) + (3 * (2 * d₁ + d₂ + 6) + groupReach D₁ D₂) *
      (4 * m)
      ≤ 4 * (4 * (2 ^ 21 * X ^ 2) * (2 ^ 11 * X ^ 2)) + 2 ^ 12 * X ^ 2 := by
        rw [stepRounds]; gcongr
    _ ≤ 2 ^ 36 * X ^ 4 + 2 ^ 12 * X ^ 4 := by
        have h6 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have h7 : 4 * (4 * (2 ^ 21 * X ^ 2) * (2 ^ 11 * X ^ 2)) = 2 ^ 36 * X ^ 4 := by ring
        rw [h7]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h6) _
    _ = (2 ^ 36 + 2 ^ 12) * X ^ 4 := by ring
    _ ≤ X ^ 20 * X ^ 4 := Nat.mul_le_mul_right _ (le_trans (by norm_num) h5)
    _ = X ^ 24 := by ring

/-- **The conditions on the numbers** that make the corrections of a branch small. The length `Q ρ^g` is a
power of the size `ρ` of the regions. -/
structure MeasurementNumbers.Small (𝒩 : MeasurementNumbers) (b : ℝ) (Q g : ℕ) (C c : ℝ) : Prop where
  s_large : C * (1 + b) ≤ Real.log 𝒩.s
  one_le_ρ : 1 ≤ 𝒩.ρ
  passes : (Q * 𝒩.ρ ^ g : ℕ) * (6 * 𝒩.η) ≤ 1
  tail : (Q * 𝒩.ρ ^ g : ℕ) * Real.exp (-(c * (𝒩.s * Real.log 𝒩.s))) ≤ 1
  boxes₁ : (Q * 𝒩.ρ ^ g : ℕ) * (2 * 𝒩.ζ₁ * Real.exp 𝒩.Λ₁) ≤ 1
  boxes₂ : (Q * 𝒩.ρ ^ g : ℕ) * (2 * 𝒩.ζ₂ * Real.exp 𝒩.Λ₂) ≤ 1
  κ_pos : 0 < 𝒩.κ
  κ_le : 𝒩.κ ≤ 1
  η_pos : 0 < 𝒩.η
  ζ₁_pos : 0 < 𝒩.ζ₁
  ζ₂_pos : 0 < 𝒩.ζ₂

/-- **Every large torus has a measurement**, with numbers that depend only on the range and on the strength of
the interaction. The constants `Q`, `C`, `c` of the conditions may depend on the numbers `c₁`, `c₂` of the
colors. -/
theorem exists_measurementSetup (R : ℕ) {b : ℝ} (hb : 0 ≤ b) (g : ℕ) (Q : ℕ → ℕ → ℕ) (C c : ℕ → ℕ → ℝ)
    (hc : ∀ c₁ c₂, 0 < c c₁ c₂) : ∃ 𝒩 : MeasurementNumbers,
      𝒩.Small b (Q 𝒩.c₁ 𝒩.c₂) g (C 𝒩.c₁ 𝒩.c₂) (c 𝒩.c₁ 𝒩.c₂) ∧
      ∀ (L : ℕ) [NeZero L], 𝒩.L₀ ≤ L → Nonempty (MeasurementSetup 𝒩 R b L) := by
  obtain ⟨h₁, h₂, c₁, c₂, hpass⟩ := localPassesAt 2 R le_rfl hb
  obtain ⟨h₀, a₀, hpar⟩ := exists_parameters_pow (Q c₁ c₂) g h₁ h₂ 24 (hc c₁ c₂)
  -- the power `a`
  set a : ℕ := max a₀ ⌈C c₁ c₂⌉₊ with ha
  obtain ⟨s, m, L₀, N₁, N₂, B, hm, hms, hs, hB, hpass⟩ := hpass a
  have haC : C c₁ c₂ ≤ a := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hb1 : 0 ≤ 1 + b := by linarith
  have hs₀ : C c₁ c₂ * (1 + b) ≤ Real.log s := (mul_le_mul_of_nonneg_right haC hb1).trans hs
  have has : (a : ℝ) ≤ Real.log s := (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)).trans hs
  obtain ⟨hρ, hη, hcs, ζ₁, ζ₂, d₁, l₂, d₂, hζ₁, hζ₁', hζ₂, hζ₂', hq₁, hq₂, hd₁, hdl, hl₂, hd₂, hla, hsize⟩ :=
    hpar a s m (le_max_left _ _) hm hms has
  set ρ : ℕ := m ^ h₀ with hρdef
  have hm0 : 0 < m := by omega
  have hρ1 : 1 ≤ ρ := by omega
  -- the laws of the boxes
  have hl₂0 : (2 : ℝ) ≤ l₂ := by exact_mod_cast hl₂
  have hlam₂0 : 0 < 1 / (6 * 10 ^ 6) / (l₂ : ℝ) ^ 2 := by positivity
  have hlam₂1 : 1 / (6 * 10 ^ 6) / (l₂ : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨M₁, p₁, hp₁, hp₁', hV⟩ := random_choices_vertices (l := 2) (d := d₁) (ζ := ζ₁)
    (lam := 1 / (4 * 10 ^ 6) / (2 : ℕ) ^ 2) le_rfl hζ₁ (by linarith) (by positivity) le_rfl
      (by exact_mod_cast hd₁)
  obtain ⟨M₂, p₂, hp₂, hp₂', hE⟩ := random_choices_edges (l := l₂) (d := d₂) (ζ := ζ₂)
    (lam := 1 / (6 * 10 ^ 6) / (l₂ : ℝ) ^ 2) hl₂ hζ₂ (by linarith) hlam₂0 le_rfl hd₂
  set D₁ : ℕ := 6 * (d₁ + (4 * 2 + 4)) with hD₁
  set D₂ : ℕ := 6 * (d₂ + (4 * l₂ + 6)) with hD₂
  -- the weight of the steps
  obtain ⟨m₁, hm₁, hm₁', hm₁''⟩ := exists_lower hp₁ hp₁'
  obtain ⟨m₂, hm₂, -, hm₂''⟩ := exists_lower hp₂ hp₂'
  set μ := min m₁ m₂ with hμ
  have hμ0 : 0 < μ := lt_min hm₁ hm₂
  have hμ1 : μ ≤ 1 := (min_le_left _ _).trans hm₁'
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  -- there are replacements
  obtain ⟨hN₁, hN₂⟩ : 0 < N₁ ∧ 0 < N₂ := by
    obtain ⟨G, n, _, sq, F, -⟩ := hpass (L₀ + 1) (Nat.le_succ _) ρ hρ
    set P := F.P (zeroInteraction (L₀ + 1) 2 R hb) with hP
    have := P.nonempty_Ξ
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, Nat.pos_of_ne_zero fun h => ?_⟩
    · subst h
      exact ((F.ι (zeroInteraction (L₀ + 1) 2 R hb) 0).symm (Classical.choice (P.nonempty_Ξ 0))).elim0
    · subst h
      have a₁ := posDef_of_ge hB0
        ((P.bounds₂ ∅ fun v => Classical.choice (P.nonempty_Ξ v)).S_ge (testedAll (0, false)))
      exact ((nonempty_of_posDef a₁ (P.S_eq₂ ∅ _ (testedAll (0, false)))).some).elim0
  have ht0 : (0 : ℝ) < (N₁ : ℝ)⁻¹ * B⁻¹ ^ 3 := by positivity
  have ht1 : (N₁ : ℝ)⁻¹ * B⁻¹ ^ 3 ≤ 1 := mul_le_one₀ (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN₁))
    (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hB))
  set k : ℕ := M₁ + M₂ + N₁ + N₂ with hk
  let 𝒩 : MeasurementNumbers :=
    { c₁ := c₁, c₂ := c₂, s := s, m := m, L₀ := L₀, N₁ := N₁, N₂ := N₂, ρ := ρ, M₁ := M₁, M₂ := M₂,
      D₁ := D₁, D₂ := D₂, k := k, δ₁ := 1 / 10 ^ 30, Λ₁ := (m : ℝ) ^ h₁, δ₂ := 1 / (m : ℝ) ^ a,
      Λ₂ := (m : ℝ) ^ h₂, η := Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ)), B := B,
      κ := stepWeight 2 k μ D₁ D₂ ((N₁ : ℝ)⁻¹ * B⁻¹ ^ 3), ζ₁ := ζ₁, ζ₂ := ζ₂, p₁ := p₁, p₂ := p₂ }
  refine ⟨𝒩, ⟨hs₀, hρ1, hη, hcs, hq₁, hq₂, ?_, ?_, Real.exp_pos _, hζ₁, hζ₂⟩, fun L _ hL => ?_⟩
  · exact stepWeight_pos hμ0 ht0
  · exact stepWeight_le_one hμ1 ht0 ht1
  obtain ⟨G, n, _, sq, F, hM, hGs, hzw, hn, hA, hsq⟩ := hpass L hL ρ hρ
  obtain ⟨Bx₁, hcl₁⟩ := hV n
  obtain ⟨Bx₂, hcl₂⟩ := hE n
  let ch := StepChoices.ofBoxes le_rfl hp₁ hp₁' hp₂ hp₂' hN₁ hN₂ (le_refl k) Bx₁ Bx₂ hn (by positivity)
    (by norm_num) hlam₂0 hlam₂1 hζ₁.le (by linarith) hζ₂.le (by linarith)
  have hδ₁ : (1 : ℝ) / 10 ^ 30 ≤ ch.lam₁ ^ 4 := by
    change (1 : ℝ) / 10 ^ 30 ≤ (1 / (4 * 10 ^ 6) / (2 : ℕ) ^ 2) ^ 4
    norm_num
  have hrad := (instrument_radius_le hm D₁ D₂ hD₁ hD₂).trans hsize
  have htab : PassFamily.tableRadius ρ G.zw D₁ D₂ (4 * m) ≤ 11 * ρ := by
    have e₁ : G.zw ≤ ρ := by rw [Scales.zw, hM, hGs]; omega
    have e₂ : (stepReach D₁ D₂ + 4) * (4 * m) ≤ ρ := by
      refine le_trans ?_ hrad
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine Nat.mul_le_mul_right _ ?_
      rw [groupReach]; omega
    rw [PassFamily.tableRadius]; omega
  exact ⟨{ G := G, n := n, sq := sq, F := F, ch := ch, hδ₁ := hδ₁, hδ₂ := hla, hB := hB, hζ₁ := rfl, hζ₂ :=
    rfl,
           scale_M := hM, scale_s := hGs, amp := hA, dist := hsq, table_le := htab
           lower :=
             fun H₀ H =>
             (F.design ch hδ₁ hla hB H₀ H).lower hμ0 hμ1 (fun c => (min_le_left _ _).trans (hm₁'' c))
             fun c => (min_le_right _ _).trans (hm₂'' c)
           small := fun H₀ H X₀ hX₀ y => (F.design ch hδ₁ hla hB H₀ H).smallGroups hsq hcl₁ (by norm_num) hcl₂
             (by omega) hrad hX₀ y }⟩

end LocalExpectations
