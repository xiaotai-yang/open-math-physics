import LocalExpectations.BranchListsSized
import LocalExpectations.ExplicitStatements
import LocalExpectations.InfluenceSized
import LocalExpectations.PitchBounds
import LocalExpectations.PropositionOne

/-!
# Lemma 5 for the labels of the measurement, with explicit constants

* `MeasurementNumbers.T`, `MeasurementNumbers.C₁`: the bound of the single differences and the prefactor of
  the mixed differences of the log weights, as functions of the numbers of the measurement.
* `exists_influence_sized`: the labels of the measurement satisfy `LocalInfluence₃` with these constants and
  with the decay length `2 Q ρ⁹`. The precision `ε₀` of the rounding is at least `exp (-s^j)`.
* `exists_measurement_exponent`: the number of rounds, the radius of the steps, the number of registers at a
  site, the decay length and `log (1/κ)` are at most one power of the pitch `m`.
* `exists_influence_exponent`: so `T ≤ m^{e'}` and `C₁ ≤ exp (m^{e'})`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
open LocalMeasurement

/-! ### Lemma 5 for the labels of the measurement -/

/-- The bound of the single differences for the measurement. -/
def MeasurementNumbers.T (𝒩 : MeasurementNumbers) : ℝ :=
  influenceT 𝒩.κ (5 * 𝒩.k + 3) (stepRounds 𝒩.D₁ 𝒩.D₂) 𝒩.radius

/-- The prefactor of the mixed differences for the measurement, for the decay length `C`. -/
def MeasurementNumbers.C₁ (𝒩 : MeasurementNumbers) (C : ℝ) : ℝ :=
  influenceC₁ 𝒩.κ C (5 * 𝒩.k + 3) (stepRounds 𝒩.D₁ 𝒩.D₂) 𝒩.radius

/-- **Lemma 5 for the labels of the measurement**, with three constants. The numbers `Q`, `j`, `C₀`, `c`
depend only on the range and on the numbers of the colors. -/
theorem exists_influence_sized (R c₁ c₂ : ℕ) : ∃ (Q j : ℕ) (C₀ c : ℝ), 1 ≤ Q ∧ 1 ≤ C₀ ∧ 0 < c ∧
    ∀ (𝒩 : MeasurementNumbers) (b : ℝ), 𝒩.c₁ = c₁ → 𝒩.c₂ = c₂ → 𝒩.Small b Q 9 C₀ c → ∃ ε₀ : ℝ,
      Real.exp (-(𝒩.s : ℝ) ^ j) ≤ ε₀ ∧ ∀ {L : ℕ} [NeZero L] (S : MeasurementSetup 𝒩 R b L)
        (H₀ H H' : Interaction L 2 R b), (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
          LocalInfluence₃ (fun i : flags L S.n 𝒩.k => S.pos H₀ i) 𝒩.T (𝒩.C₁ (2 * (Q * 𝒩.ρ ^ 9) : ℕ))
            (2 * (Q * 𝒩.ρ ^ 9) : ℕ) ((S.instrument H₀ H').weight (inputMat S.G H (wireCopy L S.n 𝒩.k))) := by
  obtain ⟨Q, j, C₀, c, hQ, hC₀, hc, hclus⟩ := exists_branch_clusters_sized R c₁ c₂
  refine ⟨Q, j, C₀, c, hQ, hC₀, hc, fun 𝒩 b e₁ e₂ h𝒩 => ?_⟩
  subst e₁ e₂
  obtain ⟨ε₀, hε₀, hclus⟩ := hclus 𝒩.s b h𝒩.s_large
  have hρ1 := h𝒩.one_le_ρ
  have hQρ : 1 ≤ Q * 𝒩.ρ ^ 9 := Nat.mul_pos hQ (Nat.pow_pos hρ1)
  have hQρ0 : (0 : ℝ) < (2 * (Q * 𝒩.ρ ^ 9) : ℕ) := by exact_mod_cast (by omega : 0 < 2 * (Q * 𝒩.ρ ^ 9))
  refine ⟨ε₀, hε₀, fun {L} _ S H₀ H H' hH => ?_⟩
  have hpat : ∀ {X₀ : Finset (Site L)} (hX₀ : #X₀ ≤ 2) (y : Step S.n → Fin 𝒩.k → Fin 2),
      Clusters (Prod.fst : Reg L → Site L) (Q * 𝒩.ρ ^ 9 : ℕ)
        (branchMatrix S.G H (S.pattern H₀ H' hX₀ y).operations)ᴴ := fun hX₀ y =>
    (hclus H H' S.G le_rfl le_rfl S.scale_M S.scale_s hH (S.pattern H₀ H' hX₀ y)
      (S.pattern H₀ H' hX₀ y).operations (by rw [(S.pattern H₀ H' hX₀ y).matrix_eq, S.amp])
      (S.F.P H').diam_region₁ ((S.F.P H').diam_region₂ _ _) hρ1
      h𝒩.passes (by have h := h𝒩.boxes₁; rw [← S.hζ₁] at h; exact h)
      (by have h := h𝒩.boxes₂; rw [← S.hζ₂] at h; exact h) h𝒩.tail).1
  have hle : ((Q * 𝒩.ρ ^ 9 : ℕ) : ℝ) ≤ (2 * (Q * 𝒩.ρ ^ 9) : ℕ) := by exact_mod_cast (by omega)
  have hle2 : (2 : ℝ) ≤ (2 * (Q * 𝒩.ρ ^ 9) : ℕ) := by exact_mod_cast (by omega)
  exact (S.instrument H₀ H').localInfluence₃ h𝒩.κ_pos h𝒩.κ_le hQρ0 (S.length_rounds H₀ H').le
    (S.card_pos_le H₀) (blankProj_mul_inputMat S.G H _ _ (S.copy_notMem_blank H₀ H'))
    (inputMat_ne_zero S.G H _) fun X₀ hX₀ z =>
      (S.hasOperations H₀ H' hX₀ z).clusters S.G H (fun _ => rfl) hle2
        (Clusters.mono (hpat hX₀ _) (by exact_mod_cast hQρ) hle)

/-! ### The sizes of the constants -/

theorem influenceT_nonneg {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (N₀ k r : ℕ) : 0 ≤ influenceT κ N₀ k r :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hκ).mpr hκ1))

theorem influenceC₁_nonneg {κ C : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 ≤ C) (N₀ k r : ℕ) :
    0 ≤ influenceC₁ κ C N₀ k r := by
  have h := influenceT_nonneg hκ hκ1 N₀ k r
  unfold influenceC₁
  positivity

/-- **One exponent for the numbers in Lemma 5.** All of them are powers of the pitch `m` of the mesh. -/
theorem exists_measurement_exponent (Q e : ℕ) : ∃ a : ℕ, ∀ 𝒩 : MeasurementNumbers, 𝒩.Sized e →
    Real.exp (-(𝒩.m : ℝ) ^ a) ≤ 𝒩.κ ∧ stepRounds 𝒩.D₁ 𝒩.D₂ ≤ 𝒩.m ^ a ∧ 𝒩.radius ≤ 𝒩.m ^ a ∧
      5 * 𝒩.k + 3 ≤ 𝒩.m ^ a ∧ 2 * (Q * 𝒩.ρ ^ 9) ≤ 𝒩.m ^ a ∧ 𝒩.s ≤ 𝒩.m ^ a := by
  let ι := {𝒩 : MeasurementNumbers // 𝒩.Sized e}
  let m : ι → ℕ := fun i => i.1.m
  have hm : ∀ i : ι, 2 ≤ m i := fun i => i.2.two_le
  have hlen : ∀ i : ι, i.1.s ≤ m i ^ e ∧ i.1.ρ ≤ m i ^ e ∧ i.1.D₁ ≤ m i ^ e ∧ i.1.D₂ ≤ m i ^ e := by
    intro i
    have h : i.1.s + i.1.ρ + i.1.D₁ + i.1.D₂ ≤ m i ^ e := i.2.lengths_le
    exact ⟨by omega, by omega, by omega, by omega⟩
  have cast : ∀ {x : ι → ℕ}, (∀ i, x i ≤ m i ^ e) → PowerLE m fun i => (x i : ℝ) := fun h =>
    ⟨e, fun i => (Nat.cast_le.mpr (h i)).trans_eq (Nat.cast_pow _ _)⟩
  have ps : PowerLE m fun i : ι => (i.1.s : ℝ) := cast fun i => (hlen i).1
  have pρ : PowerLE m fun i : ι => (i.1.ρ : ℝ) := cast fun i => (hlen i).2.1
  have pD₁ : PowerLE m fun i : ι => (i.1.D₁ : ℝ) := cast fun i => (hlen i).2.2.1
  have pD₂ : PowerLE m fun i : ι => (i.1.D₂ : ℝ) := cast fun i => (hlen i).2.2.2
  have pk : PowerLE m fun i : ι => (i.1.k : ℝ) := cast fun i => i.2.k_le
  have pm : PowerLE m fun i : ι => (i.1.m : ℝ) := PowerLE.self
  -- the reach, the radius and the number of rounds
  have pR : PowerLE m fun i : ι => (stepReach i.1.D₁ i.1.D₂ : ℝ) :=
    (((PowerLE.const_mul hm 2 pD₁ fun _ => Nat.cast_nonneg _).add hm (PowerLE.const_mul hm 2 pD₂ fun _ =>
      Nat.cast_nonneg _)).add hm (PowerLE.const hm 3)).mono fun i => by
        rw [stepReach]; push_cast; exact le_rfl
  have pr : PowerLE m fun i : ι => (i.1.radius : ℝ) :=
    (((PowerLE.const_mul hm 2 pR fun _ => Nat.cast_nonneg _).add hm (PowerLE.const hm 3)).mul
      (PowerLE.const_mul hm 4 pm fun _ => Nat.cast_nonneg _) (fun i => by positivity)
        (fun i => by positivity)).mono fun i => by
          rw [MeasurementNumbers.radius, stepRadius]; push_cast; exact le_rfl
  have pK : PowerLE m fun i : ι => (stepRounds i.1.D₁ i.1.D₂ : ℝ) :=
    (PowerLE.const_mul hm 4 ((PowerLE.const_mul hm 5 (((PowerLE.const_mul hm 4 pR fun _ =>
      Nat.cast_nonneg _).add hm (PowerLE.const hm 1)).pow (fun i => by positivity) 2)
        fun i => by positivity).add hm (PowerLE.const hm 1)) fun i => by positivity).mono fun i => by
          rw [stepRounds, stepColors]; push_cast; exact le_of_eq (by ring)
  have pN : PowerLE m fun i : ι => ((5 * i.1.k + 3 : ℕ) : ℝ) :=
    ((PowerLE.const_mul hm 5 pk fun _ => Nat.cast_nonneg _).add hm (PowerLE.const hm 3)).mono fun i => by
      push_cast; exact le_rfl
  have pC : PowerLE m fun i : ι => ((2 * (Q * i.1.ρ ^ 9) : ℕ) : ℝ) :=
    (PowerLE.const_mul hm (2 * Q) (pρ.pow (fun _ => Nat.cast_nonneg _) 9) fun i => by positivity).mono
      fun i => by push_cast; exact le_of_eq (by ring)
  -- the sum of all numbers
  obtain ⟨a, ha⟩ := ((((PowerLE.power (m := m) e).add hm pK).add hm pr).add hm (pN.add hm pC)).add hm ps
  refine ⟨a, fun 𝒩 h𝒩 => ?_⟩
  have h := ha ⟨𝒩, h𝒩⟩
  change (𝒩.m : ℝ) ^ e + stepRounds 𝒩.D₁ 𝒩.D₂ + 𝒩.radius + ((5 * 𝒩.k + 3 : ℕ) + (2 * (Q * 𝒩.ρ ^ 9) : ℕ)) +
    𝒩.s ≤ (𝒩.m : ℝ) ^ a at h
  have h' : 𝒩.m ^ e + stepRounds 𝒩.D₁ 𝒩.D₂ + 𝒩.radius + ((5 * 𝒩.k + 3) + 2 * (Q * 𝒩.ρ ^ 9)) + 𝒩.s ≤
      𝒩.m ^ a := by exact_mod_cast h
  refine ⟨(Real.exp_le_exp.mpr (neg_le_neg ?_)).trans h𝒩.κ_ge, by omega, by omega, by omega, by omega,
    by omega⟩
  exact_mod_cast (by omega : 𝒩.m ^ e ≤ 𝒩.m ^ a)

/-- **The constants of Lemma 5 for the measurement**: `T ≤ m^{e'}` and `log C₁ ≤ m^{e'}`. -/
theorem exists_influence_exponent (Q e : ℕ) (hQ : 1 ≤ Q) : ∃ e' : ℕ, ∀ 𝒩 : MeasurementNumbers, 𝒩.Sized e →
    𝒩.κ ≤ 1 → 1 ≤ 𝒩.ρ → 0 ≤ 𝒩.T ∧ 𝒩.T ≤ (𝒩.m : ℝ) ^ e' ∧ 0 ≤ 𝒩.C₁ (2 * (Q * 𝒩.ρ ^ 9) : ℕ) ∧
      Real.log (𝒩.C₁ (2 * (Q * 𝒩.ρ ^ 9) : ℕ)) ≤ (𝒩.m : ℝ) ^ e' := by
  obtain ⟨a, ha⟩ := exists_measurement_exponent Q e
  refine ⟨11 * a + 10, fun 𝒩 h𝒩 hκ1 hρ => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := ha 𝒩 h𝒩
  have hκ : 0 < 𝒩.κ := (Real.exp_pos _).trans_le h₁
  have hm1 : (1 : ℝ) ≤ 𝒩.m := by exact_mod_cast (one_le_two.trans h𝒩.two_le)
  have hC : 1 ≤ 2 * (Q * 𝒩.ρ ^ 9) := by
    have h : 1 ≤ Q * 𝒩.ρ ^ 9 := Nat.mul_pos hQ (Nat.pow_pos hρ)
    omega
  exact ⟨influenceT_nonneg hκ hκ1 _ _ _, (influenceT_le h𝒩.two_le h₁ hκ1 h₂ h₃ h₄).trans
    (pow_le_pow_right₀ hm1 (by omega)), influenceC₁_nonneg hκ hκ1 (Nat.cast_nonneg _) _ _ _,
    log_influenceC₁_le h𝒩.two_le h₁ hκ1 (by exact_mod_cast hC) (by exact_mod_cast h₅) h₂ h₃ h₄⟩

end LocalExpectations
