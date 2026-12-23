import LocalExpectations.AssemblyNumbersProof
import LocalExpectations.ExplicitStatements
import LocalExpectations.PitchBounds

/-!
# The numbers for one local computation, explicitly: constants and estimates

`exists_programNumbers` in AssemblyNumbersProof.lean chooses all numbers of a local computation. Its constants
depend on the given numbers: the numbers of the measurement, the strength `b`, the constants of the branch
decay and of the rounded gates, and so on. In AssemblyNumbersSized.lean we show that these constants are at
most `e^(Θ^e)`, if all given numbers are at most `Θ`. This file contains the preparations.

* `Given`: all given numbers with their hypotheses, and `size`, a natural number between `Θ` and `Θ²`. A
  family of numbers is bounded, `Bdd`, if it is at most a power of the size, with one exponent for all given
  numbers. Sums, products and powers of bounded families are bounded.
* `gateConst`, `normalConst`, `wordConst`, `nearConst`, `countConst`, `weightLog`: the constants in the proof
  of `exists_programNumbers`, as definitions. All of them are bounded.
* `limit`: the threshold for the length scale `t`. It is the sum of the constants and of one number `T₀` that
  depends only on the range and on `k`. So the threshold is bounded, too.
* `normal_numbers`, `word_errors`, `gate_error`: the estimates of AssemblyNumbers.lean and
  AssemblyNumbersProof.lean with explicit thresholds.

Two estimates differ from those in AssemblyNumbersProof.lean. First, the smallest weight `κ` enters only with
`log (1/κ)`. All errors are exponentially small, so another factor `κ` in the accuracy costs only `log (1/κ)`
in the exponent. Second, the stages with lengths `ℓ ≥ t^(K+1)` are omitted, not those with `ℓ ≥ t^K`. Then
`c ℓ log ℓ ≥ 6 t^K` holds already for `t ≥ 6/c`. With the lengths `t^K` we would need `log t ≥ 6/c` up to a
factor, and this threshold is not a power of `1/c`.
-/

noncomputable section
open Finset GibbsDepth Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations
namespace AssemblyNumbersSized
open AssemblyNumbers

/-! ### The given numbers and their size -/

/-- **All given numbers of a local computation**, with the number `Θ` that bounds them. -/
structure Given where
  (𝒩 : MeasurementNumbers) (x₀ Rr p₀ cf Q K : ℕ) (b b₀ c Cw κT Λ₀ Θ : ℝ)
  b_nonneg : 0 ≤ b
  ρ_pos : 1 ≤ 𝒩.ρ
  Q_pos : 1 ≤ Q
  c_pos : 0 < c
  Cw_ge : 1 ≤ Cw
  κT_pos : 0 < κT
  κT_le : κT ≤ 1
  Λ₀_pos : 0 < Λ₀
  le : NumbersLE 𝒩 x₀ Rr p₀ cf Q K b b₀ c Cw κT Λ₀ Θ

/-- The size of the given numbers, as a natural number. -/
def size (i : Given) : ℕ := ⌈i.Θ⌉₊

theorem le_size (i : Given) : i.Θ ≤ size i := Nat.le_ceil _

theorem two_le_size (i : Given) : 2 ≤ size i := by
  exact_mod_cast (i.le.two_le.trans (le_size i) : (2 : ℝ) ≤ (size i : ℝ))

/-- The size is at most `Θ ^ 2`. -/
theorem size_le (i : Given) : (size i : ℝ) ≤ i.Θ ^ 2 := by
  have h1 := i.le.two_le
  have h2 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ i.Θ)).le
  rw [size]
  nlinarith

theorem of_le {f : Given → ℝ} (h : ∀ i, f i ≤ i.Θ) : PowerLE size f :=
  PowerLE.self.mono fun i => (h i).trans (le_size i)

/-- A natural number that is at most a power of the size of the given numbers. -/
def Bdd (f : Given → ℕ) : Prop := PowerLE size fun i => (f i : ℝ)

namespace Bdd
variable {f g : Given → ℕ}

theorem const (n : ℕ) : Bdd fun _ => n := PowerLE.const two_le_size n

theorem add (hf : Bdd f) (hg : Bdd g) : Bdd fun i => f i + g i :=
  (PowerLE.add two_le_size hf hg).mono fun i => by push_cast; exact le_rfl

theorem mul (hf : Bdd f) (hg : Bdd g) : Bdd fun i => f i * g i :=
  (PowerLE.mul hf hg (fun _ => Nat.cast_nonneg _) fun _ => Nat.cast_nonneg _).mono fun i => by
    push_cast; exact le_rfl

theorem pow (hf : Bdd f) (n : ℕ) : Bdd fun i => f i ^ n :=
  (PowerLE.pow hf (fun _ => Nat.cast_nonneg _) n).mono fun i => by push_cast; exact le_rfl

theorem ceil {f : Given → ℝ} (hf : PowerLE size f) (h0 : ∀ i, 0 ≤ f i) : Bdd fun i => ⌈f i⌉₊ :=
  hf.ceil two_le_size h0

theorem real (hf : Bdd f) : PowerLE size fun i => (f i : ℝ) := hf

end Bdd

theorem bdd_s : Bdd fun i => i.𝒩.s := of_le fun i => i.le.s_le
theorem bdd_ρ : Bdd fun i => i.𝒩.ρ := of_le fun i => i.le.ρ_le
theorem bdd_c₁ : Bdd fun i => i.𝒩.c₁ := of_le fun i =>
  (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans i.le.colours_le
theorem bdd_c₂ : Bdd fun i => i.𝒩.c₂ := of_le fun i =>
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans i.le.colours_le
theorem bdd_x₀ : Bdd fun i => i.x₀ := of_le fun i => i.le.x₀_le
theorem bdd_Rr : Bdd fun i => i.Rr := of_le fun i => i.le.Rr_le
theorem bdd_p₀ : Bdd fun i => i.p₀ := of_le fun i => i.le.p₀_le
theorem bdd_cf : Bdd fun i => i.cf := of_le fun i => i.le.cf_le
theorem bdd_Q : Bdd fun i => i.Q := of_le fun i => i.le.Q_le
theorem bdd_K : Bdd fun i => i.K := of_le fun i => i.le.K_le

/-! ### The constants -/

section Constants
variable (R : ℕ)

/-- The number `ξ = Q (22 ρ)⁹`, the decay length. -/
def decayLength (i : Given) : ℕ := i.Q * (22 * i.𝒩.ρ) ^ 9

/-- The diameters of the pattern layers together. -/
def patternSum (i : Given) : ℕ := (i.𝒩.c₁ + i.𝒩.c₂ + 6) * (22 * i.𝒩.ρ)

/-- The constant for the sides of the first long stage. -/
def sideConst (i : Given) : ℕ := 10 ^ 4 * i.𝒩.s + 10 ^ 8

/-- The constant for the digit norms of the short gates. -/
def normConst (i : Given) : ℕ := ⌈famConst R 10000 i.𝒩.s i.b⌉₊

/-- The constant `Cd` for the short gates and for the letters of the long gates. -/
def gateConst (i : Given) : ℕ :=
  famDiam 10000 * (i.𝒩.s + 1) + 22 * i.𝒩.ρ + (i.Q * sideConst i + patternSum i) +
    (1201 * sideConst i + 2 * i.Rr) + ⌈(normConst R i : ℝ) * (1 + i.b) * (10000 ^ 2 * sideConst i) ^ 3⌉₊ +
    ⌈|i.Cw| * (sideConst i : ℝ) ^ 2⌉₊ + 1

/-- The constant for the normal form. -/
def normalConst (i : Given) : ℕ :=
  gateConst R i + (6678 + i.𝒩.c₁ + i.𝒩.c₂) + tableOverlap i.𝒩.ρ * (9 + 4 * gateConst R i) ^ 2

/-- The constant for the radius of the near list and for the lengths of the words. -/
def wordConst (i : Given) : ℕ := 2 + 6 * decayLength i

/-- The constant for the number of the near gates. -/
def nearConst (i : Given) : ℕ :=
  (6678 + i.𝒩.c₁ + i.𝒩.c₂) *
    (tableOverlap i.𝒩.ρ * (i.x₀ * (16 * (1 + wordConst i + i.K * (i.𝒩.s + 10 ^ 8) + patternSum i) ^ 2)))

/-- The constant for the number of all gates. -/
def countConst (i : Given) : ℕ := 150000 * (6678 + i.𝒩.c₁ + i.𝒩.c₂) * (2 + 3 * i.x₀)

/-- The logarithm `log (1/κ)` for the smallest weight `κ`, rounded up. -/
def weightLog (i : Given) : ℕ := ⌈Real.log (1 / i.κT)⌉₊

theorem bdd_colours : Bdd fun i => 6678 + i.𝒩.c₁ + i.𝒩.c₂ := ((Bdd.const _).add bdd_c₁).add bdd_c₂

theorem bdd_decayLength : Bdd decayLength := bdd_Q.mul (((Bdd.const 22).mul bdd_ρ).pow 9)

theorem bdd_patternSum : Bdd patternSum :=
  ((bdd_c₁.add bdd_c₂).add (Bdd.const 6)).mul ((Bdd.const 22).mul bdd_ρ)

theorem bdd_sideConst : Bdd sideConst := ((Bdd.const _).mul bdd_s).add (Bdd.const _)

theorem bdd_overlap : Bdd fun i => tableOverlap i.𝒩.ρ :=
  (Bdd.const 3).mul ((((Bdd.const 22).mul bdd_ρ).add (Bdd.const 1)).pow 2)

theorem power_b : PowerLE size fun i => i.b := of_le fun i => i.le.b_le

theorem power_one_add_b : PowerLE size fun i => 1 + i.b :=
  (PowerLE.const two_le_size 1).add two_le_size power_b

/-- The constant for the digit norms is at most a power of the size. -/
theorem power_famConst : PowerLE size fun i => famConst R 10000 i.𝒩.s i.b := by
  have hm := two_le_size
  have hf := flowConst_nonneg
  have g0 : ∀ i : Given, 0 ≤ RoundingFamilies.gateCost 10000 i.𝒩.s i.b := fun i =>
    RoundingFamilies.gateCost_nonneg i.b_nonneg
  have g1 : PowerLE size fun i => RoundingFamilies.gateCost 10000 i.𝒩.s i.b := by
    have h1 : PowerLE size fun i => (((10000 * i.𝒩.s) ^ 2 : ℕ) : ℝ) * i.b :=
      (((Bdd.const 10000).mul bdd_s).pow 2).real.mul power_b (fun _ => Nat.cast_nonneg _) fun i => i.b_nonneg
    refine ((h1.add hm (PowerLE.const hm 1)).const_mul hm (flowConst + 1) fun i => ?_).mono fun i => ?_
    · have := i.b_nonneg; positivity
    · rw [RoundingFamilies.gateCost]; push_cast; exact le_rfl
  have h3 : Bdd fun i => 3 * (10000 * i.𝒩.s) := (Bdd.const 3).mul ((Bdd.const _).mul bdd_s)
  have n1 : Bdd fun i => (2 * (roundingDiam 10000 * i.𝒩.s) + 1) ^ 2 + 1 :=
    ((((Bdd.const 2).mul ((Bdd.const _).mul bdd_s)).add (Bdd.const 1)).pow 2).add (Bdd.const 1)
  obtain ⟨N, hN⟩ : ∃ N : Given → ℕ, N = fun i => 385 * ((2 * (3 * (10000 * i.𝒩.s)) + 1) ^ 2 *
    (2 * (385 * (3 * (10000 * i.𝒩.s))) + 1) ^ 2) := ⟨_, rfl⟩
  have n2 : Bdd N := by
    rw [hN]
    exact (Bdd.const 385).mul (((((Bdd.const 2).mul h3).add (Bdd.const 1)).pow 2).mul
      ((((Bdd.const 2).mul ((Bdd.const 385).mul h3)).add (Bdd.const 1)).pow 2))
  have n0 : ∀ i : Given, 0 ≤ (N i : ℝ) * RoundingFamilies.gateCost 10000 i.𝒩.s i.b := fun i =>
    mul_nonneg (Nat.cast_nonneg _) (g0 i)
  have r1 : PowerLE size fun i => RoundingFamilies.roundingCost 10000 i.𝒩.s i.b := by
    refine (n1.real.mul ((g1.const_mul hm 2 g0).add hm
      ((n2.real.mul g1 (fun _ => Nat.cast_nonneg _) g0).const_mul hm 2 n0))
        (fun _ => Nat.cast_nonneg _) fun i => ?_).mono fun i => by rw [RoundingFamilies.roundingCost, hN]
    have := n0 i
    have := g0 i
    positivity
  have h4 := PowerLE.const hm (ThermalFamilies.lengthConst R 10000 + ThermalFamilies.cellConst R 10000 + 1)
  exact (h4.add hm r1).mono fun i => by rw [famConst]; linarith

theorem bdd_normConst : Bdd (normConst R) := by
  have h : PowerLE size fun i : Given => |famConst R 10000 i.𝒩.s i.b| := by
    refine (power_famConst R).mono fun i => (abs_of_nonneg ?_).le
    have h1 := ThermalFamilies.lengthConst_nonneg R 10000
    have h2 := ThermalFamilies.cellConst_nonneg R 10000
    have h3 : 0 ≤ RoundingFamilies.roundingCost 10000 i.𝒩.s i.b := by
      have := RoundingFamilies.gateCost_nonneg (M := 10000) (s := i.𝒩.s) i.b_nonneg
      unfold RoundingFamilies.roundingCost; positivity
    rw [famConst]; linarith
  exact (Bdd.ceil h fun _ => abs_nonneg _).mono fun i => by
    exact_mod_cast Nat.ceil_mono (le_abs_self (famConst R 10000 i.𝒩.s i.b))

theorem power_Cw : PowerLE size fun i => |i.Cw| := of_le fun i => by
  rw [abs_of_nonneg (by linarith [i.Cw_ge])]; exact i.le.Cw_le

theorem bdd_gateConst : Bdd (gateConst R) := by
  have hm := two_le_size
  have hb1 : ∀ i : Given, 0 ≤ 1 + i.b := fun i => by linarith [i.b_nonneg]
  have hs := bdd_sideConst.real
  have h1 : Bdd fun i => ⌈(normConst R i : ℝ) * (1 + i.b) * (10000 ^ 2 * sideConst i) ^ 3⌉₊ :=
    Bdd.ceil (((bdd_normConst R).real.mul power_one_add_b (fun _ => Nat.cast_nonneg _) hb1).mul
      ((hs.const_mul hm (10000 ^ 2) fun _ => Nat.cast_nonneg _).pow (fun i => by positivity) 3)
        (fun i => mul_nonneg (Nat.cast_nonneg _) (hb1 i)) fun i => by positivity)
      fun i => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb1 i)) (by positivity)
  have h2 : Bdd fun i => ⌈|i.Cw| * (sideConst i : ℝ) ^ 2⌉₊ :=
    Bdd.ceil (power_Cw.mul (hs.pow (fun _ => Nat.cast_nonneg _) 2) (fun _ => abs_nonneg _)
      fun i => by positivity) fun i => by positivity
  have h3 : Bdd fun i => famDiam 10000 * (i.𝒩.s + 1) := (Bdd.const _).mul (bdd_s.add (Bdd.const 1))
  have h4 : Bdd fun i => 22 * i.𝒩.ρ := (Bdd.const 22).mul bdd_ρ
  have h5 : Bdd fun i => i.Q * sideConst i + patternSum i := (bdd_Q.mul bdd_sideConst).add bdd_patternSum
  have h6 : Bdd fun i => 1201 * sideConst i + 2 * i.Rr :=
    ((Bdd.const 1201).mul bdd_sideConst).add ((Bdd.const 2).mul bdd_Rr)
  exact (((((h3.add h4).add h5).add h6).add h1).add h2).add (Bdd.const 1)

theorem bdd_normalConst : Bdd (normalConst R) :=
  ((bdd_gateConst R).add bdd_colours).add
    (bdd_overlap.mul (((Bdd.const 9).add ((Bdd.const 4).mul (bdd_gateConst R))).pow 2))

theorem bdd_wordConst : Bdd wordConst := (Bdd.const 2).add ((Bdd.const 6).mul bdd_decayLength)

theorem bdd_nearConst : Bdd nearConst := by
  have h : Bdd fun i => 1 + wordConst i + i.K * (i.𝒩.s + 10 ^ 8) + patternSum i :=
    (((Bdd.const 1).add bdd_wordConst).add (bdd_K.mul (bdd_s.add (Bdd.const _)))).add bdd_patternSum
  exact bdd_colours.mul (bdd_overlap.mul (bdd_x₀.mul ((Bdd.const 16).mul (h.pow 2))))

theorem bdd_countConst : Bdd countConst :=
  ((Bdd.const _).mul bdd_colours).mul ((Bdd.const 2).add ((Bdd.const 3).mul bdd_x₀))

theorem log_weight_nonneg (i : Given) : 0 ≤ Real.log (1 / i.κT) :=
  Real.log_nonneg (by rw [le_div_iff₀ i.κT_pos, one_mul]; exact i.κT_le)

theorem bdd_weightLog : Bdd weightLog := Bdd.ceil (of_le fun i => i.le.κT_ge) log_weight_nonneg

/-! ### The threshold for the length scale -/

/-- **The threshold.** All conditions hold if the length scale `t` is at least this number. The number `T₀`
depends only on the range and on `k`. -/
def limit (k T₀ : ℕ) (i : Given) : ℕ :=
  T₀ + 2 * normalConst R i ^ 2 + (145 * normalConst R i + 4) +
    3 * (decayLength i * (7 + 24 * (2 * normalConst R i + 1) ^ 2 + normalConst R i)) +
    2 ^ (3 * ballCard R + 3) * (normConst R i * (10000 ^ 2 * sideConst i) ^ 2) + ⌈|i.Cw|⌉₊ ^ 2 +
    gateConst R i + nearConst i + countConst i + weightLog i + 6 * ⌈1 / i.c⌉₊ + ⌈i.Λ₀⌉₊ * k ^ 2 + i.p₀

theorem bdd_limit (k T₀ : ℕ) : Bdd (limit R k T₀) := by
  have hN := bdd_normalConst R
  have h1 : Bdd fun i => T₀ + 2 * normalConst R i ^ 2 := (Bdd.const T₀).add ((Bdd.const 2).mul (hN.pow 2))
  have h2 : Bdd fun i => 145 * normalConst R i + 4 := ((Bdd.const 145).mul hN).add (Bdd.const 4)
  have h3 : Bdd fun i => 3 * (decayLength i * (7 + 24 * (2 * normalConst R i + 1) ^ 2 + normalConst R i)) :=
    (Bdd.const 3).mul (bdd_decayLength.mul (((Bdd.const 7).add ((Bdd.const 24).mul
      ((((Bdd.const 2).mul hN).add (Bdd.const 1)).pow 2))).add hN))
  have h4 : Bdd fun i => 2 ^ (3 * ballCard R + 3) * (normConst R i * (10000 ^ 2 * sideConst i) ^ 2) :=
    (Bdd.const _).mul ((bdd_normConst R).mul (((Bdd.const _).mul bdd_sideConst).pow 2))
  have h5 : Bdd fun i => ⌈|i.Cw|⌉₊ ^ 2 := (Bdd.ceil power_Cw fun _ => abs_nonneg _).pow 2
  have h6 : Bdd fun i => 6 * ⌈1 / i.c⌉₊ := (Bdd.const 6).mul (Bdd.ceil (of_le fun i => i.le.c_ge) fun i => by
    have := i.c_pos; positivity)
  have h7 : Bdd fun i => ⌈i.Λ₀⌉₊ * k ^ 2 :=
    (Bdd.ceil (of_le fun i => i.le.Λ₀_le) fun i => i.Λ₀_pos.le).mul (Bdd.const _)
  have h8 := ((((h1.add h2).add h3).add h4).add h5).add (bdd_gateConst R)
  exact (((((h8.add bdd_nearConst).add bdd_countConst).add bdd_weightLog).add h6).add h7).add bdd_p₀

end Constants

/-! ### Estimates with explicit thresholds -/

/-- Fourth powers of logarithms are small. -/
theorem exists_log_pow_le (K : ℕ) : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
    ((1 + Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ)) ^ 2) ^ 2 ≤ t := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 4 / x) atTop (𝓝 0) := by
    have := (Real.isLittleO_pow_log_id_atTop (n := 4)).tendsto_div_nhds_zero
    simpa using this
  have h2 := ((h1.comp tendsto_natCast_atTop_atTop).const_mul ((2 * (25 + K : ℝ)) ^ 4)).eventually
    (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
  obtain ⟨t₀, h3⟩ := eventually_atTop.mp h2
  refine ⟨max 3 t₀, by omega, fun t ht => ?_⟩
  have ht3 : 3 ≤ t := (le_max_left _ _).trans ht
  have hT3 : (3 : ℝ) ≤ t := by exact_mod_cast ht3
  have hT0 : (0 : ℝ) < t := by linarith
  have h4 := (h3 t ((le_max_right _ _).trans ht)).le
  simp only [Function.comp] at h4
  have hl1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le hT0]
    linarith [Real.exp_one_lt_d9]
  have hlog : Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ) ≤ 24 + K * Real.log t := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h5 : Real.log (100000000 : ℝ) ≤ 24 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h6 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (100000000 : ℝ) ≤ 2.7 ^ 24 := by norm_num
        _ ≤ Real.exp 1 ^ 24 := by gcongr
        _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have h0 : 0 ≤ 1 + Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ) := by
    have h6 : (1 : ℝ) ≤ ((10 ^ 8 * t ^ K : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by norm_num) (Nat.pow_pos (by omega))
    linarith [Real.log_nonneg h6]
  have h7 : 1 + Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ) ≤ 2 * (25 + K) * Real.log t := by
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  calc ((1 + Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ)) ^ 2) ^ 2 =
        (1 + Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ)) ^ 4 := by ring
    _ ≤ (2 * (25 + K) * Real.log t) ^ 4 := by gcongr
    _ = (2 * (25 + K : ℝ)) ^ 4 * (Real.log t ^ 4 / t) * t := by field_simp
    _ ≤ 1 * t := by gcongr
    _ = t := one_mul _

/-- The condition of the long gates, for a constant with `Cw² ≤ t`. -/
theorem mul_log_sq_le {t : ℕ} {C y : ℝ} (hC : |C| ^ 2 ≤ t) (hy : (y ^ 2) ^ 2 ≤ t) : C * y ^ 2 ≤ t := by
  have h1 : (|C| * y ^ 2) ^ 2 ≤ (t : ℝ) ^ 2 := by
    rw [mul_pow, sq (t : ℝ)]
    exact mul_le_mul hC hy (by positivity) (Nat.cast_nonneg t)
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg y)).trans
    (le_of_sq_le_sq h1 (Nat.cast_nonneg t))

/-- The low digits have a small influence for the weights with the offset `t`. -/
theorem low_digits_small {R t K p : ℕ} {C : ℝ} (hC : 0 ≤ C) (hp : (p : ℝ) ≤ 2 * (t : ℝ) ^ K)
    (h1 : (t : ℝ) ^ (K + 3) ≤ 2 ^ t) (h2 : 2 ^ (3 * ballCard R + 3) * C ≤ t) :
    InputShape.lowBound R p t * (C * (t : ℝ) ^ 2) ≤ 1 := by
  have h4 : (0 : ℝ) < 2 ^ t := by positivity
  rw [InputShape.lowBound, div_mul_eq_mul_div, div_le_one h4]
  refine le_trans ?_ h1
  calc (2 : ℝ) ^ (3 * ballCard R + 2) * p * (C * (t : ℝ) ^ 2) ≤
        2 ^ (3 * ballCard R + 2) * (2 * (t : ℝ) ^ K) * (C * (t : ℝ) ^ 2) := by gcongr
    _ = 2 ^ (3 * ballCard R + 3) * C * (t : ℝ) ^ (K + 2) := by ring
    _ ≤ t * (t : ℝ) ^ (K + 2) := by gcongr
    _ = _ := by ring

/-- The comparison of the weights of the low digits. -/
theorem half_pow_le (t : ℕ) : ((1 / 2 : ℝ)) ^ (t + 2 * t ^ 12 - t) ≤ Real.exp (-(t : ℝ) ^ 12) := by
  rw [Nat.add_sub_cancel_left, one_div, inv_pow, Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) (exp_le_two_pow ?_)
  push_cast
  exact le_rfl

/-- **The numbers of the normal form**, with explicit thresholds. This is `exists_normal_numbers`. -/
theorem normal_numbers {C N₀ t : ℕ} (hC : 1 ≤ C) {ξ : ℝ} (hξ : 1 ≤ ξ) (t₁ : 3600 ≤ t) (t₂ : 2 * C ^ 2 ≤ t)
    (t₃ : 145 * C + 4 ≤ t) (t₄ : 72 * N₀ ≤ t) (t₅ : 3 * ξ * (4 + 6 * N₀ * (2 * (C : ℝ) + 1) ^ 2 + C + 3) ≤ t)
    {d r ns Nc ρ₀ : ℕ} {A A₀ θ Λ : ℝ} (hd : d ≤ C * t) (hr : r ≤ C * t ^ 2) (hns : ns ≤ C * t)
    (hNc : Nc ≤ C * t ^ 6) (hρ₀ : ρ₀ ≤ C * t) (hA : 2 ≤ A) (hA' : A ≤ Real.exp (C * (t : ℝ) ^ 3))
    (hA₀ : A₀ ≤ Real.exp ((t : ℝ) ^ 45)) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.exp (-(t : ℝ) ^ 12)) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ Real.exp (C * t)) :
    1 ≤ t ^ 3 ∧ 4 * d + 2 * r ≤ t ^ 3 ∧
      A ^ (108 * (ns * (Nc + 1)) + 36) * (θ * A) ≤ Real.exp (-((t ^ 3 : ℕ) / (3 * ξ))) / 20 ∧
      ρ₀ + 2 * (ns * (Nc + 1) * patchDiam (t ^ 3) d) ≤ t ^ 13 ∧
      patchDiam (t ^ 3) d + 2 * (ns * (Nc + 1) * patchDiam (t ^ 3) d) ≤ t ^ 13 ∧
      A₀ * A ^ conjExp (ns * (Nc + 1)) (t ^ 3) d ρ₀ ≤ Real.exp ((t : ℝ) ^ 46) ∧
      A ^ (45 * (ns * (Nc + 1)) + 15 + conjExp (ns * (Nc + 1)) (t ^ 3) d (patchDiam (t ^ 3) d)) /
        corrBound N₀ d (t ^ 3) ξ ≤ Real.exp ((t : ℝ) ^ 46) ∧
      1 ≤ Real.exp ((t : ℝ) ^ 46) ∧ corrBound N₀ d (t ^ 3) ξ * Λ ≤ Real.exp (-(t : ℝ) ^ 2) ∧
      1 ≤ t ^ 40 ∧ t ^ 13 ≤ 4 * t ^ 40 ∧
      ∀ Nw : ℕ, 2 * (N₀ * (2 * t ^ 13 + 1) ^ 2) * (4 * t ^ 13 * Nw / t ^ 40) ≤ Nw := by
  have hξ0 : 0 < ξ := by linarith
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have ht1 : 1 ≤ t := by omega
  have hT1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hξ' : 1 / (3 * ξ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hC4 : 145 * (C : ℝ) + 4 ≤ t := by exact_mod_cast t₃
  have hx1 : 145 * (C : ℝ) + 1 / (3 * ξ) + 3 ≤ t := by linarith
  have hx3 : 61 * (C : ℝ) + 1 / (3 * ξ) + 1 ≤ t := by linarith
  have hℓ : ((t ^ 3 : ℕ) : ℝ) = (t : ℝ) ^ 3 := by push_cast; rfl
  obtain ⟨c1, c2, c3, c4⟩ := classes_le ht1 t₂ (by omega) hd hns hNc hρ₀
  have hk : ((ns * (Nc + 1) : ℕ) : ℝ) ≤ (t : ℝ) ^ 8 := by exact_mod_cast c1
  have hkpd : ns * (Nc + 1) * patchDiam (t ^ 3) d ≤ t ^ 12 := by
    calc _ ≤ t ^ 8 * t ^ 4 := Nat.mul_le_mul c1 c2
      _ = t ^ 12 := by ring
  have h12 : t ^ 2 ≤ t ^ 12 := Nat.pow_le_pow_right ht1 (by norm_num)
  have hρ₀' : ρ₀ ≤ t ^ 12 := by
    refine hρ₀.trans (le_trans ?_ h12)
    rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have n1 := conjExp_le (d := d) (ℓ := t ^ 3) t₁ c1 rfl hkpd hρ₀'
  have n2 := conjExp_le (d := d) (ℓ := t ^ 3) t₁ c1 rfl hkpd
    (c2.trans (Nat.pow_le_pow_right ht1 (by norm_num)))
  obtain ⟨l1, l2⟩ := letters_le hC1 hξ0 hT1 hx3 hA hA' hA₀ (N₀ := N₀) (d := d) hk
    (by exact_mod_cast n1) (by exact_mod_cast n2) hℓ
  refine ⟨Nat.one_le_pow _ _ ht1, ?_, low_digits_le hC1 hξ0 hT1 hx1 hA hA' hθ0 hθ hk hℓ, c3, c4, l1, l2,
    Real.one_le_exp (by positivity), corrBound_mul_le hC1 hξ0 hT1 t₅ (by exact_mod_cast hd) hℓ hΛ0 hΛ,
    Nat.one_le_pow _ _ ht1, ?_, fun Nw => crossing_le ht1 t₄⟩
  · have h1 : C * t ≤ C * t ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) t)
    calc 4 * d + 2 * r ≤ 6 * C * t ^ 2 := by
          have : 6 * C * t ^ 2 = 4 * (C * t ^ 2) + 2 * (C * t ^ 2) := by ring
          omega
      _ ≤ t * t ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = t ^ 3 := by ring
  · exact (Nat.pow_le_pow_right ht1 (by norm_num)).trans (Nat.le_mul_of_pos_left _ (by norm_num))

/-! ### The errors, with the logarithm of the smallest weight -/

/-- The numbers that all error estimates share. Here `T = t^K` is at least `log Q`, and `D₀` is at least the
logarithm of `1024 / κ`. -/
theorem error_basics {t K L p : ℕ} {η κ D₀ : ℝ} (ht : 1 ≤ t) (hK : 2 ≤ K) (hL : 1 ≤ L) (hη : 0 < η)
    (hη' : η ≤ 1 / 4) (hκ : 0 < κ) (hD₀ : Real.log (1 / κ) + 7 ≤ D₀)
    (hQ : Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K) :
    (t : ℝ) ^ 2 ≤ (t : ℝ) ^ K ∧ (t : ℝ) ≤ (t : ℝ) ^ K ∧ Real.exp (-((t : ℝ) ^ K + D₀)) ≤ η * κ / 1024 ∧
      (L : ℝ) ^ 4 ≤ Real.exp (4 * (t : ℝ) ^ K) := by
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨-, hL', -, hη1⟩ := log_inputNumber_bounds (p := p) hL hη hη'
  have hx2 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ K := pow_le_pow_right₀ hx1 hK
  refine ⟨hx2, (le_self_pow₀ hx1 (by norm_num)).trans hx2, ?_, ?_⟩
  · have h1 : Real.exp (-(t : ℝ) ^ K) ≤ η := exp_neg_le_of_log hη (hη1.trans hQ)
    have h2 : Real.exp (-D₀) ≤ κ / 1024 := by
      have h3 : Real.exp (-Real.log (1 / κ)) = κ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hκ]
      have h4 : (1024 : ℝ) ≤ Real.exp 7 := by
        have h6 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (1024 : ℝ) ≤ 2.7 ^ 7 := by norm_num
          _ ≤ Real.exp 1 ^ 7 := by gcongr
          _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
      calc Real.exp (-D₀) ≤ Real.exp (-Real.log (1 / κ) + -7) := Real.exp_le_exp.mpr (by linarith)
        _ = κ * (Real.exp 7)⁻¹ := by rw [Real.exp_add, h3, Real.exp_neg]
        _ ≤ κ * (1024 : ℝ)⁻¹ := by gcongr
        _ = _ := by ring
    calc Real.exp (-((t : ℝ) ^ K + D₀)) = Real.exp (-(t : ℝ) ^ K) * Real.exp (-D₀) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ η * (κ / 1024) := by gcongr
      _ = _ := by ring
  · have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have h1 : (L : ℝ) ≤ Real.exp ((t : ℝ) ^ K) := (Real.log_le_iff_le_exp hL0).mp (hL'.trans hQ)
    calc (L : ℝ) ^ 4 ≤ Real.exp ((t : ℝ) ^ K) ^ 4 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num

/-- **The errors of the words**, with an explicit threshold. The word sums have the errors `e^(-E)` with
`E ≥ 10 t^K`. -/
theorem word_errors {k e₀ K t L p C₁ : ℕ} (hK : 2 ≤ K) {κ D₀ η E : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hD₀ : Real.log (1 / κ) + 7 ≤ D₀) (ht : 1 ≤ t) (hB : k + 2 + e₀ + 16 + D₀ ≤ t) (hE : 10 * (t : ℝ) ^ K ≤ E)
    (hC₁ : 2 ≤ C₁) (hL : 1 ≤ L) (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (hQ : Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K) {n : ℝ} (hn : n ≤ (t : ℝ) ^ e₀) :
    Real.exp t ^ (k + 1) * (16 * (n * Real.exp (-E) + (1 / Real.exp t) ^ (C₁ * t ^ (K - 1) + 1))) ≤
      η * κ / 512 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have he0 : (0 : ℝ) ≤ e₀ := Nat.cast_nonneg e₀
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hD₀0 : 0 ≤ D₀ := by
    have := Real.log_nonneg (by rw [le_div_iff₀ hκ]; linarith : 1 ≤ 1 / κ)
    linarith
  obtain ⟨hx2, hxT, htarget, -⟩ := error_basics ht hK hL hη hη' hκ hD₀ hQ
  have hTK : (t : ℝ) * (t : ℝ) ^ (K - 1) = (t : ℝ) ^ K := by rw [← pow_succ']; congr 1; omega
  have e3 : (1 / Real.exp (t : ℝ)) ^ (C₁ * t ^ (K - 1) + 1) = Real.exp (-(C₁ * (t : ℝ) ^ K + t)) := by
    rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [← hTK]; ring
  rw [e3]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (t : ℝ) ^ K := ⟨_, rfl⟩
  rw [← hT] at hx2 hxT htarget hE ⊢
  have hBx : (k + 2 + e₀ + 16 + D₀) * t ≤ T := by
    calc (k + 2 + e₀ + 16 + D₀) * (t : ℝ) ≤ t * t := mul_le_mul_of_nonneg_right hB (by linarith)
      _ = (t : ℝ) ^ 2 := by ring
      _ ≤ T := hx2
  have h16 : (16 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have e1 : Real.exp (t : ℝ) ^ (k + 1) = Real.exp ((k + 1) * t) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have h1 : n ≤ Real.exp ((1 + e₀) * t) := by
    have h2 := mul_pow_le_exp (e := e₀) zero_le_one hx1
    rw [one_mul] at h2
    refine hn.trans (h2.trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_left (one_add_log_le hx1) (by positivity)
  have hBt : (k + 2 + e₀) * (t : ℝ) + 16 + D₀ ≤ T := by
    refine le_trans ?_ hBx
    have h2 : (16 + D₀) * 1 ≤ (16 + D₀) * (t : ℝ) := mul_le_mul_of_nonneg_left hx1 (by linarith)
    linarith
  have p1 : Real.exp (t : ℝ) ^ (k + 1) * (16 * (n * Real.exp (-E))) ≤ η * κ / 1024 := by
    refine le_trans ?_ htarget
    rw [e1]
    have h5 : n * Real.exp (-E) ≤ Real.exp ((1 + e₀) * t) * Real.exp (-E) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h6 : 16 * (n * Real.exp (-E)) ≤ Real.exp 16 * (Real.exp ((1 + e₀) * t) * Real.exp (-E)) :=
      (mul_le_mul_of_nonneg_left h5 (by norm_num)).trans (mul_le_mul_of_nonneg_right h16 (by positivity))
    calc _ ≤ Real.exp ((k + 1) * t) * (Real.exp 16 * (Real.exp ((1 + e₀) * t) * Real.exp (-E))) :=
          mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
      _ = Real.exp ((k + 1) * t + (16 + ((1 + e₀) * t + -E))) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have p2 : Real.exp (t : ℝ) ^ (k + 1) * (16 * Real.exp (-(C₁ * T + t))) ≤ η * κ / 1024 := by
    refine le_trans ?_ htarget
    rw [e1]
    have h3 : 2 * T ≤ C₁ * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hC₁) (by linarith)
    have h4 : 0 ≤ e₀ * (t : ℝ) := by positivity
    calc _ ≤ Real.exp ((k + 1) * t) * (Real.exp 16 * Real.exp (-(C₁ * T + t))) := by gcongr
      _ = Real.exp ((k + 1) * t + (16 + -(C₁ * T + t))) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc _ = Real.exp (t : ℝ) ^ (k + 1) * (16 * (n * Real.exp (-E))) +
        Real.exp (t : ℝ) ^ (k + 1) * (16 * Real.exp (-(C₁ * T + t))) := by ring
    _ ≤ η * κ / 1024 + η * κ / 1024 := add_le_add p1 p2
    _ = _ := by ring

/-- **The errors of the other gates**, with an explicit threshold. A factor `e^(-y)` with `y ≥ 6 t^K` is
enough for `C L⁴` gates. -/
theorem gate_error {C : ℝ} (hC : 0 ≤ C) {K t L p : ℕ} (hK : 2 ≤ K) {κ D₀ η : ℝ} (hκ : 0 < κ)
    (hD₀ : Real.log (1 / κ) + 7 ≤ D₀) (ht : 1 ≤ t) (hB : C + D₀ ≤ t) (hL : 1 ≤ L) (hη : 0 < η)
    (hη' : η ≤ 1 / 4) (hQ : Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K) {N y : ℝ} (hN : N ≤ C * (L : ℝ) ^ 4)
    (hy : 6 * (t : ℝ) ^ K ≤ y) : N * Real.exp (-y) ≤ η * κ / 1024 := by
  obtain ⟨-, hxT, htarget, hL4⟩ := error_basics ht hK hL hη hη' hκ hD₀ hQ
  refine le_trans ?_ htarget
  have h4 : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  calc N * Real.exp (-y) ≤ C * (L : ℝ) ^ 4 * Real.exp (-(6 * (t : ℝ) ^ K)) := by gcongr
    _ ≤ Real.exp C * Real.exp (4 * (t : ℝ) ^ K) * Real.exp (-(6 * (t : ℝ) ^ K)) := by gcongr
    _ = Real.exp (C + 4 * (t : ℝ) ^ K + -(6 * (t : ℝ) ^ K)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The omitted stages have lengths `ℓ ≥ t^(K+1)`, so `c ℓ log ℓ ≥ 6 t^K` as soon as `t ≥ 6 / c`. -/
theorem omitted_exponent {c : ℝ} (hc : 0 < c) {K t ℓ : ℕ} (ht : 3 ≤ t) (hct : 6 / c ≤ t)
    (hℓ : t ^ (K + 1) ≤ ℓ) :
    6 * (t : ℝ) ^ K ≤ c * (ℓ * Real.log ℓ) := by
  have hx3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 : t ≤ ℓ := (Nat.le_self_pow (Nat.succ_ne_zero K) t).trans hℓ
  have h2 : (3 : ℝ) ≤ ℓ := hx3.trans (by exact_mod_cast h1)
  have h3 : 1 ≤ Real.log ℓ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h4 : 6 ≤ c * t := by rw [div_le_iff₀ hc] at hct; linarith
  have h5 : (t : ℝ) ^ (K + 1) ≤ ℓ := by exact_mod_cast hℓ
  calc 6 * (t : ℝ) ^ K ≤ c * t * (t : ℝ) ^ K := by gcongr
    _ = c * ((t : ℝ) ^ (K + 1) * 1) := by ring
    _ ≤ c * (ℓ * Real.log ℓ) := by gcongr

end AssemblyNumbersSized
end LocalExpectations
