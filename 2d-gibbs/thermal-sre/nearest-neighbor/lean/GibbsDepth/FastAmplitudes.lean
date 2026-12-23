import GibbsDepth.CircuitResolution
import GibbsDepth.SmallInputs
import GibbsDepth.FastNumbers
import GibbsDepth.PolylogTheorem

/-!
# The change of scale with circuits as an input of the updates

`CircuitScalesStatement` (`CircuitResolution.lean`) takes the geometric resolution of Proposition 1 at a
start length `x` to a resolution with circuits at an end length `l`. This file chooses the lengths for large
budgets `E` and brings the result into the form that the updates need.

* `CircuitResolutionF.slowWeak`: exact data `y (1 + r)⁻¹` of the weak gates give the series of blocks of
  `slowWeak`.
* `CircuitResolutionF.absorb`: a factor `F ≤ ℓ` in the depth is absorbed by one more power of `ℓ`.
* `exists_circuit_scales`: for large `E` and `L ≥ E ^ (1/2)`, with the start length `(log E) ^ (1/8)` and an
  end length between `E ^ γ` and `E ^ (2 γ)`. The exact synthesis at the start length has a depth
  `e^{O(x²)}`, which is below `ℓ`. Every single frame gate keeps a circuit on its own support. This is used
  on large tori and on small tori above the temperature threshold.
* `circuitAmplitudes_of_scales`: input (a) of `FastUpdates.lean`.
-/

noncomputable section
open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open LengthSteps WordPhase

namespace FastAmplitudes

section Data
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- Exact data of a weak gate give a series of two blocks, at a scale that is twice as large. -/
theorem seriesBlock_of_exactData (hq : 2 ≤ q) {F T : ℕ} {a ζ : ℝ} {g : Gate V q} (h : ExactData F T a g)
    (ha : a ≤ ζ / 2) (hζ : ζ ≤ 1) :
    SeriesBlock (F * T + 3) (T + 2) ζ 0 (restrict g.supp (g.op - 1)) := by
  obtain ⟨y, r, hy, hr, -, h⟩ := h
  rw [h]
  exact SeriesBlock.mul_inv hq (hy.mono_scale hq ha) (hr.mono_scale hq ha) hζ

end Data

section Mono
variable {L q : ℕ} [NeZero L]

/-- The size of a gate of length `ρ` at a smaller rate. -/
theorem exp_rate_mono {c c' : ℝ} (hc : c' ≤ c) (ρ : ℕ) :
    Real.exp (-(c * (ρ * Real.log ρ))) ≤ Real.exp (-(c' * (ρ * Real.log ρ))) := by
  have h1 : 0 ≤ (ρ : ℝ) * Real.log ρ := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc h1))

theorem _root_.GibbsDepth.CircuitBranch.mono {k r r' D D' : ℕ} {η η' : ℝ} {W W' : Gate (Site L) q → Prop}
    {ws us : List (List (Gate (Site L) q))} (h : CircuitBranch k r η D W ws us) (hr : r ≤ r') (hη : η ≤ η')
    (hD : D ≤ D') (hW : ∀ g ∈ ws.flatten, W g → W' g) : CircuitBranch k r' η' D' W' ws us :=
  ⟨h.weak.mono le_rfl hr, fun g hg => (h.size g hg).trans hη, fun g hg => hW g hg (h.data g hg),
    h.frame.mono le_rfl hr, h.unitary, depthOn_univ.mp ((depthOn_univ.mpr h.depth).mono_depth hD)⟩

theorem _root_.GibbsDepth.IdealBranch.mono_rate {k K ℓ ρ : ℕ} {c c' : ℝ} {w : Word (Site L) q}
    {hs ws us vs ds : List (List (Gate (Site L) q))} (h : IdealBranch k K ℓ ρ c w hs ws us vs ds)
    (hc : c' ≤ c) : IdealBranch k K ℓ ρ c' w hs ws us vs ds :=
  ⟨h.weak_diam, h.repair_diam, fun g hg => (h.repair_size g hg).trans (exp_rate_mono hc ρ), h.ideal,
    h.ideal_unitary, h.defect, fun g hg => (h.defect_size g hg).trans (exp_rate_mono hc ρ), h.range⟩

/-- A resolution with circuits for larger powers and depths, a smaller rate and a weaker property. -/
theorem _root_.GibbsDepth.CircuitResolutionF.mono {k K ℓ p p' F F' : ℕ} {c c' : ℝ}
    {W W' : Gate (Site L) q → Prop} {A : Op (Site L) q} (h : CircuitResolutionF k K ℓ p F c W A)
    (hℓ : 1 ≤ ℓ) (hp : p ≤ p') (hD : F * ℓ ^ p ≤ F' * ℓ ^ p') (hc : c' ≤ c) (hW : ∀ g, W g → W' g) :
    CircuitResolutionF k K ℓ p' F' c' W' A := by
  obtain ⟨Z, _, a, hs, ws, us, w, ha, hb, hg, hi, hA⟩ := h
  have h1 : ℓ ^ p ≤ ℓ ^ p' := Nat.pow_le_pow_right hℓ hp
  refine ⟨Z, inferInstance, a, hs, ws, us, w, ha, fun z =>
    (hb z).mono h1 (exp_rate_mono hc ℓ) hD fun g _ => hW g, fun z g hgz => (hg z g hgz).mono_depth hD,
    fun z => ?_, hA⟩
  obtain ⟨ρ, vs, ds, h2, h3, h4⟩ := hi z
  exact ⟨ρ, vs, ds, h2, h3.trans h1, h4.mono_rate hc⟩

/-- **Exact data as series of blocks**, at half of the rate and with one more power of `ℓ` in the cost. -/
theorem _root_.GibbsDepth.CircuitResolutionF.slowWeak [NeZero q] (hq : 2 ≤ q) {k K ℓ p F : ℕ} {c E : ℝ}
    {A : Op (Site L) q} (hℓ : 4 ≤ ℓ) (hF : 1 ≤ F) (hc : 0 ≤ c)
    (hsmall : Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) ≤ 1 / 2)
    (h : CircuitResolutionF k K ℓ p F c (ExactData F (ℓ ^ p) (Real.exp (-(c * (ℓ * Real.log ℓ))))) A) :
    CircuitResolutionF k K ℓ (p + 1) F (c / 2) (GibbsDepth.slowWeak (p + 1) F (c / 2) L E ℓ) A := by
  have h1 : 1 ≤ ℓ ^ p := Nat.one_le_pow _ _ (by omega)
  have h2 : ℓ ^ (p + 1) = ℓ ^ p * ℓ := pow_succ ℓ p
  have h3 : ℓ ^ p * 4 ≤ ℓ ^ p * ℓ := Nat.mul_le_mul_left _ hℓ
  have h4 : 1 ≤ F * ℓ ^ p := Nat.mul_pos hF h1
  have h5 : F * ℓ ^ p * 4 ≤ F * ℓ ^ (p + 1) := by
    rw [h2, ← mul_assoc]; exact Nat.mul_le_mul_left _ hℓ
  refine h.mono (by omega) (Nat.le_succ p) (by omega) (by linarith) fun g hg => ?_
  have e : Real.exp (-(c * (ℓ * Real.log ℓ))) =
      Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) * Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) := by
    rw [← Real.exp_add]; ring_nf
  refine (seriesBlock_of_exactData hq hg (ζ := Real.exp (-(c / 2 * (ℓ * Real.log ℓ)))) ?_
    (hsmall.trans (by norm_num))).mono (by omega) (by omega) (Real.exp_pos _).le
  calc _ ≤ Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) * (1 / 2) := by
        rw [e]; exact mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
    _ = _ := by ring

/-- **The factor `F ≤ ℓ` is absorbed** by one more power of `ℓ`. -/
theorem _root_.GibbsDepth.CircuitResolutionF.absorb [NeZero q] {k K ℓ p F : ℕ} {c E : ℝ}
    {A : Op (Site L) q} (hℓ : 1 ≤ ℓ) (hF : F ≤ ℓ)
    (h : CircuitResolutionF k K ℓ p F c (GibbsDepth.slowWeak p F c L E ℓ) A) :
    CircuitResolutionF k K ℓ (p + 1) 1 c (sparseWeak (p + 1) c L E ℓ) A := by
  have h1 : F * ℓ ^ p ≤ ℓ ^ (p + 1) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hF
  exact h.mono hℓ (Nat.le_succ p) (by rwa [one_mul]) le_rfl fun g hg =>
    hg.mono h1 (Nat.pow_le_pow_right hℓ (Nat.le_succ p)) le_rfl

end Mono

/-! ### The start length and the end length -/

section Lengths

/-- `log u ≤ 2 √u`, in the form `a log u ≤ u` for `u ≥ 4 a²`. -/
theorem mul_log_le {a u : ℝ} (hu : 1 ≤ u) (h : 4 * a ^ 2 ≤ u) : a * Real.log u ≤ u := by
  have h1 : Real.log u = 2 * Real.log (√u) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h2 : Real.log (√u) ≤ √u :=
    (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))).trans (by linarith)
  have h3 : √u * √u = u := Real.mul_self_sqrt (by linarith)
  have h4 : 0 ≤ Real.log (√u) := Real.log_nonneg (Real.one_le_sqrt.mpr hu)
  have h5 : 2 * |a| ≤ √u := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs]
    linarith
  calc a * Real.log u ≤ |a| * Real.log u := mul_le_mul_of_nonneg_right (le_abs_self a) (Real.log_nonneg hu)
    _ = 2 * |a| * Real.log (√u) := by rw [h1]; ring
    _ ≤ √u * √u := mul_le_mul h5 h2 h4 (Real.sqrt_nonneg u)
    _ = u := h3

/-- A lower power of `u`, with a constant, is below `γ u ^ 8`. -/
theorem mul_pow_le {b γ u : ℝ} {n : ℕ} (hγ : 0 < γ) (hu : 1 ≤ u) (h : b / γ ≤ u) (hn : n < 8) :
    b * u ^ n ≤ γ * u ^ 8 := by
  have hu0 : 0 ≤ u := by linarith
  rw [div_le_iff₀ hγ] at h
  calc b * u ^ n ≤ u * γ * u ^ n := mul_le_mul_of_nonneg_right h (pow_nonneg hu0 n)
    _ = γ * u ^ (n + 1) := by ring
    _ ≤ γ * u ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu hn) hγ.le

/-- The depth of the exact synthesis at the length `K' x`, `x ≤ 2 u`, is at most `e^{a u²}`. -/
theorem startFactor_le (q K' : ℕ) [NeZero q] {x : ℕ} {u : ℝ} (hu : 1 ≤ u) (hx : (x : ℝ) ≤ 2 * u) :
    (startFactor q (K' * x) : ℝ) ≤
      Real.exp (Real.log (144 * (q : ℝ) ^ 2) * ((4 * K' + 1) ^ 2 + 1) * u ^ 2) := by
  have hq1 : (1 : ℝ) ≤ 144 * (q : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    have h2 := one_le_pow₀ h1 (n := 2)
    linarith
  have h2 : (((2 * (K' * x) + 1) ^ 2 + 1 : ℕ) : ℝ) ≤ ((4 * K' + 1) ^ 2 + 1) * u ^ 2 := by
    push_cast
    have h3 : 2 * ((K' : ℝ) * x) + 1 ≤ (4 * K' + 1) * u := by
      have h4 : (K' : ℝ) * x ≤ K' * (2 * u) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      linarith
    calc (2 * ((K' : ℝ) * x) + 1) ^ 2 + 1 ≤ ((4 * K' + 1) * u) ^ 2 + u ^ 2 :=
          add_le_add (pow_le_pow_left₀ (by positivity) h3 2) (one_le_pow₀ hu)
      _ = _ := by ring
  rw [startFactor, synthDepth]
  push_cast
  rw [← Real.exp_log (show (0 : ℝ) < 144 * q ^ 2 by linarith), ← Real.exp_nat_mul, Real.log_exp]
  refine Real.exp_le_exp.mpr ?_
  calc _ ≤ ((4 * (K' : ℝ) + 1) ^ 2 + 1) * u ^ 2 * Real.log (144 * q ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.log_nonneg hq1)
    _ = _ := by ring

/-- The end length `l = ⌈E ^ γ⌉`. -/
theorem endLength {E γ : ℝ} (hE : 1 ≤ E) (h4 : 4 ≤ E ^ γ) {l : ℕ} (hl : l = ⌈E ^ γ⌉₊) :
    E ^ γ ≤ l ∧ (l : ℝ) ≤ E ^ (2 * γ) ∧ 4 ≤ l ∧ 1 ≤ Real.log l := by
  have h1 : E ^ γ ≤ l := hl ▸ Nat.le_ceil _
  have h2 := (Nat.ceil_lt_add_one (show 0 ≤ E ^ γ by linarith)).le
  rw [← hl] at h2
  have h3 : (4 : ℝ) ≤ l := h4.trans h1
  refine ⟨h1, h2.trans ?_, by exact_mod_cast h3, ?_⟩
  · have e : E ^ (2 * γ) = E ^ γ * E ^ γ := by rw [← Real.rpow_add (by linarith)]; ring_nf
    rw [e]
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ E ^ γ by linarith)
    linarith
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]

/-- **The lengths of the change of scale.** Let `log E = u ^ 8`. The start length is `x = ⌈u⌉` and the end
length is `l = ⌈E ^ γ⌉`. All conditions of `CircuitScalesStatement` hold if `u` is larger than a constant.
The start length is then at most `E ^ (γ / 16)`, and the depth `e^{O(x²)}` of the exact synthesis at the
start length is at most `l`. -/
theorem exists_lengths (q K' p₂ : ℕ) [NeZero q] (X₀ C₂ : ℝ) {γ c : ℝ} (hγ : 0 < γ)
    (hγp : γ * (4 * (p₂ + 1)) ≤ 1) (hc : 0 < c) : ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ E u : ℝ, U₀ ≤ u → 0 < E →
      Real.log E = u ^ 8 → ∃ x l : ℕ, u ≤ x ∧ X₀ ≤ x ∧ (x : ℝ) ≤ E ^ (γ / 16) ∧
        X₀ * x ≤ E ^ (1 / 2 : ℝ) ∧ x ^ p₂ ≤ l ∧
        C₂ * Real.log (Real.log l) ≤ x ∧ (l : ℝ) ^ p₂ ≤ E ^ (1 / 2 : ℝ) ∧ E ^ γ ≤ l ∧
        (l : ℝ) ≤ E ^ (2 * γ) ∧ startFactor q (K' * x) ≤ l ∧ 4 ≤ l ∧
        Real.exp (-(c * (l * Real.log l))) ≤ 1 / 2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.log (144 * (q : ℝ) ^ 2) * ((4 * K' + 1) ^ 2 + 1) := ⟨_, rfl⟩
  refine ⟨2 + |X₀| + |a| / γ + 2 * p₂ / γ + 4 * (8 * C₂) ^ 2 + 32 / γ + 1 / (c * γ), ?_, ?_⟩
  · have : 0 ≤ |X₀| + |a| / γ + 2 * p₂ / γ + 4 * (8 * C₂) ^ 2 + 32 / γ + 1 / (c * γ) := by positivity
    linarith
  intro E u hu hE hlog
  have e1 : 0 ≤ |X₀| := abs_nonneg _
  have e2 : 0 ≤ |a| / γ := by positivity
  have e3 : 0 ≤ 2 * (p₂ : ℝ) / γ := by positivity
  have e4 : 0 ≤ 4 * (8 * C₂) ^ 2 := by positivity
  have e5 : 0 ≤ 32 / γ := by positivity
  have e7 : 3 / γ ≤ 32 / γ := div_le_div_of_nonneg_right (by norm_num) hγ.le
  have e6 : 0 ≤ 1 / (c * γ) := by positivity
  have u1 : 2 ≤ u := by linarith
  have u2 : |X₀| ≤ u := by linarith
  have u3 : |a| / γ ≤ u := by linarith
  have u4 : 2 * p₂ / γ ≤ u := by linarith
  have u5 : 4 * (8 * C₂) ^ 2 ≤ u := by linarith
  have u6 : 3 / γ ≤ u := by linarith
  have u8 : 32 / γ ≤ u := by linarith
  have u7 : 1 / (c * γ) ≤ u := by linarith
  clear hu e1 e2 e3 e4 e5 e6 e7
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hE' : ∀ t : ℝ, E ^ t = Real.exp (t * u ^ 8) := fun t => by
    rw [Real.rpow_def_of_pos hE, hlog, mul_comm]
  have hE1 : 1 ≤ E := by
    rw [← Real.exp_log hE, hlog]
    exact Real.one_le_exp (pow_nonneg hu0 8)
  have hg := Real.add_one_le_exp (γ * u ^ 8)
  have hEγ : 4 ≤ E ^ γ := by
    have h2 := mul_pow_le (n := 0) hγ hu1 u6 (by norm_num)
    rw [hE']
    linarith
  -- the start length
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = ⌈u⌉₊ := ⟨_, rfl⟩
  have hx1 : u ≤ x := hx ▸ Nat.le_ceil u
  have hx2 : (x : ℝ) ≤ 2 * u := by
    have := (Nat.ceil_lt_add_one hu0).le
    rw [hx]; linarith
  -- the end length
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = ⌈E ^ γ⌉₊ := ⟨_, rfl⟩
  obtain ⟨hl1, hl2, hl4, hlogl⟩ := endLength hE1 hEγ hl
  have hl4' : (4 : ℝ) ≤ l := by exact_mod_cast hl4
  have hγp' : γ * (4 * (p₂ + 1)) = 4 * (γ * p₂) + 4 * γ := by ring
  have hγ0 : 0 ≤ γ * p₂ := by positivity
  refine ⟨x, l, hx1, ((le_abs_self X₀).trans u2).trans hx1, ?_, ?_, ?_, ?_, ?_, hl1, hl2, ?_, hl4, ?_⟩
  · -- `x ≤ 2 u ≤ E ^ (γ / 16)`
    have h1 := mul_pow_le (n := 1) hγ hu1 u8 (by norm_num)
    have h2 := Real.add_one_le_exp (γ / 16 * u ^ 8)
    rw [pow_one] at h1
    rw [hE']
    linarith
  · -- `X₀ x ≤ 2 u² ≤ E ^ (1/2)`
    have h1 := Real.add_one_le_exp (1 / 2 * u ^ 8)
    have h2 : (2 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ zero_le_two u1 6
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
    have h4 : u ^ 8 = u ^ 2 * u ^ 6 := by ring
    have h5 := sq_nonneg u
    rw [hE']
    calc X₀ * x ≤ |X₀| * x := mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ u * (2 * u) := mul_le_mul u2 hx2 (Nat.cast_nonneg _) hu0
      _ = 2 * u ^ 2 := by ring
      _ ≤ _ := by linarith
  · -- `x ^ p₂ ≤ E ^ γ`
    have h1 : (x : ℝ) ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    have h2 := mul_pow_le (n := 1) hγ hu1 u4 (by norm_num)
    have h3 : ((x ^ p₂ : ℕ) : ℝ) ≤ l := by
      push_cast
      calc (x : ℝ) ^ p₂ ≤ Real.exp (2 * u) ^ p₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 p₂
        _ = Real.exp (2 * p₂ * u ^ 1) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ E ^ γ := by rw [hE']; exact Real.exp_le_exp.mpr h2
        _ ≤ l := hl1
    exact_mod_cast h3
  · -- `log log l ≤ 8 log u`
    have h1 : Real.log l ≤ u ^ 8 := by
      rw [← hlog]
      refine Real.log_le_log (by linarith) (hl2.trans ?_)
      calc E ^ (2 * γ) ≤ E ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hE1 (by linarith)
        _ = E := Real.rpow_one E
    have h2 : Real.log (Real.log l) ≤ 8 * Real.log u := by
      have h3 := Real.log_le_log (by linarith) h1
      rwa [Real.log_pow, Nat.cast_ofNat] at h3
    calc C₂ * Real.log (Real.log l) ≤ |C₂| * Real.log (Real.log l) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg hlogl)
      _ ≤ |C₂| * (8 * Real.log u) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = 8 * |C₂| * Real.log u := by ring
      _ ≤ u := mul_log_le hu1 (by rw [mul_pow, sq_abs, ← mul_pow]; exact u5)
      _ ≤ x := hx1
  · -- `l ^ p₂ ≤ E ^ (1/2)`
    calc (l : ℝ) ^ p₂ ≤ (E ^ (2 * γ)) ^ p₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hl2 p₂
      _ = E ^ (2 * γ * p₂) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hE.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hE1 (by linarith)
  · -- the exact synthesis at the start length
    have h1 := mul_pow_le (n := 2) hγ hu1 u3 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg u)
    have h3 : (startFactor q (K' * x) : ℝ) ≤ l := by
      refine (startFactor_le q K' hu1 hx2).trans (le_trans ?_ hl1)
      rw [← ha, hE']
      exact Real.exp_le_exp.mpr (h2.trans h1)
    exact_mod_cast h3
  · -- the smallest rate
    have h2 := mul_pow_le (b := 1 / c) (n := 0) hγ hu1 (by rwa [div_div]) (by norm_num)
    have h3 : 1 / c ≤ l * Real.log l := by
      calc 1 / c ≤ E ^ γ := by rw [hE']; linarith
        _ ≤ l := hl1
        _ ≤ l * Real.log l := le_mul_of_one_le_right (by linarith) hlogl
    rw [div_le_iff₀ hc] at h3
    calc Real.exp (-(c * (l * Real.log l))) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

end Lengths

end FastAmplitudes

open FastAmplitudes

/-- **The change of scale with circuits for large budgets.** From `CircuitScalesStatement`: if the budget `E`
is large compared with the temperature and `L ≥ E ^ (1/2)`, then for small powers `γ` there are scales `G`
with large cells, of a side at most `E ^ (γ / 16)`, and a length `ℓ` between `E ^ γ` and `E ^ (2 γ)` such
that the amplitude through `ℓ` has a resolution with circuits of depth and range at most `ℓ ^ p`. The start
length is `(log E) ^ (1/8)`, so that the exact synthesis has a depth below `ℓ`. Every single frame gate has a
circuit on its own support. -/
theorem exists_circuit_scales {q r₀ : ℕ} [NeZero q] (hq : 2 ≤ q) (h : CircuitScalesStatement q r₀) :
    ∃ (k K C₁ p : ℕ) (c c₁ γ₁ : ℝ), 0 < c ∧ 0 < c₁ ∧ 0 < γ₁ ∧ ∀ K₀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∃ A : ℝ,
      ∀ (L : ℕ) [NeZero L] (J β E : ℝ) (H : Interaction L q r₀ J) (hβ : 0 ≤ β), LargeRange A (β * J) E L →
        ∃ (G : Scales L r₀) (ℓ : ℕ), G.M = 10000 ∧ K₀ * (1 + β * J) ≤ Real.log G.s ∧
          (G.s : ℝ) ≤ E ^ (γ / 16) ∧
          Facts C₁ c₁ G (scaled H hβ) ∧ E ^ γ ≤ ℓ ∧ (ℓ : ℝ) ≤ E ^ (2 * γ) ∧
          CircuitResolutionF k K ℓ p 1 c (sparseWeak p c L E ℓ)
            (ampProd G (scaled H hβ) (cut G ℓ) * (ampProd G (scaled H hβ) (cut G ℓ))ᴴ) := by
  obtain ⟨k₀, C, C₁, c₀, c₁, hc₀, hc₁, -, hC₁, hamp⟩ :=
    PolylogDepth.exists_amplitudes (fun C c hC hc => weakFormChange q hq hC hc)
      (initialEnsemble_three q r₀ hq)
  obtain ⟨k, K, K', p, p₂, X₀, c, C₀, C₂, hc, hscale⟩ := h k₀ C C₁ c₀ c₁ hc₀ hc₁ hC₁
  refine ⟨k, K, C₁, p + 2, c / 2, c₁, 1 / (4 * (p₂ + 1)), half_pos hc, hc₁, by positivity,
    fun K₀ γ hγ hγ1 => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hγ1
  obtain ⟨m, Cm, p₀, hCm, hm, hamp⟩ := hamp (max K₀ C₀)
  obtain ⟨U₀, hU₀, hlen⟩ := exists_lengths q K' p₂ (max X₀ C) C₂ hγ hγ1 (half_pos hc)
  refine ⟨max (8 * (p₀ * Cm)) (U₀ ^ 8), fun L _ J β E H hβ hE => ?_⟩
  have hb0 : 0 ≤ β * J := mul_nonneg hβ H.strength_nonneg
  have hy1 : 1 ≤ 1 + β * J := by linarith
  have hy3 : 1 ≤ (1 + β * J) ^ 3 := one_le_pow₀ hy1
  have hE0 : 0 < E := (Real.exp_pos _).trans_le hE.hot
  have hlog : Real.exp (max (8 * (p₀ * Cm)) (U₀ ^ 8) * (1 + β * J) ^ 3) ≤ Real.log E :=
    (Real.le_log_iff_exp_le hE0).mpr hE.hot
  have hlog0 : 0 ≤ Real.log E := (Real.exp_pos _).le.trans hlog
  -- the number `u` with `log E = u ^ 8`
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log E ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have hu8 : Real.log E = u ^ 8 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    norm_num
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg hlog0 _
  have hUu : U₀ ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) hu0 ?_
    rw [← hu8]
    refine le_trans ?_ hlog
    calc U₀ ^ 8 ≤ max (8 * (p₀ * Cm)) (U₀ ^ 8) := le_max_right _ _
      _ ≤ max (8 * (p₀ * Cm)) (U₀ ^ 8) * (1 + β * J) ^ 3 :=
          le_mul_of_one_le_right (le_max_of_le_right (by positivity)) hy3
      _ ≤ _ := by linarith [Real.add_one_le_exp (max (8 * (p₀ * Cm)) (U₀ ^ 8) * (1 + β * J) ^ 3)]
  obtain ⟨x, l, x1, x2, x0, x3, x4, x5, l1, l2, l3, l4, l5, l6⟩ := hlen E u hUu hE0 hu8
  -- the start length is above a power of the mesh
  have hmx : m (1 + β * J) ^ p₀ ≤ x := by
    have h1 : ((m (1 + β * J) ^ p₀ : ℕ) : ℝ) ≤ x := by
      refine le_trans ?_ x1
      push_cast
      calc (m (1 + β * J) : ℝ) ^ p₀ ≤ Real.exp (Cm * (1 + β * J) ^ 3) ^ p₀ :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hm _ hy1).2 p₀
        _ = Real.exp (8 * (p₀ * Cm) * (1 + β * J) ^ 3) ^ (1 / 8 : ℝ) := by
            rw [← Real.exp_nat_mul, ← Real.exp_mul]; ring_nf
        _ ≤ Real.log E ^ (1 / 8 : ℝ) := by
            refine Real.rpow_le_rpow (Real.exp_pos _).le (le_trans ?_ hlog) (by norm_num)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
        _ = u := hu.symm
    exact_mod_cast h1
  have hCx : C * x ≤ L := by
    have h1 : ((C * x : ℕ) : ℝ) ≤ L := by
      push_cast
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans (x3.trans hE.sqrt_le)
    exact_mod_cast h1
  obtain ⟨G, hGM, hGs, hsx, -, hbx, hF, hy⟩ := hamp L J β H x hβ hmx hCx
  have hbranch := (hy x le_rfl).2 hCx
  rw [neg_mul] at hbranch
  have hG : ∀ {K₁ : ℝ}, K₁ ≤ max K₀ C₀ → K₁ * (1 + β * J) ≤ Real.log G.s := fun hK =>
    (mul_le_mul_of_nonneg_right hK (by linarith)).trans hGs
  have hres := hscale H hβ G x l hGM (hG (le_max_right _ _)) hF
    (by exact_mod_cast (le_max_left (X₀ : ℝ) C).trans x2) hsx hbx x4 x5
    (by exact_mod_cast l1.trans hE.sqrt_le) hbranch
  have hF1 : 1 ≤ startFactor q (K' * x) := by
    rw [startFactor, synthDepth]
    exact Nat.one_le_pow _ _ (by positivity)
  exact ⟨G, l, hGM, hG (le_max_left _ _), (Nat.cast_le.mpr hsx).trans x0, hF, l2, l3,
    (hres.slowWeak (E := E) hq l5 hF1 hc.le l6).absorb (by omega) l4⟩

/-- **Input (a) of `FastUpdates.lean`**, from the change of scale with circuits. -/
theorem circuitAmplitudes_of_scales {q r₀ : ℕ} [NeZero q] (hq : 2 ≤ q) (h : CircuitScalesStatement q r₀) :
    ∃ (p : ℕ) (c : ℝ), 0 < c ∧ CircuitAmplitudes q r₀ (sparseWeak p c) := by
  obtain ⟨k, K, C₁, p, c, c₁, γ₁, hc, hc₁, hγ₁, h⟩ := exists_circuit_scales hq h
  refine ⟨p, c, hc, k, K, C₁, p, c, c₁, γ₁, hc, hc₁, hγ₁, fun K₀ γ hγ hγ1 => ?_⟩
  obtain ⟨A, h⟩ := h K₀ γ hγ hγ1
  refine ⟨A, fun L _ J β E H hβ hE => ?_⟩
  obtain ⟨G, ℓ, h1, h2, h2', h3, h4, h5, h6⟩ := h L J β E H hβ hE
  exact ⟨G, ℓ, h1, h2, h2', h3, h4, h5, h6.circuitResolution_one⟩

end GibbsDepth
