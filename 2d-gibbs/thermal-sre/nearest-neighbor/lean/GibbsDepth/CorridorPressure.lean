import GibbsDepth.CorridorMarkov
import GibbsDepth.MarkovShields

/-!
# The comparison of pressures for a corridor (Section 16.4)

The Hamiltonian `K` of a corridor is compared with two operators `B⁺` and `B⁻` on the terminals, which may act
jointly on both long sides. If the pressures of `K_A - F₀ - F₁ + B⁺` and `K_A - F₀ - F₁ + B⁻` compare for all
separate fields `F₀`, `F₁` on the two arms, then so do the pressures of `K + B⁺` and `K + B⁻`. Here `K_A`
consists of the terms outside the middle.

## Levels

The chambers are the strips between consecutive lines along the corridor, see `CorridorTerms`. The chamber `c`
of `n` chambers has the transverse coordinate `t = (c + 1/2) / n` and the level
`chamberLevel n c = 200 (min (t, 1 - t) - 1/4)`. The long sides have the level `-50`, the middle has the level
`50`. The two arms are the halves `t < 1/2` and `t ≥ 1/2`.

## Main results

* `corridor_pressure_le`: Eq. (398) with the error `M⁻ᵃ` for every fixed `a`, where `M` bounds all sizes. The
  fields have norms up to `M ^ (2 a + 40)`.
* `CorridorTerms.pressure_le_explicit`: the same with an arbitrary number `n₁` of steps of the sweep and an
  arbitrary cap `H₀` for the fields. The error is `ε + 16000 M⁴ (ε^{1/8000} + 2^{-n₁} + H₀^{-1/2})`, where
  `ε = C exp (-d⁵ / 2)` is the error of the Markov bounds.
* `CorridorTerms.outer_arm`: every term of `K_A` has levels at most one, and it lies in one arm or in the
  terminals. `CorridorTerms.outer_split`: `K_A - F₀ - F₁` is a sum of two operators on disjoint arms.
* `CorridorTerms.markov_gap`: the Markov bounds for the levels of the separation theorem.
* `exists_corridorStore`: the storage for the copies exists if there are enough sites in the middle.

## The proof

The separation theorem with one scale is used in the form `pressure_le_of_gaps_uniform`, on the sites of the
corridor. It needs the Markov bounds for all pairs of regions whose levels have a gap of at least
`2 / (3 n₁)`. A level gap `δ` is a distance of at least `δ n / 200` chambers (`chamber_gap`), and the two arms
are far from each other outside the middle (`arm_gap`). So `CorridorTerms.bufferInfo_le` applies. The copies
in the separation theorem are stored in the middle with `Sectors.fields_of_stored`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Reg

/-! ### Levels and arms -/

/-- **The level of a chamber**, `200 (min (t, 1 - t) - 1/4)` with the transverse coordinate
`t = (c + 1/2) / n` of the chamber `c`. This is the number `v` of Section 16.4. -/
def chamberLevel (n c : ℕ) : ℝ :=
  200 * (min (((c : ℝ) + 1 / 2) / n) (1 - ((c : ℝ) + 1 / 2) / n) - 1 / 4)

/-- The arm of a chamber: `false` in the lower half `t < 1/2` of the corridor, `true` in the upper half. -/
def chamberArm (n c : ℕ) : Bool := decide (n ≤ 2 * c + 1)

/-- The sites of the separate field on the arm `i` of the corridor `D`: the sites of the arm with levels in
`[-10, 10]`, and the stored copies of its sites with levels in `[-6, 6]`. -/
def corridorFieldSites {V : Type*} [DecidableEq V] (D : Finset V) (n : ℕ) (ch : V → ℕ) (store : V → V)
    (i : Bool) : Finset V :=
  {x ∈ D | chamberArm n (ch x) = i ∧ |chamberLevel n (ch x)| ≤ 10} ∪
    ({x ∈ D | chamberArm n (ch x) = i ∧ |chamberLevel n (ch x)| ≤ 6} : Finset V).image store

/-- The sites of the arm `i` in the comparison for the separate fields: its sites with levels at most `10`,
and the stored copies. -/
def corridorArmSites {V : Type*} [DecidableEq V] (D : Finset V) (n : ℕ) (ch : V → ℕ) (store : V → V)
    (i : Bool) : Finset V :=
  {x ∈ D | chamberArm n (ch x) = i ∧ chamberLevel n (ch x) ≤ 10} ∪
    ({x ∈ D | chamberArm n (ch x) = i ∧ |chamberLevel n (ch x)| ≤ 6} : Finset V).image store

/-- The scale from which on the errors are at most `M⁻ᵃ`. It depends only on the constants. -/
def corridorScale (q κ r₀ : ℕ) (C₀ C₁ a : ℝ) : ℝ :=
  max 1 (2 * (|Real.log (corridorConst q κ r₀ C₀ C₁)| + 8000 * (a + 20) * C₀))

namespace CorridorPressure

/-- The levels and the arms as data for the separation theorem. -/
def sectors {V : Type*} (n : ℕ) (ch : V → ℕ) : Sectors V Bool where
  lev x := chamberLevel n (ch x)
  sec x := chamberArm n (ch x)

section Levels
variable {n c c' : ℕ}

/-- The level in the lower half of the corridor. -/
theorem chamberLevel_lower (hn : 0 < n) (h : 2 * c + 1 ≤ n) :
    chamberLevel n c = 200 * (((c : ℝ) + 1 / 2) / n - 1 / 4) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (2 : ℝ) * c + 1 ≤ n := by exact_mod_cast h
  have h2 : ((c : ℝ) + 1 / 2) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn']; linarith
  rw [chamberLevel, min_eq_left (by linarith)]

/-- The level in the upper half of the corridor. -/
theorem chamberLevel_upper (hn : 0 < n) (h : n ≤ 2 * c + 1) :
    chamberLevel n c = 200 * (3 / 4 - ((c : ℝ) + 1 / 2) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ 2 * c + 1 := by exact_mod_cast h
  have h2 : 1 / 2 ≤ ((c : ℝ) + 1 / 2) / n := by rw [le_div_iff₀ hn']; linarith
  rw [chamberLevel, min_eq_right (by linarith)]
  ring

/-- The levels of neighboring chambers differ by at most `200 / n`. -/
theorem abs_chamberLevel_sub_le (n c c' : ℕ) :
    |chamberLevel n c - chamberLevel n c'| ≤ 200 / n * |(c : ℝ) - c'| := by
  set t := ((c : ℝ) + 1 / 2) / n with ht
  set t' := ((c' : ℝ) + 1 / 2) / n with ht'
  have h1 : t - t' = ((c : ℝ) - c') / n := by rw [ht, ht']; ring
  have h2 := abs_min_sub_min_le_max t (1 - t) t' (1 - t')
  have h3 : |1 - t - (1 - t')| = |t - t'| := by rw [← abs_neg]; congr 1; ring
  rw [h3, max_self] at h2
  have h4 : chamberLevel n c - chamberLevel n c' = 200 * (min t (1 - t) - min t' (1 - t')) := by
    rw [chamberLevel, chamberLevel]; ring
  rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200)]
  calc 200 * |min t (1 - t) - min t' (1 - t')| ≤ 200 * |t - t'| := by gcongr
    _ = 200 / n * |(c : ℝ) - c'| := by
      rw [h1, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]; ring

/-- A difference of levels gives a distance in chambers. -/
theorem chamber_gap (hn : 0 < n) {δ : ℝ} (h : δ ≤ |chamberLevel n c - chamberLevel n c'|) :
    δ / 200 * n ≤ |(c : ℝ) - c'| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := h.trans (abs_chamberLevel_sub_le n c c')
  rw [div_mul_eq_mul_div, le_div_iff₀ hn'] at h1
  linarith

/-- Outside the middle the two arms are far from each other. -/
theorem arm_gap (hn : 0 < n) (h : chamberArm n c ≠ chamberArm n c') (hc : chamberLevel n c ≤ 20) :
    3 / 20 * (n : ℝ) ≤ |(c : ℝ) - c'| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : ((c : ℝ) + 1 / 2) / n * n = c + 1 / 2 := div_mul_cancel₀ _ hn'.ne'
  by_cases h2 : n ≤ 2 * c + 1
  · have h3 : ¬ n ≤ 2 * c' + 1 := fun h3 => h (by rw [chamberArm, chamberArm, decide_eq_decide]; tauto)
    have h5 : (2 : ℝ) * c' + 1 < n := by exact_mod_cast not_le.mp h3
    rw [chamberLevel_upper hn h2] at hc
    have h7 : 13 / 20 * (n : ℝ) ≤ ((c : ℝ) + 1 / 2) / n * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn'.le
    rw [le_abs]
    left
    linarith
  · have h3 : n ≤ 2 * c' + 1 := by
      by_contra h3
      exact h (by rw [chamberArm, chamberArm, decide_eq_decide]; tauto)
    have h4 : (n : ℝ) ≤ 2 * c' + 1 := by exact_mod_cast h3
    rw [chamberLevel_lower hn (by omega)] at hc
    have h7 : ((c : ℝ) + 1 / 2) / n * n ≤ 7 / 20 * n := mul_le_mul_of_nonneg_right (by linarith) hn'.le
    rw [le_abs]
    right
    linarith

/-- Let a set of sites meet the levels below `-1`, and let its chambers be equal or neighbors. Then its levels
are at most one, and it lies in one arm. -/
theorem outer_near {V : Type*} {ch : V → ℕ} {Z : Finset V} (hn : 100 ≤ n)
    (h : ∀ x ∈ Z, ∀ y ∈ Z, ch x ≤ ch y + 1) (h1 : ∃ x ∈ Z, chamberLevel n (ch x) < -1) :
    (∀ y ∈ Z, chamberLevel n (ch y) ≤ 1) ∧ ∃ i, ∀ y ∈ Z, chamberArm n (ch y) = i := by
  obtain ⟨x, hx, hlx⟩ := h1
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : ∀ y ∈ Z, |(ch y : ℝ) - ch x| ≤ 1 := fun y hy => by
    rw [abs_le]
    have a1 : (ch x : ℝ) ≤ ch y + 1 := by exact_mod_cast h x hx y hy
    have a2 : (ch y : ℝ) ≤ ch x + 1 := by exact_mod_cast h y hy x hx
    constructor <;> linarith
  have h4 : ∀ y ∈ Z, chamberLevel n (ch y) ≤ 1 := fun y hy => by
    have h5 := abs_chamberLevel_sub_le n (ch y) (ch x)
    have h6 : 200 / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h7 : 200 / (n : ℝ) * |(ch y : ℝ) - ch x| ≤ 2 * 1 := by gcongr; exact h3 y hy
    have h8 := (le_abs_self _).trans (h5.trans h7)
    linarith
  refine ⟨h4, chamberArm n (ch x), fun y hy => ?_⟩
  by_contra h5
  have h6 := (arm_gap (by omega) h5 ((h4 y hy).trans (by norm_num))).trans (h3 y hy)
  linarith

end Levels

/-- The restriction of an operator to the sites in `D` keeps its support. -/
theorem supportedOn_restrict {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (D : Finset V) {Z : Finset V}
    {A : Op V q} (hA : SupportedOn Z A) :
    SupportedOn (Z.subtype (· ∈ D)) (restrict D A : Op D q) := by
  have key : ∀ {a a' : D → Fin q} (c : (Dᶜ : Finset V) → Fin q), AgreeOn (Z.subtype (· ∈ D)) a a' →
      AgreeOn Z (split D (a, c)) (split D (a', c)) := fun {a a'} c h x hx => by
    by_cases hxD : x ∈ D
    · rw [split_apply_mem hxD, split_apply_mem hxD]
      exact h ⟨x, hxD⟩ (mem_subtype.mpr hx)
    · rw [split_apply_notMem hxD, split_apply_notMem hxD]
  have key' : ∀ {a b : D → Fin q} (c : (Dᶜ : Finset V) → Fin q),
      AgreeOff Z (split D (a, c)) (split D (b, c)) ↔ AgreeOff (Z.subtype (· ∈ D)) a b := fun {a b} c => by
    refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · have h1 := h x fun h1 => hx (mem_subtype.mpr h1)
      rwa [split_apply_mem x.2, split_apply_mem x.2] at h1
    · by_cases hxD : x ∈ D
      · rw [split_apply_mem hxD, split_apply_mem hxD]
        exact h ⟨x, hxD⟩ fun h1 => hx (mem_subtype.mp h1)
      · rw [split_apply_notMem hxD, split_apply_notMem hxD]
  refine ⟨fun a b hab => ?_, fun a b a' b' hab hab' ha hb => ?_⟩
  · rw [restrict_apply, sum_eq_zero fun c _ => hA.zero _ _ fun h => hab ((key' c).mp h), mul_zero]
  · rw [restrict_apply, restrict_apply]
    congr 1
    exact sum_congr rfl fun c _ => hA.same _ _ _ _ ((key' c).mpr hab) ((key' c).mpr hab') (key c ha)
      (key c hb)

/-- The error in terms of `M`, if the number of steps is at least `2 (a + 20) log M` and the cap for the
fields is `M ^ (2 a + 40)`. -/
theorem error_le {S C₀ a d M : ℝ} {n₁ : ℕ} (hS : 0 < S) (ha : 0 ≤ a) (hM : 2 ≤ M)
    (hd : 1 ≤ d) (hdS : 2 * (|Real.log S| + 8000 * (a + 20) * C₀) ≤ d) (hlog : Real.log M ≤ C₀ * d ^ 4)
    (hn₁ : 2 * (a + 20) * Real.log M ≤ n₁) :
    S * Real.exp (-(d ^ 5 / 2)) + 16000 * M ^ 4 * ((S * Real.exp (-(d ^ 5 / 2))) ^ (1 / 8000 : ℝ) +
      1 / 2 ^ n₁ + 1 / √(M ^ (2 * a + 40))) ≤ M ^ (-a) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hd4 : 1 ≤ d ^ 4 := one_le_pow₀ hd
  set ε := S * Real.exp (-(d ^ 5 / 2)) with hε
  set X := M ^ (-(a + 20)) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hM0 _
  -- the error of the Markov bounds
  have h1 : ε ≤ M ^ (-(8000 * (a + 20))) := by
    have e1 : S = Real.exp (Real.log S) := (Real.exp_log hS).symm
    have e2 : |Real.log S| + 8000 * (a + 20) * Real.log M ≤ d ^ 5 / 2 := by
      have h2 : |Real.log S| ≤ |Real.log S| * d ^ 4 := le_mul_of_one_le_right (abs_nonneg _) hd4
      have h3 : 8000 * (a + 20) * Real.log M ≤ 8000 * (a + 20) * (C₀ * d ^ 4) := by gcongr
      have h4 : 2 * (|Real.log S| + 8000 * (a + 20) * C₀) * d ^ 4 ≤ d * d ^ 4 := by gcongr
      have h5 : d * d ^ 4 = d ^ 5 := by ring
      nlinarith
    rw [hε, Real.rpow_def_of_pos hM0]
    calc S * Real.exp (-(d ^ 5 / 2)) = Real.exp (Real.log S + -(d ^ 5 / 2)) := by rw [Real.exp_add, ← e1]
      _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have := le_abs_self (Real.log S)
        linarith
  have hε0 : 0 ≤ ε := by positivity
  have h2 : ε ^ (1 / 8000 : ℝ) ≤ X := by
    refine (Real.rpow_le_rpow hε0 h1 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hM0.le, hX]
    congr 1
    ring
  have h3 : ε ≤ X := h1.trans (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith))
  -- the steps of the sweep
  have h4 : 1 / 2 ^ n₁ ≤ X := by
    have e1 : (2 : ℝ) ^ n₁ = Real.exp (Real.log 2 * n₁) := by
      rw [← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
    have e2 : X = (Real.exp ((a + 20) * Real.log M))⁻¹ := by
      rw [hX, Real.rpow_neg hM0.le, Real.rpow_def_of_pos hM0, mul_comm]
    rw [one_div, e1, e2]
    refine inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ?_)
    have h5 := Real.log_two_gt_d9
    have h6 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
    nlinarith
  -- the cap of the fields
  have h5 : 1 / √(M ^ (2 * a + 40)) = X := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM0.le, one_div, ← Real.rpow_neg hM0.le, hX]
    congr 1
    ring
  rw [h5]
  have h6 : X = M ^ (-a) * (M ^ 20)⁻¹ := by
    rw [hX, neg_add, Real.rpow_add hM0, Real.rpow_neg hM0.le 20]
    norm_num
  have h7 : M ^ 4 * X = M ^ (-a) * (M ^ 16)⁻¹ := by
    rw [h6]
    field_simp
  have h8 : (M ^ 16)⁻¹ ≤ (65536 : ℝ)⁻¹ := by
    refine inv_anti₀ (by norm_num) ?_
    calc (65536 : ℝ) = 2 ^ 16 := by norm_num
      _ ≤ M ^ 16 := by gcongr
  have h9 : (M ^ 20)⁻¹ ≤ (65536 : ℝ)⁻¹ := by
    refine inv_anti₀ (by norm_num) ?_
    calc (65536 : ℝ) ≤ 2 ^ 20 := by norm_num
      _ ≤ M ^ 20 := by gcongr
  have h10 : 0 < M ^ (-a) := Real.rpow_pos_of_pos hM0 _
  calc ε + 16000 * M ^ 4 * (ε ^ (1 / 8000 : ℝ) + 1 / 2 ^ n₁ + X)
      ≤ X + 16000 * M ^ 4 * (X + X + X) := by gcongr
    _ = X + 48000 * (M ^ 4 * X) := by ring
    _ = M ^ (-a) * ((M ^ 20)⁻¹ + 48000 * (M ^ 16)⁻¹) := by rw [h7, h6]; ring
    _ ≤ M ^ (-a) * (65536⁻¹ + 48000 * 65536⁻¹) := by gcongr
    _ ≤ M ^ (-a) * 1 := by gcongr; norm_num
    _ = M ^ (-a) := mul_one _

end CorridorPressure

/-- **The storage for the copies.** If `T` is a set of at least as many sites as there are sites with levels
in `[-6, 6]`, then the copies of these sites can be stored in `T`. -/
theorem exists_corridorStore {V : Type*} [DecidableEq V] {D T : Finset V} {n : ℕ} {ch : V → ℕ}
    (hT : #{x ∈ D | |chamberLevel n (ch x)| ≤ 6} ≤ #T) :
    ∃ store : V → V, Set.InjOn store {x | x ∈ D ∧ |chamberLevel n (ch x)| ≤ 6} ∧
      ∀ x ∈ D, |chamberLevel n (ch x)| ≤ 6 → store x ∈ T := by
  set S : Finset V := {x ∈ D | |chamberLevel n (ch x)| ≤ 6} with hS
  have hmem : ∀ {x : V}, x ∈ D → |chamberLevel n (ch x)| ≤ 6 → x ∈ S := fun h1 h2 =>
    mem_filter.mpr ⟨h1, h2⟩
  obtain ⟨φ⟩ : Nonempty (S ↪ T) := Function.Embedding.nonempty_of_card_le (by simpa using hT)
  refine ⟨fun x => if hx : x ∈ S then φ ⟨x, hx⟩ else x, fun x hx y hy hxy => ?_, fun x h1 h2 => ?_⟩
  · simp only [dif_pos (hmem hx.1 hx.2), dif_pos (hmem hy.1 hy.2)] at hxy
    exact congrArg Subtype.val (φ.injective (Subtype.ext hxy))
  · simp only [dif_pos (hmem h1 h2)]
    exact (φ _).2

/-- The two arms with their stored copies are disjoint. -/
theorem disjoint_corridorArmSites {V : Type*} [DecidableEq V] {D : Finset V} {n : ℕ} {ch : V → ℕ}
    {store : V → V} (hinj : Set.InjOn store {x | x ∈ D ∧ |chamberLevel n (ch x)| ≤ 6})
    (hstore : ∀ x ∈ D, |chamberLevel n (ch x)| ≤ 6 → store x ∈ D ∧ 10 < chamberLevel n (ch (store x))) :
    Disjoint (corridorArmSites D n ch store false) (corridorArmSites D n ch store true) := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  rcases mem_union.mp hx with h1 | h1 <;> rcases mem_union.mp hx' with h2 | h2
  · exact Bool.false_ne_true ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
    obtain ⟨hyD, -, hy6⟩ := mem_filter.mp hy
    linarith [(mem_filter.mp h1).2.2, (hstore y hyD hy6).2]
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
    obtain ⟨hyD, -, hy6⟩ := mem_filter.mp hy
    linarith [(mem_filter.mp h2).2.2, (hstore y hyD hy6).2]
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
    obtain ⟨z, hz, hyz⟩ := mem_image.mp h2
    obtain ⟨hyD, hya, hy6⟩ := mem_filter.mp hy
    obtain ⟨hzD, hza, hz6⟩ := mem_filter.mp hz
    obtain rfl := hinj ⟨hzD, hz6⟩ ⟨hyD, hy6⟩ hyz
    exact Bool.false_ne_true (hya.symm.trans hza)

namespace CorridorTerms
open CorridorMarkov CorridorPressure

variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {D core J : Finset V} {dst : V → V → ℕ}
  {ch : V → ℕ} {E : Finset ι} {k : ι → Op V q} {Sp : ι → Finset V} {ord : ι → Prop} [DecidablePred ord]
  {κ r₀ u n n₁ : ℕ} {b w C₁ C₀ d M : ℝ} {Bp Bm : Op V q} {e : ι}

/-! ### The comparison on the sites of the corridor -/

/-- **The terms outside the middle.** A term that meets the levels below `-1` has levels at most one. It lies
in one arm, or it is supported in the terminals. -/
theorem outer_arm (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hu : r₀ < u) (hn : 100 ≤ n)
    (hJ : ∀ x ∈ J, chamberLevel n (ch x) < -10) (he : e ∈ E)
    (h1 : ∃ x ∈ Sp e, chamberLevel n (ch x) < -1) : (∀ y ∈ Sp e, chamberLevel n (ch y) ≤ 1) ∧
      (Sp e ⊆ J ∨ ∃ i, ∀ y ∈ Sp e, chamberArm n (ch y) = i) := by
  rcases h.chamber_le hu he with h2 | h2
  · exact (outer_near hn h2 h1).imp id Or.inr
  · exact ⟨fun y hy => (hJ y (h2 hy)).le.trans (by norm_num), Or.inl h2⟩

/-- **The two arms, Section 16.4.** Suppose that every large term lies in one chamber. Then `K_A - F₀ - F₁` is
a sum of two operators on disjoint arms, see `disjoint_corridorArmSites`. -/
theorem outer_split (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hu : r₀ < u)
    (hn : 100 ≤ n) (hE : ∀ e ∈ E, ¬ ord e → ∀ x ∈ Sp e, ∀ y ∈ Sp e, ch x = ch y) {store : V → V}
    {F : Bool → Op V q}
    (hF : ∀ i, (F i).IsHermitian ∧ SupportedOn (corridorFieldSites D n ch store i) (F i)) :
    ∃ K' : Bool → Op V q,
      (∀ i, (K' i).IsHermitian ∧ SupportedOn (corridorArmSites D n ch store i) (K' i)) ∧
      (∑ e ∈ E with ∃ x ∈ Sp e, chamberLevel n (ch x) < -1, k e) - ∑ i, F i = ∑ i, K' i := by
  classical
  set EA : Finset ι := {e ∈ E | ∃ x ∈ Sp e, chamberLevel n (ch x) < -1} with hEA
  have hnear : ∀ e ∈ EA, (∀ y ∈ Sp e, chamberLevel n (ch y) ≤ 1) ∧
      ∃ i, ∀ y ∈ Sp e, chamberArm n (ch y) = i := fun e he => by
    obtain ⟨he, h1⟩ := mem_filter.mp he
    refine outer_near hn (fun x hx y hy => ?_) h1
    by_cases ho : ord e
    · exact (h.chamber_near (h.inside e he hx) (h.inside e he hy)
        ((h.diam e he ho x hx y hy).trans_lt hu)).1
    · exact (hE e he ho x hx y hy).le.trans (Nat.le_succ _)
  let P : Bool → ι → Prop := fun i e => ∀ y ∈ Sp e, chamberArm n (ch y) = i
  have hP : ∀ e ∈ EA, ¬ P false e ↔ P true e := fun e he => by
    obtain ⟨x, hx, -⟩ := (mem_filter.mp he).2
    obtain ⟨i, hi⟩ := (hnear e he).2
    constructor
    · intro h1
      cases i
      exacts [absurd hi h1, hi]
    · intro h1 h2
      exact Bool.false_ne_true ((h2 x hx).symm.trans (h1 x hx))
  refine ⟨fun i => ∑ e ∈ EA with P i e, k e - F i, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (EvoAux.isHermitian_sum fun e he =>
      h.herm e (mem_filter.mp (mem_filter.mp he).1).1).sub (hF i).1
  · refine (SupportedOn.sum fun e he => ?_).sub ((hF i).2.mono fun x hx => ?_)
    · obtain ⟨h1, h2⟩ := mem_filter.mp he
      have h3 := (mem_filter.mp h1).1
      exact (h.supp e h3).mono fun y hy => mem_union_left _
        (mem_filter.mpr ⟨h.inside e h3 hy, h2 y hy, ((hnear e h1).1 y hy).trans (by norm_num)⟩)
    · refine (mem_union.mp hx).elim (fun h1 => mem_union_left _ ?_) fun h1 => mem_union_right _ h1
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨h1, h2, (le_abs_self _).trans h3⟩
  · have h1 := sum_filter_add_sum_filter_not EA (P false) k
    rw [filter_congr hP] at h1
    rw [Fintype.sum_bool, Fintype.sum_bool, ← h1]
    abel

variable [NeZero q]

/-- **The Markov bounds for the levels of the separation theorem**, for the whole overlap and for all regions
of one arm with a level gap of at least `2 / (3 n₁)`. -/
theorem markov_gap (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁)
    (hJ : ∀ x ∈ J, chamberLevel n (ch x) < -10) (hd : 1 ≤ d) (hb : b ≤ d) (hw : w ≤ d ^ 4) (hC₁ : 0 ≤ C₁)
    (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u) (htot : ∑ e ∈ E with ord e, ‖k e‖ ≤ Real.exp (C₀ * d ^ 4))
    (hn₁ : 1 ≤ n₁) (hn : 3000 * d ^ 32 * n₁ ≤ n) {K : Op V q} (hK : K = ∑ e ∈ E, k e) :
    bufferInfo (R := fun _ : V => Fin q) (gibbsState K) (sectors n ch).V (sectors n ch).C ≤
        corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) ∧
      ∀ (i : Bool) (N N' : Finset V), N ⊆ N' → N' ⊆ (sectors n ch).block i (-10) 20 →
        (sectors n ch).Gap (2 / (3 * n₁)) N N' →
        bufferInfo (R := fun _ : V => Fin q) (gibbsState K) N N' ≤
          corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) := by
  have hn₁' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hD : 1 ≤ d ^ 32 := one_le_pow₀ hd
  have hn3 : 3000 * d ^ 32 ≤ n := by
    refine le_trans ?_ hn
    have : 3000 * d ^ 32 * 1 ≤ 3000 * d ^ 32 * n₁ := by gcongr
    linarith
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  constructor
  · refine h.bufferInfo_le hd hb hw hC₁ hu htot hK (Finset.disjoint_left.mpr fun x hx hx' => ?_)
      fun x hx y hy => ?_
    · have h1 := hJ x hx
      have h2 : -1 ≤ chamberLevel n (ch x) := Sectors.mem_C.mp hx'
      linarith
    · have h1 : 1 < chamberLevel n (ch x) := Sectors.mem_V.mp hx
      have h2 : chamberLevel n (ch y) < -1 := not_le.mp fun h3 => hy (Sectors.mem_C.mpr h3)
      have h3 := chamber_gap (δ := 2) hn0 ((by linarith : (2 : ℝ) ≤ chamberLevel n (ch x) -
        chamberLevel n (ch y)).trans (le_abs_self _))
      linarith
  · intro i N N' hNN hN' hgap
    refine h.bufferInfo_le hd hb hw hC₁ hu htot hK (Finset.disjoint_left.mpr fun x hx hx' => ?_)
      fun x hx y hy => ?_
    · have h1 := hJ x hx
      have h2 : -10 ≤ chamberLevel n (ch x) := (Sectors.mem_block.mp (hN' hx')).2.1
      linarith
    · by_cases hs : chamberArm n (ch y) = chamberArm n (ch x)
      · have h1 := chamber_gap hn0 (hgap x hx y hy hs)
        refine le_trans ?_ h1
        rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      · have h1 : chamberLevel n (ch x) ≤ 20 := (Sectors.mem_block.mp (hN' (hNN hx))).2.2
        have h2 := arm_gap hn0 (fun h3 => hs h3.symm) h1
        linarith

/-- The explicit form of the comparison of pressures, if `M` bounds the log dimension of all sites. -/
theorem pressure_le_aux (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hJD : J ⊆ D)
    (hJ : ∀ x ∈ J, chamberLevel n (ch x) < -10) (hd : 1 ≤ d) (hb : b ≤ d) (hw : w ≤ d ^ 4) (hC₁ : 0 ≤ C₁)
    (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u) (hM : 1 ≤ M) (hMd : M ≤ Real.exp (C₀ * d ^ 4)) (hn₁ : 1 ≤ n₁)
    (hn : 3000 * d ^ 32 * n₁ ≤ n) (hdim : Fintype.card V * Real.log q ≤ M) (hnorm : ∑ e ∈ E, ‖k e‖ ≤ M)
    (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian) (sBp : SupportedOn J Bp) (sBm : SupportedOn J Bm)
    (nBp : ‖Bp‖ ≤ M) (nBm : ‖Bm‖ ≤ M) {store : V → V}
    (hinj : Set.InjOn store {x | |chamberLevel n (ch x)| ≤ 6})
    (hstore : ∀ x, |chamberLevel n (ch x)| ≤ 6 → 10 < chamberLevel n (ch (store x))) {η₀ H₀ : ℝ}
    (hH₀ : 0 < H₀)
    (hF : ∀ F : Bool → Op V q, (∀ i, (F i).IsHermitian ∧ ‖F i‖ ≤ H₀ ∧
        SupportedOn (corridorFieldSites univ n ch store i) (F i)) →
      pressure ((∑ e ∈ E with ∃ x ∈ Sp e, chamberLevel n (ch x) < -1, k e) - ∑ i, F i + Bm) - η₀ ≤
        pressure ((∑ e ∈ E with ∃ x ∈ Sp e, chamberLevel n (ch x) < -1, k e) - ∑ i, F i + Bp)) :
    pressure (∑ e ∈ E, k e + Bm) - η₀ - (corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) +
        16000 * M ^ 4 * ((corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2))) ^ (1 / 8000 : ℝ) +
          1 / 2 ^ n₁ + 1 / √H₀)) ≤ pressure (∑ e ∈ E, k e + Bp) := by
  classical
  set ε := corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) with hε
  have hn₁' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hD : 1 ≤ d ^ 32 := one_le_pow₀ hd
  have hn3 : 3000 * d ^ 32 ≤ n := by
    refine le_trans ?_ hn
    have : 3000 * d ^ 32 * 1 ≤ 3000 * d ^ 32 * n₁ := by gcongr
    linarith
  have hn100 : 100 ≤ n := by
    have : (100 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hu' : r₀ < u := by
    have h1 : (r₀ : ℝ) < u := by
      refine lt_of_lt_of_le ?_ hu
      have : 1 ≤ d ^ 20 := one_le_pow₀ hd
      nlinarith [(Nat.cast_nonneg r₀ : (0 : ℝ) ≤ r₀)]
    exact_mod_cast h1
  set g := sectors n ch with hg
  set EA : Finset ι := {e ∈ E | ∃ x ∈ Sp e, chamberLevel n (ch x) < -1} with hEA
  set EC : Finset ι := {e ∈ E | ¬ ∃ x ∈ Sp e, chamberLevel n (ch x) < -1} with hEC
  have hEAE : EA ⊆ E := filter_subset _ _
  have hECE : EC ⊆ E := filter_subset _ _
  have hsum : ∑ e ∈ EA, k e + ∑ e ∈ EC, k e = ∑ e ∈ E, k e := sum_filter_add_sum_filter_not _ _ _
  -- supports
  have sA : SupportedOn g.A (∑ e ∈ EA, k e) := SupportedOn.sum fun e he => by
    obtain ⟨he, h1⟩ := mem_filter.mp he
    exact (h.supp e he).mono fun y hy => Sectors.mem_A.mpr ((h.outer_arm hu' hn100 hJ he h1).1 y hy)
  have sC : SupportedOn g.C (∑ e ∈ EC, k e) := SupportedOn.sum fun e he => by
    obtain ⟨he, h1⟩ := mem_filter.mp he
    refine (h.supp e he).mono fun y hy => Sectors.mem_C.mpr ?_
    by_contra h2
    exact h1 ⟨y, hy, not_le.mp h2⟩
  have hJA : J ⊆ g.A := fun x hx => Sectors.mem_A.mpr ((hJ x hx).le.trans (by norm_num))
  have herA : (∑ e ∈ EA, k e).IsHermitian := EvoAux.isHermitian_sum fun e he => h.herm e (hEAE he)
  have herC : (∑ e ∈ EC, k e).IsHermitian := EvoAux.isHermitian_sum fun e he => h.herm e (hECE he)
  -- the Hamiltonians on the two parts
  have pA : ∀ {T : Op V q}, SupportedOn J T →
      place (R := fun _ : V => Fin q) g.A (restrict g.A (∑ e ∈ EA, k e + T)) = ∑ e ∈ EA, k e + T :=
    fun hT => place_restrict (sA.add (hT.mono hJA))
  have pC : place (R := fun _ : V => Fin q) g.C (restrict g.C (∑ e ∈ EC, k e)) = ∑ e ∈ EC, k e :=
    place_restrict sC
  have pAC : ∀ {T : Op V q}, SupportedOn J T →
      place (R := fun _ : V => Fin q) g.A (restrict g.A (∑ e ∈ EA, k e + T)) +
        place (R := fun _ : V => Fin q) g.C (restrict g.C (∑ e ∈ EC, k e)) = ∑ e ∈ E, k e + T := fun hT => by
    rw [pA hT, pC, ← hsum]; abel
  have pO : ∀ T : Op V q, ∑ e ∈ E, k e + T = ∑ o ∈ insertNone E, GibbsMarkov.addTerm T k o := fun T => by
    rw [sum_insertNone, add_comm]; rfl
  -- sizes
  have nA : ∀ {T : Op V q}, ‖T‖ ≤ M → ‖restrict g.A (∑ e ∈ EA, k e + T)‖ ≤ 2 * M := fun {T} hT => by
    refine (norm_restrict_le _ _).trans ((norm_add_le _ _).trans ?_)
    have h1 : ‖∑ e ∈ EA, k e‖ ≤ ∑ e ∈ E, ‖k e‖ := (norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg hEAE fun _ _ _ => norm_nonneg _)
    linarith
  have nC : ‖restrict g.C (∑ e ∈ EC, k e)‖ ≤ 2 * M := by
    refine (norm_restrict_le _ _).trans ?_
    have h1 : ‖∑ e ∈ EC, k e‖ ≤ ∑ e ∈ E, ‖k e‖ := (norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg hECE fun _ _ _ => norm_nonneg _)
    linarith
  have htot : ∀ T : Op V q, ∑ o ∈ insertNone E with onSome ord o, ‖GibbsMarkov.addTerm T k o‖ ≤
      Real.exp (C₀ * d ^ 4) := fun T => by
    rw [GibbsMarkov.sum_insertNone_filter _ _ fun h1 => h1]
    refine le_trans ?_ (hnorm.trans hMd)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _
  -- the two pressure comparisons
  have hcomp : g.Comparison (S := fun _ : V => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bp))
      (restrict g.A (∑ e ∈ EA, k e + Bm)) (restrict g.C (∑ e ∈ EC, k e)) ε η₀ H₀ (2 * M) := by
    refine
    { Kp_herm := restrict_isHermitian _ (herA.add hBp)
      Km_herm := restrict_isHermitian _ (herA.add hBm)
      Kc_herm := restrict_isHermitian _ herC
      joint := ?_
      fields := ?_
      field_pos := hH₀
      one_le := by linarith
      dim_le := ?_
      card_le := ?_
      Kp_le := nA nBp
      Km_le := nA nBm
      Kc_le := nC }
    · refine (h.addTerminal hBp sBp hJD).compatiblePressure (p := fun c => 1 < chamberLevel n c)
        (p' := fun c => -1 ≤ chamberLevel n c) hd hb hw hC₁ hu (htot Bp)
        (restrict_isHermitian _ (herA.add hBp)) (restrict_isHermitian _ herC) ((pAC sBp).trans (pO Bp))
        (fun x => Sectors.mem_A.trans not_lt.symm) (fun x => Sectors.mem_C)
        (Finset.disjoint_left.mpr fun x hx hx' => ?_) fun a c ha hc => ?_
      · have h1 := hJ x hx
        have h2 : -1 ≤ chamberLevel n (ch x) := Sectors.mem_C.mp hx'
        linarith
      · have h3 := chamber_gap (n := n) (c := a) (c' := c) (δ := 2) (by omega)
          ((by linarith [not_le.mp hc] : (2 : ℝ) ≤ chamberLevel n a - chamberLevel n c).trans
            (le_abs_self _))
        linarith
    · intro P hP
      refine g.fields_of_stored (q := q) (store := store)
        (fun x hx y hy hxy => hinj (abs_le.mpr hx) (abs_le.mpr hy) hxy)
        (fun x h1 h2 => hstore x (abs_le.mpr ⟨h1, h2⟩)) (restrict_isHermitian _ (herA.add hBp))
        (restrict_isHermitian _ (herA.add hBm)) (η₀ := η₀) (H₀ := H₀) (fun F hFi => ?_) P hP
      rw [pA sBm, pA sBp]
      have h1 := hF F fun i => ⟨(hFi i).1, (hFi i).2.1, (hFi i).2.2.mono fun x hx => ?_⟩
      · rw [sub_add_eq_add_sub, sub_add_eq_add_sub] at h1
        exact h1
      · have e1 : ∀ {t : ℝ} {x : V}, x ∈ g.block i (-t) t ↔
            chamberArm n (ch x) = i ∧ |chamberLevel n (ch x)| ≤ t := fun {t x} => by
          rw [Sectors.mem_block, abs_le]; rfl
        rcases mem_union.mp hx with h2 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, e1.mp h2⟩)
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
          exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, e1.mp hy⟩))
    · simp only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul]
      linarith
    · rw [Fintype.card_bool]
      push_cast
      linarith
  -- the Markov bounds
  have hgibbs : g.gibbs (S := fun _ : V => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bm))
      (restrict g.C (∑ e ∈ EC, k e)) = gibbsState (∑ o ∈ insertNone E, GibbsMarkov.addTerm Bm k o) := by
    rw [Sectors.gibbs, pAC sBm, pO]
  obtain ⟨hUV, hN⟩ := (h.addTerminal hBm sBm hJD).markov_gap hJ hd hb hw hC₁ hu (htot Bm) hn₁ hn rfl
  have key := pressure_le_of_gaps_uniform (n := n₁) (ε₀ := ε) hcomp (by rw [hgibbs]; exact hUV)
    fun i N N' h1 h2 h3 => by rw [hgibbs]; exact hN i N N' h1 h2 h3
  rw [pAC sBm, pAC sBp] at key
  refine le_trans (le_of_eq ?_) key
  change pressure _ - η₀ - _ = pressure _ - η₀ - ε - _
  ring

/-! ### Corridors inside a larger set of sites -/

omit [NeZero q] in
/-- The terms of a corridor as operators on the sites of the corridor. -/
theorem onCorridor (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) :
    CorridorTerms (univ : Finset D) (fun x y => dst x y) (fun x => ch x) E (fun e => restrict D (k e))
      (fun e => (Sp e).subtype (· ∈ D)) ord (core.subtype (· ∈ D)) (J.subtype (· ∈ D)) κ r₀ u b w C₁ where
  herm e he := restrict_isHermitian D (h.herm e he)
  supp e he := supportedOn_restrict D (h.supp e he)
  nonneg := h.nonneg
  triangle x y z := h.triangle x y z
  card e he ho := by
    rw [card_subtype]
    exact (card_filter_le _ _).trans (h.card e he ho)
  diam e he ho x hx y hy := h.diam e he ho x (mem_subtype.mp hx) y (mem_subtype.mp hy)
  incident x := by
    simp only [mem_subtype]
    exact (sum_le_sum fun e _ => norm_restrict_le D (k e)).trans (h.incident x)
  dist_self x := h.dist_self x
  inside e _ := subset_univ _
  far x _ y _ hxy := h.far x x.2 y y.2 hxy
  large e he ho := by
    refine (h.large e he ho).imp (fun h1 => ⟨fun x hx => mem_subtype.mpr (h1.1 (mem_subtype.mp hx)),
      fun x hx y hy => h1.2 x (mem_subtype.mp hx) y (mem_subtype.mp hy)⟩)
      fun h1 x hx => mem_subtype.mpr (h1 (mem_subtype.mp hx))
  clear j l hl := by
    refine le_trans (sum_le_sum fun e _ => norm_restrict_le D (k e)) (le_trans ?_ (h.clear j l hl))
    refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => norm_nonneg _
    obtain ⟨h0, h1, ⟨x, hx, ex⟩, ⟨y, hy, ey⟩, z, hz, z', hz', hd⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h0, h1, ⟨x, mem_subtype.mp hx, ex⟩, ⟨y, mem_subtype.mp hy, ey⟩, z,
      mem_subtype.mp hz, z', mem_subtype.mp hz', hd⟩

/-- **The comparison of pressures for a corridor, explicit form.** The sweep has `n₁` steps, and `H₀` is the
cap for the separate fields. See `corridor_pressure_le` for the meaning of the hypotheses. -/
theorem pressure_le_explicit (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hJD : J ⊆ D)
    (hJ : ∀ x ∈ J, chamberLevel n (ch x) < -10) (hd : 1 ≤ d) (hb : b ≤ d) (hw : w ≤ d ^ 4) (hC₁ : 0 ≤ C₁)
    (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u) (hM : 1 ≤ M) (hMd : M ≤ Real.exp (C₀ * d ^ 4)) (hn₁ : 1 ≤ n₁)
    (hn : 3000 * d ^ 32 * n₁ ≤ n) (hdim : #D * Real.log q ≤ M) (hnorm : ∑ e ∈ E, ‖k e‖ ≤ M)
    (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian) (sBp : SupportedOn J Bp) (sBm : SupportedOn J Bm)
    (nBp : ‖Bp‖ ≤ M) (nBm : ‖Bm‖ ≤ M) {store : V → V}
    (hinj : Set.InjOn store {x | x ∈ D ∧ |chamberLevel n (ch x)| ≤ 6})
    (hstore : ∀ x ∈ D, |chamberLevel n (ch x)| ≤ 6 → store x ∈ D ∧ 10 < chamberLevel n (ch (store x)))
    {η₀ H₀ : ℝ} (hH₀ : 0 < H₀)
    (hF : ∀ F : Bool → Op V q, (∀ i, (F i).IsHermitian ∧ ‖F i‖ ≤ H₀ ∧
        SupportedOn (corridorFieldSites D n ch store i) (F i)) →
      pressure ((∑ e ∈ E with ∃ x ∈ Sp e, chamberLevel n (ch x) < -1, k e) - ∑ i, F i + Bm) - η₀ ≤
        pressure ((∑ e ∈ E with ∃ x ∈ Sp e, chamberLevel n (ch x) < -1, k e) - ∑ i, F i + Bp)) :
    pressure (∑ e ∈ E, k e + Bm) - η₀ - (corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) +
        16000 * M ^ 4 * ((corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2))) ^ (1 / 8000 : ℝ) +
          1 / 2 ^ n₁ + 1 / √H₀)) ≤ pressure (∑ e ∈ E, k e + Bp) := by
  classical
  set EA : Finset ι := {e ∈ E | ∃ x ∈ Sp e, chamberLevel n (ch x) < -1} with hEA
  have hEAE : EA ⊆ E := filter_subset _ _
  have sE : ∀ {E' : Finset ι}, E' ⊆ E → SupportedOn D (∑ e ∈ E', k e) := fun hE =>
    SupportedOn.sum fun e he => (h.supp e (hE he)).mono (h.inside e (hE he))
  have herE : ∀ {E' : Finset ι}, E' ⊆ E → (∑ e ∈ E', k e).IsHermitian := fun hE =>
    EvoAux.isHermitian_sum fun e he => h.herm e (hE he)
  have sJ : ∀ {T : Op V q}, SupportedOn J T → SupportedOn D T := fun hT => hT.mono hJD
  let store' : D → D := fun x => if hx : store x ∈ D then ⟨store x, hx⟩ else x
  have hst : ∀ x : D, |chamberLevel n (ch x)| ≤ 6 → (store' x : V) = store x := fun x hx => by
    simp only [store', dif_pos (hstore x x.2 hx).1]
  have hEA' : ({e ∈ E | ∃ x ∈ (Sp e).subtype (· ∈ D), chamberLevel n (ch x) < -1} : Finset ι) = EA := by
    refine filter_congr fun e he => ⟨?_, ?_⟩
    · rintro ⟨x, hx, h1⟩
      exact ⟨x, mem_subtype.mp hx, h1⟩
    · rintro ⟨x, hx, h1⟩
      exact ⟨⟨x, h.inside e he hx⟩, mem_subtype.mpr hx, h1⟩
  have key := h.onCorridor.pressure_le_aux (n := n) (n₁ := n₁) (C₀ := C₀) (d := d) (M := M)
    (Bp := restrict D Bp) (Bm := restrict D Bm) (store := store') (η₀ := η₀) (H₀ := H₀) (subset_univ _)
    (fun x hx => hJ x (mem_subtype.mp hx)) hd hb hw hC₁ hu hM hMd hn₁ hn (by rwa [Fintype.card_coe])
    ((sum_le_sum fun e _ => norm_restrict_le D (k e)).trans hnorm) (restrict_isHermitian D hBp)
    (restrict_isHermitian D hBm) (supportedOn_restrict D sBp) (supportedOn_restrict D sBm)
    ((norm_restrict_le D _).trans nBp) ((norm_restrict_le D _).trans nBm) ?_ ?_ hH₀ ?_
  · rw [← map_sum, ← map_add, ← map_add, sub_sub] at key
    rw [sub_sub]
    exact (pressure_restrict_le_iff ((herE Subset.rfl).add hBm) ((herE Subset.rfl).add hBp)
      ((sE Subset.rfl).add (sJ sBm)) ((sE Subset.rfl).add (sJ sBp))).mp key
  · intro x hx y hy hxy
    have h1 := congrArg Subtype.val hxy
    rw [hst x hx, hst y hy] at h1
    exact Subtype.ext (hinj ⟨x.2, hx⟩ ⟨y.2, hy⟩ h1)
  · intro x hx
    rw [hst x hx]
    exact (hstore x x.2 hx).2
  · intro F' hF'
    rw [hEA']
    have h1 := hF (fun i => place (R := fun _ : V => Fin q) D (F' i)) fun i =>
      ⟨Separation.isHermitian_place (hF' i).1, (norm_place _).le.trans (hF' i).2.1, ?_⟩
    · have e1 : ∀ T : Op V q,
          restrict D (∑ e ∈ EA, k e - ∑ i, place (R := fun _ : V => Fin q) D (F' i) + T) =
            ∑ e ∈ EA, restrict D (k e) - ∑ i, F' i + restrict D T := fun T => by
        rw [map_add, map_sub, map_sum, map_sum]
        simp only [restrict_place]
      have sF : SupportedOn D (∑ i, place (R := fun _ : V => Fin q) D (F' i)) :=
        SupportedOn.sum fun i _ => supportedOn_place D _
      have heF : (∑ i, place (R := fun _ : V => Fin q) D (F' i)).IsHermitian :=
        EvoAux.isHermitian_sum fun i _ => Separation.isHermitian_place (hF' i).1
      rw [← e1, ← e1]
      exact (pressure_restrict_le_iff (((herE hEAE).sub heF).add hBm) (((herE hEAE).sub heF).add hBp)
        (((sE hEAE).sub sF).add (sJ sBm)) (((sE hEAE).sub sF).add (sJ sBp))).mpr h1
    · change SupportedOn _ (place (R := fun _ : V => Fin q) D (F' i))
      rw [place_eq_push]
      refine (supportedOn_push _ (hF' i).2.2).mono fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      rcases mem_union.mp hy with h2 | h2
      · obtain ⟨-, h3⟩ := mem_filter.mp h2
        exact mem_union_left _ (mem_filter.mpr ⟨y.2, h3⟩)
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp h2
        obtain ⟨-, h3⟩ := mem_filter.mp hz
        refine mem_union_right _ (mem_image.mpr ⟨z, mem_filter.mpr ⟨z.2, h3⟩, ?_⟩)
        exact (hst z h3.2).symm

end CorridorTerms

/-! ### The final form -/

/-- **The comparison of pressures for a corridor, Section 16.4, Eq. (398).** Let `K = ∑ e ∈ E, k e` be the
Hamiltonian of a corridor `D` with `n` chambers, as in `CorridorTerms`. Let `B⁺` and `B⁻` be Hermitian
operators on the terminals `J`, where the levels are below `-10`. They may act jointly on both sides of the
corridor. Let `K_A` be the sum of all terms that meet the levels below `-1`. Suppose that
`P(K_A - F₀ - F₁ + B⁻) - η₀ ≤ P(K_A - F₀ - F₁ + B⁺)` for all Hermitian operators `F₀`, `F₁` of norm at most
`M ^ (2 a + 40)`, where `Fᵢ` acts on the arm `i`: on its sites with levels in `[-10, 10]`, and on the stored
copies of its sites with levels in `[-6, 6]`. Then `P(K + B⁻) - η₀ - M⁻ᵃ ≤ P(K + B⁺)`.

* `M ≥ 2` bounds the log dimension of the corridor, the total norm of all terms, and the norms of `B⁺` and
  `B⁻`.
* `d` is at least `corridorScale q κ r₀ C₀ C₁ a`, which depends only on the constants. It bounds the strength
  `b` of the ordinary terms, the clearance `w ≤ d⁴`, and the size `log M ≤ C₀ d⁴`.
* Chambers that are not neighbors have distance `u ≥ 3 d²⁰ (r₀ + 1)`, and there are
  `n ≥ 6000 (a + 21) d³² log M` chambers.
* `store` puts the copies on sites of the corridor with levels above `10`. By `exists_corridorStore` it exists
  if there are enough such sites. -/
theorem corridor_pressure_le {q κ r₀ : ℕ} [NeZero q] {C₀ C₁ a : ℝ} (ha : 0 ≤ a) (hC₁ : 0 ≤ C₁)
    {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] {D core J : Finset V} {dst : V → V → ℕ} {ch : V → ℕ}
    {E : Finset ι} {k : ι → Op V q} {Sp : ι → Finset V} {ord : ι → Prop} [DecidablePred ord] {u n : ℕ}
    {b w d M : ℝ} (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁)
    (hd : corridorScale q κ r₀ C₀ C₁ a ≤ d) (hb : b ≤ d) (hw : w ≤ d ^ 4) (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u)
    (hM : 2 ≤ M) (hlog : Real.log M ≤ C₀ * d ^ 4) (hn : 6000 * (a + 21) * d ^ 32 * Real.log M ≤ n)
    (hdim : #D * Real.log q ≤ M) (hnorm : ∑ e ∈ E, ‖k e‖ ≤ M)
    (hJD : J ⊆ D) (hJ : ∀ x ∈ J, chamberLevel n (ch x) < -10)
    {Bp Bm : Op V q} (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian) (sBp : SupportedOn J Bp)
    (sBm : SupportedOn J Bm) (nBp : ‖Bp‖ ≤ M) (nBm : ‖Bm‖ ≤ M)
    {store : V → V} (hinj : Set.InjOn store {x | x ∈ D ∧ |chamberLevel n (ch x)| ≤ 6})
    (hstore : ∀ x ∈ D, |chamberLevel n (ch x)| ≤ 6 → store x ∈ D ∧ 10 < chamberLevel n (ch (store x)))
    {η₀ : ℝ}
    (hF : ∀ F : Bool → Op V q, (∀ i, (F i).IsHermitian ∧ ‖F i‖ ≤ M ^ (2 * a + 40) ∧
        SupportedOn (corridorFieldSites D n ch store i) (F i)) →
      pressure ((∑ e ∈ E with ∃ x ∈ Sp e, chamberLevel n (ch x) < -1, k e) - ∑ i, F i + Bm) - η₀ ≤
        pressure ((∑ e ∈ E with ∃ x ∈ Sp e, chamberLevel n (ch x) < -1, k e) - ∑ i, F i + Bp)) :
    pressure (∑ e ∈ E, k e + Bm) - η₀ - M ^ (-a) ≤ pressure (∑ e ∈ E, k e + Bp) := by
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  have hM0 : 0 < M := by linarith
  have hlog2 : 1 / 2 ≤ Real.log M := by
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_log two_pos hM
    linarith
  set n₁ := ⌈2 * (a + 20) * Real.log M⌉₊ with hn₁
  have h1 : 2 * (a + 20) * Real.log M ≤ n₁ := Nat.le_ceil _
  have h2 : (n₁ : ℝ) ≤ 2 * (a + 21) * Real.log M := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (a + 20) * Real.log M)
    linarith
  have h3 : 1 ≤ n₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have h4 : 3000 * d ^ 32 * n₁ ≤ n := by
    refine le_trans ?_ hn
    calc 3000 * d ^ 32 * n₁ ≤ 3000 * d ^ 32 * (2 * (a + 21) * Real.log M) := by gcongr
      _ = _ := by ring
  have hMd : M ≤ Real.exp (C₀ * d ^ 4) := by rwa [← Real.log_le_iff_le_exp hM0]
  have h5 := h.pressure_le_explicit hJD hJ hd1 hb hw hC₁ hu (by linarith) hMd h3 h4 hdim hnorm hBp hBm sBp
    sBm nBp nBm hinj hstore (Real.rpow_pos_of_pos hM0 _) hF
  have h6 := CorridorPressure.error_le (S := corridorConst q κ r₀ C₀ C₁) (corridorConst_pos q κ r₀ C₀ C₁)
    ha hM hd1 ((le_max_right _ _).trans hd) hlog h1
  linarith

end GibbsDepth
