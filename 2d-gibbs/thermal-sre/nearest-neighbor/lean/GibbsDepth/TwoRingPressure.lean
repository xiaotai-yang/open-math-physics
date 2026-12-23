import GibbsDepth.TwoRingScales
import GibbsDepth.TwoRingAbsorb
import GibbsDepth.TrialTree
import GibbsDepth.MainRing
import GibbsDepth.MeshTheorem

/-!
# Two rings: Proposition 13, and the main theorems with the exponent 3

This file combines the parts of the construction with two rings.

1. The trials with first squares at all marks of the main ring, `exists_two_ring_trials` in
  `TrialTree.lean`: the comparison of pressures passes from the Hamiltonians after the trials to the
  Hamiltonian of the disk.
2. The main ring for a fixed success assignment, `exists_main_comparison` in `MainRing.lean`: the comparison
  passes from the outside part with separate fields to the Hamiltonian after the trials.
3. The absorption, `TwoRings.comparison_of_openedHam` in `TwoRingAbsorb.lean`: the outside part with
  separate fields is the Hamiltonian of an opened disk with one ring of small openings.
4. The lengths of `TwoRingScales.lean`, for which `log r = O(y² log s)`.

**Results.**
* `exists_two_ring_comparison`: the comparison of pressures for a disk with two rings, in the form of
  Proposition 13.
* `exists_diskComparison_twoRing`: the same as input for the mesh, for a family of lengths with `e = 1`.
* `initialEnsemble_three`: **Theorem 2 of the paper**, for `q ≥ 2`.
* `InitialEnsemble.exists_cubicMesh`: the bound `CubicMesh` for the pitch of the mesh, for
  `depth_of_regimes`.
* `block_diameter_three`: **Corollary 1 of the paper**, with the exponent `3`. There are no open hypotheses.

**The order of the constants.** The constants `Ch`, `Cw` and `κ` depend only on the range and on `q`. The
exponents are fixed: the number of marks of a first square is a multiple of `(log s)^37`, because the main
ring needs a multiple of `d^32 log r` chambers with `d = log s`. All sizes are bounded by the power
`M = r^p` of the radius. The lower bound for `log s / (1 + b)` comes last.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open MeshData

namespace TwoRingPressure

/-- **The numerical conditions of the main ring**, for sizes that are powers of the radius `r` of the main
ring. The fields of the first squares have norm at most `cap = r₁^n`, the operators of the unsuccessful
trials at most `β`. -/
theorem sizes_le {n : ℕ} {r r₁ b β x lq : ℝ} (hr : 1000 ≤ r) (h₁ : 0 ≤ r₁) (h₁' : r₁ ≤ r) (hx : x ≤ r)
    (hb₀ : 0 ≤ b) (hb : b ≤ x) (hβ : β ≤ x * r₁) (hq : lq ≤ x) (hn : 4 ≤ n) :
    100 * r ^ 2 * lq ≤ r ^ (n + 2) ∧ 100 * r ^ 2 * b + r * r₁ ^ n + r * β + r ≤ r ^ (n + 2) := by
  have hr0 : 0 ≤ r := by linarith
  have hx0 : 0 ≤ x := hb₀.trans hb
  have e₁ : ∀ t, t ≤ x → 100 * r ^ 2 * t ≤ r ^ 4 := fun t ht => by
    calc 100 * r ^ 2 * t ≤ r * r ^ 2 * r := by
          have : t ≤ r := ht.trans hx
          have h2 : 100 * r ^ 2 * t ≤ 100 * r ^ 2 * r := mul_le_mul_of_nonneg_left this (by positivity)
          have h3 : 100 * r ^ 2 * r ≤ r * r ^ 2 * r := by gcongr; linarith
          exact h2.trans h3
      _ = r ^ 4 := by ring
  have e₂ : r ^ 4 ≤ r ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have e₃ : r ^ (n + 1) ≤ r ^ (n + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  refine ⟨((e₁ lq hq).trans e₂).trans e₃, ?_⟩
  have e₄ : r * r₁ ^ n ≤ r ^ (n + 1) := by
    calc r * r₁ ^ n ≤ r * r ^ n := by gcongr
      _ = r ^ (n + 1) := by ring
  have e₅ : r * β ≤ r ^ 4 := by
    calc r * β ≤ r * (x * r₁) := mul_le_mul_of_nonneg_left hβ hr0
      _ ≤ r * (r * r) := by gcongr
      _ = r ^ 3 := by ring
      _ ≤ r ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e₆ : r ≤ r ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  calc 100 * r ^ 2 * b + r * r₁ ^ n + r * β + r ≤ 4 * r ^ (n + 1) := by linarith [e₁ b hb]
    _ ≤ r * r ^ (n + 1) := by gcongr; linarith
    _ = r ^ (n + 2) := by ring

/-- The norms of the fields of the virtual disk. -/
theorem cap_le {m : ℕ} {r b c₁ c₂ : ℝ} (hr : 1000 ≤ r) (hb : b ≤ r) (h₁ : c₁ ≤ r ^ m) (h₂ : c₂ ≤ r ^ m)
    (hm : 1 ≤ m) : 100 * r ^ 2 * (b + c₁ + c₂) ≤ r ^ (m + 3) := by
  have e₁ : r ≤ r ^ m := le_self_pow₀ (by linarith) (by omega)
  calc 100 * r ^ 2 * (b + c₁ + c₂) ≤ 100 * r ^ 2 * (3 * r ^ m) := by gcongr; linarith
    _ = 300 * (r ^ 2 * r ^ m) := by ring
    _ ≤ r * (r ^ 2 * r ^ m) := by gcongr; linarith
    _ = r ^ (m + 3) := by ring

end TwoRingPressure

/-- **The comparison of pressures for the disks with two rings (Proposition 13 and Section 15.4)**, for the
lengths `LengthConsts.twoLengths` with `k = 37`. Two Hamiltonians on a disk have the same ordinary terms,
and they differ by operators far outside of the main ring, of norm at most `r^a`. Suppose that for every
choice of the openings, and for all separate fields of norm at most `r^p` on the arcs, the pressures of the
opened Hamiltonians are ordered up to `η₀`. Then the pressures of the two Hamiltonians are ordered up to
`η₀ + 2 r^(-a)`.

The openings are those in the middle of the outward faces of the first squares. The radius of the disk
satisfies `log r = O(y² log s)`, see `LengthConsts.exists_log_mainRadius_le`. -/
theorem exists_two_ring_comparison (ρ₀ q : ℕ) [NeZero q] :
    ∃ (Ch : ℕ) (Cw : ℝ), 1 ≤ Ch ∧ 1 ≤ Cw ∧ ∀ K : LengthConsts, 1 ≤ K.a → Ch ≤ K.Ch → Cw ≤ K.Cw →
      12 * ((ρ₀ : ℝ) + 1) ≤ K.Cv → ∀ a : ℕ, 2 ≤ a → ∃ C : ℝ, 1 ≤ C ∧
        ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀}
          (h : K.FirstGood (1 + b) G.s ρ₀) (hM : G.M = 10000) (hL : 100 * K.mainRadius 37 (1 + b) G.s ≤ L)
          (c : Site L) (h₁ : G.IsEdge c.1) (h₂ : G.IsEdge c.2), C * (1 + b) ≤ Real.log G.s →
          let S := (K.twoLengths 37 (1 + b) G h hM hL).toDiskLengths.disk c h₁ h₂
          PressureComparison (S.disk \ S.deep) (S.diskHam H)
            (fun ξ : S.Repl q ((S.r : ℝ) ^ (42 * (12 * (a + 9) + 2) + 3)) => S.openedHam H ξ.1.1 ξ.1.2)
            ((S.r : ℝ) ^ a) (2 / (S.r : ℝ) ^ a) := by
  obtain ⟨Ch, Cw, κ, hCh, hCw, hκ, trials⟩ := exists_two_ring_trials ρ₀ q
  refine ⟨Ch, Cw, hCh, hCw, fun K hKa hK₁ hK₂ hK₃ a ha => ?_⟩
  obtain ⟨C₁, hC₁, trials⟩ := trials a (37 + 1) K.a ha hKa
  obtain ⟨C₂, hC₂, main⟩ := exists_main_comparison q ρ₀ (a := 1) zero_le_one
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 12 * (a + 9) + 2 := ⟨_, rfl⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  obtain ⟨C₃, hC₃, numbers⟩ := K.exists_two_conditions 37 (C₁ + C₂ + p + (4 * a + 8))
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨C₁ + C₂ + C₃ + κ + Real.log q, by linarith, ?_⟩
  intro L _ b H G h hM hL c h₁ h₂ hs S
  have hb := Restoration.strength_nonneg H
  have hy : 1 ≤ 1 + b := by linarith
  have use : ∀ {u : ℝ}, u ≤ C₁ + C₂ + C₃ + κ + Real.log q → u * (1 + b) ≤ Real.log G.s := fun hu =>
    (mul_le_mul_of_nonneg_right hu (by linarith)).trans hs
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := numbers h (use (by linarith))
  obtain ⟨T, hT⟩ : ∃ T, T = (K.twoLengths 37 (1 + b) G h hM hL).rings c h₁ h₂ := ⟨_, rfl⟩
  -- the lengths of the two rings
  have t₁ : T.S.s = G.s := by rw [hT]; rfl
  have t₂ : T.h₁ = K.Ch * G.s := by rw [hT]; rfl
  have t₃ : T.S.w = K.firstWidth (1 + b) G.s := by rw [hT]; rfl
  have t₄ : T.N₁ = K.firstCand (1 + b) G.s := by rw [hT]; rfl
  have t₅ : T.k₁ = LengthConsts.squareMarks 37 G.s := by rw [hT]; rfl
  have t₆ : T.r₁ = K.squareRadius 37 (1 + b) G.s := by rw [hT]; rfl
  have t₇ : T.S.r = K.mainRadius 37 (1 + b) G.s := by rw [hT]; rfl
  have t₈ : T.Nt = LengthConsts.trialNumber G.s := by rw [hT]; rfl
  have t₉ : T.u₁ = K.firstGap (1 + b) G.s := by rw [hT]; rfl
  have t₁₀ : (T.K₁ : ℝ) = 2 * LengthConsts.squareMarks 37 G.s + 1 := by
    unfold TwoRings.K₁
    rw [t₅]
    push_cast
    ring
  have hS : T.S = S := by rw [hT]; rfl
  clear_value S
  subst hS
  clear hT
  have h₀ := T.lengths
  -- the size of the cells
  have hs0 : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log G.s := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hx]; exact h.one_le_log
  have hxs : x ≤ G.s := by rw [hx]; exact Real.log_le_self hs0.le
  have hlogr : 0 ≤ Real.log T.S.r := Real.log_natCast_nonneg _
  have hr₁r : T.r₁ ≤ T.S.r := by omega
  have hr1000 : (1000 : ℝ) ≤ T.S.r := by exact_mod_cast (by omega : 1000 ≤ T.S.r)
  have hr₁0 : (0 : ℝ) < T.r₁ := by exact_mod_cast (by omega : 0 < T.r₁)
  have hsr : (G.s : ℝ) ≤ T.S.r := by exact_mod_cast (by omega : G.s ≤ T.S.r)
  have hxr : x ≤ T.S.r := hxs.trans hsr
  have hbx : b ≤ x := by
    have := use (u := 1) (by linarith)
    rw [hx]
    linarith
  have hκx : κ * (1 + b) ≤ x := by rw [hx]; exact use (by linarith)
  -- multiples of the logarithm of the radius
  have mul_log : ∀ {u : ℝ}, u ≤ C₁ + C₂ + p + (4 * a + 8) →
      u * Real.log T.S.r ≤ (C₁ + C₂ + p + (4 * a + 8)) * Real.log (K.mainRadius 37 (1 + b) G.s) := by
    intro u hu
    rw [← t₇]
    exact mul_le_mul_of_nonneg_right hu hlogr
  -- the trials
  obtain ⟨B, hB, hP⟩ := trials H T (v := K.firstPrice (1 + b) G.s) hM t₁ (by rw [t₁]; exact use (by linarith))
    (by rw [t₁, t₂]; exact Nat.mul_le_mul_right _ hK₁) (by rw [t₁, t₂]; exact n₁)
    (by
      rw [t₁, t₃]
      refine le_trans ?_ h.le_width
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hK₂ (by positivity))
    (by
      rw [t₃, LengthConsts.firstPrice]
      gcongr)
    (by rw [t₁]; exact n₂) (by rw [t₁, t₄]; exact h.le_cand) (by rw [t₄]; exact h.cand_le)
    (by rw [t₁, t₁₀]; exact n₄)
    (by
      rw [t₁]
      have e₁ : Real.log T.r₁ ≤ 1 * Real.log T.S.r := by
        rw [one_mul]
        exact Real.log_le_log hr₁0 (by exact_mod_cast hr₁r)
      exact (e₁.trans (mul_log (by linarith))).trans n₅)
    (by
      rw [t₈]
      exact ((mul_log (by linarith)).trans n₅).trans (LengthConsts.le_trialNumber _))
    (by
      rw [t₆]
      exact (mul_log (by linarith)).trans n₆)
  -- the main ring after the trials, and the absorption into the virtual disk
  have hcap₀ : (0 : ℝ) ≤ (T.r₁ : ℝ) ^ (12 * (a + 9)) := by positivity
  have hβ₀ : 0 ≤ κ * (1 + b) * T.r₁ := by positivity
  obtain ⟨m₁, m₂⟩ := TwoRingPressure.sizes_le (n := 12 * (a + 9)) (r := T.S.r) (r₁ := T.r₁) (b := b)
    (β := κ * (1 + b) * T.r₁) (x := x) (lq := Real.log q) hr1000 hr₁0.le (by exact_mod_cast hr₁r) hxr hb hbx
    (mul_le_mul_of_nonneg_right hκx hr₁0.le) (by
      have := use (u := Real.log q) (by linarith)
      have h3 : Real.log q ≤ Real.log q * (1 + b) := le_mul_of_one_le_right hlq hy
      rw [hx]
      linarith) (by omega)
  rw [← hp] at m₁ m₂
  have hM2 : (2 : ℝ) ≤ (T.S.r : ℝ) ^ p := by
    have : (T.S.r : ℝ) ≤ (T.S.r : ℝ) ^ p := le_self_pow₀ (by linarith) (by omega)
    linarith
  have hlogM : Real.log ((T.S.r : ℝ) ^ p) ≤ x ^ 4 := by
    rw [Real.log_pow, hx]
    exact (mul_log (by linarith)).trans n₅
  have hlogM₀ : 0 ≤ Real.log ((T.S.r : ℝ) ^ p) := Real.log_nonneg (by linarith)
  have hmain : ∀ τ : T.Success q ((T.r₁ : ℝ) ^ (12 * (a + 9))),
      PressureComparison (T.S.disk \ T.S.deep) (T.ham τ H B)
        (fun ξ : T.S.Repl q ((T.S.r : ℝ) ^ (42 * (12 * (a + 9) + 2) + 3)) => T.S.openedHam H ξ.1.1 ξ.1.2)
        ((T.S.r : ℝ) ^ a) (1 / (T.S.r : ℝ) ^ a) := fun τ => by
    have key := main T H (cap := (T.r₁ : ℝ) ^ (12 * (a + 9))) (β := κ * (1 + b) * T.r₁) τ (B := B) (d := x)
      (M := (T.S.r : ℝ) ^ p) hB hcap₀ hβ₀ (by
        have := use (u := C₂) (by linarith)
        have h3 : C₂ ≤ C₂ * (1 + b) := le_mul_of_one_le_right (by linarith) hy
        rw [hx]
        linarith) hbx (by rw [t₃, hx]; exact n₃)
      (by
        rw [t₉, hx]
        refine le_trans ?_ n₇
        gcongr
        linarith) hM2 hlogM
      (by
        rw [t₅]
        have e₁ := LengthConsts.le_squareMarks (k := 37) h.one_le_log
        rw [← hx] at e₁
        have e₂ : C₂ ≤ x := by
          have := use (u := C₂) (by linarith)
          have h3 : C₂ ≤ C₂ * (1 + b) := le_mul_of_one_le_right (by linarith) hy
          rw [hx]
          linarith
        calc C₂ * x ^ 32 * Real.log ((T.S.r : ℝ) ^ p) ≤ x * x ^ 32 * x ^ 4 := by gcongr
          _ = 1 * x ^ 37 := by ring
          _ ≤ 1000 * x ^ 37 := by gcongr; norm_num
          _ ≤ _ := e₁) m₁ m₂
    intro B₁ B₂ i₁ i₂ s₁ s₂ b₁ b₂ η₀ hη
    have e₁ : (T.S.r : ℝ) ^ a ≤ (T.S.r : ℝ) ^ p := pow_le_pow_right₀ (by linarith) (by omega)
    have e₂ : ((T.S.r : ℝ) ^ p) ^ (2 * (1 : ℝ) + 40) = (T.S.r : ℝ) ^ (42 * p) := by
      rw [show (2 * (1 : ℝ) + 40) = ((42 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm p 42]
    have e₃ : ((T.S.r : ℝ) ^ p) ^ (-(1 : ℝ)) ≤ 1 / (T.S.r : ℝ) ^ a := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by positivity) e₁
    have key' := key B₁ B₂ i₁ i₂ s₁ s₂ (b₁.trans e₁) (b₂.trans e₁) η₀ fun F =>
      T.comparison_of_openedHam H τ (cap'' := (T.S.r : ℝ) ^ (42 * (12 * (a + 9) + 2) + 3)) (by
        rw [e₂, ← hp]
        refine TwoRingPressure.cap_le hr1000 (hbx.trans hxr) ?_ le_rfl (by omega)
        calc (T.r₁ : ℝ) ^ (12 * (a + 9)) ≤ (T.S.r : ℝ) ^ (12 * (a + 9)) :=
              pow_le_pow_left₀ hr₁0.le (by exact_mod_cast hr₁r) _
          _ ≤ (T.S.r : ℝ) ^ (42 * p) := pow_le_pow_right₀ (by linarith) (by omega)) Reg.pressure hη F
    linarith
  have h2 : 2 / (T.S.r : ℝ) ^ a = 1 / (T.S.r : ℝ) ^ a + 1 / (T.S.r : ℝ) ^ a := by ring
  rw [h2]
  exact hP.trans hmain

/-- **The comparison of pressures at the disks for two rings**, for a family of lengths with `e = 1`. -/
theorem exists_diskComparison_twoRing (q r₀ : ℕ) [NeZero q] :
    ∃ (F : LengthFamily r₀ 1) (p : ℕ), DiskComparison F q p := by
  obtain ⟨Ch, Cw, h1, h2, h⟩ := exists_two_ring_comparison r₀ q
  have h3 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  obtain ⟨K, hK, e1, e2, e3⟩ : ∃ K : LengthConsts, 1 ≤ K.a ∧ Ch ≤ K.Ch ∧ Cw ≤ K.Cw ∧
      12 * ((r₀ : ℝ) + 1) ≤ K.Cv :=
    ⟨⟨1, Ch, Cw, 12 * ((r₀ : ℝ) + 1), h1, h2, by linarith⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  obtain ⟨C, hC, h⟩ := h K hK e1 e2 e3 5 (by norm_num)
  obtain ⟨F, hF⟩ := K.exists_twoRing r₀ 37
  refine ⟨F, 42 * (12 * (5 + 9) + 2) + 3, C, ?_⟩
  intro L _ b H G A hy hs hM hL hs' hA v
  obtain ⟨hG, hL', e4⟩ := hF (1 + b) G hy hs hM hL
  have h4 := h H hG hM hL' (A.center v) (A.isEdge_start v.1) (A.isEdge_start v.2) hs'
  rw [← e4, ← hA] at h4
  have h5 : PressureComparison ((A.dsk v).disk \ (A.dsk v).deep) ((A.dsk v).diskHam H)
      (fun ξ : (A.dsk v).Repl q ((A.r : ℝ) ^ (42 * (12 * (5 + 9) + 2) + 3)) =>
        (A.dsk v).openedHam H ξ.1.1 ξ.1.2) ((A.r : ℝ) ^ 5) (2 / (A.r : ℝ) ^ 5) := h4
  clear h4
  have hr : (1000 : ℝ) ≤ A.r := by
    have := A.toDiskLengths.scales
    have := A.band_lengths
    exact_mod_cast (by omega : 1000 ≤ A.r)
  have h6 : 2 / (A.r : ℝ) ^ 5 ≤ 1 / 10 ^ 8 / (8 * 10 ^ 4) := by
    calc 2 / (A.r : ℝ) ^ 5 ≤ 2 / 1000 ^ 5 := by gcongr
      _ ≤ _ := by norm_num
  exact h5.mono (Z' := (A.dsk v).disk \ (A.dsk v).deep) Subset.rfl
    (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 5)) h6

/-- **The two passes on the mesh with two rings**, for spins of dimension `q ≥ 2` and any range `r₀`. -/
theorem meshPasses_two (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) : MeshPasses q r₀ 1 := by
  obtain ⟨F, p, h⟩ := exists_diskComparison_twoRing q r₀
  exact meshPasses_of_comparison hq h

/-- **Theorem 2 of the paper**, with the exponent `3`, for spins of dimension `q ≥ 2`. -/
theorem initialEnsemble_three (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) : InitialEnsemble q r₀ 3 := by
  have h : InitialEnsemble q r₀ (2 + 1) := initialEnsemble_of_passes (meshPasses_two q r₀ hq)
  rwa [show 2 + 1 = 3 from rfl] at h

/-- **The cubic mesh.** The pitch `m` of the mesh in Theorem 2 with the exponent `3` satisfies the bound
`CubicMesh`, `1 ≤ m ≤ exp (C (1 + βJ)³)`, that `depth_of_regimes` needs. The other properties of the mesh
are those of `InitialEnsemble`. -/
theorem InitialEnsemble.exists_cubicMesh {q r₀ : ℕ} [NeZero q] (h : InitialEnsemble q r₀ 3) :
    ∃ k₀ c₁ : ℕ, ∀ (a : ℕ) (C₀ : ℝ), ∃ (c₃ : ℕ) (m s : ℝ → ℕ), CubicMesh (fun y => (m y : ℝ)) ∧
      (∀ y : ℝ, 1 ≤ y → C₀ * y ≤ Real.log (s y) ∧ s y ≤ m y ∧ a ≤ m y ∧
        (a : ℝ) * Real.log (m y) ≤ s y * Real.log (s y)) ∧
      ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = 10000 →
        G.s = s (1 + b) → m (1 + b) ^ c₃ ≤ L →
          BranchSum k₀ (m (1 + b) ^ c₁) (((m (1 + b) : ℕ) : ℝ) ^ a)⁻¹
            (gprod (G.initLayers H).flatten * (gprod (G.initLayers H).flatten)ᴴ) := by
  obtain ⟨k₀, c₁, h⟩ := h
  refine ⟨k₀, c₁, fun a C₀ => ?_⟩
  obtain ⟨c₃, C₂, m, s, h₁, h₂⟩ := h a (max C₀ 1)
  refine ⟨c₃, m, s, ⟨max C₂ 1, lt_max_of_lt_right one_pos, fun y hy => ⟨?_, ?_⟩⟩, fun y hy => ?_, h₂⟩
  · -- the cells are not empty
    obtain ⟨g₁, g₂, -⟩ := h₁ y hy
    have g₃ : 1 ≤ Real.log (s y) := by
      have : 1 * y ≤ max C₀ 1 * y := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      linarith
    have g₄ : 1 ≤ s y := by
      by_contra g₄
      rw [show s y = 0 by omega, Nat.cast_zero, Real.log_zero] at g₃
      linarith
    exact (Nat.one_le_cast (α := ℝ)).mpr (g₄.trans g₂)
  · refine (h₁ y hy).2.2.2.1.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · obtain ⟨g₁, g₂, g₃, -, g₅⟩ := h₁ y hy
    exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans g₁, g₂, g₃, g₅⟩

/-- **Corollary 1 of the paper**, with the exponent `3`. -/
theorem block_diameter_three (q r₀ : ℕ) [NeZero q] : BlockDiameterTheorem q r₀ 3 := by
  have h : BlockDiameterTheorem q r₀ (2 + 1) := blockDiameter_of_passes fun hq => meshPasses_two q r₀ hq
  rwa [show 2 + 1 = 3 from rfl] at h

end GibbsDepth
