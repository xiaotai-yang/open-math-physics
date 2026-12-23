import GibbsDepth.SeparationTwoNear
import GibbsDepth.RingPressure

/-!
# The first ring of the two-ring construction (Proposition 12, Sections 14.1-14.6)

The first ring removes the interior of a disk with constant accuracy, or with the accuracy `(log s)^{-a}`
for any fixed `a`. In comparison with the ring in `GibbsDepth.RingPressure` it has few marks and small
openings. Write `x = log s` for the size `s` of the cells and `y = 1 + b`.

* The number of marks is at most a power of `x`.
* The openings have the radius `w`, a multiple of `y x` instead of `y x²`. A trial has the cost `y w`, so
  `log r = O(y² x)` for the radius `r` of the ring. This is Eq. (341), and it is the reason for the cubic
  exponent.

## Two near sets

The sweep and the strip next to the overlap use the ends of the sectors with different accuracies, see
`GibbsDepth.SeparationTwoNear`.

* **The sweep.** The sites within `x^10` of the centers of the openings are near. Their log dimension is a
  power of `x`, so a multiple of `log x` full steps suffices. One of these steps has the gap `w / log x` at
  the ends. The Markov error is `e^{-c w / (y log x)}`, which is smaller than every fixed power of `1 / x`.
* **The strip.** All sites within `400 hmax` are near. Their number is a power of `s`. But here the belts
  have the full width, so the Markov error at the ends is `e^{-c w / y}`, a large power of `1 / s` if the
  constant `Cw` of the openings is large.

## The order of the constants

1. `Ch` for the width of the band and `Cw` for the openings depend only on the range `ρ₀` and on `q`. The
  first one comes from the margin of the reference states and the second one from the strip.
2. The exponents `a` of the accuracy, `k` of the number of marks and `e` of the trials are arbitrary.
3. The numbers of steps are `n₁ = ⌈6 (a + 9) log r⌉` and `n₂ = ⌈2 (2 k + a + 24) log x⌉`.
4. The lower bound `C` for `log s / (1 + b)` comes last. The marks enter only through powers of `x`.

## Main results

* `HeightTerms.pressure_le_twoNear`, `RingTerms.pressure_le_twoNear`: the comparison for terms with heights
  and for a fixed choice of the openings, with two near sets.
* `RingData.pressure_le_of_successes`: the reduction by trials for any comparison with fixed openings.
* `RingData.pressure_le_explicit_twoNear`: the comparison for one ring with explicit errors.
* `exists_first_ring_comparison`: **the comparison for the first ring**, for any `RingData` and any disk
  with at most `r⁴` sites.
* `exists_first_disk_comparison`: the same for a disk of the mesh, in the form of the hypothesis of
  `exists_order_disk`.
* `LengthConsts.FirstGood`, `LengthConsts.exists_firstGood`, `LengthConsts.exists_log_firstRadius_le`: the
  lengths of the first ring and the bound `log r ≤ C y² log s`.
* `exists_first_mesh_comparison`: the comparison for these lengths. There all numerical conditions are
  verified, so they can be satisfied. Every face has at least `(log s)^k` marks for a prescribed `k`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Two near sets for terms with heights -/

open Reg RingMarkov in
/-- **The separation theorem for terms with levels and heights, with two near sets.** This is
`HeightTerms.pressure_le` with the errors of `pressure_le_of_gaps_twoNear_of_reference`. The same terms are
described twice: with the small near set `Nr` of the sweep, outside of which the heights are at least `h`,
and with the near set `Nr'` of the strip, outside of which they are at least `h'`. The Markov errors are
computed from the heights. The level gaps are `1 / (3 n₁)` and `1 / (3 n₂)` in the sweep, and one for the
strip. -/
theorem HeightTerms.pressure_le_twoNear {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥]
    {q : ℕ} [NeZero q] {ι : Type*} {g : Sectors W 𝒥} {dst : W → W → ℕ} {ht : W → ℝ} {Nr Nr' : Finset W}
    {E : Finset ι} {k : ι → Op W q} {Sp : ι → Finset W} {ord : ι → Prop} [DecidablePred ord]
    {κ r₀ n₁ n₂ : ℕ} {b w h h' : ℝ} (H : HeightTerms g dst ht Nr E k Sp ord κ r₀ b w h)
    (H' : HeightTerms g dst ht Nr' E k Sp ord κ r₀ b w h') {Bp Bm : Op W q} (hBp : Bp.IsHermitian)
    (hBm : Bm.IsHermitian) {J : Finset W} (sBp : SupportedOn J Bp) (sBm : SupportedOn J Bm)
    (hJ : ∀ x ∈ J, g.lev x < -10) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hw : 6 * n₂ * r₀ < w)
    (hh₁ : 6 * n₁ * r₀ < h) (hh₂ : 6 * n₂ * r₀ < h) (hh' : 2 * r₀ < h') {Λ Λ₀ Λₛ Λ₁ : ℝ} (s1 : 1 ≤ Λₛ)
    (s2 : Λₛ ≤ Λ) (hNr : #Nr * Real.log q ≤ Λₛ) (hq : Real.log q ≤ Λₛ) (t1 : 1 ≤ Λ₀) (t2 : Λ₀ ≤ Λ)
    (hNr' : #Nr' * Real.log q ≤ Λ₀) (hq' : Real.log q ≤ Λ₀) (h5 : 1 ≤ Λ₁) (h6 : Λ₁ ≤ Λ)
    (h7 : (Fintype.card 𝒥 : ℝ) ≤ Λ₁) (hdim : Fintype.card W * Real.log q ≤ Λ)
    (hnp : ∑ e ∈ E, ‖k e‖ + ‖Bp‖ ≤ Λ) (hnm : ∑ e ∈ E, ‖k e‖ + ‖Bm‖ ≤ Λ) {M Q D₀ : Finset W}
    (hMC : M ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q) (hQD : Q ∩ Nr' ⊆ D₀)
    (hQ : ∀ x ∈ Q, g.lev x ≤ 2) {ℓ : Op g.C q} {ℓM : Op M q} {κ₀ : Type*} [Fintype κ₀]
    {T : κ₀ → Matrix (Word g.C q) (Word M q) ℂ} {ε ε₀ ε₀' π₀ π₀' : ℝ}
    (hε₀ : markovError q κ r₀ b #Nr (Fintype.card W) (1 / (3 * n₂)) w h ≤ ε₀)
    (hε₀' : markovError q κ r₀ b 0 (Fintype.card W) (min (1 / (3 * n₁)) (1 / (3 * n₂))) h h ≤ ε₀')
    (hπ₀ : markovError q κ r₀ b #Nr' (Fintype.card W) 1 w h' ≤ π₀)
    (hπ₀' : markovError q κ r₀ b 0 (Fintype.card W) 1 h' h' ≤ π₀')
    (o1 : ε₀ ≤ 1) (o2 : ε₀' ≤ 1) (o3 : π₀ ≤ 1) (o4 : π₀' ≤ 1)
    (hs : StripReference (R := fun _ : W => Fin q) hMC (hJQ.trans hQM) D₀
      (restrict g.C (∑ e ∈ E with ¬ ∃ x ∈ Sp e, g.lev x < -1, k e)) ℓ ℓM T ε Λ Λ₀) {η₀ H₀ : ℝ}
    (hH₀ : 0 < H₀)
    (hF : ∀ P : ∀ i, Matrix (Reg.Part (Doubled fun _ : W => Fin q) (g.fieldRegs i))
        (Reg.Part (Doubled fun _ : W => Fin q) (g.fieldRegs i)) ℂ,
      (∀ i, (P i).IsHermitian ∧ ‖P i‖ ≤ H₀) →
      Reg.pressure (g.replaced (S := fun _ : W => Fin q)
          (restrict g.A (∑ e ∈ E with ∃ x ∈ Sp e, g.lev x < -1, k e + Bm)) P) - η₀ ≤
        Reg.pressure (g.replaced (S := fun _ : W => Fin q)
          (restrict g.A (∑ e ∈ E with ∃ x ∈ Sp e, g.lev x < -1, k e + Bp)) P)) :
    Reg.pressure (∑ e ∈ E, k e + Bm) - η₀ - π₀ -
      16000 * (2 * Λ * √ε + Λ₁ * ((Λ / 2 ^ n₁ + Λₛ) / 2 ^ n₂) +
        Λ₁ * Λₛ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * π₀ ^ (1 / 112000 : ℝ) +
        Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + π₀' ^ (1 / 112000 : ℝ) + 1 / √H₀)) ≤
      Reg.pressure (∑ e ∈ E, k e + Bp) := by
  classical
  have hb := H.terms.nonneg
  have hr0 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hn₁' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hn₂' : (1 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
  have hw0 : 0 ≤ w := H.low_nonneg
  have hh0 : 0 ≤ h := le_trans (by positivity) hh₁.le
  have d1 : (1 : ℝ) / (3 * n₁) ≤ 1 := MarkovShields.one_div_three_mul_le n₁
  have d2 : (1 : ℝ) / (3 * n₂) ≤ 1 := MarkovShields.one_div_three_mul_le n₂
  have p1 : (0 : ℝ) < 1 / (3 * n₁) := by positivity
  have p2 : (0 : ℝ) < 1 / (3 * n₂) := by positivity
  set d := min (1 / (3 * (n₁ : ℝ))) (1 / (3 * n₂)) with hd
  have p3 : 0 < d := lt_min p1 p2
  have d3 : d ≤ 1 := (min_le_left _ _).trans d1
  have sep : ∀ {n : ℕ} {t : ℝ}, (1 : ℝ) ≤ n → 6 * n * r₀ < t → 2 * r₀ < 1 / (3 * (n : ℝ)) * t :=
    fun {n t} hn ht => by
      have hn0 : (0 : ℝ) < 3 * n := by linarith
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hn0]
      linarith
  have sepd : 2 * r₀ < d * h := by
    rcases min_choice (1 / (3 * (n₁ : ℝ))) (1 / (3 * n₂)) with h3 | h3
    · rw [hd, h3]; exact sep hn₁' hh₁
    · rw [hd, h3]; exact sep hn₂' hh₂
  have hw1 : 2 * r₀ < w := by nlinarith
  -- the terms on both sides
  set EA : Finset ι := {e ∈ E | ∃ x ∈ Sp e, g.lev x < -1} with hEA
  set EC : Finset ι := {e ∈ E | ¬ ∃ x ∈ Sp e, g.lev x < -1} with hEC
  have hEAE : EA ⊆ E := filter_subset _ _
  have hECE : EC ⊆ E := filter_subset _ _
  have hsum : ∑ e ∈ EA, k e + ∑ e ∈ EC, k e = ∑ e ∈ E, k e := sum_filter_add_sum_filter_not _ _ _
  have low : ∀ e ∈ EA, ∀ y ∈ Sp e, g.lev y ≤ 1 := fun e he y hy => by
    obtain ⟨he, x, hx, hxl⟩ := mem_filter.mp he
    by_cases ho : ord e
    · by_contra h3
      have h4 := H.overlap y x (not_le.mp h3) hxl
      have h5 : (dst y x : ℝ) ≤ r₀ := by exact_mod_cast H.terms.diam e he ho y hy x hx
      linarith [H.low y]
    · linarith [H.large e he ho y hy]
  have sA : SupportedOn g.A (∑ e ∈ EA, k e) := SupportedOn.sum fun e he =>
    (H.terms.supp e (hEAE he)).mono fun y hy => Sectors.mem_A.mpr (low e he y hy)
  have sC : SupportedOn g.C (∑ e ∈ EC, k e) := SupportedOn.sum fun e he => by
    obtain ⟨he, h3⟩ := mem_filter.mp he
    refine (H.terms.supp e he).mono fun y hy => Sectors.mem_C.mpr ?_
    by_contra h4
    exact h3 ⟨y, hy, not_le.mp h4⟩
  have hJA : J ⊆ g.A := fun x hx => Sectors.mem_A.mpr ((hJ x hx).le.trans (by norm_num))
  have herA : (∑ e ∈ EA, k e).IsHermitian := EvoAux.isHermitian_sum fun e he => H.terms.herm e (hEAE he)
  have herC : (∑ e ∈ EC, k e).IsHermitian := EvoAux.isHermitian_sum fun e he => H.terms.herm e (hECE he)
  have pAC : ∀ {B : Op W q}, SupportedOn J B →
      place (R := fun _ : W => Fin q) g.A (restrict g.A (∑ e ∈ EA, k e + B)) +
        place (R := fun _ : W => Fin q) g.C (restrict g.C (∑ e ∈ EC, k e)) = ∑ e ∈ E, k e + B := fun hB => by
    rw [place_restrict (sA.add (hB.mono hJA)), place_restrict sC, ← hsum]; abel
  -- the sizes
  have nA : ∀ {B : Op W q}, ∑ e ∈ E, ‖k e‖ + ‖B‖ ≤ Λ → ‖restrict g.A (∑ e ∈ EA, k e + B)‖ ≤ Λ := fun hB => by
    refine (norm_restrict_le _ _).trans ((norm_add_le _ _).trans (le_trans ?_ hB))
    gcongr
    exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg hEAE fun _ _ _ => norm_nonneg _)
  have nC : ‖restrict g.C (∑ e ∈ EC, k e)‖ ≤ Λ := by
    refine (norm_restrict_le _ _).trans ((norm_sum_le _ _).trans (le_trans ?_ hnp))
    exact (sum_le_sum_of_subset_of_nonneg hECE fun _ _ _ => norm_nonneg _).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  -- the Markov bounds
  have Hm := H.addLarge hBm sBm hJ
  have Hm' := H'.addLarge hBm sBm hJ
  have Hp' := H'.addLarge hBp sBp hJ
  have hn0 : (0 : ℝ) ≤ #Nr := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  have hgibbs : g.gibbs (S := fun _ : W => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bm))
      (restrict g.C (∑ e ∈ EC, k e)) = gibbsState (∑ e ∈ E, k e + Bm) := by
    rw [Sectors.gibbs, pAC sBm]
  have hK := (sum_addLarge E k Bm).symm
  have hC10 : ∀ x ∈ g.C, -10 ≤ g.lev x := fun x hx => by linarith [Sectors.mem_C.mp hx]
  have hVC : g.V ⊆ g.C := fun x hx => by rw [Sectors.mem_V] at hx; rw [Sectors.mem_C]; linarith
  have hover : ∀ x ∈ g.V, ∀ y ∉ g.C, 1 * ht x ≤ 2 * dst x y := fun x hx y hy => by
    have h3 := H.overlap x y (Sectors.mem_V.mp hx) (not_le.mp fun h4 => hy (Sectors.mem_C.mpr h4))
    have h4 := hw0.trans (H.low x)
    linarith
  have hUV : bufferInfo (g.gibbs (S := fun _ : W => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bm))
      (restrict g.C (∑ e ∈ EC, k e))) g.V g.C ≤ ε₀ := by
    rw [hgibbs]
    refine (Hm.bufferInfo_le hVC hC10 zero_le_one (fun x _ => H.low x) (by linarith) hover hK).trans
      (le_trans ?_ hε₀)
    refine markovError_mono q κ r₀ hb (Nat.cast_nonneg _) hm0 ?_ le_rfl ?_ ?_
    · exact_mod_cast card_le_card inter_subset_right
    · exact mul_le_mul_of_nonneg_right d2 hw0
    · exact mul_le_mul_of_nonneg_right d2 hh0
  have hfar : ∀ {N : Finset W}, Disjoint N Nr → ((#(N ∩ Nr) : ℕ) : ℝ) = 0 := fun hN => by
    rw [disjoint_iff_inter_eq_empty.mp hN, card_empty, Nat.cast_zero]
  have hht : ∀ {N : Finset W}, Disjoint N Nr → ∀ x ∈ N, h ≤ ht x := fun hN x hx =>
    H.far x (Finset.disjoint_left.mp hN hx)
  have hUV' : bufferInfo (g.gibbs (S := fun _ : W => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bm))
      (restrict g.C (∑ e ∈ EC, k e))) (g.V \ Nr) g.C ≤ ε₀' := by
    rw [hgibbs]
    refine (Hm.bufferInfo_le (sdiff_subset.trans hVC) hC10 zero_le_one (hht sdiff_disjoint) ?_
      (fun x hx => hover x (mem_sdiff.mp hx).1) hK).trans (le_trans ?_ hε₀')
    · have := mul_le_mul_of_nonneg_right d3 hh0
      linarith
    · rw [hfar sdiff_disjoint]
      exact markovError_mono q κ r₀ hb le_rfl hm0 le_rfl le_rfl (mul_le_mul_of_nonneg_right d3 hh0)
        (mul_le_mul_of_nonneg_right d3 hh0)
  have hblock : ∀ {i : 𝒥} {N' : Finset W}, N' ⊆ g.block i (-10) 20 → ∀ x ∈ N', -10 ≤ g.lev x ∧ g.lev x ≤ 20 :=
    fun hN x hx => (Sectors.mem_block.mp (hN hx)).2
  -- the comparison for the separate fields
  have hn0' : (0 : ℝ) ≤ #Nr' := Nat.cast_nonneg _
  have hh0' : 0 ≤ h' := le_trans (by positivity) hh'.le
  have hcomp : g.Comparison (S := fun _ : W => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bp))
      (restrict g.A (∑ e ∈ EA, k e + Bm)) (restrict g.C (∑ e ∈ EC, k e)) π₀ η₀ H₀ Λ :=
  { Kp_herm := restrict_isHermitian _ (herA.add hBp)
    Km_herm := restrict_isHermitian _ (herA.add hBm)
    Kc_herm := restrict_isHermitian _ herC
    joint := (Hp'.compatiblePressure hw1 (restrict_isHermitian _ (herA.add hBp)) (restrict_isHermitian _ herC)
      ((pAC sBp).trans (sum_addLarge E k Bp).symm)).mono hπ₀
    fields := hF
    field_pos := hH₀
    one_le := s1.trans s2
    dim_le := by simpa only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul] using hdim
    card_le := h7.trans h6
    Kp_le := nA hnp
    Km_le := nA hnm
    Kc_le := nC }
  have key := pressure_le_of_gaps_twoNear_of_reference (n₁ := n₁) (n₂ := n₂) (Nr := Nr) (Nr' := Nr')
    (ε₀ := ε₀) (ε₀' := ε₀') (π₀ := π₀) (π₀' := π₀') hcomp s1 s2
    (by simpa only [Fintype.card_fin, sum_const, nsmul_eq_mul] using hNr)
    (fun _ => by simpa only [Fintype.card_fin] using hq) h5 h6 h7 hUV hUV'
    (fun i N N' hN hN' hgap => by
      rw [hgibbs]
      refine (Hm.bufferInfo_le hN (fun x hx => (hblock hN' x hx).1) p2.le (fun x _ => H.low x)
        (sep hn₂' hw) (fun x hx y hy => H.sector x y _ d2 (hblock hN' x (hN hx)).1 (hblock hN' x (hN hx)).2
          (hgap x hx y hy)) hK).trans (le_trans ?_ hε₀)
      refine markovError_mono q κ r₀ hb (Nat.cast_nonneg _) hm0 ?_ le_rfl le_rfl le_rfl
      exact_mod_cast card_le_card inter_subset_right)
    (fun i N N' hN hN' hd' hgap => by
      rw [hgibbs]
      have h3 := Hm.bufferInfo_le hN (fun x hx => (hblock hN' x hx).1) p3.le (hht hd') sepd
        (fun x hx y hy => H.sector x y _ d3 (hblock hN' x (hN hx)).1 (hblock hN' x (hN hx)).2
          (hgap x hx y hy)) hK
      rw [hfar hd'] at h3
      exact h3.trans hε₀')
    o1 o2 t1 t2 (by simpa only [Fintype.card_fin, sum_const, nsmul_eq_mul] using hNr')
    (fun _ => by simpa only [Fintype.card_fin] using hq')
    (fun i N N' hN hN' hgap => by
      rw [hgibbs]
      refine (Hm'.bufferInfo_le hN (fun x hx => (hblock hN' x hx).1) zero_le_one (fun x _ => H.low x)
        (by linarith) (fun x hx y hy => H.sector x y _ le_rfl (hblock hN' x (hN hx)).1
          (hblock hN' x (hN hx)).2 (hgap x hx y hy)) hK).trans (le_trans ?_ hπ₀)
      refine markovError_mono q κ r₀ hb (Nat.cast_nonneg _) hm0 ?_ le_rfl le_rfl le_rfl
      exact_mod_cast card_le_card inter_subset_right)
    (fun i N N' hN hN' hd' hgap => by
      rw [hgibbs]
      have h3 := Hm'.bufferInfo_le hN (fun x hx => (hblock hN' x hx).1) zero_le_one
        (fun x hx => H'.far x (Finset.disjoint_left.mp hd' hx)) (by linarith)
        (fun x hx y hy => H.sector x y _ le_rfl (hblock hN' x (hN hx)).1 (hblock hN' x (hN hx)).2
          (hgap x hx y hy)) hK
      have h4 : ((#(N ∩ Nr') : ℕ) : ℝ) = 0 := by
        rw [disjoint_iff_inter_eq_empty.mp hd', card_empty, Nat.cast_zero]
      rw [h4] at h3
      exact h3.trans hπ₀')
    ((markovError_nonneg q κ r₀ hn0' hm0 _ _ _).trans hπ₀) o3
    ((markovError_nonneg q κ r₀ le_rfl hm0 _ _ _).trans hπ₀') o4
    hMC hJQ hQM hDQ hQD hQ hs
  rw [pAC sBm, pAC sBp] at key
  exact key

section Part2
open Reg

/-! ### The comparison for a fixed choice of the openings -/

namespace RingData
variable {L : ℕ} (R : RingData L) (σ : R.Choice) (D : Finset (Site L))

/-- The near sites of the sweep: those within `Z` of the centers of the openings. -/
def sweepSites (Z : ℕ) : Finset D := {x | R.z σ x ≤ Z}

/-- A bound for the number of sites within `Z` of the centers of the openings. -/
def sweepCount (Z : ℕ) : ℕ := 4 * R.K * (2 * Z + 1) ^ 2

end RingData

namespace RingTerms
open RingData RingMarkov

variable {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q ρ₀ b} {R : RingData L} {σ : R.Choice}
  {D : Finset (Site L)} {F : Finset (Finset (Site L))} {κ : Type*} [Fintype κ] {Φ : κ → Op (Site L) q}
  {Λ : κ → Finset (Site L)}

local notation "gR" => RingData.ringSectors R σ D

theorem card_sweep_le {Z : ℕ} : #(R.sweepSites σ D Z) ≤ R.sweepCount Z := by
  have h1 : #((R.sweepSites σ D Z).map (incl D)) ≤ #{p : Site L | R.z σ p ≤ Z} := card_le_card fun p hp => by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
    exact (mem_filter_univ _).mpr ((mem_filter_univ x).mp hx)
  rw [card_map] at h1
  exact h1.trans (R.card_z_le σ Z)

/-- **The terms with levels and heights, for the near sites of the sweep.** -/
theorem heightTerms_near (h : RingTerms H R σ D F Φ Λ) (hw : (200 * ρ₀ : ℕ) < R.w) {Z : ℕ}
    (hZ : Z ≤ 400 * R.hmax) :
    HeightTerms (R.ringSectors σ D) (fun x y : D => Site.dist x.1 y.1) (fun x => R.H σ x) (R.sweepSites σ D Z)
      (F.disjSum univ) (tm H D Φ) (sp D Λ) (onLeft (ι' := κ) fun _ => True) ((2 * ρ₀ + 1) ^ 2) ρ₀ b
      (R.w / 200) (Z / 400) :=
  { h.heightTerms hw with
    far := fun x hx => by
      have h1 : ¬ R.z σ x ≤ Z := fun h2 => hx ((mem_filter_univ x).mpr h2)
      have h2 : (Z : ℝ) ≤ R.z σ x := by exact_mod_cast (not_le.mp h1).le
      have h3 : (Z : ℝ) ≤ 400 * R.hmax := by exact_mod_cast hZ
      have h4 : (0 : ℝ) ≤ R.w := Nat.cast_nonneg _
      refine le_min ?_ ?_ <;> linarith }

variable [NeZero q]

/-- **The strip next to the overlap and its reference state.** The set `M` is the `m`-neighborhood of the
overlap in the annulus, `D₀` is its part within `401 hmax` of the centers of the openings, and `Q` its part
of level at most two. -/
theorem exists_strip (h : RingTerms H R σ D F Φ Λ) {m : ℕ} (hm : 2 * m ≤ R.hmax) {nC εr cs : ℝ}
    (href : HasReference H m nC εr cs) (hnC : 9 * (R.r : ℝ) ^ 2 ≤ nC) (hcs : 0 ≤ cs) {Λs Λ₀ : ℝ}
    (hnear' : cs * (R.nearCount + 1) ≤ Λ₀) (hC : cs * (9 * (R.r : ℝ) ^ 2 + 1) ≤ Λs) :
    ∃ (M Q D₀ : Finset D) (hMC : M ⊆ (gR).C) (hJQ : (gR).A ∩ (gR).C ⊆ Q) (hQM : Q ⊆ M),
      M \ D₀ ⊆ Q ∧ Q ∩ R.nearSites σ D ⊆ D₀ ∧ (∀ x ∈ Q, (gR).lev x ≤ 2) ∧
      ∃ (κ₀ : Type) (_ : Fintype κ₀) (ℓ : Op (gR).C q) (ℓM : Op M q)
        (T : κ₀ → Matrix (Word (gR).C q) (Word M q) ℂ),
        StripReference (R := fun _ : D => Fin q) hMC (hJQ.trans hQM) D₀ (restrict (gR).C
          (∑ e ∈ F.disjSum univ with ¬ ∃ x ∈ sp D Λ e, (gR).lev x < -1, tm H D Φ e)) ℓ ℓM T εr Λs Λ₀ := by
  classical
  have hmp := R.hmax_pos
  -- the regions
  set M : Finset D := {y ∈ (gR).C | ∃ x ∈ (gR).A ∩ (gR).C, Site.dist x.1 y.1 ≤ m} with hMdef
  set Q : Finset D := {y ∈ M | R.slev σ y ≤ 2} with hQdef
  set D₀ : Finset D := {y ∈ M | R.z σ y ≤ 401 * R.hmax} with hD₀def
  have hMC : M ⊆ (gR).C := filter_subset _ _
  have hQM : Q ⊆ M := filter_subset _ _
  have hD₀M : D₀ ⊆ M := filter_subset _ _
  have hJQ : (gR).A ∩ (gR).C ⊆ Q := fun x hx => by
    have h3 : R.slev σ x ≤ 1 := Sectors.mem_A.mp (mem_inter.mp hx).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hx).2, x, hx, ?_⟩, by linarith⟩
    rw [Site.dist_self]
    exact Nat.zero_le _
  have hm' : 2 * (m : ℝ) ≤ R.hmax := by exact_mod_cast hm
  have hDQ : M \ D₀ ⊆ Q := fun y hy => by
    obtain ⟨hyM, hyD⟩ := mem_sdiff.mp hy
    refine mem_filter.mpr ⟨hyM, ?_⟩
    obtain ⟨-, x, hx, hd⟩ := mem_filter.mp hyM
    have hzy : 401 * R.hmax < R.z σ y := not_le.mp fun h3 => hyD (mem_filter.mpr ⟨hyM, h3⟩)
    have h3 : R.slev σ x ≤ 1 := Sectors.mem_A.mp (mem_inter.mp hx).1
    have h4 : -1 ≤ R.slev σ x := Sectors.mem_C.mp (mem_inter.mp hx).2
    have hd' : (Site.dist x.1 y.1 : ℝ) ≤ m := by exact_mod_cast hd
    have h6 := abs_le.mp (abs_v_sub_le_dist σ x.1 y.1)
    have hzx : 400 * R.hmax ≤ R.w + R.z σ x := by
      have h7 := R.z_le_add σ y.1 x.1
      have h8 := supDist_le_dist y.1 x.1
      rw [Site.dist_comm] at h8
      omega
    have hHx := H_eq_hmax hzx
    have hHy : R.H σ y = R.hmax := H_eq_hmax (by omega)
    rcases le_or_gt (R.lev σ x) (R.innerLev σ x) with h7 | h7
    · rw [slev_of_le h7] at h3
      have h8 : R.v σ x ≤ R.hmax := by
        rw [v_eq_lev_mul (h.occ x x.2), hHx]
        nlinarith
      have h9 : R.lev σ y ≤ 2 := by
        rw [lev_of_occ (h.occ y y.2), hHy, div_le_iff₀ hmp]
        linarith
      exact slev_le_lev.trans h9
    · rw [slev_of_lt h7] at h3
      have h8 := v_eq_inn (R := R) (σ := σ) (p := x.1)
      have h9 := v_eq_inn (R := R) (σ := σ) (p := y.1)
      have h10 : R.innerLev σ y ≤ 2 := by
        by_contra h11
        have h11 := not_le.mp h11
        nlinarith
      exact slev_le_inn.trans h10
  have hQD : Q ∩ R.nearSites σ D ⊆ D₀ := fun y hy => by
    obtain ⟨h3, h4⟩ := mem_inter.mp hy
    have h5 : R.z σ y ≤ 400 * R.hmax := (mem_filter_univ y).mp h4
    exact mem_filter.mpr ⟨hQM h3, by omega⟩
  -- the reference state
  set X : Op (Site L) q := ∑ Z ∈ ringTerms R σ F, H.term Z with hX
  have hZC : ∀ Z ∈ ringTerms R σ F, Z ⊆ (gR).C.map (incl D) := fun Z hZ p hp => by
    obtain ⟨h3, h4⟩ := mem_filter.mp hZ
    refine mem_map.mpr ⟨⟨p, h.inside Z h3 hp⟩, Sectors.mem_C.mpr ?_, rfl⟩
    by_contra h5
    exact h4 ⟨p, hp, not_le.mp h5⟩
  have hXC : SupportedOn ((gR).C.map (incl D)) X := SupportedOn.sum fun Z hZ => (H.support Z).mono (hZC Z hZ)
  have hcC : (#((gR).C.map (incl D)) : ℝ) ≤ 9 * (R.r : ℝ) ^ 2 := by
    rw [card_map]
    exact_mod_cast card_C_le (R := R) (σ := σ) (D := D)
  obtain ⟨κ₀, hκ₀, ℓ, ℓM, T, hs⟩ := exists_reference_restrict hMC (hJQ.trans hQM) hXC
    (href (ringTerms R σ F) (D₀ := D₀.map (incl D)) (map_subset_map.mpr hMC)
      (map_subset_map.mpr (hJQ.trans hQM)) (fun Z hZ => ⟨h.nonempty Z (mem_filter.mp hZ).1, hZC Z hZ⟩)
      (fun p hp p' hp' => by
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
        obtain ⟨h3, h4⟩ := mem_sdiff.mp hp'
        obtain ⟨y, hy, rfl⟩ := mem_map.mp h3
        by_contra h5
        exact h4 (mem_map_of_mem _ (mem_filter.mpr ⟨hy, x, hx, not_lt.mp h5⟩)))
      (map_subset_map.mpr hD₀M) (hcC.trans hnC))
  have hs' := SeparationReference.stripReference_mono hs le_rfl
    ((mul_le_mul_of_nonneg_left (add_le_add_left hcC 1) hcs).trans hC) (Λ₀' := Λ₀) (by
      refine (mul_le_mul_of_nonneg_left ?_ hcs).trans hnear'
      rw [card_map]
      have := card_near_le (R := R) (σ := σ) D₀ fun x hx => (mem_filter.mp hx).2
      gcongr)
  rw [hX, ← h.sum_upper] at hs'
  exact ⟨M, Q, D₀, hMC, hJQ, hQM, hDQ, hQD, fun x hx => (mem_filter.mp hx).2, κ₀, hκ₀, ℓ, ℓM, T, hs'⟩

/-- **The comparison of pressures for a fixed choice of the openings, with two near sets.** This is
`RingTerms.pressure_le` with a smaller near set for the sweep: the sites within `Z ≤ 400 hmax` of the
centers of the openings, which are counted by `R.sweepCount Z`. Outside of it the half height is at least `Z
/ 400`. -/
theorem pressure_le_twoNear (h : RingTerms H R σ D F Φ Λ) {Bp Bm : Op (Site L) q} (hBp : Bp.IsHermitian)
    (hBm : Bm.IsHermitian) {J : Finset (Site L)} (hJD : J ⊆ D) (hJ : ∀ p ∈ J, R.r + 1000 * R.hmax ≤ R.rho p)
    (sBp : SupportedOn J Bp) (sBm : SupportedOn J Bm) {n₁ n₂ m Z : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hw : 1200 * n₂ * ρ₀ < R.w) (hZ₁ : 2400 * n₁ * ρ₀ < Z) (hZ₂ : 2400 * n₂ * ρ₀ < Z) (hZ : Z ≤ 400 * R.hmax)
    (hm : 2 * m ≤ R.hmax) {nC εr cs : ℝ} (href : HasReference H m nC εr cs) (hnC : 9 * (R.r : ℝ) ^ 2 ≤ nC)
    (hcs : 0 ≤ cs) {Λs Λ₀ Λₛ Λ₁ B₀ : ℝ} (s1 : 1 ≤ Λₛ) (s2 : Λₛ ≤ Λs) (h1 : 1 ≤ Λ₀) (h2 : Λ₀ ≤ Λs)
    (h5 : 4 * (R.K : ℝ) + 1 ≤ Λ₁) (h6 : Λ₁ ≤ Λs) (hsweep : R.sweepCount Z * Real.log q ≤ Λₛ)
    (hnear : R.nearCount * Real.log q ≤ Λ₀) (hnear' : cs * (R.nearCount + 1) ≤ Λ₀)
    (hdim : #D * Real.log q ≤ Λs) (hC : cs * (9 * (R.r : ℝ) ^ 2 + 1) ≤ Λs)
    (hnorm : b * #D + ∑ c, ‖Φ c‖ + B₀ ≤ Λs) (nBp : ‖Bp‖ ≤ B₀) (nBm : ‖Bm‖ ≤ B₀) {η₀ H₀ : ℝ} (hH₀ : 0 < H₀)
    (hop : ∀ P : R.Arc → Op (Site L) q,
      (∀ a, (P a).IsHermitian ∧ SupportedOn (R.fld σ a) (P a) ∧ ‖P a‖ ≤ H₀) →
      Reg.pressure (∑ Z ∈ F with R.IsOuter σ Z, H.term Z - ∑ a, P a + Bm) - η₀ ≤
        Reg.pressure (∑ Z ∈ F with R.IsOuter σ Z, H.term Z - ∑ a, P a + Bp)) {ε₀ ε₀' π₀ π₀' : ℝ}
    (hε₀ : markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b (R.sweepCount Z) #D (1 / (3 * n₂)) (R.w / 200)
      (Z / 400) ≤ ε₀)
    (hε₀' : markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b 0 #D (min (1 / (3 * n₁)) (1 / (3 * n₂))) (Z / 400)
      (Z / 400) ≤ ε₀')
    (hπ₀ : markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b R.nearCount #D 1 (R.w / 200) R.hmax ≤ π₀)
    (hπ₀' : markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b 0 #D 1 R.hmax R.hmax ≤ π₀')
    (o1 : ε₀ ≤ 1) (o2 : ε₀' ≤ 1) (o3 : π₀ ≤ 1) (o4 : π₀' ≤ 1) :
    Reg.pressure (∑ Z ∈ F, H.term Z + ∑ c, Φ c + Bm) - η₀ - π₀ -
      16000 * (2 * Λs * √εr + Λ₁ * ((Λs / 2 ^ n₁ + Λₛ) / 2 ^ n₂) +
        Λ₁ * Λₛ ^ 4 * (1 + Real.log Λs) * ε₀ ^ (1 / 112000 : ℝ) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λs) * π₀ ^ (1 / 112000 : ℝ) +
        Λs ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + π₀' ^ (1 / 112000 : ℝ) + 1 / √H₀)) ≤
      Reg.pressure (∑ Z ∈ F, H.term Z + ∑ c, Φ c + Bp) := by
  classical
  have hb := Restoration.strength_nonneg H
  have hw' : 200 * ρ₀ < R.w := by
    refine lt_of_le_of_lt ?_ hw
    calc 200 * ρ₀ ≤ 1200 * n₂ * ρ₀ := Nat.mul_le_mul_right _ (by omega)
      _ = _ := rfl
  have HT := h.heightTerms hw'
  obtain ⟨M, Q, D₀, hMC, hJQ, hQM, hDQ, hQD, hQ, κ₀, hκ₀, ℓ, ℓM, T, hs'⟩ :=
    h.exists_strip hm href hnC hcs hnear' hC
  -- sizes
  have hlogq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hNr : (#(R.nearSites σ D) : ℝ) ≤ R.nearCount := by
    exact_mod_cast card_near_le (R.nearSites σ D) fun x hx => ((mem_filter_univ x).mp hx).trans (by omega)
  have hone : (1 : ℝ) ≤ R.nearCount := by
    have h3 : 1 ≤ R.nearCount := Nat.mul_pos (Nat.mul_pos (by norm_num) R.one_le_K) (by positivity)
    exact_mod_cast h3
  have hJ' : ∀ x ∈ J.subtype (· ∈ D), (gR).lev x < -10 := fun x hx => by
    have h3 := (arc_of_far (σ := σ) (hJ x (mem_subtype.mp hx))).2.2
    change R.slev σ x < -10
    linarith
  have hwR : 1200 * (n₂ : ℝ) * ρ₀ < R.w := by exact_mod_cast hw
  have hwh : (R.w : ℝ) ≤ R.hmax := by exact_mod_cast R.w_le
  have hcardD : (Fintype.card D : ℝ) = #D := by rw [Fintype.card_coe]
  have hn₂0 : (0 : ℝ) ≤ n₂ * ρ₀ := by positivity
  have HT' := h.heightTerms_near hw' hZ
  have hNs : (#(R.sweepSites σ D Z) : ℝ) ≤ R.sweepCount Z := by exact_mod_cast card_sweep_le
  have hones : (1 : ℝ) ≤ R.sweepCount Z := by
    have h3 : 1 ≤ R.sweepCount Z := Nat.mul_pos (Nat.mul_pos (by norm_num) R.one_le_K) (by positivity)
    exact_mod_cast h3
  have hZ₁' : 2400 * (n₁ : ℝ) * ρ₀ < Z := by exact_mod_cast hZ₁
  have hZ₂' : 2400 * (n₂ : ℝ) * ρ₀ < Z := by exact_mod_cast hZ₂
  have hρn : (ρ₀ : ℝ) ≤ n₂ * ρ₀ := le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hn₂)
  have key := HT'.pressure_le_twoNear HT (Bp := (restrict D Bp : Op D q)) (Bm := (restrict D Bm : Op D q))
    (n₁ := n₁) (n₂ := n₂) (Λ := Λs) (Λ₀ := Λ₀) (Λₛ := Λₛ) (Λ₁ := Λ₁) (η₀ := η₀) (H₀ := H₀) (ε₀ := ε₀)
    (ε₀' := ε₀') (π₀ := π₀) (π₀' := π₀') (restrict_isHermitian D hBp) (restrict_isHermitian D hBm)
    (CorridorPressure.supportedOn_restrict D sBp) (CorridorPressure.supportedOn_restrict D sBm) hJ' hn₁ hn₂
    (by linarith) (by linarith) (by linarith) (by linarith) s1 s2
    ((mul_le_mul_of_nonneg_right hNs hlogq).trans hsweep)
    ((le_mul_of_one_le_left hlogq hones).trans hsweep) h1 h2
    ((mul_le_mul_of_nonneg_right hNr hlogq).trans hnear)
    ((le_mul_of_one_le_left hlogq hone).trans hnear)
    (le_trans (by linarith [(Nat.cast_nonneg R.K : (0 : ℝ) ≤ R.K)]) h5) h6
    (by
      rw [Fintype.card_sum, R.card_arc, Fintype.card_unit]
      push_cast
      exact h5)
    (by rwa [hcardD])
    ((add_le_add h.sum_norm_le ((norm_restrict_le D Bp).trans nBp)).trans hnorm)
    ((add_le_add h.sum_norm_le ((norm_restrict_le D Bm).trans nBm)).trans hnorm)
    hMC hJQ hQM hDQ hQD hQ
    ((markovError_mono q _ ρ₀ hb (Nat.cast_nonneg _) (Nat.cast_nonneg _) hNs hcardD.le le_rfl
      le_rfl).trans hε₀)
    (by rw [hcardD]; exact hε₀')
    ((markovError_mono q _ ρ₀ hb (Nat.cast_nonneg _) (Nat.cast_nonneg _) hNr hcardD.le le_rfl
      le_rfl).trans hπ₀)
    (by rw [hcardD]; exact hπ₀') o1 o2 o3 o4 hs' hH₀
    (h.fields_of_opened hw' hBp hBm hJD hJ sBp sBm hop)
  rw [sum_all, ← map_add, ← map_add] at key
  -- back to the torus
  have sK : SupportedOn D (∑ Z ∈ F, H.term Z + ∑ c, Φ c) :=
    (SupportedOn.sum fun Z hZ => (H.support Z).mono (h.inside Z hZ)).add
      (SupportedOn.sum fun c _ => (h.supp c).mono (h.deep_inside c))
  have herK : (∑ Z ∈ F, H.term Z + ∑ c, Φ c).IsHermitian :=
    (EvoAux.isHermitian_sum fun Z _ => H.hermitian Z).add (EvoAux.isHermitian_sum fun c _ => h.herm c)
  rw [sub_sub, sub_sub] at key ⊢
  exact (pressure_restrict_le_iff (herK.add hBm) (herK.add hBp) (sK.add (sBm.mono hJD))
    (sK.add (sBp.mono hJD))).mp key

end RingTerms

end Part2

section Part3
open Reg

/-! ### The comparison with explicit errors -/

/-- **The numbers in the comparison with two near sets.** They are as in `RingParams`. In addition `Z` is the
distance from the centers of the openings up to which the sites are near for the sweep, `Λₛ` bounds the log
dimension of these sites, and `π₀`, `π₀'` are the Markov errors for the level gap one. The errors are at most
one. -/
structure RingParamsTwo {L : ℕ} (R : RingData L) (q ρ₀ : ℕ) (b nD B₀ : ℝ) (n₁ n₂ m Z : ℕ)
    (nC cs Λ Λ₀ Λₛ Λ₁ H₀ ε₀ ε₀' π₀ π₀' : ℝ) : Prop where
  steps₁ : 1 ≤ n₁
  steps₂ : 1 ≤ n₂
  width : 1200 * n₂ * ρ₀ < R.w
  reach₁ : 2400 * n₁ * ρ₀ < Z
  reach₂ : 2400 * n₂ * ρ₀ < Z
  reach_le : Z ≤ 400 * R.hmax
  margin : 2 * m ≤ R.hmax
  sites_le : 9 * (R.r : ℝ) ^ 2 ≤ nC
  cs_nonneg : 0 ≤ cs
  one_le_sweep : 1 ≤ Λₛ
  sweep_le : Λₛ ≤ Λ
  one_le_near : 1 ≤ Λ₀
  near_le : Λ₀ ≤ Λ
  sectors : 4 * (R.K : ℝ) + 1 ≤ Λ₁
  sectors_le : Λ₁ ≤ Λ
  sweep_dim : R.sweepCount Z * Real.log q ≤ Λₛ
  near_dim : R.nearCount * Real.log q ≤ Λ₀
  near_ref : cs * (R.nearCount + 1) ≤ Λ₀
  dim : nD * Real.log q ≤ Λ
  ref : cs * (9 * (R.r : ℝ) ^ 2 + 1) ≤ Λ
  norm : b * nD + 4 * R.K * R.N + B₀ ≤ Λ
  cap_pos : 0 < H₀
  markov : RingMarkov.markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b (R.sweepCount Z) nD (1 / (3 * n₂)) (R.w / 200)
    (Z / 400) ≤ ε₀
  markov' : RingMarkov.markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b 0 nD (min (1 / (3 * n₁)) (1 / (3 * n₂)))
    (Z / 400) (Z / 400) ≤ ε₀'
  privacy : RingMarkov.markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b R.nearCount nD 1 (R.w / 200) R.hmax ≤ π₀
  privacy' : RingMarkov.markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b 0 nD 1 R.hmax R.hmax ≤ π₀'
  small : ε₀ ≤ 1 ∧ ε₀' ≤ 1 ∧ π₀ ≤ 1 ∧ π₀' ≤ 1

/-- The error of the separation theorem with two near sets and a reference state of accuracy `εr`. -/
def ringErrorTwo (n₁ n₂ : ℕ) (Λ Λ₀ Λₛ Λ₁ H₀ ε₀ ε₀' π₀ π₀' εr : ℝ) : ℝ :=
  π₀ + 16000 * (2 * Λ * √εr + Λ₁ * ((Λ / 2 ^ n₁ + Λₛ) / 2 ^ n₂) +
    Λ₁ * Λₛ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) +
    Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * π₀ ^ (1 / 112000 : ℝ) +
    Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + π₀' ^ (1 / 112000 : ℝ) + 1 / √H₀))

namespace RingData
open RingMarkov
variable {L : ℕ} [NeZero L] {R : RingData L} {q ρ₀ : ℕ} {b : ℝ} {H : Interaction L q ρ₀ b}
  {F : Finset (Finset (Site L))} [NeZero q]

/-- **The reduction by trials.** It is enough to compare the Hamiltonians after the successes, for every
choice `σ` of the openings. They consist of the terms that do not touch the openings, of the additions of the
failed squares, which have norm at most one, and of `B⁺` or `B⁻`. The comparison for a fixed choice is a
hypothesis here, so the reduction can be combined with different separation theorems. The candidates at one
mark are separated. -/
theorem pressure_le_of_successes (hg : R.Separated) (hρ : ρ₀ ≤ R.r₀) {Dsk : Finset (Site L)}
    (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ Dsk) {a : ℕ} {v : ℝ} (hv : 12 * (ρ₀ + 1) * (1 + b) * R.w ≤ v)
    (h1 : trialThreshold ρ₀ a * (1 + b) ≤ Real.log R.s) (h2 : Real.log R.s ≤ v)
    (h3 : trialThreshold ρ₀ a * v ≤ R.s * Real.log R.s) (h4 : 4 * (R.K : ℝ) ≤ (R.s : ℝ) ^ a)
    (h5 : (4 * a + 4) * Real.log R.s * Real.exp ((trialCost a + 1) * v) ≤ R.N)
    (h6 : R.N ≤ Real.exp ((trialCost a + 2) * v)) {D₀ : ℕ} (hD₀ : R.g ≤ D₀) {Bp Bm : Op (Site L) q}
    (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian) (sBp : SupportedOn (farSites R Dsk D₀) Bp)
    (sBm : SupportedOn (farSites R Dsk D₀) Bm) {η : ℝ}
    (hfix : ∀ (σ : R.Choice) (Φ : Failed σ → Op (Site L) q),
      RingTerms H R σ (occSites R Dsk σ) (outsideTerms R (nonzeroTerms H F) σ) Φ
        (fun c => R.collar c.1.1 c.1.2) → ∑ c, ‖Φ c‖ ≤ 4 * R.K * R.N →
      Reg.pressure (∑ Z ∈ outsideTerms R (nonzeroTerms H F) σ, H.term Z + ∑ c, Φ c + Bm) - η ≤
        Reg.pressure (∑ Z ∈ outsideTerms R (nonzeroTerms H F) σ, H.term Z + ∑ c, Φ c + Bp)) :
    Reg.pressure (∑ Z ∈ F, H.term Z + Bm) - η - 1 / (R.s : ℝ) ^ a ≤
      Reg.pressure (∑ Z ∈ F, H.term Z + Bp) := by
  classical
  have hsc := R.scales
  set F₁ := nonzeroTerms H F with hF₁
  have hF' : ∀ Z ∈ F₁, Z.Nonempty ∧ DiamLE Z ρ₀ ∧ Z ⊆ Dsk := fun Z hZ => by
    obtain ⟨h7, h8, h9⟩ := mem_nonzeroTerms.mp hZ
    exact ⟨h8, H.range Z h9, hF Z h7 h9⟩
  -- the scalar term
  set c₀ : Op (Site L) q := ∑ Z ∈ F with ¬ (Z.Nonempty ∧ H.term Z ≠ 0), H.term Z with hc₀
  have hsum : ∑ Z ∈ F, H.term Z = ∑ Z ∈ F₁, H.term Z + c₀ := by
    rw [hc₀, ← sum_filter_add_sum_filter_not F (fun Z => Z.Nonempty ∧ H.term Z ≠ 0)]
    congr 1
  have hc₁ : c₀.IsHermitian := EvoAux.isHermitian_sum fun Z _ => H.hermitian Z
  have hc₂ : SupportedOn (univ : Finset (Site L))ᶜ c₀ := SupportedOn.sum fun Z hZ => by
    have h7 := (mem_filter.mp hZ).2
    by_cases h8 : H.term Z = 0
    · rw [h8]; exact supportedOn_zero _
    · have h9 : ¬ Z.Nonempty := fun h => h7 ⟨h, h8⟩
      refine (H.support Z).mono ?_
      rw [Finset.not_nonempty_iff_eq_empty.mp h9]
      exact empty_subset _
  have herF : (∑ Z ∈ F₁, H.term Z).IsHermitian := EvoAux.isHermitian_sum fun Z _ => H.hermitian Z
  -- the trials
  have htr : H.SquareTrials a F₁ (R.squareCrossing F₁) R.collar R.s v :=
    squareTrials hg hρ (fun Z hZ => (hF' Z hZ).2.1) hv h1 h2 h3 h4 h5 h6
  have hfar : ∀ μ k, ∀ p ∈ farSites R Dsk D₀, p ∈ (R.collar μ k)ᶜ := fun μ k p hp => by
    rw [mem_compl]
    intro h7
    obtain ⟨z, hz, h8⟩ := mem_thicken.mp h7
    have h9 : supDist z (R.ctr μ k) ≤ R.w := (mem_filter_univ z).mp hz
    have h10 := (mem_filter.mp hp).2
    have h11 := R.rho_le_add p z
    have h12 := R.rho_le_add z (R.ctr μ k)
    have h13 := rho_ctr μ k
    have h14 := supDist_le_dist p z
    omega
  suffices key : Reg.pressure (∑ Z ∈ F₁, H.term Z + Bm) - η -
      1 / (R.s : ℝ) ^ a ≤ Reg.pressure (∑ Z ∈ F₁, H.term Z + Bp) by
    have e1 : ∀ B : Op (Site L) q, ∑ Z ∈ F, H.term Z + B = ∑ Z ∈ F₁, H.term Z + B + c₀ := fun B => by
      rw [hsum]; abel
    rw [e1, e1, sub_sub]
    refine (pressure_add_le_iff (herF.add hBm) (herF.add hBp) hc₁ (SupportedOn.univ _) (SupportedOn.univ _)
      hc₂).mpr ?_
    linarith
  refine htr.pressure_ge hBp hBm (fun μ k => sBp.mono (hfar μ k)) (fun μ k => sBm.mono (hfar μ k)) fun σ => ?_
  have hT : ∀ μ k, (((Real.exp (-trialCost a * v) : ℝ) : ℂ) •
        cutTests H.term id F₁ (R.squareCrossing F₁) R.collar μ k).IsHermitian ∧
      SupportedOn (R.collar μ k) (((Real.exp (-trialCost a * v) : ℝ) : ℂ) •
        cutTests H.term id F₁ (R.squareCrossing F₁) R.collar μ k) := fun μ k =>
    ⟨(htr.failure μ k).1.isHermitian, (htr.failure μ k).2.1⟩
  have hJ : ∀ p ∈ farSites R Dsk D₀, R.r + 1000 * R.hmax ≤ R.rho p := fun p hp => by
    have := (mem_filter.mp hp).2
    omega
  have hJD : farSites R Dsk D₀ ⊆ occSites R Dsk σ := fun p hp =>
    (mem_filter_univ p).mpr ⟨(arc_of_far (hJ p hp)).1, Or.inl (mem_filter.mp hp).1⟩
  refine (success_le_iff hg hρ hF' σ hT hBp hBm hJD sBp sBm).mpr ?_
  have hfail : ∑ c : Failed σ, ‖((Real.exp (-trialCost a * v) : ℝ) : ℂ) •
      cutTests H.term id F₁ (R.squareCrossing F₁) R.collar c.1.1 c.1.2‖ ≤ 4 * R.K * R.N := by
    refine (sum_le_card_nsmul _ _ 1 fun c _ => (htr.failure c.1.1 c.1.2).2.2).trans ?_
    rw [nsmul_eq_mul, mul_one, card_univ]
    have h7 : Fintype.card (Failed σ) ≤ Fintype.card (R.Mark × Fin R.N) := Fintype.card_subtype_le _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h7
    exact_mod_cast h7
  exact hfix σ _ (ringTerms_of_success (H := H) hg hρ hF' σ hT) hfail

/-- **The comparison for one ring with two near sets, with explicit errors.** This is
`RingData.pressure_le_explicit` for the separation theorem with two near sets. -/
theorem pressure_le_explicit_twoNear (hg : R.Separated) (hρ : ρ₀ ≤ R.r₀) {Dsk : Finset (Site L)}
    (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ Dsk) {a : ℕ} {v : ℝ} (hv : 12 * (ρ₀ + 1) * (1 + b) * R.w ≤ v)
    (h1 : trialThreshold ρ₀ a * (1 + b) ≤ Real.log R.s) (h2 : Real.log R.s ≤ v)
    (h3 : trialThreshold ρ₀ a * v ≤ R.s * Real.log R.s) (h4 : 4 * (R.K : ℝ) ≤ (R.s : ℝ) ^ a)
    (h5 : (4 * a + 4) * Real.log R.s * Real.exp ((trialCost a + 1) * v) ≤ R.N)
    (h6 : R.N ≤ Real.exp ((trialCost a + 2) * v)) {nD B₀ : ℝ} (hnD : #Dsk + (2 * (R.r : ℝ) + 1) ^ 2 ≤ nD)
    {n₁ n₂ m Z : ℕ} {nC cs Λ Λ₀ Λₛ Λ₁ H₀ ε₀ ε₀' π₀ π₀' εr : ℝ}
    (hp : RingParamsTwo R q ρ₀ b nD B₀ n₁ n₂ m Z nC cs Λ Λ₀ Λₛ Λ₁ H₀ ε₀ ε₀' π₀ π₀')
    (href : HasReference H m nC εr cs) {D₀ : ℕ} (hD₀ : R.g ≤ D₀) {Bp Bm : Op (Site L) q}
    (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian) (sBp : SupportedOn (farSites R Dsk D₀) Bp)
    (sBm : SupportedOn (farSites R Dsk D₀) Bm) (nBp : ‖Bp‖ ≤ B₀) (nBm : ‖Bm‖ ≤ B₀) {η₀ : ℝ}
    (hop : ∀ (σ : R.Choice) (P : R.Arc → Op (Site L) q), R.Admissible H₀ σ P →
      Reg.pressure (R.opened H F σ P + Bm) - η₀ ≤ Reg.pressure (R.opened H F σ P + Bp)) :
    Reg.pressure (∑ Z ∈ F, H.term Z + Bm) - η₀ -
        (ringErrorTwo n₁ n₂ Λ Λ₀ Λₛ Λ₁ H₀ ε₀ ε₀' π₀ π₀' εr + 1 / (R.s : ℝ) ^ a) ≤
      Reg.pressure (∑ Z ∈ F, H.term Z + Bp) := by
  have hb := Restoration.strength_nonneg H
  have hlogq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hsc := R.scales
  have hJ : ∀ p ∈ farSites R Dsk D₀, R.r + 1000 * R.hmax ≤ R.rho p := fun p hp => by
    have := (mem_filter.mp hp).2
    omega
  have key := pressure_le_of_successes hg hρ hF hv h1 h2 h3 h4 h5 h6 hD₀ hBp hBm sBp sBm
    (η := η₀ + ringErrorTwo n₁ n₂ Λ Λ₀ Λₛ Λ₁ H₀ ε₀ ε₀' π₀ π₀' εr) fun σ Φ hR hΦ => by
      have hJD : farSites R Dsk D₀ ⊆ occSites R Dsk σ := fun p hp =>
        (mem_filter_univ p).mpr ⟨(arc_of_far (hJ p hp)).1, Or.inl (mem_filter.mp hp).1⟩
      have hD : (#(occSites R Dsk σ) : ℝ) ≤ nD := by
        refine le_trans ?_ hnD
        exact_mod_cast card_occSites_le Dsk σ
      have hD' : (0 : ℝ) ≤ #(occSites R Dsk σ) := Nat.cast_nonneg _
      obtain ⟨o1, o2, o3, o4⟩ := hp.small
      have key := hR.pressure_le_twoNear hBp hBm hJD hJ sBp sBm hp.steps₁ hp.steps₂ hp.width hp.reach₁
        hp.reach₂ hp.reach_le hp.margin href hp.sites_le hp.cs_nonneg hp.one_le_sweep hp.sweep_le
        hp.one_le_near hp.near_le hp.sectors hp.sectors_le hp.sweep_dim hp.near_dim hp.near_ref
        ((mul_le_mul_of_nonneg_right hD hlogq).trans hp.dim) hp.ref
        (le_trans (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hD hb) hΦ) _) hp.norm) nBp nBm
        hp.cap_pos (η₀ := η₀) (fun P hP => by rw [sum_outer_eq]; exact hop σ P hP)
        ((markovError_mono q _ ρ₀ hb (Nat.cast_nonneg _) hD' le_rfl hD le_rfl le_rfl).trans hp.markov)
        ((markovError_mono q _ ρ₀ hb le_rfl hD' le_rfl hD le_rfl le_rfl).trans hp.markov')
        ((markovError_mono q _ ρ₀ hb (Nat.cast_nonneg _) hD' le_rfl hD le_rfl le_rfl).trans hp.privacy)
        ((markovError_mono q _ ρ₀ hb le_rfl hD' le_rfl hD le_rfl le_rfl).trans hp.privacy') o1 o2 o3 o4
      unfold ringErrorTwo
      linarith
  linarith

end RingData

end Part3

/-! ### The size of the error -/

namespace FirstRing
open RingPressure

/-- The conditions on `x = log s`: it is large, `x⁴` is small compared with `s^{1/8}`, `(log x)²` is small
compared with `x`, and a power of `x` is at most `s`. -/
theorem exists_large (Γ : ℝ) (m : ℕ) : ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → Γ ≤ x ∧
    Γ * x ^ 4 ≤ Real.exp (x / 8) ∧ 1 ≤ Real.log x ∧ Γ * Real.log x ^ 2 ≤ x ∧ x ^ m ≤ Real.exp x := by
  obtain ⟨X, hX1, hX⟩ := RingPressure.exists_large Γ
  have hf : (0 : ℝ) < (m + 1).factorial := by positivity
  refine ⟨X + 3 + 256 * Γ ^ 2 + (m + 1).factorial, by nlinarith [sq_nonneg Γ], fun x hx => ?_⟩
  have h0 := sq_nonneg Γ
  obtain ⟨h1, h2⟩ := hX x (by nlinarith)
  have hx3 : 3 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  · have h3 := Real.log_le_rpow_div hx0.le (ε := 1 / 4) (by norm_num)
    have h4 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h5 : Real.log x ^ 2 ≤ 16 * √x := by
      have h6 : (x ^ (1 / 4 : ℝ)) ^ 2 = √x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
        norm_num
      calc Real.log x ^ 2 ≤ (x ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 := pow_le_pow_left₀ h4 h3 2
        _ = 16 * (x ^ (1 / 4 : ℝ)) ^ 2 := by ring
        _ = 16 * √x := by rw [h6]
    have h6 : 16 * |Γ| ≤ √x := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, sq_abs]
      nlinarith
    calc Γ * Real.log x ^ 2 ≤ |Γ| * (16 * √x) := by
          refine mul_le_mul (le_abs_self Γ) h5 (sq_nonneg _) (abs_nonneg _)
      _ = 16 * |Γ| * √x := by ring
      _ ≤ √x * √x := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt hx0.le
  · have h3 := Real.pow_div_factorial_le_exp x hx0.le (m + 1)
    refine le_trans ?_ h3
    rw [le_div_iff₀ hf, pow_succ]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- **The error of the comparison** for the numbers of steps `n₁ ≥ 6 A log r` and `n₂ ≥ 2 P log x`, where
`A = a + 9` and `P = 2 k + a + 24`. The sizes are `Λ = r^A`, `Λ₀ = s^10`, `Λₛ = x^{k + 22}` and
`Λ₁ = x^{k + 1}`, for `s = e^x` and `r = e^l`. -/
theorem ringErrorTwo_le {a k n₁ n₂ : ℕ} {x l εr : ℝ} (hx : 200000 ≤ x) (hxl : x ≤ l)
    (hlog : 1 + (a + 9) * l ≤ x ^ 5) (hpow : ((k : ℝ) + a + 22) * Real.log x ≤ x)
    (hn₁ : 6 * (a + 9) * l ≤ n₁) (hn₂ : 2 * (2 * k + a + 24) * Real.log x ≤ n₂)
    (hr : εr ≤ Real.exp (-(4 * (a + 9) * l))) :
    ringErrorTwo n₁ n₂ (Real.exp l ^ (a + 9)) (Real.exp x ^ 10) (x ^ (k + 22)) (x ^ (k + 1))
      (Real.exp l ^ (12 * (a + 9))) (Real.exp (-(112000 * (5 * k + a + 95) * Real.log x)))
      (Real.exp (-(112000 * (6 * (a + 9) + 1) * l))) (Real.exp (-(112000 * 42 * x)))
      (Real.exp (-(112000 * (6 * (a + 9) + 1) * l))) εr ≤ 1 / x ^ a := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ l := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = a + 9 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log x := ⟨_, rfl⟩
  have hy1 : 0 ≤ y := by rw [hy]; exact Real.log_nonneg (by linarith)
  have hxy : Real.exp y = x := by rw [hy]; exact Real.exp_log hx0
  have hA9 : 9 ≤ A := by linarith
  have e0 : ∀ n : ℕ, x ^ n = Real.exp (n * y) := fun n => by rw [Real.exp_nat_mul, hxy]
  have e1 : Real.exp l ^ (a + 9) = Real.exp (A * l) := by
    rw [← Real.exp_nat_mul, hA]; push_cast; rfl
  have e2 : √(Real.exp l ^ (12 * (a + 9))) = Real.exp (6 * A * l) := by
    rw [← Real.exp_nat_mul, ← Real.exp_half, hA]
    congr 1
    push_cast
    ring
  have e3 : ∀ z : ℝ, Real.exp (-(112000 * z)) ^ (1 / 112000 : ℝ) = Real.exp (-z) := fun z => by
    rw [← Real.exp_mul]
    congr 1
    ring
  have e4 : Real.exp x ^ 10 = Real.exp (10 * x) := by rw [← Real.exp_nat_mul]; norm_num
  rw [← hy] at hpow hn₂
  rw [← hA] at hlog hn₁ hr
  -- everything is compared with `u = x^{-(a+1)}`
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.exp (-((a + 1) * y)) := ⟨_, rfl⟩
  have hky : 0 ≤ (k : ℝ) * y := by positivity
  have hay : 0 ≤ (a : ℝ) * y := by positivity
  have hxu : ∀ z : ℝ, x ≤ z → Real.exp (-z) ≤ u := fun z hz => by
    rw [hu]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hAl : x ≤ A * l := by nlinarith
  unfold ringErrorTwo
  rw [e1, e2, e4, e0, e0, Real.log_exp, ← hy]
  simp only [mul_assoc (112000 : ℝ), e3]
  have t0 : Real.exp (-(112000 * (42 * x))) ≤ u := hxu _ (by nlinarith)
  have t1 : 2 * Real.exp (A * l) * √εr ≤ 2 * u := by
    have h1 : √εr ≤ Real.exp (-(2 * A * l)) := by
      refine (Real.sqrt_le_sqrt hr).trans_eq ?_
      rw [← Real.exp_half]
      congr 1
      ring
    calc 2 * Real.exp (A * l) * √εr ≤ 2 * Real.exp (A * l) * Real.exp (-(2 * A * l)) := by gcongr
      _ = 2 * Real.exp (-(A * l)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * u := mul_le_mul_of_nonneg_left (hxu _ hAl) zero_le_two
  have p1 : Real.exp (3 * (A * l)) ≤ 2 ^ n₁ :=
    (Real.exp_le_exp.mpr (by linarith)).trans (exp_half_le_two_pow n₁)
  have p2 : Real.exp ((2 * k + a + 24) * y) ≤ 2 ^ n₂ :=
    (Real.exp_le_exp.mpr (by linarith)).trans (exp_half_le_two_pow n₂)
  have t2 : Real.exp ((k + 1 : ℕ) * y) *
      ((Real.exp (A * l) / 2 ^ n₁ + Real.exp ((k + 22 : ℕ) * y)) / 2 ^ n₂) ≤ 2 * u := by
    have h1 : Real.exp (A * l) / 2 ^ n₁ ≤ Real.exp ((k + 22 : ℕ) * y) := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.exp (A * l) ≤ 1 * Real.exp (3 * (A * l)) := by
            rw [one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ Real.exp ((k + 22 : ℕ) * y) * 2 ^ n₁ := by
            gcongr
            exact Real.one_le_exp (by positivity)
    calc Real.exp ((k + 1 : ℕ) * y) * ((Real.exp (A * l) / 2 ^ n₁ + Real.exp ((k + 22 : ℕ) * y)) / 2 ^ n₂)
        ≤ Real.exp ((k + 1 : ℕ) * y) * ((Real.exp ((k + 22 : ℕ) * y) + Real.exp ((k + 22 : ℕ) * y)) /
            Real.exp ((2 * k + a + 24) * y)) := by gcongr
      _ = 2 * u := by
          rw [← two_mul, mul_div_assoc, ← Real.exp_sub, mul_left_comm, ← Real.exp_add, hu]
          congr 2
          push_cast
          ring
  have hx5 : 1 + A * l ≤ Real.exp (5 * y) := by
    refine hlog.trans_eq ?_
    rw [e0]; norm_num
  have hlog0 : 0 ≤ 1 + A * l := by positivity
  have t3 : Real.exp ((k + 1 : ℕ) * y) * Real.exp ((k + 22 : ℕ) * y) ^ 4 * (1 + A * l) *
      Real.exp (-((5 * k + a + 95) * y)) ≤ u := by
    calc Real.exp ((k + 1 : ℕ) * y) * Real.exp ((k + 22 : ℕ) * y) ^ 4 * (1 + A * l) *
        Real.exp (-((5 * k + a + 95) * y))
        ≤ Real.exp ((k + 1 : ℕ) * y) * Real.exp ((k + 22 : ℕ) * y) ^ 4 * Real.exp (5 * y) *
          Real.exp (-((5 * k + a + 95) * y)) := by gcongr
      _ = u := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hu]
          congr 1
          push_cast
          ring
  have t4 : Real.exp ((k + 1 : ℕ) * y) * Real.exp (10 * x) ^ 4 * (1 + A * l) * Real.exp (-(42 * x)) ≤ u := by
    calc Real.exp ((k + 1 : ℕ) * y) * Real.exp (10 * x) ^ 4 * (1 + A * l) * Real.exp (-(42 * x))
        ≤ Real.exp ((k + 1 : ℕ) * y) * Real.exp (10 * x) ^ 4 * Real.exp (5 * y) * Real.exp (-(42 * x)) := by
          gcongr
      _ = Real.exp (((k : ℝ) + 6) * y - 2 * x) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
      _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ u := hxu x le_rfl
  have t5 : Real.exp (A * l) ^ 5 * (Real.exp (-((6 * A + 1) * l)) + Real.exp (-((6 * A + 1) * l)) +
      1 / Real.exp (6 * A * l)) ≤ 3 * u := by
    have h1 : Real.exp (-((6 * A + 1) * l)) ≤ Real.exp (-(6 * A * l)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [one_div, ← Real.exp_neg]
    calc Real.exp (A * l) ^ 5 * (Real.exp (-((6 * A + 1) * l)) + Real.exp (-((6 * A + 1) * l)) +
        Real.exp (-(6 * A * l)))
        ≤ Real.exp (A * l) ^ 5 * (Real.exp (-(6 * A * l)) + Real.exp (-(6 * A * l)) +
          Real.exp (-(6 * A * l))) := by gcongr
      _ = 3 * (Real.exp (A * l) ^ 5 * Real.exp (-(6 * A * l))) := by ring
      _ = 3 * Real.exp (-(A * l)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          push_cast
          ring
      _ ≤ 3 * u := mul_le_mul_of_nonneg_left (hxu _ hAl) (by norm_num)
  have hfin : 200000 * u ≤ 1 / x ^ a := by
    have h1 : 1 / x ^ a = x * u := by
      rw [e0, hu, one_div, ← Real.exp_neg, ← hxy, ← Real.exp_add]
      congr 1
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hx (by rw [hu]; exact (Real.exp_pos _).le)
  rw [← hA]
  refine le_trans ?_ hfin
  have hu0 : 0 ≤ u := by rw [hu]; exact (Real.exp_pos _).le
  linarith

end FirstRing

section Part5
open Reg GibbsMarkov RingMarkov

namespace FirstRing
open RingPressure

/-! ### The choice of the parameters -/

/-- **The basic inequalities between the lengths of the first ring.** Here `x = log s`, `y = 1 + b`, `l =
log r` and `t = s^{1/8}`, and `Γ` is a large constant. In contrast to `RingPressure.Lengths` the number of
marks is at most `x^k`, and `log r` is at most `x⁴`. -/
structure FirstLengths {L : ℕ} (R : RingData L) (Γ b x l t : ℝ) (k m : ℕ) : Prop
    extends RingPressure.Lengths R Γ b x l t where
  l_le_pow : l ≤ x ^ 4
  one_le_log : 1 ≤ Real.log x
  log_sq_le : Γ * Real.log x ^ 2 ≤ x
  pow_le : x ^ m ≤ R.s
  marks : 4 * (R.K : ℝ) ≤ x ^ k

/-- The distance `⌈x^10⌉` up to which the sites are near for the sweep. -/
def reach (x : ℝ) : ℕ := ⌈x ^ 10⌉₊

/-- The number of steps `⌈2 (2 k + a + 24) z⌉` in the second group, for `z = log x`. -/
def fullSteps (k a : ℕ) (z : ℝ) : ℕ := ⌈2 * (2 * (k : ℝ) + a + 24) * z⌉₊

theorem le_reach (x : ℝ) : x ^ 10 ≤ reach x := Nat.le_ceil _

theorem reach_le {x : ℝ} (hx : 1 ≤ x) : (reach x : ℝ) ≤ 2 * x ^ 10 := by
  have h1 := (Nat.ceil_lt_add_one (a := x ^ 10) (by positivity)).le
  have h2 : 1 ≤ x ^ 10 := one_le_pow₀ hx
  unfold reach
  linarith

theorem le_fullSteps (k a : ℕ) (z : ℝ) : 2 * (2 * (k : ℝ) + a + 24) * z ≤ fullSteps k a z := Nat.le_ceil _

theorem fullSteps_le (k a : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (fullSteps k a z : ℝ) ≤ 3 * (2 * (k : ℝ) + a + 24) * z := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 := (Nat.ceil_lt_add_one (a := 2 * (2 * (k : ℝ) + a + 24) * z) (by positivity)).le
  have h2 : 1 ≤ (2 * (k : ℝ) + a + 24) * z := by nlinarith
  unfold fullSteps
  linarith

theorem one_le_fullSteps (k a : ℕ) {z : ℝ} (hz : 1 ≤ z) : 1 ≤ fullSteps k a z :=
  Nat.one_le_ceil_iff.mpr (by positivity)

/-- **A bound for the Markov errors.** The prefactor is at most `e^c`, and the numbers of sites are at most
`e^N` and `e^M`. The two exponents exceed `B` by these numbers and by one. -/
theorem markovError_le {q κ ρ₀ : ℕ} [NeZero q] {b n m d w h c N M B : ℝ} (hn0 : 0 ≤ n) (hm0 : 0 ≤ m)
    (hc : beltConst q κ * (1 + b) ^ 2 ≤ Real.exp c) (hn : n ≤ Real.exp N) (hm : m ≤ Real.exp M)
    (h1 : B + c + N + 1 ≤ RingMarkov.rate q κ ρ₀ b * (d * w))
    (h2 : B + c + M + 1 ≤ RingMarkov.rate q κ ρ₀ b * (d * h)) :
    markovError q κ ρ₀ b n m d w h ≤ Real.exp (-B) := by
  have hc0 := (beltConst_pos q κ).le
  have f : ∀ {n N e : ℝ}, 0 ≤ n → n ≤ Real.exp N → B + c + N + 1 ≤ e →
      n * Real.exp (-e) ≤ Real.exp (-(B + c + 1)) := fun {n N e} h0 h3 h4 => by
    calc n * Real.exp (-e) ≤ Real.exp N * Real.exp (-(B + c + N + 1)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  unfold markovError
  calc beltConst q κ * (1 + b) ^ 2 * (n * Real.exp (-(RingMarkov.rate q κ ρ₀ b * (d * w))) +
        m * Real.exp (-(RingMarkov.rate q κ ρ₀ b * (d * h))))
      ≤ Real.exp c * (Real.exp (-(B + c + 1)) + Real.exp (-(B + c + 1))) := by
        refine mul_le_mul hc (add_le_add (f hn0 hn h1) (f hm0 hm h2)) ?_ (Real.exp_pos _).le
        positivity
    _ = 2 * Real.exp (-(B + 1)) := by
        rw [← two_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ Real.exp 1 * Real.exp (-(B + 1)) := by
        have := Real.exp_one_gt_d9
        gcongr
        linarith
    _ = Real.exp (-B) := by rw [← Real.exp_add]; congr 1; ring

section Parameters
variable {L : ℕ} {R : RingData L} {Γ b x l t : ℝ} {q ρ₀ a k m : ℕ}

/-- The prefactor of the Markov errors is at most `x³`. -/
theorem prefactor_le (h : FirstLengths R Γ b x l t k m) (hc : beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Γ) :
    beltConst q ((2 * ρ₀ + 1) ^ 2) * (1 + b) ^ 2 ≤ Real.exp (3 * Real.log x) := by
  have h1 := h.x_ge
  have h3 := h.b_nonneg
  have hx0 : 0 < x := by linarith
  have e : Real.exp (3 * Real.log x) = x * x ^ 2 := by
    rw [show (3 : ℝ) * Real.log x = ((3 : ℕ) : ℝ) * Real.log x by norm_num, Real.exp_nat_mul,
      Real.exp_log hx0]
    ring
  rw [e]
  have h4 := hc.trans h.le_x
  have h5 := h.y_le
  gcongr

/-- The number of near sites of the sweep. -/
theorem sweepCount_le (h : FirstLengths R Γ b x l t k m) :
    (R.sweepCount (reach x) : ℝ) ≤ x ^ (k + 21) := by
  have h1 := h.x_ge
  have h2 := reach_le (by linarith : 1 ≤ x)
  have h3 : 1 ≤ x ^ 10 := one_le_pow₀ (by linarith)
  have hx0 : 0 ≤ x := by linarith
  calc (R.sweepCount (reach x) : ℝ) = 4 * R.K * (2 * reach x + 1) ^ 2 := by
        unfold RingData.sweepCount; push_cast; ring
    _ ≤ x ^ k * (5 * x ^ 10) ^ 2 := by
        have := h.marks
        gcongr
        linarith
    _ = 25 * x ^ (k + 20) := by ring
    _ ≤ x * x ^ (k + 20) := by gcongr; linarith
    _ = x ^ (k + 21) := by ring

theorem pow_eq_exp (h : FirstLengths R Γ b x l t k m) (n : ℕ) : x ^ n = Real.exp (n * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log (by linarith [h.x_ge])]

theorem sites_eq_exp (h : FirstLengths R Γ b x l t k m) : (R.r : ℝ) ^ 5 = Real.exp (5 * l) := by
  rw [h.r_eq, ← Real.exp_nat_mul]
  norm_num

theorem log_le_self (h : FirstLengths R Γ b x l t k m) : Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos (by linarith [h.x_ge] : 0 < x)
  linarith

variable [NeZero q]

/-- **The Markov error of the full steps**, for the level gap `1 / (3 n₂)`: near the ends it is only a power
of `1 / x`. -/
theorem markov_sweep (h : FirstLengths R Γ b x l t k m) (hc : beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Γ)
    (hw : (1 + b) * x ≤ R.w)
    (h1 : 3600 * (2 * (k : ℝ) + a + 24) * (112000 * (5 * k + a + 95) + k + 26) ≤
      beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ)
    (h2 : 7200 * (2 * (k : ℝ) + a + 24) * (112000 * (5 * k + a + 95) + 9) ≤
      beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ) :
    markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b (R.sweepCount (reach x)) ((R.r : ℝ) ^ 5)
      (1 / (3 * fullSteps k a (Real.log x))) (R.w / 200) (reach x / 400) ≤
        Real.exp (-(112000 * (5 * k + a + 95) * Real.log x)) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx := h.x_ge
  have hy : 0 < 1 + b := by linarith [h.b_nonneg]
  have hz := h.one_le_log
  have hzx := log_le_self h
  have hn1 : (1 : ℝ) ≤ fullSteps k a (Real.log x) := by exact_mod_cast one_le_fullSteps k a hz
  have hn2 := fullSteps_le k a hz
  have hZ := le_reach x
  set n : ℝ := (fullSteps k a (Real.log x) : ℝ) with hn
  set z := Real.log x with hzdef
  set β := beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ with hβ
  have hβ0 : 0 < β := beltRate_pos q _ ρ₀
  set P : ℝ := 2 * (k : ℝ) + a + 24 with hP
  have hP0 : 24 ≤ P := by linarith
  set B : ℝ := 112000 * (5 * k + a + 95) with hB
  have hB0 : 0 ≤ B := by positivity
  refine markovError_le (c := 3 * z) (N := (k + 21 : ℕ) * z) (M := 5 * l) (Nat.cast_nonneg _) (by positivity)
    (prefactor_le h hc) ((sweepCount_le h).trans_eq (pow_eq_exp h _)) (sites_eq_exp h).le ?_ ?_
  · have e : RingMarkov.rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (3 * n) * (R.w / 200)) =
        β * R.w / (1200 * (1 + b) * n) := by
      unfold RingMarkov.rate
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    have h3 : B * z + 3 * z + (k + 21 : ℕ) * z + 1 ≤ (B + k + 26) * z := by push_cast; nlinarith
    calc (B * z + 3 * z + (k + 21 : ℕ) * z + 1) * (1200 * (1 + b) * n)
        ≤ (B + k + 26) * z * (1200 * (1 + b) * (3 * P * z)) := by gcongr
      _ = 3600 * P * (B + k + 26) * ((1 + b) * z ^ 2) := by ring
      _ ≤ β * Γ * ((1 + b) * z ^ 2) := by gcongr
      _ = β * ((1 + b) * (Γ * z ^ 2)) := by ring
      _ ≤ β * ((1 + b) * x) := by have := h.log_sq_le; gcongr
      _ ≤ β * R.w := by gcongr
  · have e : RingMarkov.rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (3 * n) * (reach x / 400)) =
        β * reach x / (2400 * (1 + b) * n) := by
      unfold RingMarkov.rate
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    have hx4 : x ≤ x ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have hl := h.l_le_pow
    have h3 : B * z + 3 * z + 5 * l + 1 ≤ (B + 9) * x ^ 4 := by nlinarith
    have hy2 := h.y_le
    have hx10 : x ^ 4 * (x * x) * x ≤ x ^ 10 := by
      calc x ^ 4 * (x * x) * x = x ^ 7 := by ring
        _ ≤ x ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (B * z + 3 * z + 5 * l + 1) * (2400 * (1 + b) * n)
        ≤ (B + 9) * x ^ 4 * (2400 * x * (3 * P * x)) := by
          gcongr
          exact hn2.trans (mul_le_mul_of_nonneg_left hzx (by positivity))
      _ = 7200 * P * (B + 9) * (x ^ 4 * (x * x)) := by ring
      _ ≤ β * Γ * (x ^ 4 * (x * x)) := by gcongr
      _ = β * (x ^ 4 * (x * x) * Γ) := by ring
      _ ≤ β * (x ^ 4 * (x * x) * x) := by have := h.le_x; gcongr
      _ ≤ β * reach x := by gcongr; exact hx10.trans hZ

/-- **The Markov error of the sweep away from the ends**, for the smaller of the two level gaps. -/
theorem markov_sweep_far (h : FirstLengths R Γ b x l t k m) (hc : beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Γ)
    (h1 : 2400 * (7 * ((a : ℝ) + 9) + 3 * (2 * k + a + 24)) * (112000 * (6 * (a + 9) + 1) + 9) ≤
      beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ) :
    markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b 0 ((R.r : ℝ) ^ 5)
      (min (1 / (3 * steps a l)) (1 / (3 * fullSteps k a (Real.log x)))) (reach x / 400) (reach x / 400) ≤
        Real.exp (-(112000 * (6 * (a + 9) + 1) * l)) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx := h.x_ge
  have hl0 : 1000 ≤ l := hx.trans h.x_le_l
  have hy : 0 < 1 + b := by linarith [h.b_nonneg]
  have hz := h.one_le_log
  have hzx := log_le_self h
  have hn1 : (1 : ℝ) ≤ fullSteps k a (Real.log x) := by exact_mod_cast one_le_fullSteps k a hz
  have hn2 := fullSteps_le k a hz
  have hn3 : (1 : ℝ) ≤ steps a l := by exact_mod_cast one_le_steps a (by linarith)
  have hn4 := steps_le a (by linarith : 1 ≤ l)
  have hZ := le_reach x
  have hl := h.l_le_pow
  have hx4 : x ≤ x ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  set β := beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ with hβ
  have hβ0 : 0 < β := beltRate_pos q _ ρ₀
  set P : ℝ := 2 * (k : ℝ) + a + 24 with hP
  have hP0 : 24 ≤ P := by linarith
  set B : ℝ := 112000 * (6 * (a + 9) + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  set C : ℝ := 7 * ((a : ℝ) + 9) + 3 * P with hC
  have hC0 : 0 < C := by positivity
  have hd : 1 / (3 * (C * x ^ 4)) ≤
      min (1 / (3 * (steps a l : ℝ))) (1 / (3 * fullSteps k a (Real.log x))) := by
    have q1 : (steps a l : ℝ) ≤ C * x ^ 4 := by
      refine hn4.trans ?_
      calc 7 * ((a : ℝ) + 9) * l ≤ 7 * ((a : ℝ) + 9) * x ^ 4 := by gcongr
        _ ≤ C * x ^ 4 := by gcongr; rw [hC]; linarith
    have q2 : (fullSteps k a (Real.log x) : ℝ) ≤ C * x ^ 4 := by
      refine hn2.trans ?_
      calc 3 * P * Real.log x ≤ 3 * P * x ^ 4 := by gcongr; exact hzx.trans hx4
        _ ≤ C * x ^ 4 := by gcongr; rw [hC]; linarith
    refine le_min ?_ ?_ <;> refine one_div_le_one_div_of_le (by positivity) ?_ <;> linarith
  have key : B * l + 3 * Real.log x + 5 * l + 1 ≤ RingMarkov.rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b *
      (min (1 / (3 * (steps a l : ℝ))) (1 / (3 * fullSteps k a (Real.log x))) * (reach x / 400)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
      (rate_pos q ((2 * ρ₀ + 1) ^ 2) ρ₀ h.b_nonneg).le)
    have e : RingMarkov.rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (3 * (C * x ^ 4)) * (reach x / 400)) =
        β * reach x / (2400 * (1 + b) * (C * x ^ 4)) := by
      unfold RingMarkov.rate
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    have h3 : B * l + 3 * Real.log x + 5 * l + 1 ≤ (B + 9) * x ^ 4 := by nlinarith [h.x_le_l]
    have hy2 := h.y_le
    calc (B * l + 3 * Real.log x + 5 * l + 1) * (2400 * (1 + b) * (C * x ^ 4))
        ≤ (B + 9) * x ^ 4 * (2400 * x * (C * x ^ 4)) := by gcongr
      _ = 2400 * C * (B + 9) * x ^ 9 := by ring
      _ ≤ β * Γ * x ^ 9 := by gcongr
      _ = β * (Γ * x ^ 9) := by ring
      _ ≤ β * (x * x ^ 9) := by have := h.le_x; gcongr
      _ = β * x ^ 10 := by ring
      _ ≤ β * reach x := by gcongr
  exact markovError_le (N := 5 * l) le_rfl (by positivity) (prefactor_le h hc) (Real.exp_pos _).le
    (sites_eq_exp h).le key key

/-- **The Markov errors for the strip**, where the level gap is one: near the ends the error is a power of
`1 / s`. -/
theorem markov_strip (h : FirstLengths R Γ b x l t k m) (hc : beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Γ)
    (hs : (R.s : ℝ) ≤ R.hmax) (hn : (R.nearCount : ℝ) ≤ (R.s : ℝ) ^ 10)
    (hw : 400 * (112000 * 42 + 14) * ((1 + b) * x) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * R.w)
    (h1 : 2 * (112000 * 42 + 9) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ)
    (h2 : 2 * (112000 * (6 * ((a : ℝ) + 9) + 1) + 9) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ) :
    markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b R.nearCount ((R.r : ℝ) ^ 5) 1 (R.w / 200) R.hmax ≤
        Real.exp (-(112000 * 42 * x)) ∧
      markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b 0 ((R.r : ℝ) ^ 5) 1 R.hmax R.hmax ≤
        Real.exp (-(112000 * (6 * (a + 9) + 1) * l)) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hx := h.x_ge
  have ht := h.t_ge
  have hy : 0 < 1 + b := by linarith [h.b_nonneg]
  have hzx := log_le_self h
  have hxt := h.x_le_t
  have hlt := h.l_le
  set β := beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ with hβ
  have hβ0 : 0 < β := beltRate_pos q _ ρ₀
  -- the exponent of the far sites
  have far : ∀ {C : ℝ}, 0 ≤ C → 2 * C ≤ β * Γ → C * t ≤
      RingMarkov.rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 * R.hmax) := fun {C} hC0 hC => by
    have e : RingMarkov.rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 * R.hmax) = β * R.hmax / (2 * (1 + b)) := by
      unfold RingMarkov.rate
      rw [one_mul, div_mul_eq_mul_div]
    rw [e, le_div_iff₀ (by positivity)]
    have hy2 := h.y_le.trans hxt
    calc C * t * (2 * (1 + b)) ≤ C * t * (2 * t) := by gcongr
      _ = 2 * C * (t * t) := by ring
      _ ≤ β * Γ * (t * t) := by gcongr
      _ = β * (Γ * (t * t)) := by ring
      _ ≤ β * (t * (t * t)) := by have := h.Γ_le_t; gcongr
      _ = β * t ^ 3 := by ring
      _ ≤ β * R.hmax := by have := h.cube_le.trans hs; gcongr
  constructor
  · refine markovError_le (c := 3 * Real.log x) (N := 10 * x) (M := 5 * l) (Nat.cast_nonneg _) (by positivity)
      (prefactor_le h hc) (hn.trans_eq ?_) (sites_eq_exp h).le ?_ ?_
    · rw [h.s_eq, ← Real.exp_nat_mul]
      norm_num
    · have e : RingMarkov.rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 * (R.w / 200)) =
          β * R.w / (400 * (1 + b)) := by
        unfold RingMarkov.rate
        field_simp
        ring
      rw [e, le_div_iff₀ (by positivity)]
      refine le_trans ?_ hw
      calc (112000 * 42 * x + 3 * Real.log x + 10 * x + 1) * (400 * (1 + b))
          ≤ (112000 * 42 + 14) * x * (400 * (1 + b)) := by gcongr; linarith
        _ = _ := by ring
    · refine le_trans ?_ (far (C := 112000 * 42 + 9) (by norm_num) h1)
      linarith
  · have key : 112000 * (6 * ((a : ℝ) + 9) + 1) * l + 3 * Real.log x + 5 * l + 1 ≤
        RingMarkov.rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 * R.hmax) := by
      refine le_trans ?_ (far (C := 112000 * (6 * ((a : ℝ) + 9) + 1) + 9) (by positivity) h2)
      have h3 : 112000 * (6 * ((a : ℝ) + 9) + 1) * l ≤ 112000 * (6 * ((a : ℝ) + 9) + 1) * t := by gcongr
      linarith
    exact markovError_le (N := 5 * l) le_rfl (by positivity) (prefactor_le h hc) (Real.exp_pos _).le
      (sites_eq_exp h).le key key

end Parameters

end FirstRing

end Part5

section Part6
open Reg GibbsMarkov RingMarkov

namespace FirstRing
open RingPressure

section Parameters
variable {L : ℕ} {R : RingData L} {Γ b x l t : ℝ} {q ρ₀ a k : ℕ} [NeZero q]

/-- The constants that have to be large, for the exponent `a` of the accuracy and the exponent `k` of the
number of marks. They are compared with `Γ`. -/
structure Constants (ρ₀ q a k : ℕ) [NeZero q] (CΛ Γ : ℝ) : Prop where
  ref : CΛ ≤ Γ
  belt : beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Γ
  dim : (q : ℝ) ≤ Γ
  abs : 1289618 ≤ Γ
  range : 7200 * (2 * (k : ℝ) + a + 24) * ρ₀ + 16800 * ((a : ℝ) + 9) * ρ₀ < Γ
  acc : 4 * ((a : ℝ) + 9) + 1 ≤ Γ
  near₁ : 3600 * (2 * (k : ℝ) + a + 24) * (112000 * (5 * k + a + 95) + k + 26) ≤
    beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ
  near₂ : 7200 * (2 * (k : ℝ) + a + 24) * (112000 * (5 * k + a + 95) + 9) ≤
    beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ
  far : 2400 * (7 * ((a : ℝ) + 9) + 3 * (2 * k + a + 24)) * (112000 * (6 * (a + 9) + 1) + 9) ≤
    beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ
  strip₁ : 2 * (112000 * 42 + 9) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ
  strip₂ : 2 * (112000 * (6 * ((a : ℝ) + 9) + 1) + 9) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ

/-- A large constant exists. -/
theorem exists_constants (ρ₀ q a k : ℕ) [NeZero q] {CΛ : ℝ} (hCΛ : 0 ≤ CΛ) :
    ∃ Γ : ℝ, Constants ρ₀ q a k CΛ Γ := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hρ : (0 : ℝ) ≤ ρ₀ := Nat.cast_nonneg ρ₀
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hβ : 0 < beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ := beltRate_pos q _ ρ₀
  have hc := (beltConst_pos q ((2 * ρ₀ + 1) ^ 2)).le
  -- the conditions with the rate are of the form `z ≤ β Γ`
  have aux : ∀ {z Γ : ℝ}, 0 ≤ z → z / beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ ≤ Γ →
      z ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ := fun _ h => by
    rwa [div_le_iff₀ hβ, mul_comm] at h
  obtain ⟨z₁, hz₁⟩ : ∃ z, z = 3600 * (2 * (k : ℝ) + a + 24) * (112000 * (5 * k + a + 95) + k + 26) := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z, z = 7200 * (2 * (k : ℝ) + a + 24) * (112000 * (5 * k + a + 95) + 9) := ⟨_, rfl⟩
  obtain ⟨z₃, hz₃⟩ : ∃ z, z = 2400 * (7 * ((a : ℝ) + 9) + 3 * (2 * k + a + 24)) *
    (112000 * (6 * (a + 9) + 1) + 9) := ⟨_, rfl⟩
  obtain ⟨z₄, hz₄⟩ : ∃ z : ℝ, z = 2 * (112000 * 42 + 9) := ⟨_, rfl⟩
  obtain ⟨z₅, hz₅⟩ : ∃ z, z = 2 * (112000 * (6 * ((a : ℝ) + 9) + 1) + 9) := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u, u = 7200 * (2 * (k : ℝ) + a + 24) * ρ₀ + 16800 * ((a : ℝ) + 9) * ρ₀ := ⟨_, rfl⟩
  have p₁ : 0 ≤ z₁ := by rw [hz₁]; positivity
  have p₂ : 0 ≤ z₂ := by rw [hz₂]; positivity
  have p₃ : 0 ≤ z₃ := by rw [hz₃]; positivity
  have p₄ : 0 ≤ z₄ := by rw [hz₄]; positivity
  have p₅ : 0 ≤ z₅ := by rw [hz₅]; positivity
  have p₆ : 0 ≤ u₁ := by rw [hu₁]; positivity
  have q₁ := div_nonneg p₁ hβ.le
  have q₂ := div_nonneg p₂ hβ.le
  have q₃ := div_nonneg p₃ hβ.le
  have q₄ := div_nonneg p₄ hβ.le
  have q₅ := div_nonneg p₅ hβ.le
  refine ⟨CΛ + beltConst q ((2 * ρ₀ + 1) ^ 2) + q + 1289618 + u₁ + (4 * ((a : ℝ) + 9) + 1) +
    z₁ / beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ + z₂ / beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ +
    z₃ / beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ + z₄ / beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ +
    z₅ / beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀, ?_⟩
  constructor
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [← hu₁]; linarith
  · linarith
  · rw [← hz₁]; exact aux p₁ (by linarith)
  · rw [← hz₂]; exact aux p₂ (by linarith)
  · rw [← hz₃]; exact aux p₃ (by linarith)
  · rw [← hz₄]; exact aux p₄ (by linarith)
  · rw [← hz₅]; exact aux p₅ (by linarith)

/-- **All conditions of the comparison hold for the first ring.** There are `n₁ = ⌈6 (a + 9) log r⌉` steps
with shortened belts and `n₂ = ⌈2 (2 k + a + 24) log x⌉` full steps. The sites within `x^10` of the centers
of the openings are near for the sweep. The sizes are `Λ = r^{a+9}`, `Λ₀ = s^10`, `Λₛ = x^{k+22}`, `Λ₁ =
x^{k+1}`, and the cap for the fields is `r^{12 (a+9)}`. -/
theorem ringParamsTwo (h : FirstLengths R Γ b x l t k (k + a + 22)) {Cm : ℕ} {CΛ : ℝ} (hCΛ0 : 0 ≤ CΛ)
    (hc : Constants ρ₀ q a k CΛ Γ) (ha1 : 1 ≤ a) (hm : (2 * Cm + 1) * R.s ≤ R.hmax)
    (hh : (R.hmax : ℝ) ≤ (R.s : ℝ) ^ 2) (hw1 : (1 + b) * x ≤ R.w)
    (hw : 400 * (112000 * 42 + 14) * ((1 + b) * x) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * R.w) :
    RingParamsTwo R q ρ₀ b ((R.r : ℝ) ^ 5) ((R.r : ℝ) ^ a) (steps a l) (fullSteps k a (Real.log x)) (Cm * R.s)
      (reach x) (Real.exp (3 * t)) (CΛ * (1 + b) * (R.s : ℝ) ^ 2) ((R.r : ℝ) ^ (a + 9)) ((R.s : ℝ) ^ 10)
      (x ^ (k + 22)) (x ^ (k + 1)) ((R.r : ℝ) ^ (12 * (a + 9)))
      (Real.exp (-(112000 * (5 * k + a + 95) * Real.log x))) (Real.exp (-(112000 * (6 * (a + 9) + 1) * l)))
      (Real.exp (-(112000 * 42 * x))) (Real.exp (-(112000 * (6 * (a + 9) + 1) * l))) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hρ : (0 : ℝ) ≤ ρ₀ := Nat.cast_nonneg ρ₀
  have hx := h.x_ge
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : 1000 ≤ l := hx.trans h.x_le_l
  have hz := h.one_le_log
  have hzx := log_le_self h
  have hs := h.s_ge
  have hs1 : (1 : ℝ) ≤ R.s := by linarith
  have hsr := h.s_le_r
  have hr1 : (1 : ℝ) ≤ R.r := hs1.trans hsr
  have hb := h.b_nonneg
  have hZ := le_reach x
  have hxw : x ≤ R.w := (le_mul_of_one_le_left hx0.le (by linarith)).trans hw1
  have hsh : (R.s : ℝ) ≤ R.hmax := by
    have h1 : R.s ≤ (2 * Cm + 1) * R.s := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast h1.trans hm
  -- powers of `x` are at most `s`
  have hpow : ∀ {n : ℕ}, n ≤ k + a + 22 → x ^ n ≤ R.s := fun hn =>
    (pow_le_pow_right₀ hx1 hn).trans h.pow_le
  have hsΛ : (R.s : ℝ) ≤ (R.r : ℝ) ^ (a + 9) := hsr.trans (le_self_pow₀ hr1 (by omega))
  have hKs : 4 * (R.K : ℝ) ≤ R.s := h.marks.trans (hpow (by omega))
  obtain ⟨n1, n2, n3, -⟩ := sizes_near (q := q) (a := 1) h.toLengths hc.ref hc.dim hc.abs hh
    (by rwa [pow_one])
  obtain ⟨m1, m2, m3⟩ := sizes_all (q := q) (a := a) h.toLengths hc.ref hc.dim
    (hKs.trans (le_self_pow₀ hs1 (by omega)))
  obtain ⟨p1, p2⟩ := markov_strip (a := a) h hc.belt hsh n1 hw hc.strip₁ hc.strip₂
  have hlogq : Real.log q ≤ x := by
    have h1 : Real.log q ≤ q := Real.log_le_self (Nat.cast_nonneg _)
    exact h1.trans (hc.dim.trans h.le_x)
  have hlogq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hx4 : x ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
  have hrange := hc.range
  have r1 : 0 ≤ 7200 * (2 * (k : ℝ) + a + 24) * ρ₀ := by positivity
  have r2 : 0 ≤ 16800 * ((a : ℝ) + 9) * ρ₀ := by positivity
  have hn₂ := fullSteps_le k a hz
  refine
  { steps₁ := one_le_steps a (by linarith)
    steps₂ := one_le_fullSteps k a hz
    width := ?_
    reach₁ := ?_
    reach₂ := ?_
    reach_le := ?_
    margin := ?_
    sites_le := annulus_le h.toLengths
    cs_nonneg := by positivity
    one_le_sweep := one_le_pow₀ hx1
    sweep_le := (hpow (by omega)).trans hsΛ
    one_le_near := one_le_pow₀ hs1
    near_le := (pow_le_pow_left₀ (by linarith) hsr 10).trans (pow_le_pow_right₀ hr1 (by omega))
    sectors := ?_
    sectors_le := (hpow (by omega)).trans hsΛ
    sweep_dim := ?_
    near_dim := n2
    near_ref := n3
    dim := m1
    ref := m2
    norm := m3
    cap_pos := by positivity
    markov := markov_sweep h hc.belt hw1 hc.near₁ hc.near₂
    markov' := markov_sweep_far h hc.belt hc.far
    privacy := p1
    privacy' := p2
    small := ?_ }
  · have h2 : 1200 * (fullSteps k a (Real.log x) : ℝ) * ρ₀ < R.w := by
      calc 1200 * (fullSteps k a (Real.log x) : ℝ) * ρ₀
          ≤ 1200 * (3 * (2 * (k : ℝ) + a + 24) * Real.log x) * ρ₀ := by gcongr
        _ = 3600 * (2 * (k : ℝ) + a + 24) * ρ₀ * Real.log x := by ring
        _ ≤ 7200 * (2 * (k : ℝ) + a + 24) * ρ₀ * Real.log x := by gcongr; norm_num
        _ < Γ * Real.log x := by gcongr; linarith
        _ ≤ Γ * Real.log x ^ 2 := by
            have h3 := h.one_le_Γ
            gcongr
            exact le_self_pow₀ hz (by norm_num)
        _ ≤ x := h.log_sq_le
        _ ≤ R.w := hxw
    exact_mod_cast h2
  · have h1 := steps_le a (by linarith : 1 ≤ l)
    have h2 : 2400 * (steps a l : ℝ) * ρ₀ < reach x := by
      calc 2400 * (steps a l : ℝ) * ρ₀ ≤ 2400 * (7 * ((a : ℝ) + 9) * x ^ 4) * ρ₀ := by
            have := h.l_le_pow
            gcongr
            exact h1.trans (by gcongr)
        _ = 16800 * ((a : ℝ) + 9) * ρ₀ * x ^ 4 := by ring
        _ < Γ * x ^ 4 := by gcongr; linarith
        _ ≤ x * x ^ 4 := by have := h.le_x; gcongr
        _ = x ^ 5 := by ring
        _ ≤ x ^ 10 := pow_le_pow_right₀ hx1 (by norm_num)
        _ ≤ reach x := hZ
    exact_mod_cast h2
  · have h2 : 2400 * (fullSteps k a (Real.log x) : ℝ) * ρ₀ < reach x := by
      calc 2400 * (fullSteps k a (Real.log x) : ℝ) * ρ₀
          ≤ 2400 * (3 * (2 * (k : ℝ) + a + 24) * x) * ρ₀ := by
            gcongr
            exact hn₂.trans (by gcongr)
        _ = 7200 * (2 * (k : ℝ) + a + 24) * ρ₀ * x := by ring
        _ < Γ * x := by gcongr; linarith
        _ ≤ x * x := by have := h.le_x; gcongr
        _ = x ^ 2 := by ring
        _ ≤ x ^ 10 := pow_le_pow_right₀ hx1 (by norm_num)
        _ ≤ reach x := hZ
    exact_mod_cast h2
  · have h2 : (reach x : ℝ) ≤ 400 * R.hmax := by
      have h3 := reach_le hx1
      have h4 : x ^ 10 ≤ R.s := hpow (by omega)
      linarith
    exact_mod_cast h2
  · refine le_trans ?_ hm
    calc 2 * (Cm * R.s) = 2 * Cm * R.s := by ring
      _ ≤ (2 * Cm + 1) * R.s := Nat.mul_le_mul_right _ (by omega)
  · calc 4 * (R.K : ℝ) + 1 ≤ x ^ k + x ^ k := add_le_add h.marks (one_le_pow₀ hx1)
      _ = 2 * x ^ k := by ring
      _ ≤ x * x ^ k := by gcongr; linarith
      _ = x ^ (k + 1) := by ring
  · calc (R.sweepCount (reach x) : ℝ) * Real.log q ≤ x ^ (k + 21) * x := by
          have := sweepCount_le h
          gcongr
      _ = x ^ (k + 22) := by ring
  · have hl0 : 0 ≤ l := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_) <;> positivity

end Parameters

end FirstRing

end Part6

section Part7
open Reg GibbsMarkov RingMarkov RingPressure

/-! ### The comparison for the first ring -/

namespace FirstRing

/-- The comparison for given lengths, if the constant `Γ` in `FirstLengths` is large enough. -/
theorem comparison_of_lengths {L : ℕ} [NeZero L] {R : RingData L} {Γ b l t : ℝ} {q ρ₀ a k e : ℕ} [NeZero q]
    {H : Interaction L q ρ₀ b} {Dsk : Finset (Site L)} {F : Finset (Finset (Site L))} {D₀ : ℕ} {v : ℝ}
    (hg : R.Separated) (h : FirstLengths R Γ b (Real.log R.s) l t k (k + a + 22)) {Cm : ℕ} {CΛ : ℝ}
    (hCΛ0 : 0 ≤ CΛ) (hc : Constants ρ₀ q a k CΛ Γ) (ha1 : 1 ≤ a) (he : 1 ≤ e)
    (href : HasReference H (Cm * R.s) (Real.exp (3 * t)) (Real.exp (-t)) (CΛ * (1 + b) * (R.s : ℝ) ^ 2))
    (hρ : ρ₀ ≤ R.r₀) (hth : trialThreshold ρ₀ e * (1 + b) ≤ Real.log R.s) (hm : (2 * Cm + 1) * R.s ≤ R.hmax)
    (hh : R.hmax ≤ R.s ^ 2) (hw1 : (1 + b) * Real.log R.s ≤ R.w)
    (hw : 400 * (112000 * 42 + 14) * ((1 + b) * Real.log R.s) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * R.w)
    (hv1 : 12 * (ρ₀ + 1) * (1 + b) * R.w ≤ v) (hv2 : v ≤ R.s)
    (hN1 : (4 * e + 4) * Real.log R.s * Real.exp ((trialCost e + 1) * v) ≤ R.N)
    (hN2 : R.N ≤ Real.exp ((trialCost e + 2) * v)) (hDsk : #Dsk ≤ R.r ^ 4)
    (hD₀ : R.g ≤ D₀) (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ Dsk) :
    PressureComparison (R.farSites Dsk D₀) (∑ Z ∈ F, H.term Z)
      (fun ξ : R.Opening q ((R.r : ℝ) ^ (12 * (a + 9))) => R.opened H F ξ.1.1 ξ.1.2) ((R.r : ℝ) ^ a)
      (2 / Real.log R.s ^ a) := by
  have hpar := ringParamsTwo (q := q) (ρ₀ := ρ₀) (a := a) h hCΛ0 hc ha1 hm (by exact_mod_cast hh) hw1 hw
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log R.s := ⟨_, rfl⟩
  rw [← hx] at h hth hw1 hN1 hpar ⊢
  have hx1 := h.x_ge
  have hx0 : 0 < x := by linarith
  have hb := h.b_nonneg
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hs1 : (1 : ℝ) ≤ R.s := by linarith [h.s_ge]
  have hpow : ∀ {n : ℕ}, n ≤ k + a + 22 → x ^ n ≤ R.s := fun hn =>
    (pow_le_pow_right₀ (by linarith) hn).trans h.pow_le
  have hse : (R.s : ℝ) ≤ (R.s : ℝ) ^ e := le_self_pow₀ hs1 (by omega)
  have hK : 4 * (R.K : ℝ) ≤ (R.s : ℝ) ^ e := (h.marks.trans (hpow (by omega))).trans hse
  -- the cost of a trial
  have hwpos : (0 : ℝ) ≤ R.w := Nat.cast_nonneg _
  have hv3 : x ≤ v := by
    refine le_trans ?_ hv1
    have h2 : x ≤ R.w := (le_mul_of_one_le_left hx0.le (by linarith)).trans hw1
    have h3 : (0 : ℝ) ≤ ρ₀ := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ 12 * (ρ₀ + 1) * (1 + b) := by nlinarith
    exact h2.trans (le_mul_of_one_le_left hwpos h4)
  have hv4 : trialThreshold ρ₀ e * v ≤ R.s * x := by
    have h2 : trialThreshold ρ₀ e ≤ x := by
      have h3 := (one_le_cutThreshold ρ₀).trans (cutThreshold_le_trialThreshold ρ₀ e)
      exact le_trans (by nlinarith) hth
    calc trialThreshold ρ₀ e * v ≤ x * v := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ x * R.s := mul_le_mul_of_nonneg_left hv2 hx0.le
      _ = R.s * x := mul_comm _ _
  -- the error
  have hacc := hc.acc
  have hx5 : 1 + ((a : ℝ) + 9) * l ≤ x ^ 5 := by
    have h2 : 1 ≤ x ^ 4 := one_le_pow₀ (by linarith)
    calc 1 + ((a : ℝ) + 9) * l ≤ x ^ 4 + (a + 9) * x ^ 4 := by
          have := h.l_le_pow
          gcongr
      _ = (a + 10) * x ^ 4 := by ring
      _ ≤ x * x ^ 4 := by have := h.le_x; gcongr; linarith
      _ = x ^ 5 := by ring
  have hlogpow : ((k : ℝ) + a + 22) * Real.log x ≤ x := by
    have h2 := h.pow_le
    rw [h.s_eq, pow_eq_exp h, Real.exp_le_exp] at h2
    push_cast at h2
    exact h2
  have hεr : Real.exp (-t) ≤ Real.exp (-(4 * ((a : ℝ) + 9) * l)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    calc 4 * ((a : ℝ) + 9) * l ≤ 4 * ((a : ℝ) + 9) * x ^ 4 := by have := h.l_le_pow; gcongr
      _ ≤ Γ * x ^ 4 := by gcongr; linarith
      _ ≤ t := h.le_t
  have herr := ringErrorTwo_le (a := a) (k := k) (by linarith [hc.abs, h.le_x]) h.x_le_l hx5 hlogpow
    (le_steps a l) (le_fullSteps k a (Real.log x)) hεr
  rw [← h.s_eq, ← h.r_eq] at herr
  have hinv : 1 / (R.s : ℝ) ^ e ≤ 1 / x ^ a :=
    one_div_le_one_div_of_le (by positivity) ((hpow (by omega)).trans hse)
  intro B₁ B₂ hB₁ hB₂ sB₁ sB₂ nB₁ nB₂ η₀ hop
  have key := RingData.pressure_le_explicit_twoNear (H := H) hg hρ hF hv1 (by rwa [← hx]) (by rwa [← hx])
    (by rwa [← hx]) hK (by rwa [← hx]) hN2 (sites_le h.toLengths hDsk) hpar href hD₀ hB₁ hB₂ sB₁ sB₂ nB₁ nB₂
    (η₀ := η₀) fun σ P hP => hop ⟨(σ, P), hP⟩
  refine le_trans ?_ key
  have h1 : 2 / x ^ a = 1 / x ^ a + 1 / x ^ a := by ring
  linarith

end FirstRing

/-- **Proposition 12 of the paper: the comparison for the first ring**, with few marks and small openings.
Two Hamiltonians on a disk have the same ordinary terms, and they differ by operators `B⁺`, `B⁻` far outside
of the ring. Suppose that for every choice of the openings, and for all separate fields of norm at most
`r^{12 (a + 9)}` on the arcs, the pressures of the opened Hamiltonians are ordered up to `η₀`. Then the
pressures of the two Hamiltonians are ordered up to `η₀ + 2 (log s)^{-a}`.

The constants `Ch` and `Cw` for the width of the band and of the openings depend only on `ρ₀` and `q`. The
constant `C` depends also on the exponents `a` of the accuracy, `k` of the number of marks and `e` of the
trials. The candidates at a mark have to be separated, `R.Separated`. In comparison with
`exists_ring_comparison`:
* the openings have the radius `w ≥ Cw (1 + b) log s`, without the square of `log s`;
* the number `4 K` of marks is at most `(log s)^k`, and `log r ≤ (log s)⁴`;
* the accuracy is a power of `1 / log s` instead of `1 / s`.

The replacements do not depend on the operators `B⁺`, `B⁻`. -/
theorem exists_first_ring_comparison (ρ₀ q : ℕ) [NeZero q] :
    ∃ (Ch : ℕ) (Cw : ℝ), 1 ≤ Ch ∧ 1 ≤ Cw ∧ ∀ (a k e : ℕ), 1 ≤ a → 1 ≤ e → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) (G : Scales L ρ₀) (R : RingData L)
        {Dsk : Finset (Site L)} {F : Finset (Finset (Site L))} {D₀ : ℕ} {v : ℝ},
        G.M = 10000 → R.s = G.s → ρ₀ ≤ R.r₀ → R.Separated →
        C * (1 + b) ≤ Real.log R.s → Ch * R.s ≤ R.hmax → R.hmax ≤ R.s ^ 2 →
        Cw * (1 + b) * Real.log R.s ≤ R.w →
        12 * (ρ₀ + 1) * (1 + b) * R.w ≤ v → v ≤ R.s →
        (4 * e + 4) * Real.log R.s * Real.exp ((trialCost e + 1) * v) ≤ R.N →
        R.N ≤ Real.exp ((trialCost e + 2) * v) →
        4 * (R.K : ℝ) ≤ Real.log R.s ^ k → Real.log R.r ≤ Real.log R.s ^ 4 →
        #Dsk ≤ R.r ^ 4 → R.g ≤ D₀ → (∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ Dsk) →
        PressureComparison (R.farSites Dsk D₀) (∑ Z ∈ F, H.term Z)
          (fun ξ : R.Opening q ((R.r : ℝ) ^ (12 * (a + 9))) => R.opened H F ξ.1.1 ξ.1.2) ((R.r : ℝ) ^ a)
          (2 / Real.log R.s ^ a) := by
  obtain ⟨C₀, Cm, CΛ', href⟩ := referenceStates ρ₀ q 1
  obtain ⟨CΛ, hCΛ0, hCΛ'⟩ : ∃ CΛ : ℝ, 0 ≤ CΛ ∧ CΛ' ≤ CΛ := ⟨max CΛ' 0, le_max_right _ _, le_max_left _ _⟩
  have hβ : 0 < beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ := beltRate_pos q _ ρ₀
  obtain ⟨W, hW, hWβ⟩ : ∃ W : ℝ, 0 ≤ W ∧ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * W = 400 * (112000 * 42 + 14) :=
    ⟨_, by positivity, mul_div_cancel₀ _ hβ.ne'⟩
  refine ⟨2 * Cm + 1, 1 + W, by omega, by linarith, fun a k e ha1 he => ?_⟩
  obtain ⟨Γ, hc⟩ := FirstRing.exists_constants ρ₀ q a k hCΛ0
  obtain ⟨X, hX1, hX⟩ := FirstRing.exists_large Γ (k + a + 22)
  have ay := abs_nonneg C₀
  have at' := abs_nonneg (trialThreshold ρ₀ e)
  refine ⟨X + |C₀| + |trialThreshold ρ₀ e|, by linarith, ?_⟩
  intro L _ b H G R Dsk F D₀ v hM hsG hρ hg hC hh1 hh2 hw hv1 hv2 hN1 hN2 hK hlr hDsk hD₀ hF
  have hb := Restoration.strength_nonneg H
  have hy1 : 1 ≤ 1 + b := by linarith
  -- the consequences of the first condition
  have use : ∀ {c : ℝ}, c ≤ X + |C₀| + |trialThreshold ρ₀ e| → c * (1 + b) ≤ Real.log R.s := fun hc =>
    (mul_le_mul_of_nonneg_right hc (by linarith)).trans hC
  have c1 : X ≤ Real.log R.s := (le_mul_of_one_le_right (by linarith) hy1).trans (use (by linarith))
  have c2 : C₀ * (1 + b) ≤ Real.log G.s := by
    rw [← hsG]
    exact use (by linarith [le_abs_self C₀])
  have c3 := use (c := trialThreshold ρ₀ e) (by linarith [le_abs_self (trialThreshold ρ₀ e)])
  have c4 : 1 + b ≤ Real.log R.s := (le_mul_of_one_le_left (by linarith) hX1).trans (use (by linarith))
  obtain ⟨g1, g2, g3, g4, g5⟩ := hX _ c1
  have hΓ : 1000 ≤ Γ := by linarith [hc.abs]
  have hs0 : (0 : ℝ) < R.s := by
    rcases Nat.eq_zero_or_pos R.s with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at g1; linarith
    · exact_mod_cast h
  have ht8 : (R.s : ℝ) ^ (1 / 8 : ℝ) = Real.exp (Real.log R.s / 8) := by
    rw [Real.rpow_def_of_pos hs0]
    congr 1
    ring
  have hlen := Lengths.of_log R hb hΓ g1 g2 c4 (by
    rw [ht8]
    refine hlr.trans (le_trans ?_ g2)
    exact le_mul_of_one_le_left (by positivity) (by linarith))
  have hlen' : FirstRing.FirstLengths R Γ b (Real.log R.s) (Real.log R.r) (Real.exp (Real.log R.s / 8)) k
      (k + a + 22) := ⟨hlen, hlr, g3, g4, by rwa [Real.exp_log hs0] at g5, hK⟩
  have hyx : 0 ≤ (1 + b) * Real.log R.s := by have := hlen.x_ge; positivity
  have hw' : (1 + W) * ((1 + b) * Real.log R.s) ≤ R.w := by rw [← mul_assoc]; exact hw
  have hw1 : (1 + b) * Real.log R.s ≤ R.w := (le_mul_of_one_le_left hyx (by linarith)).trans hw'
  have hw2 : 400 * (112000 * 42 + 14) * ((1 + b) * Real.log R.s) ≤
      beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * R.w := by
    rw [← hWβ, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (by linarith) hyx).trans hw') hβ.le
  -- the reference states
  have h1 := href H G hM c2
  rw [← hsG, ht8, one_mul] at h1
  have href' := h1.mono le_rfl le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCΛ' (by linarith)) (by positivity : (0 : ℝ) ≤ (R.s : ℝ) ^ 2))
  exact FirstRing.comparison_of_lengths hg hlen' hCΛ0 hc ha1 he href' hρ c3 hh1 hh2 hw1 hw2 hv1 hv2 hN1 hN2
    hDsk
    hD₀ hF

/-- **The comparison for the first ring in a disk of the mesh**, in the form of the hypothesis of
`exists_order_disk`. The numerical conditions are those of `exists_first_ring_comparison`. -/
theorem exists_first_disk_comparison (ρ₀ q : ℕ) [NeZero q] :
    ∃ (Ch : ℕ) (Cw : ℝ), 1 ≤ Ch ∧ 1 ≤ Cw ∧ ∀ (a k e : ℕ), 1 ≤ a → 1 ≤ e → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} (S : DiskData G) {v : ℝ},
        G.M = 10000 → S.s = G.s → S.toRingData.Separated →
        C * (1 + b) ≤ Real.log S.s → Ch * S.s ≤ S.hmax → S.hmax ≤ S.s ^ 2 →
        Cw * (1 + b) * Real.log S.s ≤ S.w →
        12 * (ρ₀ + 1) * (1 + b) * S.w ≤ v → v ≤ S.s →
        (4 * e + 4) * Real.log S.s * Real.exp ((trialCost e + 1) * v) ≤ S.N →
        S.N ≤ Real.exp ((trialCost e + 2) * v) →
        4 * (S.K : ℝ) ≤ Real.log S.s ^ k → Real.log S.r ≤ Real.log S.s ^ 4 →
        PressureComparison (S.disk \ S.deep) (S.diskHam H)
          (fun ξ : S.Repl q ((S.r : ℝ) ^ (12 * (a + 9))) => S.openedHam H ξ.1.1 ξ.1.2) ((S.r : ℝ) ^ a)
          (2 / Real.log S.s ^ a) := by
  obtain ⟨Ch, Cw, h1, h2, h⟩ := exists_first_ring_comparison ρ₀ q
  refine ⟨Ch, Cw, h1, h2, fun a k e ha1 he => ?_⟩
  obtain ⟨C, h3, h⟩ := h a k e ha1 he
  refine ⟨C, h3, ?_⟩
  intro L _ b H G S v hM hsG hg hC hh1 hh2 hw hv1 hv2 hN1 hN2 hK hlr
  have h4 := S.lengths
  have h5 := S.toRingData.scales
  have hcard : #S.disk ≤ S.r ^ 4 := by
    refine S.card_disk_le.trans ?_
    have h6 : 10 ≤ S.r := by omega
    calc 100 * S.r ^ 2 = 10 ^ 2 * S.r ^ 2 := by norm_num
      _ ≤ S.r ^ 2 * S.r ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h6 2)
      _ = S.r ^ 4 := by ring
  have key := h H G S.toRingData (Dsk := S.disk) (F := {Z | Z.Nonempty ∧ Z ⊆ S.disk}) (D₀ := S.g) hM hsG
    S.range_eq.ge hg hC hh1 hh2 hw hv1 hv2 hN1 hN2 hK hlr hcard le_rfl fun Z hZ _ =>
      ((mem_filter_univ Z).mp hZ).2
  have e1 : ∀ σ : S.Choice,
      ({Z ∈ ({Z | Z.Nonempty ∧ Z ⊆ S.disk} : Finset (Finset (Site L))) | S.IsOuter σ Z} :
        Finset (Finset (Site L))) =
      ({Z | Z ⊆ S.disk ∧ S.IsOuter σ Z} : Finset (Finset (Site L))) := fun σ => by
    ext Z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, h6⟩, h7⟩
      exact ⟨h6, h7⟩
    · rintro ⟨h6, h7⟩
      obtain ⟨p, hp, -⟩ := h7.2
      exact ⟨⟨⟨p, hp⟩, h6⟩, h7⟩
  have e2 : (fun ξ : S.Repl q ((S.r : ℝ) ^ (12 * (a + 9))) => S.openedHam H ξ.1.1 ξ.1.2) =
      fun ξ : S.Repl q ((S.r : ℝ) ^ (12 * (a + 9))) =>
        S.toRingData.opened H {Z | Z.Nonempty ∧ Z ⊆ S.disk} ξ.1.1 ξ.1.2 := by
    funext ξ
    unfold DiskData.openedHam RingData.opened
    rw [e1]
  rw [e2]
  refine PressureComparison.mono key (fun p hp => ?_) le_rfl le_rfl
  have h6 := DiskData.le_rho_of_mem_sdiff_deep hp
  exact mem_filter.mpr ⟨(mem_sdiff.mp hp).1, by omega⟩

end Part7

/-! ### The lengths of the first ring, Eq. (338) -/

namespace LengthConsts

/-- The ratio `r / u` of the radius of the first ring and the distance of the marks, `10^12 ⌈log s⌉^k`. -/
def firstRatio (k s : ℕ) : ℕ := 10 ^ 12 * ⌈Real.log s⌉₊ ^ k

variable (K : LengthConsts) (k : ℕ) (y : ℝ) (s : ℕ)

/-- The radius `w = ⌈Cw y log s⌉` of an opening of the first ring. -/
def firstWidth : ℕ := ⌈K.Cw * y * Real.log s⌉₊

/-- The cost `v` of one trial for the first ring. -/
def firstPrice : ℝ := K.Cv * y * K.firstWidth y s

/-- The number `N` of candidates at a mark of the first ring, Eq. (346). -/
def firstCand : ℕ := ⌈(4 * K.a + 4) * Real.log s * Real.exp ((trialCost K.a + 1) * K.firstPrice y s)⌉₊

/-- The distance `u` between two marks of the first ring. The distance between two candidates is `K.spacing
s`. -/
def firstGap : ℕ := 10 ^ 5 * (K.firstCand y s * K.spacing s)

/-- The radius of the first ring. -/
def firstRadius : ℕ := firstRatio k s * K.firstGap y s

/-- The inequalities between the lengths of the first ring. -/
structure FirstGood (r₀ : ℕ) : Prop where
  one_le_y : 1 ≤ y
  one_le_log : 1 ≤ Real.log s
  /-- The width of an opening is between `Cw y log s` and twice this number. -/
  le_width : K.Cw * y * Real.log s ≤ K.firstWidth y s
  width_le : (K.firstWidth y s : ℝ) ≤ 2 * (K.Cw * y * Real.log s)
  range_le : r₀ ≤ K.firstWidth y s
  width_le_s : K.firstWidth y s ≤ s
  one_le_width : 1 ≤ K.firstWidth y s
  le_cand : (4 * K.a + 4) * Real.log s * Real.exp ((trialCost K.a + 1) * K.firstPrice y s) ≤ K.firstCand y s
  cand_le : (K.firstCand y s : ℝ) ≤ Real.exp ((trialCost K.a + 2) * K.firstPrice y s)
  one_le_cand : 1 ≤ K.firstCand y s

variable {K y s}

theorem FirstGood.s_pos {r₀ : ℕ} (h : K.FirstGood y s r₀) : 0 < s := by
  rcases Nat.eq_zero_or_pos s with h1 | h1
  · have := h.one_le_log
    rw [h1, Nat.cast_zero, Real.log_zero] at this
    linarith
  · exact h1

/-- **The candidates of the first ring are separated.** The spacing `g` of the candidates is large compared
with the openings, the bands and the cells. -/
theorem FirstGood.separated {r₀ : ℕ} (h : K.FirstGood y s r₀) :
    10000 * (K.firstWidth y s + K.Ch * s + r₀ + s) ≤ K.spacing s := by
  have h1 := h.range_le
  have h2 := h.width_le_s
  have h3 : s ≤ K.Ch * s := Nat.le_mul_of_pos_left _ K.one_le_Ch
  unfold spacing
  omega

/-- **The inequalities hold for large cells**, `log s ≥ C y`. -/
theorem exists_firstGood (K : LengthConsts) (r₀ : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {y : ℝ} {s : ℕ}, 1 ≤ y → C * y ≤ Real.log s → K.FirstGood y s r₀ := by
  have hw := K.one_le_Cw
  have hv := K.one_le_Cv
  have ht := abs_nonneg (trialThreshold r₀ K.a)
  have hr : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  refine ⟨K.Cw + r₀ + |trialThreshold r₀ K.a|, by linarith, fun {y s} hy hs => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log s := ⟨_, rfl⟩
  rw [← hx] at hs
  have h1 : K.Cw * y ≤ x := le_trans (by nlinarith) hs
  have h2 : K.Cw + r₀ + |trialThreshold r₀ K.a| ≤ x := le_trans (le_mul_of_one_le_right (by positivity) hy) hs
  have hx1 : 1 ≤ x := by linarith
  have hs0 : (0 : ℝ) < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [hx, h, Nat.cast_zero, Real.log_zero] at hx1; linarith
    · exact_mod_cast h
  have hexp : Real.exp x = s := by rw [hx]; exact Real.exp_log hs0
  -- the width
  obtain ⟨z, hz⟩ : ∃ z, z = K.Cw * y * x := ⟨_, rfl⟩
  have hwy : 1 ≤ K.Cw * y := one_le_mul_of_one_le_of_one_le hw hy
  have hz1 : x ≤ z := by rw [hz]; exact le_mul_of_one_le_left (by linarith) hwy
  have hdef : K.firstWidth y s = ⌈z⌉₊ := by rw [firstWidth, ← hx, ← hz]
  have hzc : z ≤ K.firstWidth y s := by rw [hdef]; exact Nat.le_ceil _
  have hzc' : (K.firstWidth y s : ℝ) < z + 1 := by
    rw [hdef]; exact Nat.ceil_lt_add_one (by linarith)
  have hzs : z + 1 ≤ s := by
    have h3 := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ x) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one, zero_add,
      Nat.cast_one, div_one, Nat.succ_eq_add_one, Nat.reduceAdd, mul_one] at h3
    norm_num at h3
    have h4 : z ≤ x * x := by rw [hz]; exact mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [← hexp]
    have h5 : 0 ≤ x * ((x - 3 / 2) ^ 2) := by positivity
    nlinarith
  have hprice : x ≤ K.firstPrice y s := by
    have h3 : 1 ≤ K.Cv * y := one_le_mul_of_one_le_of_one_le hv hy
    have h4 : (0 : ℝ) ≤ K.firstWidth y s := Nat.cast_nonneg _
    rw [firstPrice]
    nlinarith
  obtain ⟨N, hN, hN'⟩ := exists_trial_count (r₀ := r₀) (a := K.a) (s := s) (v := K.firstPrice y s)
    (by rw [← hx]; exact (le_abs_self _).trans (by linarith)) (by rwa [← hx])
  refine ⟨hy, by rwa [← hx], by rwa [← hx, ← hz], by rw [← hx, ← hz]; linarith, ?_, ?_, ?_, Nat.le_ceil _,
    ?_, ?_⟩
  · have h3 : (r₀ : ℝ) ≤ K.firstWidth y s := by linarith
    exact_mod_cast h3
  · have h3 : (K.firstWidth y s : ℝ) ≤ s := by linarith
    exact_mod_cast h3
  · have h3 : (1 : ℝ) ≤ K.firstWidth y s := by linarith
    exact_mod_cast h3
  · refine le_trans ?_ hN'
    exact Nat.cast_le.mpr (show K.firstCand y s ≤ N from Nat.ceil_le.mpr hN)
  · refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
    rw [← hx]
    positivity

theorem one_le_ceil_log {s : ℕ} (h : 1 ≤ Real.log s) : 1 ≤ ⌈Real.log s⌉₊ :=
  Nat.one_le_ceil_iff.mpr (by linarith)

/-- **The size of the first ring, Eq. (341)**: `log r` is at most a multiple of `y² log s`. -/
theorem exists_log_firstRadius_le (K : LengthConsts) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {y : ℝ} {s r₀ : ℕ},
    K.FirstGood y s r₀ → 0 < K.firstRadius k y s ∧
      Real.log (K.firstRadius k y s) ≤ C * (y ^ 2 * Real.log s) := by
  have hw := K.one_le_Cw
  have hv := K.one_le_Cv
  have ht := trialCost_nonneg K.a
  have hc : (1 : ℝ) ≤ K.Ch := by exact_mod_cast K.one_le_Ch
  have hc0 : 0 ≤ Real.log K.Ch := Real.log_nonneg hc
  have h10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨22 * Real.log 10 + Real.log K.Ch + 1 + k + 2 * (trialCost K.a + 2) * K.Cv * K.Cw, by positivity,
    fun {y s r₀} h => ?_⟩
  have hs : 0 < s := h.s_pos
  have hN : 0 < K.firstCand y s := h.one_le_cand
  have hL : 0 < ⌈Real.log s⌉₊ := one_le_ceil_log h.one_le_log
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hN' : (0 : ℝ) < K.firstCand y s := by exact_mod_cast hN
  have hL' : (0 : ℝ) < ⌈Real.log s⌉₊ := by exact_mod_cast hL
  have hC : 0 < K.Ch := K.one_le_Ch
  have hc1 : (0 : ℝ) < K.Ch := by linarith
  have e : (K.firstRadius k y s : ℝ) =
      10 ^ 22 * K.Ch * s * K.firstCand y s * (⌈Real.log s⌉₊ : ℝ) ^ k := by
    simp only [firstRadius, firstRatio, firstGap, spacing]; push_cast; ring
  refine ⟨by unfold firstRadius firstRatio firstGap spacing; positivity, ?_⟩
  have hlc : Real.log ⌈Real.log s⌉₊ ≤ Real.log s := by
    have h1 := Real.log_le_sub_one_of_pos hL'
    have h2 := (Nat.ceil_lt_add_one (a := Real.log s) (by linarith [h.one_le_log])).le
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log s := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hx]; exact h.one_le_log
  have h1 : Real.log (K.firstCand y s) ≤ (trialCost K.a + 2) * K.firstPrice y s :=
    (Real.log_le_iff_le_exp hN').mpr h.cand_le
  have h2 : K.firstPrice y s ≤ K.Cv * y * (2 * (K.Cw * y * x)) := by
    have := h.one_le_y
    rw [firstPrice, hx]
    exact mul_le_mul_of_nonneg_left h.width_le (by positivity)
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ h.one_le_y
  have h4 : x ≤ y ^ 2 * x := le_mul_of_one_le_left (by linarith) hy2
  have h3 : 1 ≤ y ^ 2 * x := hx1.trans h4
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hN'.ne',
    Real.log_mul (by positivity) hs'.ne', Real.log_mul (by positivity) hc1.ne', Real.log_pow, Real.log_pow]
  rw [← hx] at hlc ⊢
  have h5 : (trialCost K.a + 2) * K.firstPrice y s ≤
      (trialCost K.a + 2) * (K.Cv * y * (2 * (K.Cw * y * x))) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : (trialCost K.a + 2) * (K.Cv * y * (2 * (K.Cw * y * x))) =
      2 * (trialCost K.a + 2) * K.Cv * K.Cw * (y ^ 2 * x) := by ring
  have h7 : 22 * Real.log 10 ≤ 22 * Real.log 10 * (y ^ 2 * x) := le_mul_of_one_le_right (by positivity) h3
  have h8 : Real.log K.Ch ≤ Real.log K.Ch * (y ^ 2 * x) := le_mul_of_one_le_right hc0 h3
  have h9 : (k : ℝ) * Real.log ⌈x⌉₊ ≤ k * (y ^ 2 * x) := mul_le_mul_of_nonneg_left (hlc.trans h4) hk
  push_cast
  linarith

/-! ### The disks of the first ring -/

section Disk
variable {L r₀ : ℕ} {G : Scales L r₀}

/-- **The lengths of the disk of a first ring** for the cell size `s = G.s`. The ring has the radius
`r = 10^12 ⌈log s⌉^k u`, and the boundary of the disk is at the distance `D = r / 10^4`. -/
def firstLengths (K : LengthConsts) (k : ℕ) (y : ℝ) (G : Scales L r₀) (h : K.FirstGood y G.s r₀)
    (hM : G.M = 10000) (hL : 100 * K.firstRadius k y G.s ≤ L) : DiskLengths G where
  r := K.firstRadius k y G.s
  N := K.firstCand y G.s
  g := K.spacing G.s
  w := K.firstWidth y G.s
  hmax := K.Ch * G.s
  u := K.firstGap y G.s
  s := G.s
  D₁ := 10 ^ 4 * K.firstGap y G.s
  D := 10 ^ 8 * ⌈Real.log G.s⌉₊ ^ k * K.firstGap y G.s
  one_le_N := h.one_le_cand
  one_le_w := h.one_le_width
  w_le := h.width_le_s.trans (Nat.le_mul_of_pos_left _ K.one_le_Ch)
  range_le := h.range_le
  scale_g := h.separated.trans (Nat.le_mul_of_pos_left _ h.one_le_cand)
  scale_u := by unfold firstGap; exact Nat.mul_le_mul_right _ (by norm_num)
  scale_cell := by
    have h1 := G.side_lt (Nat.zero_le G.p)
    rw [G.len_zero, hM] at h1
    have h2 : 1 * K.spacing G.s ≤ K.firstCand y G.s * K.spacing G.s := Nat.mul_le_mul_right _ h.one_le_cand
    have h3 : G.s ≤ K.Ch * G.s := Nat.le_mul_of_pos_left _ K.one_le_Ch
    unfold firstGap
    unfold spacing at h2 ⊢
    omega
  scale_D₁ := le_of_eq (by norm_num)
  scale_D := by
    have h1 : 1 ≤ ⌈Real.log G.s⌉₊ ^ k := Nat.one_le_pow _ _ (one_le_ceil_log h.one_le_log)
    calc 10000 * (10 ^ 4 * K.firstGap y G.s) = 10 ^ 8 * 1 * K.firstGap y G.s := by ring
      _ ≤ 10 ^ 8 * ⌈Real.log G.s⌉₊ ^ k * K.firstGap y G.s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
  scale_r := le_of_eq (by unfold firstRadius firstRatio; ring)
  scale_L := hL

/-- **The candidates of the disks with these lengths are separated**, the condition `RingData.Separated`. -/
theorem first_disk_separated [NeZero L] (K : LengthConsts) {k : ℕ} {y : ℝ} {G : Scales L r₀}
    (h : K.FirstGood y G.s r₀) (hM : G.M = 10000) (hL : 100 * K.firstRadius k y G.s ≤ L) (c : Site L)
    (h₁ : G.IsEdge c.1) (h₂ : G.IsEdge c.2) :
    ((K.firstLengths k y G h hM hL).disk c h₁ h₂).toRingData.Separated := h.separated

/-- **The number of marks on a face** is between `(log s)^k` and `(log s)^{k+1} / 4`. -/
theorem first_marks (K : LengthConsts) {k : ℕ} {y : ℝ} (h : K.FirstGood y G.s r₀) (hM : G.M = 10000)
    (hL : 100 * K.firstRadius k y G.s ≤ L) (hx : 9 * 10 ^ 12 * 2 ^ k ≤ Real.log G.s) :
    Real.log G.s ^ k ≤ (K.firstLengths k y G h hM hL).K ∧
      4 * ((K.firstLengths k y G h hM hL).K : ℝ) ≤ Real.log G.s ^ (k + 1) := by
  set ℓ := K.firstLengths k y G h hM hL with hℓ
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈Real.log G.s⌉₊ ^ k := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow _ _ (one_le_ceil_log h.one_le_log)
  have h1 := ℓ.scales
  have hu0 : 0 < ℓ.u := by omega
  have hstep : ℓ.step = 3 * ℓ.u / 2 := rfl
  have hr : ℓ.r = 10 ^ 12 * m * ℓ.u := by
    rw [hm]
    rfl
  have hK : ℓ.K = 2 * (ℓ.r - 20 * ℓ.u) / ℓ.step + 1 := rfl
  have hsub : ℓ.r - 20 * ℓ.u = (10 ^ 12 * m - 20) * ℓ.u := by rw [hr, Nat.sub_mul]
  have hlow : m ≤ ℓ.K := by
    have h2 : 10 ^ 12 * m - 20 ≤ 2 * (ℓ.r - 20 * ℓ.u) / ℓ.step := by
      refine le_trans (le_of_eq ?_) (Nat.div_le_div_left (a := 2 * (ℓ.r - 20 * ℓ.u))
        (show ℓ.step ≤ 2 * ℓ.u by omega) (by omega))
      rw [Nat.mul_div_mul_left _ _ two_pos, hsub, Nat.mul_div_cancel _ hu0]
    rw [hK]
    omega
  have hupp : ℓ.K ≤ 2 * (10 ^ 12 * m) + 1 := by
    have h3 : 2 * (ℓ.r - 20 * ℓ.u) / ℓ.step ≤ 2 * ℓ.r / ℓ.u :=
      Nat.div_le_div (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (by omega) hu0.ne'
    have h4 : 2 * ℓ.r / ℓ.u = 2 * (10 ^ 12 * m) := by
      rw [hr, ← mul_assoc, Nat.mul_div_cancel _ hu0]
    omega
  have hlog := h.one_le_log
  have hmR : (m : ℝ) = (⌈Real.log G.s⌉₊ : ℝ) ^ k := by rw [hm]; push_cast; rfl
  constructor
  · calc Real.log G.s ^ k ≤ (⌈Real.log G.s⌉₊ : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) k
      _ = m := hmR.symm
      _ ≤ ℓ.K := by exact_mod_cast hlow
  · have h2 : 4 * ℓ.K ≤ 9 * 10 ^ 12 * m := by omega
    have h3 : (⌈Real.log G.s⌉₊ : ℝ) ≤ 2 * Real.log G.s := by
      have := (Nat.ceil_lt_add_one (a := Real.log G.s) (by linarith)).le
      linarith
    calc 4 * (ℓ.K : ℝ) ≤ 9 * 10 ^ 12 * m := by exact_mod_cast h2
      _ = 9 * 10 ^ 12 * (⌈Real.log G.s⌉₊ : ℝ) ^ k := by rw [hmR]
      _ ≤ 9 * 10 ^ 12 * (2 * Real.log G.s) ^ k := by gcongr
      _ = 9 * 10 ^ 12 * 2 ^ k * Real.log G.s ^ k := by rw [mul_pow]; ring
      _ ≤ Real.log G.s * Real.log G.s ^ k := by gcongr
      _ = Real.log G.s ^ (k + 1) := by ring

end Disk

end LengthConsts

/-! ### The replacements are common to all exteriors -/

namespace DiskData
variable {L ρ₀ q : ℕ} [NeZero L] {b b' : ℝ} {G : Scales L ρ₀} {S : DiskData G} {H : Interaction L q ρ₀ b}
  {H' : Interaction L q ρ₀ b'}

/-- The Hamiltonian of the disk depends only on the terms inside of the disk. -/
theorem diskHam_congr (h : ∀ Z ⊆ S.disk, H.term Z = H'.term Z) : S.diskHam H = S.diskHam H' :=
  sum_congr rfl fun Z hZ => h Z ((mem_filter_univ Z).mp hZ).2

/-- **The opened Hamiltonians depend only on the terms inside of the disk.** So the replacements of
`exists_first_disk_comparison` are common to all Hamiltonians that agree on the disk, and to all operators
outside of the ring, as in Section 15.2. -/
theorem openedHam_congr (h : ∀ Z ⊆ S.disk, H.term Z = H'.term Z) (σ : S.Choice)
    (P : S.Arc → Op (Site L) q) : S.openedHam H σ P = S.openedHam H' σ P :=
  congrArg (· - ∑ a, P a) (sum_congr rfl fun Z hZ => h Z ((mem_filter_univ Z).mp hZ).1)

end DiskData

/-- **The first ring with explicit lengths.** The lengths are those of `LengthConsts.firstLengths`: openings
of radius `w` between `Cw y log s` and twice this number, for `y = 1 + b`, and the radius `r = 10^12 ⌈log s⌉^k u`
of the ring, where `u` is the distance of the marks. For large cells, `log s ≥ C (1 + b)`, the following holds
for the disk about every corner `c` of a cell.
* The number of marks on every face is between `(log s)^k` and `(log s)^{k+1} / 4`.
* The boundary of the disk is at the distance `D = r / 10^4` from the ring.
* The size of the ring is `log r ≤ C (1 + b)² log s`, Eq. (341).
* The pressures compare with the loss `2 (log s)^{-a}`, for the replacements `S.Repl q (r^{12 (a + 9)})`.

The positions of the marks on the faces are those of `DiskLengths.disk`. The openings of a replacement are
displaced only in the normal direction. -/
theorem exists_first_mesh_comparison (ρ₀ q : ℕ) [NeZero q] :
    ∃ (Ch : ℕ) (Cw : ℝ), 1 ≤ Ch ∧ 1 ≤ Cw ∧ ∀ K : LengthConsts, 1 ≤ K.a → Ch ≤ K.Ch → Cw ≤ K.Cw →
      12 * ((ρ₀ : ℝ) + 1) ≤ K.Cv → ∀ (a k : ℕ), 1 ≤ a → ∃ C : ℝ, 1 ≤ C ∧
        ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀}
          (h : K.FirstGood (1 + b) G.s ρ₀) (hM : G.M = 10000)
          (hL : 100 * K.firstRadius k (1 + b) G.s ≤ L) (c : Site L) (h₁ : G.IsEdge c.1) (h₂ : G.IsEdge c.2),
          C * (1 + b) ≤ Real.log G.s →
          let S := (K.firstLengths k (1 + b) G h hM hL).disk c h₁ h₂
          Real.log G.s ^ k ≤ S.K ∧ 4 * (S.K : ℝ) ≤ Real.log G.s ^ (k + 1) ∧ 10 ^ 4 * S.D = S.r ∧
            Real.log S.r ≤ C * ((1 + b) ^ 2 * Real.log G.s) ∧
            PressureComparison (S.disk \ S.deep) (S.diskHam H)
              (fun ξ : S.Repl q ((S.r : ℝ) ^ (12 * (a + 9))) => S.openedHam H ξ.1.1 ξ.1.2) ((S.r : ℝ) ^ a)
              (2 / Real.log G.s ^ a) := by
  obtain ⟨Ch, Cw, h1, h2, hmain⟩ := exists_first_disk_comparison ρ₀ q
  refine ⟨Ch, Cw, h1, h2, fun K he hKh hKw hKv a k ha => ?_⟩
  obtain ⟨C₀, h3, hmain⟩ := hmain a (k + 1) K.a ha he
  obtain ⟨Cr, hCr0, hCr⟩ := K.exists_log_firstRadius_le k
  obtain ⟨X, hX1, hX⟩ := RingPressure.exists_large (Cr + 2 * K.Cv * K.Cw + K.Ch + 9 * 10 ^ 12 * 2 ^ k)
  have hw1 := K.one_le_Cw
  have hv1 := K.one_le_Cv
  have hvw : 0 ≤ 2 * K.Cv * K.Cw := by positivity
  have hCh0 : (0 : ℝ) ≤ K.Ch := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 9 * 10 ^ 12 * 2 ^ k := by positivity
  refine ⟨C₀ + X + Cr, by linarith, ?_⟩
  intro L _ b H G h hM hL c h₁ h₂ hC S
  have hb := Restoration.strength_nonneg H
  have hy1 : 1 ≤ 1 + b := by linarith
  have use : ∀ {c : ℝ}, c ≤ C₀ + X + Cr → c * (1 + b) ≤ Real.log G.s := fun hc =>
    (mul_le_mul_of_nonneg_right hc (by linarith)).trans hC
  have c1 : X ≤ Real.log G.s := (le_mul_of_one_le_right (by linarith) hy1).trans (use (by linarith))
  have c2 : 1 + b ≤ Real.log G.s := (le_mul_of_one_le_left (by linarith) hX1).trans (use (by linarith))
  obtain ⟨g1, g2⟩ := hX _ c1
  have hs0 : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  have hex : Real.exp (Real.log G.s) = G.s := Real.exp_log hs0
  have hlogr := (hCr h).2
  obtain ⟨m1, m2⟩ := K.first_marks h hM hL (by linarith)
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log G.s := ⟨_, rfl⟩
  rw [← hx] at hC use c1 c2 g1 g2 hex hlogr
  have hx1 : 1 ≤ x := by linarith
  have hxs : x ≤ G.s := by
    have := Real.add_one_le_exp x
    rw [hex] at this
    linarith
  have hy2 : (1 + b) ^ 2 * x ≤ x ^ 3 := by
    calc (1 + b) ^ 2 * x ≤ x ^ 2 * x := by gcongr
      _ = x ^ 3 := by ring
  have hx34 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have hx3 : 0 ≤ x ^ 3 := by positivity
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have he8 : Real.exp (x / 8) ≤ G.s := by
    rw [← hex]
    exact Real.exp_le_exp.mpr (by linarith)
  -- the conditions
  have hprice : K.firstPrice (1 + b) G.s ≤ G.s := by
    refine le_trans ?_ (g2.trans he8)
    calc K.firstPrice (1 + b) G.s = K.Cv * (1 + b) * K.firstWidth (1 + b) G.s := rfl
      _ ≤ K.Cv * (1 + b) * (2 * (K.Cw * (1 + b) * x)) := by
          rw [hx]
          exact mul_le_mul_of_nonneg_left h.width_le (by positivity)
      _ = 2 * K.Cv * K.Cw * ((1 + b) ^ 2 * x) := by ring
      _ ≤ 2 * K.Cv * K.Cw * x ^ 4 := mul_le_mul_of_nonneg_left (hy2.trans hx34) hvw
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hx4
  have hlogr4 : Real.log (K.firstRadius k (1 + b) G.s) ≤ Real.log G.s ^ 4 := by
    rw [← hx]
    refine hlogr.trans ?_
    calc Cr * ((1 + b) ^ 2 * x) ≤ Cr * x ^ 3 := mul_le_mul_of_nonneg_left hy2 hCr0
      _ ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right (by linarith) hx3
      _ = x ^ 4 := by ring
  have hChs : K.Ch * G.s ≤ G.s ^ 2 := by
    have h4 : (K.Ch : ℝ) ≤ G.s := le_trans (by linarith) hxs
    have h5 : K.Ch ≤ G.s := by exact_mod_cast h4
    rw [sq]
    exact Nat.mul_le_mul_right _ h5
  refine ⟨m1, m2, ?_, ?_, ?_⟩
  · change 10 ^ 4 * (10 ^ 8 * ⌈Real.log G.s⌉₊ ^ k * K.firstGap (1 + b) G.s) =
      10 ^ 12 * ⌈Real.log G.s⌉₊ ^ k * K.firstGap (1 + b) G.s
    ring
  · change Real.log (K.firstRadius k (1 + b) G.s) ≤ _
    rw [← hx]
    exact hlogr.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have c3 := use (c := C₀) (by linarith)
    rw [hx] at c3
    refine hmain H S (v := K.firstPrice (1 + b) G.s) hM rfl (K.first_disk_separated h hM hL c h₁ h₂) c3
      (Nat.mul_le_mul_right _ hKh) hChs ?_ ?_ hprice
      h.le_cand h.cand_le m2 hlogr4
    · refine le_trans ?_ h.le_width
      change Cw * (1 + b) * Real.log (G.s : ℝ) ≤ K.Cw * (1 + b) * Real.log (G.s : ℝ)
      rw [← hx, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hKw (by positivity)
    · change 12 * ((ρ₀ : ℝ) + 1) * (1 + b) * K.firstWidth (1 + b) G.s ≤
        K.Cv * (1 + b) * K.firstWidth (1 + b) G.s
      gcongr

end GibbsDepth
