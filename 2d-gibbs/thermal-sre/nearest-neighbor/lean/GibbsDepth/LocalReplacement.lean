import GibbsDepth.LocalReplacementAux

/-!
# The local replacement (Section 18.5)

One tile is removed from the old product `G`. The new product is `G₋`. The input on the region `I`
around the tile is a code `v` that hides the labelled densities `ξ(z(l))` of the old seeds `l`. It
is replaced by codes `u a' s'` that hide the labelled densities around the new centers. The tools are
in `LocalReplacementAux`.

* `local_replacement_patch`, `local_replacement`: one replacement (Theorem 1 of the brief), with the
  correcting operations on a patch `P` in the first version.
* `product_conversion_patch`, `product_conversion`: conversion of a product input (Theorem 2).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace GibbsDepth
namespace LocalReplacement
open ProductLaws Transport

/-! ### One replacement -/

section Main
open Filter Topology

set_option maxHeartbeats 4000000 in
/-- **One replacement (Section 18.5), on a patch.** The old product `G` acts on the input
`codeDensity v` on `I`, whose code hides the labelled densities of the old seeds. It is an exact
positive combination of the new product `G₋`, without the marked gates, acting on the inputs
`codeDensity (u a' s')`, followed by the operations `B W` with `W` unitary and `B` within
`exp (-c' X log X)` of the identity. All gates act inside the patch `P ⊇ I`, and so do `B` and `W`. -/
theorem local_replacement_patch {q : ℕ} [NeZero q] (hq : 2 ≤ q) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ (X₀ : ℕ) (c' : ℝ), 0 < c' ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Type*} {dist : V → V → ℕ} {X : ℕ}
      {gate : E → Gate V q} {len : E → ℕ} {l : List E} {mark : E → Prop} [DecidablePred mark]
      {D I P : Finset V}, X₀ ≤ X →
      (∀ x y z, dist x z ≤ dist x y + dist y z) →
      (∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2) →
      WeakList dist C c X gate len l →
      (∀ e ∈ l, mark e → (gate e).supp ⊆ near dist D (C * len e)) →
      (#D : ℝ) ≤ C * X ^ 2 → near dist D X ⊆ I → (#I : ℝ) ≤ C * X ^ 2 →
      I ⊆ P → (∀ e ∈ l, (gate e).supp ⊆ P) →
      FewBody ((gprod (l.map gate))ᴴ * gprod (l.map gate)) ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ 4
        (Real.exp (-c * X * Real.log X)) →
      FewBody ((gprod ((l.filter fun e => ¬ mark e).map gate))ᴴ *
        gprod ((l.filter fun e => ¬ mark e).map gate)) ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ 4
        (Real.exp (-c * X * Real.log X)) →
      ∀ {m : ℕ} {S : Type} [Fintype S] [DecidableEq S] {D' : Type} [Fintype D'] [DecidableEq D']
        [Nonempty D'] {Mg : I → Matrix (Fin (m + 2)) S (ZMod q)} {a : I → Fin q × Fin q}
        {s : I → Fin (m + 2) → ZMod q} {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ σ' δ : ℝ}
        {v : (S → ZMod q) × ((S → ZMod q) × D') → Word I q → ℂ}
        {u : (I → Fin q × Fin q) → (I → Fin (m + 2) → ZMod q) → (S → ZMod q) × D' →
          Word I q → ℂ},
        (X : ℝ) ^ 3 ≤ (q : ℝ) ^ m → (q : ℝ) ^ m ≤ (X : ℝ) ^ 5 →
        SmallUniform ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ Mg →
        (∀ x, trace (c₀ x) = 1) → (∀ x, (c₀ x - ((2 * σ : ℝ) : ℂ) • 1).PosSemidef) →
        0 < σ → σ ≤ 1 → Real.log (1 / σ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) →
        Hides ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ δ (fun L => labelled c₀ σ (shortLabel Mg a L.1 s)) v →
        0 < σ' → σ' ≤ (X : ℝ) ^ (-20 : ℝ) * σ → Real.log (1 / σ') ≤ (X : ℝ) ^ (1 / 10 : ℝ) →
        (∀ a' s', Hides ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ δ
          (fun L => labelled (nextCenter m c₀ σ a) σ' (shortLabel Mg a' L.1 s')) (u a' s')) →
        (Fintype.card ((S → ZMod q) × ((S → ZMod q) × D')) : ℝ) ^ 2 * δ ≤
          Real.exp (-(X * Real.log X)) →
        ∃ (E' : Type) (_ : Fintype E') (p : E' → ℝ) (a' : E' → I → Fin q × Fin q)
          (s' : E' → I → Fin (m + 2) → ZMod q) (B Bi W : E' → Op V q),
          (∀ e, 0 ≤ p e) ∧ (∀ e, W e ∈ unitary (Op V q)) ∧ (∀ e, B e * Bi e = 1) ∧
          (∀ e, ‖B e - 1‖ + ‖Bi e - 1‖ ≤ Real.exp (-c' * X * Real.log X)) ∧
          (∀ e, SupportedOn P (B e) ∧ SupportedOn P (Bi e) ∧ SupportedOn P (W e)) ∧
          ∀ ω : Op V q, SupportedOn Iᶜ ω →
            gprod (l.map gate) * (embed I (codeDensity v) * ω) * (gprod (l.map gate))ᴴ =
              ∑ e, (p e : ℂ) • (B e * W e * gprod ((l.filter fun e => ¬ mark e).map gate) *
                (embed I (codeDensity (u (a' e) (s' e))) * ω) *
                (gprod ((l.filter fun e => ¬ mark e).map gate))ᴴ * (W e)ᴴ * (B e)ᴴ) := by
  obtain ⟨X₁, c₁, hc₁, htpl⟩ := transport_product_laws hC hc
  set c₂ : ℝ := min (min c 1) c₁ with hc₂
  have hc₂0 : 0 < c₂ := lt_min (lt_min hc one_pos) hc₁
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (eventually_rnums q C c (c₁ := c₂ / 2) (by positivity))
  refine ⟨max X₁ X₂, c₂ / 2, by positivity, ?_⟩
  intro V _ _ E dist X gate len l mark _ D I P hX tri grow H hmark hD hDI hIC hIP hP hFew hFew'
    m S _ _ D' _ _ _ Mg a s c₀ σ σ' δ v u hm3 hm5 hMg htr0 hc2σ hσ hσ1 hlσ hv hσ' hσ'σ hlσ' hu hδX
  have N := hX₂ X (le_of_max_le_right hX)
  have hX3 : (3 : ℝ) ≤ X := N.three_le
  have hX0 : (0 : ℝ) < X := by linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  set k := ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ with hk
  set vs := ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ with hvsdef
  set hh := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ with hhdef
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith [Real.exp_one_lt_d9]
  have hXL : 0 ≤ (X : ℝ) * Real.log X := by positivity
  have hvsk : vs + hh ≤ k := by
    have h1 := N.tail
    have h2 : 0 ≤ (Real.log 5 + X * Real.log X) / Real.log 2 := by
      have : 0 < Real.log 5 := Real.log_pos (by norm_num)
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have h3 : ((hh + vs : ℕ) : ℝ) ≤ k := by push_cast; linarith
    have := Nat.cast_le.mp h3
    omega
  -- the old centers
  have hc₀σ : ∀ x, (c₀ x - (σ : ℂ) • 1).PosSemidef := fun x => by
    have h := (hc2σ x).add ((PosSemidef.one (n := Fin q) (R := ℂ)).smul
      (show (0 : ℂ) ≤ (σ : ℂ) from by exact_mod_cast hσ.le))
    convert h using 1
    rw [show ((2 * σ : ℝ) : ℂ) = (σ : ℂ) + σ by push_cast; ring, add_smul]
    abel
  have hc₀d : ∀ x, (c₀ x).PosSemidef ∧ trace (c₀ x) = 1 := fun x => by
    refine ⟨?_, htr0 x⟩
    have h := (hc₀σ x).add ((PosSemidef.one (n := Fin q) (R := ℂ)).smul
      (show (0 : ℂ) ≤ (σ : ℂ) from by exact_mod_cast hσ.le))
    simpa using h
  have hc₀n : ∀ x, ‖c₀ x‖ ≤ 1 := fun x => norm_le_one_of_density (hc₀d x).1 (hc₀d x).2
  have hc₀H : ∀ x, (c₀ x).IsHermitian := fun x => (hc₀d x).1.isHermitian
  -- the new centers
  set τ' := nextCenter m c₀ σ a with hτ'def
  set τe : V → Matrix (Fin q) (Fin q) ℂ := fun x => if h : x ∈ I then τ' ⟨x, h⟩ else 1 with hτe
  have hτex : ∀ x : I, τe x = τ' x := fun x => by simp [hτe, x.2]
  have hτcoord : ∀ (x : I) w, coord (c₀ x) σ w (τe x) = labelLaw q m (a x) w := fun x w => by
    rw [hτex, hτ'def, nextCenter, map_sum]
    simp only [map_smul, coord_input (htr0 x) hσ.ne', smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
    simp
  have hσ'1 : σ' ≤ σ := by
    have h1 : (X : ℝ) ^ (-20 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
      (by norm_num)
    nlinarith
  have hτσ' : ∀ x : I, (τ' x - (σ' : ℂ) • 1).PosSemidef := fun x => by
    have hlaw1 : ∑ z, (labelLaw q m (a x) z : ℂ) = 1 := by exact_mod_cast sum_labelLaw (m := m) (a x)
    have e : τ' x - (σ' : ℂ) • 1 = ∑ z, (labelLaw q m (a x) z : ℂ) •
        ((c₀ x - (σ' : ℂ) • 1) + (σ : ℂ) • simplex z) := by
      rw [hτ'def, nextCenter]
      simp only [smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, ← sum_smul, hlaw1, one_smul]
      abel
    rw [e]
    refine posSemidef_sum _ fun z _ => PosSemidef.smul ?_ (by exact_mod_cast (labelLaw_pos _ _).le)
    have h1 : ((c₀ x - (σ' : ℂ) • 1) - (σ : ℂ) • 1).PosSemidef := by
      have h2 := (hc2σ x).add ((PosSemidef.one (n := Fin q) (R := ℂ)).smul
        (show (0 : ℂ) ≤ ((σ - σ' : ℝ) : ℂ) from by exact_mod_cast (sub_nonneg.mpr hσ'1)))
      convert h2 using 1
      rw [show ((2 * σ : ℝ) : ℂ) = (σ : ℂ) + σ by push_cast; ring, add_smul,
        show ((σ - σ' : ℝ) : ℂ) = (σ : ℂ) - σ' by push_cast; ring, sub_smul]
      abel
    have h3 := siteInput_posSemidef (τ := fun _ : I => c₀ x - (σ' : ℂ) • 1) (I := (univ : Finset I))
      hσ.le (fun _ => z) (mem_univ x) h1
    rwa [siteInput_of_mem _ (mem_univ x)] at h3
  have hτd : ∀ x ∈ I, (τe x).PosSemidef ∧ trace (τe x) = 1 := fun x hx => by
    have hx' : τe x = τ' ⟨x, hx⟩ := hτex ⟨x, hx⟩
    rw [hx']
    refine ⟨?_, ?_⟩
    · have h := (hτσ' ⟨x, hx⟩).add ((PosSemidef.one (n := Fin q) (R := ℂ)).smul
        (show (0 : ℂ) ≤ (σ' : ℂ) from by exact_mod_cast hσ'.le))
      simpa using h
    · rw [hτ'def, nextCenter, trace_sum]
      simp only [trace_smul, trace_add, trace_simplex, htr0, smul_eq_mul, mul_zero, add_zero,
        mul_one]
      exact_mod_cast sum_labelLaw (m := m) (a ⟨x, hx⟩)
  have hsite : ∀ (z : I → Fin q × Fin q), ∀ x ∈ I, (siteInput τe σ' I z x).PosSemidef :=
    fun z x hx => siteInput_posSemidef hσ'.le z hx (by rw [hτex ⟨x, hx⟩]; exact hτσ' ⟨x, hx⟩)
  have hσ'1' : σ' ≤ 1 := hσ'1.trans hσ1
  have hX5 : (1 : ℝ) ≤ (X : ℝ) ^ 5 := one_le_pow₀ (by linarith)
  have hexpσ : ∀ {t : ℝ}, 0 < t → Real.log (1 / t) ≤ (X : ℝ) ^ (1 / 10 : ℝ) →
      1 / t ≤ Real.exp ((X : ℝ) ^ (1 / 10 : ℝ)) := fun {t} ht hlt => by
    rw [← Real.exp_log (one_div_pos.mpr ht)]
    exact Real.exp_le_exp.mpr hlt
  have hK0 : 0 < (q : ℝ) ^ 4 * (9 * q + 10) := by positivity
  have hlaw : lawConst q / σ' ≤ Real.exp ((X : ℝ) ^ (1 / 8 : ℝ)) := by
    rw [lawConst, div_eq_mul_one_div]
    refine le_trans ?_ N.coeff
    have h1 := hexpσ hσ' hlσ'
    calc (q : ℝ) ^ 4 * (9 * q + 10) * (1 / σ') ≤
          (q : ℝ) ^ 4 * (9 * q + 10) * Real.exp ((X : ℝ) ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hK0.le
      _ ≤ (q : ℝ) ^ 4 * (9 * q + 10) * (X : ℝ) ^ 5 * Real.exp ((X : ℝ) ^ (1 / 10 : ℝ)) := by
          have h2 := Real.exp_pos ((X : ℝ) ^ (1 / 10 : ℝ))
          have h3 := mul_le_mul_of_nonneg_left hX5 (mul_pos hK0 h2).le
          linarith
  have hθ : ((q : ℝ) ^ m)⁻¹ * #I ≤ 1 / 10 := by
    have h1 : ((q : ℝ) ^ m)⁻¹ ≤ ((X : ℝ) ^ 3)⁻¹ := inv_anti₀ (by positivity) hm3
    have h2 : ((q : ℝ) ^ m)⁻¹ * #I ≤ ((X : ℝ) ^ 3)⁻¹ * (C * X ^ 2) :=
      mul_le_mul h1 hIC (Nat.cast_nonneg _) (by positivity)
    refine h2.trans ?_
    rw [show ((X : ℝ) ^ 3)⁻¹ * (C * X ^ 2) = C / X by field_simp]
    rw [div_le_iff₀ hX0]
    linarith [N.tenC]
  obtain ⟨𝒜, _, Sα, b, W, g, hSα, hb, hW, hg0, hg2, hsum⟩ :=
    htpl (le_of_max_le_left hX) tri grow H hmark hD hDI hτd hσ' hσ'1' hsite hlaw
      (θ := ((q : ℝ) ^ m)⁻¹) (by positivity) hθ
  -- the transported densities of Lemma 26 and their coordinates
  set Ω : (I → Fin q × Fin q) → Op V q := fun z => prodDens I (siteInput τe σ' I z) +
    ∑ α, W α z * prodDens (I \ Sα α) (siteInput τe σ' I z) with hΩ
  have hΩI : ∀ z, SupportedOn I (Ω z) := fun z =>
    (supportedOn_prodDens I _).add (SupportedOn.sum fun α _ =>
      (((hW z).1 α).2.1.mono (hSα α).1).mul ((supportedOn_prodDens _ _).mono sdiff_subset))
  have hdo := fun z => dual_omega (m := m) (σ' := σ') hc₀d hσ hσ1 (a := a) hτcoord (Sα := Sα)
    (fun α => (hSα α).1) (Wα := fun α => W α z) (fun α => ⟨((hW z).1 α).1, ((hW z).1 α).2.1⟩) z
  choose cα hcα hdual0 using hdo
  set R : 𝒜 → Finset I := fun α => inI I (Sα α) with hR
  set Cf : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℂ :=
    fun z w => coordFun (m := m) R (cα z) a (corr m c₀ σ σ' a z) w with hCf
  have hdual : ∀ z w, dual c₀ σ w (restrict I (Ω z)) = (plaw q m a w : ℂ) * Cf z w :=
    fun z w => by
      rw [hdual0 z w]
      show _ = _ * coordFun (m := m) R (cα z) a (corr m c₀ σ σ' a z) w
      rw [coordFun_eq]
  have hcorr_real : ∀ z x w, star (corr m c₀ σ σ' a z x w) = corr m c₀ σ σ' a z x w :=
    fun z x w => by
      have hc : star (coord (c₀ x) σ w (simplex (z x))) = coord (c₀ x) σ w (simplex (z x)) := by
        rw [← coord_conjTranspose (hc₀H x), (simplex_isHermitian _).eq]
      simp only [corr, star_div₀, star_mul', hc, Complex.star_def, Complex.conj_ofReal]
  set Cw : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℝ := fun z w => (Cf z w).re with hCw
  have hCfre : ∀ z w, Cf z w = (Cw z w : ℂ) := fun z w => by
    have h1 := star_coordFun (m := m) R (cα z) a (hcorr_real z) w
    rw [Complex.star_def, Complex.conj_eq_iff_re] at h1
    exact h1.symm
  -- the bounds on the coordinates
  set ε₁ : ℝ := σ' * ((9 * q + 10) / σ) * (q : ℝ) ^ (m + 2) with hε₁
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hcorr : ∀ z x w, ‖corr m c₀ σ σ' a z x w‖ ≤ ε₁ := fun z x w => by
    have h1 := norm_coord_le (hc₀n x) hσ hσ1 w (simplex (z x))
    have h2 := norm_simplex_le (q := q) (z x)
    have h3 : ((q : ℝ) ^ (m + 2))⁻¹ ≤ labelLaw q m (a x) w := by
      refine le_trans (le_of_eq ?_) (le_labelLaw (q := q) (m := m) (a x) w)
      rw [pow_add, mul_inv, div_eq_mul_inv]
    have hl := labelLaw_pos (q := q) (m := m) (a x) w
    rw [corr, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hσ'.le, Real.norm_of_nonneg hl.le, div_le_iff₀ hl]
    have h4 : ‖coord (c₀ x) σ w (simplex (z x))‖ ≤ (9 * q + 10) / σ :=
      h1.trans (mul_le_of_le_one_right (by positivity) h2)
    have h5 : 1 ≤ (q : ℝ) ^ (m + 2) * labelLaw q m (a x) w := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (m + 2))
      rwa [mul_inv_cancel₀ (by positivity)] at this
    calc σ' * ‖coord (c₀ x) σ w (simplex (z x))‖ ≤ σ' * ((9 * q + 10) / σ) :=
          mul_le_mul_of_nonneg_left h4 hσ'.le
      _ ≤ σ' * ((9 * q + 10) / σ) * ((q : ℝ) ^ (m + 2) * labelLaw q m (a x) w) :=
          le_mul_of_one_le_right (by positivity) h5
      _ = _ := by rw [hε₁]; ring
  -- the prefactors of the corrections
  set Kα : 𝒜 → ℝ := fun α => ((q : ℝ) ^ (m + 4) * (9 * q + 10) / σ) ^ #(R α) * b α with hKα
  have hfac : ∀ z α w, ‖facO (m := m) R (cα z) a (some α) w‖ ≤ Kα α := fun z α w => by
    have hp : 0 < ∏ x ∈ R α, labelLaw q m (a x) (w x) := prod_pos fun x _ => labelLaw_pos _ _
    have h1 := prod_labelLaw_ge (m := m) (R α) a w
    have h2 := hcα z α ((R α).restrict w)
    have h3 : ‖W α z‖ ≤ b α := ((hW z).1 α).2.2
    simp only [facO]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_prod]
    simp only [Complex.norm_real, Real.norm_of_nonneg (labelLaw_pos _ _).le]
    rw [div_le_iff₀ hp]
    have hb0 : 0 ≤ b α := (hSα α).2.2
    calc |cα z α ((R α).restrict w)| ≤ ((q : ℝ) ^ 2 * (9 * q + 10) / σ) ^ #(R α) * b α :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = Kα α * ((q : ℝ) ^ (m + 2))⁻¹ ^ #(R α) := by
          rw [hKα]
          simp only
          rw [mul_right_comm, ← mul_pow]
          congr 2
          field_simp
          ring
      _ ≤ Kα α * ∏ x ∈ R α, labelLaw q m (a x) (w x) :=
          mul_le_mul_of_nonneg_left h1 (by rw [hKα]; positivity)
  have hbase : (q : ℝ) ^ (m + 4) * (9 * q + 10) / σ ≤ Real.exp ((X : ℝ) ^ (1 / 8 : ℝ)) := by
    refine le_trans ?_ N.coeff
    have h1 := hexpσ hσ hlσ
    rw [show (q : ℝ) ^ (m + 4) * (9 * q + 10) / σ =
      (q : ℝ) ^ 4 * (9 * q + 10) * (q : ℝ) ^ m * (1 / σ) by rw [pow_add]; ring]
    have h2 : (q : ℝ) ^ 4 * (9 * q + 10) * (q : ℝ) ^ m ≤ (q : ℝ) ^ 4 * (9 * q + 10) * (X : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left hm5 hK0.le
    exact mul_le_mul h2 h1 (by positivity) (by positivity)
  have hKsum : ∑ α, Kα α ≤ 1 / 1000 := by
    have h1 : ∀ α, Kα α ≤ Real.exp ((X : ℝ) ^ (1 / 8 : ℝ) * #(Sα α)) * b α := fun α => by
      rw [hKα]
      simp only
      refine mul_le_mul_of_nonneg_right ?_ (hSα α).2.2
      have hRS : #(R α) ≤ #(Sα α) := by
        rw [hR]; simp only [inI, card_subtype]; exact card_filter_le _ _
      calc ((q : ℝ) ^ (m + 4) * (9 * q + 10) / σ) ^ #(R α) ≤
            Real.exp ((X : ℝ) ^ (1 / 8 : ℝ)) ^ #(R α) := pow_le_pow_left₀ (by positivity) hbase _
        _ ≤ Real.exp ((X : ℝ) ^ (1 / 8 : ℝ)) ^ #(Sα α) :=
            pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hRS
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    refine (sum_le_sum fun α _ => h1 α).trans (hb.trans ?_)
    rw [Real.rpow_neg hX0.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : (3 : ℝ) ^ 10 ≤ (X : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hX3 10
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num at h2 ⊢
    linarith
  have hε₁N : ε₁ * Fintype.card I ≤ 1 / 200 := by
    rw [Fintype.card_coe]
    have h1 : σ' / σ ≤ ((X : ℝ) ^ 20)⁻¹ := by
      rw [div_le_iff₀ hσ, ← Real.rpow_natCast, ← Real.rpow_neg hX0.le]
      exact_mod_cast hσ'σ
    have h2 : ε₁ ≤ ((X : ℝ) ^ 20)⁻¹ * (9 * q + 10) * q ^ 2 * (X : ℝ) ^ 5 := by
      rw [hε₁, pow_add]
      calc σ' * ((9 * q + 10) / σ) * ((q : ℝ) ^ m * q ^ 2) =
            σ' / σ * (9 * q + 10) * q ^ 2 * (q : ℝ) ^ m := by ring
        _ ≤ ((X : ℝ) ^ 20)⁻¹ * (9 * q + 10) * q ^ 2 * (X : ℝ) ^ 5 := by
            gcongr
    have h3 := N.eps
    calc ε₁ * #I ≤ ((X : ℝ) ^ 20)⁻¹ * (9 * q + 10) * q ^ 2 * (X : ℝ) ^ 5 * (C * X ^ 2) :=
          mul_le_mul h2 hIC (Nat.cast_nonneg _) (by positivity)
      _ = (9 * q + 10) * q ^ 2 * C / (X : ℝ) ^ 13 := by field_simp
      _ ≤ 1 / 200 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hpow : (1 + ε₁) ^ Fintype.card I ≤ 1 + 1 / 100 ∧ (1 + 2 * ε₁) ^ Fintype.card I ≤ 2 := by
    have hN0 : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
    have hp0 : 0 ≤ ε₁ * Fintype.card I := mul_nonneg hε₁0 hN0
    constructor
    · have h1 := exp_le_of_le_small hp0 (by linarith)
      refine (one_add_pow_le_exp hε₁0 _).trans (h1.trans ?_)
      linarith
    · have h2 : 2 * ε₁ * Fintype.card I = 2 * (ε₁ * Fintype.card I) := by ring
      have h3 := one_add_pow_le_exp (mul_nonneg two_pos.le hε₁0) (Fintype.card I)
      have h4 := exp_le_of_le_small (t := 2 * ε₁ * Fintype.card I) (by rw [h2]; linarith)
        (by rw [h2]; linarith)
      refine h3.trans (h4.trans ?_)
      rw [h2]
      linarith
  have hCw : ∀ z w, 3 / 4 ≤ Cw z w ∧ Cw z w ≤ 5 / 4 := fun z w => by
    have h1 := norm_coordFun_sub_one_le (m := m) R (cα z) a hε₁0 (hcorr z) (hfac z) w
    have h2 : |Cw z w - 1| ≤ ‖Cf z w - 1‖ := by
      rw [hCfre, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h3 : ‖Cf z w - 1‖ ≤ 1 / 4 := by
      refine h1.trans ?_
      have h4 : (∑ α, Kα α) * (1 + ε₁) ^ Fintype.card I ≤ 1 / 1000 * (1 + 1 / 100) :=
        mul_le_mul hKsum hpow.1 (by positivity) (by norm_num)
      linarith [hpow.1]
    have := abs_le.mp (h2.trans h3)
    constructor <;> linarith
  -- the average over the old seeds
  set εc : ℝ := 5 / 2 ^ (k + 1 - (hh + vs)) with hεc
  have hεc0 : 0 ≤ εc := by positivity
  have hεcX : εc ≤ Real.exp (-(X * Real.log X)) := by
    have h1 := N.tail
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h2 : (Real.log 5 + X * Real.log X) / Real.log 2 ≤ ((k + 1 - (hh + vs) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    have h3 : 5 * Real.exp (X * Real.log X) ≤ 2 ^ (k + 1 - (hh + vs)) := by
      rw [← Real.rpow_natCast, ← Real.exp_log (by norm_num : (0 : ℝ) < 5), ← Real.exp_add,
        Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ hl2] at h2
      linarith
    rw [hεc, div_le_iff₀ (by positivity), Real.exp_neg]
    have h4 := Real.exp_pos (X * Real.log X)
    calc (5 : ℝ) = (Real.exp (X * Real.log X))⁻¹ * (5 * Real.exp (X * Real.log X)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hseeds : (Fintype.card (S → ZMod q) : ℂ) = (q : ℂ) ^ Fintype.card S := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  have hcoreZ : ∀ z (T : Finset I) (W' : Op I q), #T ≤ vs → SupportedOn T W' →
      ‖((Fintype.card (S → ZMod q) : ℂ))⁻¹ * ∑ l, (Cw z (shortLabel Mg a l s) : ℂ) *
          trace (productOp (labelled c₀ σ (shortLabel Mg a l s)) * W') -
        trace (restrict I (Ω z) * W')‖ ≤ εc * ‖W'‖ := fun z T W' hT hW' => by
    set Kf : Option 𝒜 → ℝ := fun i => Option.elim i 1 Kα with hKf
    have hKf' : ∀ i w, ‖facO (m := m) R (cα z) a i w‖ ≤ Kf i := by
      intro i w
      cases i with
      | none => simp [facO, Kf]
      | some α => exact hfac z α w
    have h1 := average_dual_sub_le hMg a s (fun x => ⟨htr0 x, hc₀σ x, hc₀n x⟩) hσ hσ1 (setO R)
      (facO (m := m) R (cα z) a) (fun i w w' h => facO_congr R (cα z) a i w w' h) Kf hKf'
      (corr m c₀ σ σ' a z) hε₁0 (hcorr z) (Y := restrict I (Ω z)) (fun w => hdual z w) hW'
    have e1 : ∀ l : S → ZMod q, (Cw z (shortLabel Mg a l s) : ℂ) =
        ∑ i, facO (m := m) R (cα z) a i (shortLabel Mg a l s) *
          ∏ x ∈ (setO R i)ᶜ, (1 + corr m c₀ σ σ' a z x (shortLabel Mg a l s x)) := fun l => by
      rw [← hCfre]
      rfl
    simp only [e1, hseeds]
    refine h1.trans ?_
    have hR' : ∀ i, #(setO R i) + #T ≤ hh + vs := fun i => by
      have h2 : #(setO R i) ≤ hh := by
        cases i with
        | none => simp [setO]
        | some α =>
          simp only [setO]
          refine Nat.le_floor ?_
          refine le_trans ?_ (hSα α).2.1
          exact_mod_cast (show #(R α) ≤ #(Sα α) by
            rw [hR]; simp only [inI, card_subtype]; exact card_filter_le _ _)
      omega
    have h3 : ∀ i, 2 * Kf i * ‖W'‖ * (1 + 2 * ε₁) ^ Fintype.card I /
        2 ^ (k + 1 - (#(setO R i) + #T)) ≤ 4 * Kf i * ‖W'‖ / 2 ^ (k + 1 - (hh + vs)) := fun i => by
      have hK0 : 0 ≤ Kf i := (norm_nonneg _).trans (hKf' i (fun _ => (0, 0)))
      have h4 : (2 : ℝ) ^ (k + 1 - (hh + vs)) ≤ 2 ^ (k + 1 - (#(setO R i) + #T)) :=
        pow_le_pow_right₀ one_le_two (by have := hR' i; omega)
      have hp1 : (0 : ℝ) < 2 ^ (k + 1 - (hh + vs)) := pow_pos two_pos _
      have hp2 : (0 : ℝ) < 2 ^ (k + 1 - (#(setO R i) + #T)) := pow_pos two_pos _
      rw [div_le_div_iff₀ hp2 hp1]
      have hKW : 0 ≤ Kf i * ‖W'‖ := mul_nonneg hK0 (norm_nonneg _)
      have h5 : 2 * Kf i * ‖W'‖ * (1 + 2 * ε₁) ^ Fintype.card I ≤ 4 * Kf i * ‖W'‖ := by
        have := mul_le_mul_of_nonneg_left hpow.2 (mul_nonneg two_pos.le hKW)
        calc 2 * Kf i * ‖W'‖ * (1 + 2 * ε₁) ^ Fintype.card I =
              2 * (Kf i * ‖W'‖) * (1 + 2 * ε₁) ^ Fintype.card I := by ring
          _ ≤ 2 * (Kf i * ‖W'‖) * 2 := this
          _ = 4 * Kf i * ‖W'‖ := by ring
      calc 2 * Kf i * ‖W'‖ * (1 + 2 * ε₁) ^ Fintype.card I * 2 ^ (k + 1 - (hh + vs)) ≤
            4 * Kf i * ‖W'‖ * 2 ^ (k + 1 - (hh + vs)) := mul_le_mul_of_nonneg_right h5 hp1.le
        _ ≤ 4 * Kf i * ‖W'‖ * 2 ^ (k + 1 - (#(setO R i) + #T)) := by
            have := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hKW)
            calc 4 * Kf i * ‖W'‖ * 2 ^ (k + 1 - (hh + vs)) =
                  4 * (Kf i * ‖W'‖) * 2 ^ (k + 1 - (hh + vs)) := by ring
              _ ≤ 4 * (Kf i * ‖W'‖) * 2 ^ (k + 1 - (#(setO R i) + #T)) := this
              _ = _ := by ring
    refine (sum_le_sum fun i _ => h3 i).trans ?_
    rw [← sum_div, ← sum_mul, ← mul_sum, Fintype.sum_option]
    have h6 : Kf none + ∑ α, Kf (some α) ≤ 1 + 1 / 1000 := by
      simp only [Kf, Option.elim]
      linarith only [hKsum]
    have h8 : (0 : ℝ) < 2 ^ (k + 1 - (hh + vs)) := pow_pos two_pos _
    rw [hεc, div_mul_eq_mul_div, div_le_div_iff₀ h8 h8]
    have h7 := norm_nonneg W'
    have h9 := mul_le_mul_of_nonneg_left h6 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h7)
    have h10 : 4 * ‖W'‖ * (Kf none + ∑ α, Kf (some α)) ≤ 5 * ‖W'‖ := by linarith only [h9, h7]
    have h11 := mul_le_mul_of_nonneg_right h10 h8.le
    calc 4 * (Kf none + ∑ α, Kf (some α)) * ‖W'‖ * 2 ^ (k + 1 - (hh + vs)) =
          4 * ‖W'‖ * (Kf none + ∑ α, Kf (some α)) * 2 ^ (k + 1 - (hh + vs)) := by ring
      _ ≤ 5 * ‖W'‖ * 2 ^ (k + 1 - (hh + vs)) := h11
  -- the coordinates as operators
  have hΩn : ∀ z (W' : Op I q), ‖trace (restrict I (Ω z) * W')‖ ≤ 2 * ‖W'‖ := fun z W' => by
    rw [trace_eq_sum_dual (fun x => ⟨htr0 x, hc₀n x⟩) hσ hσ1]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ w, ‖dual c₀ σ w (restrict I (Ω z)) *
        trace (productOp (labelled c₀ σ w) * W')‖ ≤ plaw q m a w * (5 / 4 * ‖W'‖) := fun w => by
      rw [hdual, hCfre, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (plaw_pos a w).le, Real.norm_of_nonneg (by linarith [(hCw z w).1])]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hCw z w).2 (norm_trace_productOp_mul_le
        (labelled_dens hσ.le (fun x => ⟨htr0 x, hc₀σ x⟩) w) W') (norm_nonneg _) (by norm_num))
        (plaw_pos a w).le
    refine (sum_le_sum fun w _ => h1 w).trans ?_
    rw [← sum_mul, sum_plaw, one_mul]
    linarith [norm_nonneg W']
  -- the transport estimate and the positive weights, in terms of `Ω`
  have htrΩ : ∀ z, ‖ptrace I (Ω z * ((gprod (l.map gate))ᴴ * gprod (l.map gate))) -
      ptrace I (prodDens I (siteInput τe σ' I z) * ((gprod ((l.filter fun e => ¬ mark e).map gate))ᴴ *
        gprod ((l.filter fun e => ¬ mark e).map gate)))‖ ≤ Real.exp (-c₁ * X * Real.log X) :=
    fun z => (hW z).2
  have hsumΩ : ∑ z, ((∑ a', g a' * plaw q m a' z : ℝ) : ℂ) • Ω z = prodDens I τe := by
    refine Eq.trans ?_ hsum
    refine sum_congr rfl fun z _ => ?_
    congr 2
  clear_value Ω Cw Cf
  -- the products of gates
  set G := gprod (l.map gate) with hGdef
  set G' := gprod ((l.filter fun e => ¬ mark e).map gate) with hG'def
  have hG : SupportedOn P G := supportedOn_gprod fun g hg => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact hP e he
  have hG' : SupportedOn P G' := supportedOn_gprod fun g hg => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact hP e (List.mem_of_mem_filter he)
  have hF' : ‖G'ᴴ * G' - 1‖ ≤ 1 / 3 := by
    have hnum := numbers hC hc N.thr
    have h1 := H.totalSize_le hc rfl rfl hnum
    exact norm_gram_sub_one_le gate _ ((totalSize_mono gate List.filter_sublist).trans h1)
  obtain ⟨D₁, hD1s, hD1z, hD1n, hD1F⟩ := hFew
  obtain ⟨D₂, hD2s, hD2z, hD2n, hD2F⟩ := hFew'
  -- the smallness of the hiding errors
  have hδ0 : 0 ≤ δ := Hides.nonneg (M := (S → ZMod q) × ((S → ZMod q) × D')) I hv
  have hMsg : (Fintype.card ((S → ZMod q) × ((S → ZMod q) × D')) : ℝ) ^ 2 * δ ≤ 1 / 100 :=
    hδX.trans N.small
  have hΛ : (Fintype.card ((S → ZMod q) × D') : ℝ) ^ 2 ≤
      (Fintype.card ((S → ZMod q) × ((S → ZMod q) × D')) : ℝ) ^ 2 := by
    have : Fintype.card ((S → ZMod q) × D') ≤ Fintype.card ((S → ZMod q) × ((S → ZMod q) × D')) := by
      simp only [Fintype.card_prod]
      exact Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := S → ZMod q))
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast this) 2
  -- the exponential bounds
  set e' : ℝ := Real.exp (-(c₂ / 2) * X * Real.log X) with he'
  have he'0 : 0 ≤ e' := (Real.exp_pos _).le
  have he'200 : e' ≤ 1 / 200 := by
    have h1 := N.final
    rw [he', show -(c₂ / 2) * X * Real.log X = -(c₂ / 2 * X * Real.log X) by ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    exact h1
  set e₂ : ℝ := Real.exp (-(c₂ * X * Real.log X)) with he₂
  have he₂0 : 0 ≤ e₂ := (Real.exp_pos _).le
  have he₂e : e₂ ≤ e' / 200 := by
    have h1 : e₂ = e' * e' := by rw [he₂, he', ← Real.exp_add]; ring_nf
    rw [h1]
    exact (mul_le_mul_of_nonneg_left he'200 he'0).trans_eq (by ring)
  have hcXL : 0 ≤ c₂ * X * Real.log X := by positivity
  have hεF : Real.exp (-c * X * Real.log X) ≤ e₂ := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c₂ ≤ c := (min_le_left _ _).trans (min_le_left _ _)
    have := mul_le_mul_of_nonneg_right h1 hXL
    nlinarith
  have hεtr : Real.exp (-c₁ * X * Real.log X) ≤ e₂ := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c₂ ≤ c₁ := min_le_right _ _
    have := mul_le_mul_of_nonneg_right h1 hXL
    nlinarith
  have hεX : Real.exp (-(X * Real.log X)) ≤ e₂ := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c₂ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right h1 hXL
    nlinarith
  -- the densities of the new code
  have hτ'd : ∀ x : I, trace (τ' x) = 1 ∧ (τ' x - (σ' : ℂ) • 1).PosSemidef := fun x =>
    ⟨by rw [← hτex]; exact (hτd x x.2).2, hτσ' x⟩
  have hξn : ∀ z : I → Fin q × Fin q, ∀ x, (labelled τ' σ' z x).PosSemidef ∧
      trace (labelled τ' σ' z x) = 1 := fun z x => labelled_dens hσ'.le hτ'd z x
  have htrξo : ∀ l : S → ZMod q, trace (productOp (labelled c₀ σ (shortLabel Mg a l s))) = 1 :=
    fun l => by
      rw [trace_productOp']
      exact prod_eq_one fun x _ => (labelled_dens hσ.le (fun y => ⟨htr0 y, hc₀σ y⟩) _ x).2
  have hξ' : ∀ z, restrict I (prodDens I (siteInput τe σ' I z)) = productOp (labelled τ' σ' z) :=
    fun z => by
      rw [restrict_prodDens (subset_refl I)]
      congr 1
      funext x
      rw [if_pos x.2, siteInput_of_mem z x.2, hτex]
      rfl
  have hvsk' : vs ≤ k := le_trans (Nat.le_add_right _ _) hvsk
  -- the Gram estimates and Lemma 23 for one choice of letters, shifts and signs
  have hfactor : ∀ (a' : I → Fin q × Fin q) (s' : I → Fin (m + 2) → ZMod q)
      (ε : (S → ZMod q) → Bool), ∃ B Bi Wu : Op V q, SupportedOn P B ∧ SupportedOn P Bi ∧
        SupportedOn P Wu ∧ Wu ∈ unitary (Op V q) ∧ B * Bi = 1 ∧ ‖B - 1‖ + ‖Bi - 1‖ ≤ e' ∧
        G * cols I (fiberCols I Prod.snd (amp (fun L => Cw (shortLabel Mg a' L.2.1 s')
          (shortLabel Mg a L.1 s)) (Fintype.card (S → ZMod q)) ε) v) =
          B * Wu * (G' * cols I (u a' s')) := by
    intro a' s' ε
    have hsmall : δ * Fintype.card ((S → ZMod q) × ((S → ZMod q) × D')) ^ 2 ≤ 1 / 8 := by
      linarith only [hMsg]
    have hsmallΛ : δ * Fintype.card ((S → ZMod q) × D') ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hΛ hδ0
      linarith only [hMsg, this]
    have hA := approx_replacement I (ξo := fun l => labelled c₀ σ (shortLabel Mg a l s)) hv hδ0
      htrξo hsmall (Cw := fun L => Cw (shortLabel Mg a' L.2.1 s') (shortLabel Mg a L.1 s))
      (fun L => by linarith only [(hCw (shortLabel Mg a' L.2.1 s') (shortLabel Mg a L.1 s)).1])
      (fun L => (hCw (shortLabel Mg a' L.2.1 s') (shortLabel Mg a L.1 s)).2) ε
      (Ω := fun lam => Ω (shortLabel Mg a' lam.1 s'))
      (fun lam => hΩI (shortLabel Mg a' lam.1 s')) hvsk' hεc0
      (fun lam T W' hT hW' => hcoreZ (shortLabel Mg a' lam.1 s') T W' hT hW')
      (fun lam W' => hΩn (shortLabel Mg a' lam.1 s') W')
      (ξn := fun lam => siteInput τe σ' I (shortLabel Mg a' lam.1 s'))
      (ξ' := fun lam => labelled τ' σ' (shortLabel Mg a' lam.1 s'))
      (fun lam => hξ' (shortLabel Mg a' lam.1 s'))
      (G := G) (G' := G') (Real.exp_pos _).le (fun lam => htrΩ (shortLabel Mg a' lam.1 s'))
      hD1s hD1z hD1n hD1F
    have hB := approx_code I (hu a' s') hδ0 (fun lam x => hξn (shortLabel Mg a' lam.1 s') x)
      hsmallΛ (G' := G') hvsk' hD2s hD2z hD2n hD2F
    set Vc := fiberCols I Prod.snd (amp (fun L => Cw (shortLabel Mg a' L.2.1 s')
      (shortLabel Mg a L.1 s)) (Fintype.card (S → ZMod q)) ε) v with hVc
    set nM : ℝ := (Fintype.card ((S → ZMod q) × ((S → ZMod q) × D')) : ℝ) ^ 2 with hnM
    set nΛ : ℝ := (Fintype.card ((S → ZMod q) × D') : ℝ) ^ 2 with hnΛ
    set ηA : ℝ := 4 * Real.exp (-c * X * Real.log X) + 16 * δ * nM + 4 * εc +
      Real.exp (-c₁ * X * Real.log X) with hηA
    set ηB : ℝ := 3 * Real.exp (-c * X * Real.log X) + 4 * δ * nΛ with hηB
    have hηA0 : 0 ≤ ηA := by
      have := Real.exp_pos (-c * X * Real.log X)
      have := Real.exp_pos (-c₁ * X * Real.log X)
      have : 0 ≤ δ * nM := mul_nonneg hδ0 (sq_nonneg _)
      linarith only [this, hεc0, ‹0 < Real.exp (-c * X * Real.log X)›,
        ‹0 < Real.exp (-c₁ * X * Real.log X)›]
    have hηB0 : 0 ≤ ηB := by
      have := Real.exp_pos (-c * X * Real.log X)
      have : 0 ≤ δ * nΛ := mul_nonneg hδ0 (sq_nonneg _)
      linarith only [this, ‹0 < Real.exp (-c * X * Real.log X)›]
    have h1 : ‖(G * cols I Vc)ᴴ * (G * cols I Vc) - (G' * cols I (u a' s'))ᴴ *
        (G' * cols I (u a' s'))‖ ≤ ηA + ηB := by
      refine norm_le_of_form (add_nonneg hηA0 hηB0) fun Y Y' => ?_
      rw [sub_mulVec, dotProduct_sub]
      have hA' := hA Y Y'
      have hB' := hB Y Y'
      have h4 := norm_sub_le_norm_sub_add_norm_sub (star Y ⬝ᵥ (((G * cols I Vc)ᴴ * (G * cols I Vc)) *ᵥ Y'))
        (∑ lam, trace (productOp (labelled τ' σ' (shortLabel Mg a' lam.1 s')) *
          sand I (blk Y lam) (blk Y' lam) (G'ᴴ * G')))
        (star Y ⬝ᵥ (((G' * cols I (u a' s'))ᴴ * (G' * cols I (u a' s'))) *ᵥ Y'))
      rw [norm_sub_rev (∑ lam, _)] at h4
      calc _ ≤ _ := h4
        _ ≤ ηA * vnorm Y * vnorm Y' + ηB * vnorm Y * vnorm Y' := add_le_add hA' hB'
        _ = _ := by ring
    have h3 : ‖(G' * cols I (u a' s'))ᴴ * (G' * cols I (u a' s')) - 1‖ ≤ 1 / 2 := by
      have h4 := norm_gram_code_sub_one_le I (hu a' s') hδ0
        (fun lam x => hξn (shortLabel Mg a' lam.1 s') x) G'
      have h5 : δ * nΛ ≤ 1 / 100 := by
        have := mul_le_mul_of_nonneg_left hΛ hδ0
        linarith only [hMsg, this]
      have h5' : 0 ≤ δ * nΛ := mul_nonneg hδ0 (sq_nonneg _)
      have h6 := mul_le_mul_of_nonneg_left hF' (by linarith only [h5'] : (0 : ℝ) ≤ 1 + δ * nΛ)
      refine h4.trans ?_
      linarith only [h5, h6]
    have hηe : ηA + ηB ≤ 32 * e₂ := by
      have h4 : δ * nM ≤ e₂ := by
        have := hδX.trans hεX
        rw [hnM]
        linarith only [this]
      have h5 : δ * nΛ ≤ e₂ := (mul_le_mul_of_nonneg_left hΛ hδ0).trans h4
      linarith only [hεF, hεtr, h4, h5, hεcX.trans hεX]
    have h2 : ‖(G * cols I Vc)ᴴ * (G * cols I Vc) - 1‖ ≤ 1 / 2 := by
      have h4 := norm_sub_le_norm_sub_add_norm_sub ((G * cols I Vc)ᴴ * (G * cols I Vc))
        ((G' * cols I (u a' s'))ᴴ * (G' * cols I (u a' s'))) 1
      have h5 : (G' * cols I (u a' s'))ᴴ * (G' * cols I (u a' s')) - 1 =
          (G' * cols I (u a' s'))ᴴ * (G' * cols I (u a' s')) - 1 := rfl
      have h6 : ‖(G' * cols I (u a' s'))ᴴ * (G' * cols I (u a' s')) - 1‖ ≤ 1 / 3 + 1 / 50 := by
        have h7 := norm_gram_code_sub_one_le I (hu a' s') hδ0
          (fun lam x => hξn (shortLabel Mg a' lam.1 s') x) G'
        have h8 : δ * nΛ ≤ 1 / 100 := by
          have := mul_le_mul_of_nonneg_left hΛ hδ0
          linarith only [hMsg, this]
        have h8' : 0 ≤ δ * nΛ := mul_nonneg hδ0 (sq_nonneg _)
        have h9 := mul_le_mul_of_nonneg_left hF' (by linarith only [h8'] : (0 : ℝ) ≤ 1 + δ * nΛ)
        refine h7.trans ?_
        linarith only [h8, h9]
      linarith only [h4, h1, h6, hηe, he₂e, he'200, he₂0]
    obtain ⟨B, Bi, Wu, hBs, hBis, hWs, hWu, hBB, hnorm, hfac⟩ :=
      exists_factor hIP hG hG' Vc (u a' s') h1 h2 h3
    refine ⟨B, Bi, Wu, hBs, hBis, hWs, hWu, hBB, hnorm.trans ?_, hfac⟩
    linarith only [hηe, he₂e, he'0]
  choose B Bi Wu hBs hBis hWs hWu hBB hnorm hfac using hfactor
  -- the averaged columns give back the old input
  set Nd := Fintype.card (S → ZMod q) with hNd
  set NΛ := Fintype.card ((S → ZMod q) × D') with hNΛ
  set Nsh := Fintype.card (I → Fin (m + 2) → ZMod q) with hNsh
  set NB := Fintype.card ((S → ZMod q) → Bool) with hNB
  have hdual' : ∀ z w, dual c₀ σ w (restrict I (Ω z)) = (plaw q m a w : ℂ) * (Cw z w : ℂ) :=
    fun z w => by rw [hdual, hCfre]
  have hNsh' : (Nsh : ℝ) = ((q : ℝ) ^ (m + 2)) ^ Fintype.card I := by
    rw [hNsh, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  have hex : ∀ L : (S → ZMod q) × ((S → ZMod q) × D'), ∑ a', g a' * ((Nsh : ℝ)⁻¹ *
      ∑ s', Cw (shortLabel Mg a' L.2.1 s') (shortLabel Mg a L.1 s)) = 1 := fun L => by
    rw [hNsh']
    exact coords_average I Mg hτcoord hdual' hsumΩ L.2.1 (shortLabel Mg a L.1 s)
  have havg := average_columns I v g
    (fun a' s' L => Cw (shortLabel Mg a' L.2.1 s') (shortLabel Mg a L.1 s))
    (fun a' s' L => by linarith only [(hCw (shortLabel Mg a' L.2.1 s') (shortLabel Mg a L.1 s)).1])
    hex
  have hcd := codeDensity_eq_average I v (fun a' => g a' / (Nsh * NB)) _ havg
  refine ⟨(I → Fin q × Fin q) × (I → Fin (m + 2) → ZMod q) × ((S → ZMod q) → Bool), inferInstance,
    fun e => g e.1 / (Nsh * NB), fun e => e.1, fun e => e.2.1, fun e => B e.1 e.2.1 e.2.2,
    fun e => Bi e.1 e.2.1 e.2.2, fun e => Wu e.1 e.2.1 e.2.2,
    fun e => div_nonneg (hg0 e.1) (by positivity), fun e => hWu _ _ _, fun e => hBB _ _ _,
    fun e => hnorm _ _ _, fun e => ⟨hBs _ _ _, hBis _ _ _, hWs _ _ _⟩, fun ω hω => ?_⟩
  rw [hcd, conj_nested]
  conv_rhs => simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a' _ => sum_congr rfl fun s' _ => sum_congr rfl fun ε _ => ?_
  exact conj_term I (hfac a' s' ε) hω _

end Main

/-! ### Conversion of a product input -/

section ConversionMain
open Filter Topology

set_option maxHeartbeats 2000000 in
/-- **Conversion of a product input (Section 18.5), on a patch.** The product input `productOp c₀`
on `I` is an exact positive combination of stored inputs `codeDensity (u a' s' j₀)`, followed by
the operations `B W` on the patch `P`. The codes `u a' s' j` hide the labelled densities with the
centers `c₀`, and their weighted mean is exactly the labelled product density. -/
theorem product_conversion_patch {q : ℕ} [NeZero q] {c : ℝ} (hc : 0 < c) :
    ∃ (X₀ : ℕ) (c' : ℝ), 0 < c' ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {X : ℕ} {I P : Finset V} {G : Op V q}, X₀ ≤ X →
      I ⊆ P → SupportedOn P G → ‖Gᴴ * G - 1‖ ≤ 1 / 8 →
      FewBody (Gᴴ * G) ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ 4 (Real.exp (-c * X * Real.log X)) →
      ∀ {m : ℕ} {S : Type} [Fintype S] [DecidableEq S] {D' : Type} [Fintype D'] [DecidableEq D']
        [Nonempty D'] {Mg : I → Matrix (Fin (m + 2)) S (ZMod q)}
        {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ δ : ℝ}
        {J : (I → Fin q × Fin q) → (I → Fin (m + 2) → ZMod q) → Type}
        [∀ a' s', Fintype (J a' s')] {w : ∀ a' s', J a' s' → ℝ}
        {u : ∀ a' s', J a' s' → (S → ZMod q) × D' → Word I q → ℂ} (j₀ : ∀ a' s', J a' s'),
        (∀ x, trace (c₀ x) = 1) → (∀ x, (c₀ x - ((2 * σ : ℝ) : ℂ) • 1).PosSemidef) → 0 ≤ σ →
        (∀ a' s' j, 0 ≤ w a' s' j) →
        (∀ a' s' j, Hides ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ δ
          (fun L => labelled c₀ σ (shortLabel Mg a' L.1 s')) (u a' s' j)) →
        (∀ a' s' L, ∑ j, (w a' s' j : ℂ) • vecMulVec (u a' s' j L) (star (u a' s' j L)) =
          productOp (labelled c₀ σ (shortLabel Mg a' L.1 s'))) →
        (Fintype.card ((S → ZMod q) × D') : ℝ) ^ 2 * δ ≤ Real.exp (-(X * Real.log X)) →
        ∃ (E' : Type) (_ : Fintype E') (p : E' → ℝ) (a' : E' → I → Fin q × Fin q)
          (s' : E' → I → Fin (m + 2) → ZMod q) (B Bi W : E' → Op V q),
          (∀ e, 0 ≤ p e) ∧ (∀ e, W e ∈ unitary (Op V q)) ∧ (∀ e, B e * Bi e = 1) ∧
          (∀ e, ‖B e - 1‖ + ‖Bi e - 1‖ ≤ Real.exp (-c' * X * Real.log X)) ∧
          (∀ e, SupportedOn P (B e) ∧ SupportedOn P (Bi e) ∧ SupportedOn P (W e)) ∧
          ∀ ω : Op V q, SupportedOn Iᶜ ω →
            G * (embed I (productOp c₀) * ω) * Gᴴ =
              ∑ e, (p e : ℂ) • (B e * W e * G *
                (embed I (codeDensity (u (a' e) (s' e) (j₀ (a' e) (s' e)))) * ω) * Gᴴ *
                (W e)ᴴ * (B e)ᴴ) := by
  set c₂ : ℝ := min c 1 with hc₂
  have hc₂0 : 0 < c₂ := lt_min hc one_pos
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (eventually_rnums q 1 c (c₁ := c₂ / 2) (by positivity))
  refine ⟨X₂, c₂ / 2, by positivity, ?_⟩
  intro V _ _ X I P G hX hIP hG hF hFew m S _ _ D' _ _ _ Mg c₀ σ δ J _ w u j₀ htr0 hc2σ hσ hw0 hu
    hmean hδX
  have N := hX₂ X hX
  have hX3 : (3 : ℝ) ≤ X := N.three_le
  have hX0 : (0 : ℝ) < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith [Real.exp_one_lt_d9]
  have hXL : 0 ≤ (X : ℝ) * Real.log X := by positivity
  -- the labelled densities
  have hc₀σ : ∀ x, (c₀ x - (σ : ℂ) • 1).PosSemidef := fun x => by
    have h := (hc2σ x).add ((PosSemidef.one (n := Fin q) (R := ℂ)).smul
      (show (0 : ℂ) ≤ (σ : ℂ) from by exact_mod_cast hσ))
    convert h using 1
    rw [show ((2 * σ : ℝ) : ℂ) = (σ : ℂ) + σ by push_cast; ring, add_smul]
    abel
  have hξ : ∀ z : I → Fin q × Fin q, ∀ x, (labelled c₀ σ z x).PosSemidef ∧
      trace (labelled c₀ σ z x) = 1 := fun z x => labelled_dens hσ (fun y => ⟨htr0 y, hc₀σ y⟩) z x
  -- the numbers
  set e' : ℝ := Real.exp (-(c₂ / 2) * X * Real.log X) with he'
  have he'0 : 0 ≤ e' := (Real.exp_pos _).le
  have he'200 : e' ≤ 1 / 200 := by
    have h1 := N.final
    rw [he', show -(c₂ / 2) * X * Real.log X = -(c₂ / 2 * X * Real.log X) by ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    exact h1
  set e₂ : ℝ := Real.exp (-(c₂ * X * Real.log X)) with he₂
  have he₂e : e₂ ≤ e' / 200 := by
    have h1 : e₂ = e' * e' := by rw [he₂, he', ← Real.exp_add]; ring_nf
    rw [h1]
    exact (mul_le_mul_of_nonneg_left he'200 he'0).trans_eq (by ring)
  have hεF : Real.exp (-c * X * Real.log X) ≤ e₂ := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c₂ ≤ c := min_le_left _ _
    have := mul_le_mul_of_nonneg_right h1 hXL
    nlinarith
  have hεX : Real.exp (-(X * Real.log X)) ≤ e₂ := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c₂ ≤ 1 := min_le_right _ _
    have := mul_le_mul_of_nonneg_right h1 hXL
    nlinarith
  have hvs : ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ ≤ ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  obtain ⟨D, hDs, hDz, hDn, hDF⟩ := hFew
  have hδ0 : 0 ≤ δ := by
    obtain ⟨a'⟩ : Nonempty (I → Fin q × Fin q) := inferInstance
    obtain ⟨s'⟩ : Nonempty (I → Fin (m + 2) → ZMod q) := inferInstance
    exact Hides.nonneg (M := (S → ZMod q) × D') I (hu a' s' (j₀ a' s'))
  have hsmall : δ * Fintype.card ((S → ZMod q) × D') ^ 2 ≤ 1 / 100 := by
    have := hδX.trans N.small
    linarith
  -- Lemma 23 for each choice
  have hfactor : ∀ a' s' (j : J a' s'), ∃ B Bi W : Op V q, SupportedOn P B ∧ SupportedOn P Bi ∧
      SupportedOn P W ∧ W ∈ unitary (Op V q) ∧ B * Bi = 1 ∧ ‖B - 1‖ + ‖Bi - 1‖ ≤ e' ∧
      G * cols I (u a' s' j) = B * W * (G * cols I (u a' s' (j₀ a' s'))) := fun a' s' j => by
    obtain ⟨B, Bi, W, h1, h2, h3, h4, h5, h6, h7⟩ := exists_factor_codes hIP (hu a' s' j)
      (hu a' s' (j₀ a' s')) hδ0 (fun lam x => hξ _ x) hsmall hG hF hvs
      (hεF.trans (he₂e.trans (by linarith))) hDs hDz hDn hDF
    refine ⟨B, Bi, W, h1, h2, h3, h4, h5, h6.trans ?_, h7⟩
    have h8 : δ * Fintype.card ((S → ZMod q) × D') ^ 2 ≤ e₂ := by
      have := hδX.trans hεX
      linarith
    linarith
  choose B Bi W hBs hBis hWs hWu hBB hnorm hfac using hfactor
  -- the product input as an average of the stored inputs
  set Na := Fintype.card (I → Fin q × Fin q) with hNa
  set Ns := Fintype.card (I → Fin (m + 2) → ZMod q) with hNs
  set NΛ := Fintype.card ((S → ZMod q) × D') with hNΛ
  have hNΛ0 : (NΛ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNa0 : (Na : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNs0 : (Ns : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have step : ∀ a' s', ∑ j : J a' s', (((w a' s' j / (Na * Ns)) : ℝ) : ℂ) • codeDensity (u a' s' j) =
      ((Na * Ns * NΛ : ℂ))⁻¹ • ∑ L : (S → ZMod q) × D',
        productOp (labelled c₀ σ (shortLabel Mg a' L.1 s')) := fun a' s' => by
    rw [show ∑ L : (S → ZMod q) × D', productOp (labelled c₀ σ (shortLabel Mg a' L.1 s')) =
      ∑ L, ∑ j, (w a' s' j : ℂ) • vecMulVec (u a' s' j L) (star (u a' s' j L)) from
      sum_congr rfl fun L _ => (hmean a' s' L).symm]
    simp only [codeDensity, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun L _ => ?_
    congr 1
    push_cast
    field_simp
    rfl
  have hprod : productOp c₀ = ∑ a', ∑ s', ∑ j : J a' s',
      (((w a' s' j / (Na * Ns)) : ℝ) : ℂ) • codeDensity (u a' s' j) := by
    simp only [step]
    have h1 : ∀ L : (S → ZMod q) × D', ((Na * Ns : ℂ))⁻¹ • ∑ a', ∑ s',
        productOp (labelled c₀ σ (shortLabel Mg a' L.1 s')) = productOp c₀ := fun L =>
      mean_labelled Mg c₀ σ L.1
    calc productOp c₀ = ((NΛ : ℂ))⁻¹ • ∑ L : (S → ZMod q) × D', productOp c₀ := by
          rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hNΛ0,
            one_smul]
      _ = ((NΛ : ℂ))⁻¹ • ∑ L : (S → ZMod q) × D', ((Na * Ns : ℂ))⁻¹ • ∑ a', ∑ s',
            productOp (labelled c₀ σ (shortLabel Mg a' L.1 s')) := by
          simp only [h1]
      _ = _ := by
          simp only [smul_sum, smul_smul]
          rw [sum_comm]
          refine sum_congr rfl fun a' _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun s' _ => sum_congr rfl fun L _ => ?_
          congr 1
          field_simp
  refine ⟨(Σ p : (I → Fin q × Fin q) × (I → Fin (m + 2) → ZMod q), J p.1 p.2), inferInstance,
    fun e => w e.1.1 e.1.2 e.2 / (Na * Ns), fun e => e.1.1, fun e => e.1.2,
    fun e => B e.1.1 e.1.2 e.2, fun e => Bi e.1.1 e.1.2 e.2, fun e => W e.1.1 e.1.2 e.2,
    fun e => div_nonneg (hw0 _ _ _) (by positivity), fun e => hWu _ _ _, fun e => hBB _ _ _,
    fun e => hnorm _ _ _, fun e => ⟨hBs _ _ _, hBis _ _ _, hWs _ _ _⟩, fun ω hω => ?_⟩
  rw [hprod]
  simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine sum_congr rfl fun a' _ => sum_congr rfl fun s' _ => sum_congr rfl fun j _ => ?_
  -- one term
  have h1 := conj_term I (hfac a' s' j) hω (w a' s' j / (Na * Ns))
  rw [← h1, codeDensity, map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  push_cast
  ring

/-- **Conversion of a product input (Section 18.5).** The version of `product_conversion_patch`
without a patch. -/
theorem product_conversion {q : ℕ} [NeZero q] {c : ℝ} (hc : 0 < c) :
    ∃ (X₀ : ℕ) (c' : ℝ), 0 < c' ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {X : ℕ} {I : Finset V} {G : Op V q}, X₀ ≤ X →
      ‖Gᴴ * G - 1‖ ≤ 1 / 8 →
      FewBody (Gᴴ * G) ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ 4 (Real.exp (-c * X * Real.log X)) →
      ∀ {m : ℕ} {S : Type} [Fintype S] [DecidableEq S] {D' : Type} [Fintype D'] [DecidableEq D']
        [Nonempty D'] {Mg : I → Matrix (Fin (m + 2)) S (ZMod q)}
        {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ δ : ℝ}
        {J : (I → Fin q × Fin q) → (I → Fin (m + 2) → ZMod q) → Type}
        [∀ a' s', Fintype (J a' s')] {w : ∀ a' s', J a' s' → ℝ}
        {u : ∀ a' s', J a' s' → (S → ZMod q) × D' → Word I q → ℂ} (j₀ : ∀ a' s', J a' s'),
        (∀ x, trace (c₀ x) = 1) → (∀ x, (c₀ x - ((2 * σ : ℝ) : ℂ) • 1).PosSemidef) → 0 ≤ σ →
        (∀ a' s' j, 0 ≤ w a' s' j) →
        (∀ a' s' j, Hides ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ δ
          (fun L => labelled c₀ σ (shortLabel Mg a' L.1 s')) (u a' s' j)) →
        (∀ a' s' L, ∑ j, (w a' s' j : ℂ) • vecMulVec (u a' s' j L) (star (u a' s' j L)) =
          productOp (labelled c₀ σ (shortLabel Mg a' L.1 s'))) →
        (Fintype.card ((S → ZMod q) × D') : ℝ) ^ 2 * δ ≤ Real.exp (-(X * Real.log X)) →
        ∃ (E' : Type) (_ : Fintype E') (p : E' → ℝ) (a' : E' → I → Fin q × Fin q)
          (s' : E' → I → Fin (m + 2) → ZMod q) (B Bi W : E' → Op V q),
          (∀ e, 0 ≤ p e) ∧ (∀ e, W e ∈ unitary (Op V q)) ∧ (∀ e, B e * Bi e = 1) ∧
          (∀ e, ‖B e - 1‖ + ‖Bi e - 1‖ ≤ Real.exp (-c' * X * Real.log X)) ∧
          ∀ ω : Op V q, SupportedOn Iᶜ ω →
            G * (embed I (productOp c₀) * ω) * Gᴴ =
              ∑ e, (p e : ℂ) • (B e * W e * G *
                (embed I (codeDensity (u (a' e) (s' e) (j₀ (a' e) (s' e)))) * ω) * Gᴴ *
                (W e)ᴴ * (B e)ᴴ) := by
  obtain ⟨X₀, c', hc', h⟩ := product_conversion_patch (q := q) hc
  refine ⟨X₀, c', hc', ?_⟩
  intro V _ _ X I G hX hF hFew m S _ _ D' _ _ _ Mg c₀ σ δ J _ w u j₀ htr0 hc2σ hσ hw0 hu hmean
    hδX
  obtain ⟨E', _, p, a', s', B, Bi, W, h1, h2, h3, h4, -, h6⟩ := h (P := univ) hX (subset_univ I)
    (SupportedOn.univ G) hF hFew j₀ htr0 hc2σ hσ hw0 hu hmean hδX
  exact ⟨E', inferInstance, p, a', s', B, Bi, W, h1, h2, h3, h4, h6⟩

end ConversionMain

/-- **One replacement (Section 18.5).** The version of `local_replacement_patch` without a patch. -/
theorem local_replacement {q : ℕ} [NeZero q] (hq : 2 ≤ q) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ (X₀ : ℕ) (c' : ℝ), 0 < c' ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Type*} {dist : V → V → ℕ} {X : ℕ}
      {gate : E → Gate V q} {len : E → ℕ} {l : List E} {mark : E → Prop} [DecidablePred mark]
      {D I : Finset V}, X₀ ≤ X →
      (∀ x y z, dist x z ≤ dist x y + dist y z) →
      (∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2) →
      WeakList dist C c X gate len l →
      (∀ e ∈ l, mark e → (gate e).supp ⊆ near dist D (C * len e)) →
      (#D : ℝ) ≤ C * X ^ 2 → near dist D X ⊆ I → (#I : ℝ) ≤ C * X ^ 2 →
      FewBody ((gprod (l.map gate))ᴴ * gprod (l.map gate)) ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ 4
        (Real.exp (-c * X * Real.log X)) →
      FewBody ((gprod ((l.filter fun e => ¬ mark e).map gate))ᴴ *
        gprod ((l.filter fun e => ¬ mark e).map gate)) ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ 4
        (Real.exp (-c * X * Real.log X)) →
      ∀ {m : ℕ} {S : Type} [Fintype S] [DecidableEq S] {D' : Type} [Fintype D'] [DecidableEq D']
        [Nonempty D'] {Mg : I → Matrix (Fin (m + 2)) S (ZMod q)} {a : I → Fin q × Fin q}
        {s : I → Fin (m + 2) → ZMod q} {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ σ' δ : ℝ}
        {v : (S → ZMod q) × ((S → ZMod q) × D') → Word I q → ℂ}
        {u : (I → Fin q × Fin q) → (I → Fin (m + 2) → ZMod q) → (S → ZMod q) × D' →
          Word I q → ℂ},
        (X : ℝ) ^ 3 ≤ (q : ℝ) ^ m → (q : ℝ) ^ m ≤ (X : ℝ) ^ 5 →
        SmallUniform ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ Mg →
        (∀ x, trace (c₀ x) = 1) → (∀ x, (c₀ x - ((2 * σ : ℝ) : ℂ) • 1).PosSemidef) →
        0 < σ → σ ≤ 1 → Real.log (1 / σ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) →
        Hides ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ δ (fun L => labelled c₀ σ (shortLabel Mg a L.1 s)) v →
        0 < σ' → σ' ≤ (X : ℝ) ^ (-20 : ℝ) * σ → Real.log (1 / σ') ≤ (X : ℝ) ^ (1 / 10 : ℝ) →
        (∀ a' s', Hides ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ δ
          (fun L => labelled (nextCenter m c₀ σ a) σ' (shortLabel Mg a' L.1 s')) (u a' s')) →
        (Fintype.card ((S → ZMod q) × ((S → ZMod q) × D')) : ℝ) ^ 2 * δ ≤
          Real.exp (-(X * Real.log X)) →
        ∃ (E' : Type) (_ : Fintype E') (p : E' → ℝ) (a' : E' → I → Fin q × Fin q)
          (s' : E' → I → Fin (m + 2) → ZMod q) (B Bi W : E' → Op V q),
          (∀ e, 0 ≤ p e) ∧ (∀ e, W e ∈ unitary (Op V q)) ∧ (∀ e, B e * Bi e = 1) ∧
          (∀ e, ‖B e - 1‖ + ‖Bi e - 1‖ ≤ Real.exp (-c' * X * Real.log X)) ∧
          ∀ ω : Op V q, SupportedOn Iᶜ ω →
            gprod (l.map gate) * (embed I (codeDensity v) * ω) * (gprod (l.map gate))ᴴ =
              ∑ e, (p e : ℂ) • (B e * W e * gprod ((l.filter fun e => ¬ mark e).map gate) *
                (embed I (codeDensity (u (a' e) (s' e))) * ω) *
                (gprod ((l.filter fun e => ¬ mark e).map gate))ᴴ * (W e)ᴴ * (B e)ᴴ) := by
  obtain ⟨X₀, c', hc', h⟩ := local_replacement_patch hq hC hc
  refine ⟨X₀, c', hc', ?_⟩
  intro V _ _ E dist X gate len l mark _ D I hX tri grow H hmark hD hDI hIC hFew hFew'
    m S _ _ D' _ _ _ Mg a s c₀ σ σ' δ v u hm3 hm5 hMg htr0 hc2σ hσ hσ1 hlσ hv hσ' hσ'σ hlσ' hu hδX
  obtain ⟨E', _, p, a', s', B, Bi, W, h1, h2, h3, h4, -, h6⟩ := h (P := univ) hX tri grow H hmark
    hD hDI hIC (subset_univ I) (fun e _ => subset_univ _) hFew hFew' hm3 hm5 hMg htr0 hc2σ hσ hσ1
    hlσ hv hσ' hσ'σ hlσ' hu hδX
  exact ⟨E', inferInstance, p, a', s', B, Bi, W, h1, h2, h3, h4, h6⟩

end LocalReplacement
end GibbsDepth
