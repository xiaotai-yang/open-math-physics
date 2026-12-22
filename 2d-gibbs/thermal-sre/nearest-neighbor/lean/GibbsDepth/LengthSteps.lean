import GibbsDepth.MakingRoom
import GibbsDepth.LengthStepsAux

/-!
# Proposition 1 and Corollary 1 from the change of scale and the initial ensemble

The iteration over lengths of Section 18.6, with the scale parameters of Section 17.2. The two hypotheses are
`WeakFormChange` (Proposition 14 for a branch in weak form) and `InitialEnsemble` (Theorem 2).

* `LengthSteps.exists_step`: one step from a length `y` to a length `X ≥ y ^ p₁`. The corrections with lengths
  between `y` and `X` are put at the output, `making_room` and `weakForm_of_framed` bring all branches into
  weak form, `WeakFormChange` is applied to every branch, and the unitary frames are regrouped by Lemma 2.
* `ensembleAtLength_of_steps`: **Proposition 1**, geometric form. `amplitudesAtLength_of_steps` is the version
  with the explicit amplitudes, which the circuits need.
* `blockDiameter_of_steps`: **Corollary 1**, and `blockDiameter_of_steps_all` for every local dimension.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

namespace LengthSteps

/-- Powers of the diameter `C' y` of the old layers are below the new length. -/
theorem diam_pow_le {C' y X e p₁ : ℕ} (hy : C' ≤ y) (hy1 : 1 ≤ y) (he : 2 * e ≤ p₁) (hX : y ^ p₁ ≤ X) :
    (C' * y) ^ e ≤ X := by
  calc (C' * y) ^ e ≤ (y ^ 2) ^ e := Nat.pow_le_pow_left (by rw [sq]; exact Nat.mul_le_mul_right y hy) e
    _ = y ^ (2 * e) := (pow_mul y 2 e).symm
    _ ≤ y ^ p₁ := Nat.pow_le_pow_right hy1 he
    _ ≤ X := hX

/-- If `a ^ 16 ≤ X` then `a ≤ X ^ (1/16)`. -/
theorem le_rpow_sixteenth {a X : ℕ} (h : a ^ 16 ≤ X) : (a : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ) := by
  have h1 : ((a : ℝ) ^ 16) ^ (1 / 16 : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  have h2 : ((a : ℝ) ^ 16) ^ (1 / 16 : ℝ) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]
    norm_num
  rwa [h2] at h1

/-- **One step from the length `y` to the length `X`**, Section 17.2 and Proposition 14. The amplitude
through `y` contains the first `n` corrections, and the one through `X` the first `n'`. -/
theorem exists_step {q r₀ : ℕ} [NeZero q]
    (hW : ∀ C c : ℝ, 1 ≤ C → 0 < c → WeakFormChange q C c) (k₀ : ℕ) {C₁ : ℕ} {c₁ : ℝ} (hC₁ : 1 ≤ C₁)
    (hc₁ : 0 < c₁) :
    ∃ (C₀ : ℝ) (C' : ℕ) (c' : ℝ) (p₁ Y₀ : ℕ), 1 ≤ C₀ ∧ 1 ≤ C' ∧ 0 < c' ∧ 2 ≤ p₁ ∧
      ∀ {L : ℕ} [NeZero L] {b : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b}, G.M = 10000 →
        Facts C₁ c₁ G H → C₀ * (1 + b) ≤ Real.log G.s →
        ∀ {y X s n n' : ℕ} {η : ℝ}, Y₀ ≤ y → y ^ p₁ ≤ X → C' * X ≤ L → G.s ≤ y → 1 + b ≤ y →
          n ≤ n' → n' ≤ G.p → (∀ j < n, G.len j ≤ y) → (∀ j < n', G.len j ≤ X) →
          1 ≤ s → s ≤ X → (n < n' → s = G.len n) →
          Real.exp (-c₁ * (s * Real.log s)) ≤ (X : ℝ) ^ (-110 : ℝ) → η ≤ (X : ℝ) ^ (-110 : ℝ) →
          BranchSum (max k₀ 103) (C' * y) η (ampProd G H n * (ampProd G H n)ᴴ) →
          BranchSum 103 (C' * X) (Real.exp (-c' * (X * Real.log X)))
            (ampProd G H n' * (ampProd G H n')ᴴ) := by
  have hC₁' : (1 : ℝ) ≤ C₁ := by exact_mod_cast hC₁
  obtain ⟨C, c, hC, hc, hroom⟩ := making_room C₁ c₁ 10000 hC₁' hc₁ (by norm_num)
  obtain ⟨A, hA, p, hroom⟩ := hroom 9 (by norm_num)
  obtain ⟨y₀, hroom⟩ := hroom q (max k₀ 103)
  obtain ⟨C₀, hC₀, hweak⟩ := weakForm_of_framed r₀ 10000
  obtain ⟨X₁, hweak⟩ := hweak hC hc
  obtain ⟨C', c', X₂, hC', hc', hch⟩ := hW C (min c 1) hC (lt_min hc one_pos)
  set k₁ := max k₀ 103 with hk₁
  refine ⟨C₀, C', c', 2 * max p 40, y₀ + X₁ + X₂ + C' + 9216 * C₁ + k₁ + 100, hC₀, hC', hc',
    by have := le_max_right p 40; omega, ?_⟩
  intro L _ b G H hGM hF hlog y X s n n' η hy hyX hXL hsy hby hnn' hn'p hny hn'X hs1 hsX hsn hsX' hηX hB
  have hb := H.strength_nonneg
  -- the diameter `y'` of the old layers
  have hy1 : 1 ≤ y := by omega
  have hyy : y ≤ C' * y := Nat.le_mul_of_pos_left y hC'
  have hpw : ∀ e, 2 * e ≤ 2 * max p 40 → (C' * y) ^ e ≤ X := fun e he =>
    diam_pow_le (by omega) hy1 he hyX
  have h40 : (C' * y) ^ 40 ≤ X := hpw 40 (Nat.mul_le_mul_left 2 (le_max_right p 40))
  have hpp : (C' * y) ^ p ≤ X := hpw p (Nat.mul_le_mul_left 2 (le_max_left p 40))
  set y' := C' * y with hy'
  have hy'1 : 100 ≤ y' := le_trans (by omega) hyy
  have hy'X : ∀ e ≤ 40, y' ^ e ≤ X := fun e he =>
    (Nat.pow_le_pow_right (by omega) he).trans h40
  have hyX1 : y' ≤ X := by simpa using hy'X 1 (by norm_num)
  have hk₁y : k₁ ≤ y' := le_trans (by omega) hyy
  have hky : k₁ * y' ≤ y' ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right y' hk₁y
  have hXC : X ≤ C' * X := Nat.le_mul_of_pos_left X hC'
  have hX1 : 1 ≤ X := by omega
  obtain ⟨hδ, hroom⟩ := hroom y' X (le_trans (by omega) hyy) hpp
  set δ := Real.exp (-((y' : ℝ) ^ A * Real.log X)) with hδdef
  -- the thermal corrections of this step
  have hthermal : ThermalLayers (C₁ : ℝ) c₁ 10000 s (n' - n) (fun i => G.lengthLayers H (n + i)) := by
    rcases Nat.lt_or_ge n n' with h | h
    · have h1 := hF.thermalLayers (n := n) (p := n' - n) (by omega)
      rwa [hGM, ← hsn h] at h1
    · rw [Nat.sub_eq_zero_of_le h]
      exact thermalLayers_zero _ _ _ _ _
  have hlenX : 10000 ^ (n' - n - 1) * s ≤ X := by
    rcases Nat.lt_or_ge n n' with h | h
    · have h1 := hn'X (n + (n' - n - 1)) (by omega)
      rwa [← len_add, hGM, ← hsn h] at h1
    · rw [Nat.sub_eq_zero_of_le h]; simpa using hsX
  -- the common amplitude
  have hloc := hF.localCost hc₁.le (hnn'.trans hn'p) hsy hny
  obtain ⟨hρ, hK⟩ := cost_poly hb hby hC₁ (by omega : 9216 * C₁ ≤ y)
  have hy9 : (y : ℝ) ^ 9 ≤ (y' : ℝ) ^ (9 : ℝ) := by
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg y) (by exact_mod_cast hyy) 9
  obtain ⟨Z, _, w8, w, R, us, l, hw8, hR, hus, huu, hsum, hpre, halt⟩ := hroom L s (n' - n) _ _ η δ
    (ampLayers G H n).flatten (fun i => G.lengthLayers H (n + i)) hs1 hlenX (hρ.trans hy9)
    (hK.trans hy9) hηX hsX' (Real.exp_pos _).le le_rfl hloc hB hthermal
  have hprod : ampProd G H n' * (ampProd G H n')ᴴ =
      thermalProd (n' - n) (fun i => G.lengthLayers H (n + i)) *
        (gprod (ampLayers G H n).flatten * (gprod (ampLayers G H n).flatten)ᴴ) *
        (thermalProd (n' - n) (fun i => G.lengthLayers H (n + i)))ᴴ := by
    have h1 := thermalProd_mul_ampProd G H n (n' - n)
    rw [Nat.add_sub_cancel' hnn'] at h1
    rw [← h1, conjTranspose_mul, ampProd]
    simp only [Matrix.mul_assoc]
  have hframe : ((k₁ * y' : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ) := by
    refine le_rpow_sixteenth ((Nat.pow_le_pow_left hky 16).trans ?_)
    rw [← pow_mul]
    exact hy'X _ (by norm_num)
  -- all branches are in weak form
  have hwf : ∀ z, WeakForm C (min c 1) X (l z) := fun z => by
    refine hweak H G hGM hlog (by omega) (hXC.trans hXL) (hpre z) fun e he => ?_
    rcases halt z e he with h | ⟨j, hj, g, hg, hfr, -, -, hlen⟩
    · exact Or.inl h.1
    · have hnn : n < n' := by omega
      have hlenj : 10000 ^ j * s = G.len (n + j) := by rw [← len_add, hGM, hsn hnn]
      rw [hlenj] at hlen
      refine Or.inr ⟨k₁ * y', n + j, g, hframe, hfr, by omega, hg, ?_, hlen⟩
      exact (hn'X (n + j) (by omega)).trans (Nat.le_self_pow (by norm_num) X)
  refine branchSum_of_weakForms (k₁ := k₁) (y := y') (hch (by omega) hXL) hC' ?_ ?_ ?_ hw8 hus huu hwf
    (fun z x => ?_) ?_ (δ := δ) (w := w) (R := R)
  · have h3 := hy'X 3 (by norm_num)
    calc 24 * (1 + k₁ * y') ≤ 24 * (y' ^ 2 + y' ^ 2) := by
          have : 1 ≤ y' ^ 2 := Nat.one_le_pow _ _ (by omega)
          omega
      _ = 48 * y' ^ 2 := by ring
      _ ≤ y' * y' ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = y' ^ 3 := by ring
      _ ≤ X := h3
  · rw [hδdef]
    exact Real.exp_le_exp.mpr (neg_le_neg hδ)
  · rw [hδdef, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.log_nonneg (by exact_mod_cast hX1))
  · obtain ⟨r, hr, hd⟩ := hR z x
    refine ⟨r, hr, le_trans (by exact_mod_cast hd) (le_rpow_sixteenth (a := y') ?_)⟩
    exact hy'X 16 (by norm_num)
  · rw [hprod, hsum]
    refine sum_congr rfl fun z _ => ?_
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]

end LengthSteps

/-! ### Proposition 1 and Corollary 1 -/

/-- **Proposition 1 with the amplitudes.** At all lengths `y` above a fixed power of the mesh spacing, on tori
of side at least `C y`, the operator `A A†` has an exact resolution with at most `k` layers of diameter `C y`
and weak changes of size `exp (-c y log y)`. Here `A` is the amplitude of Proposition 5 with the corrections
of lengths up to `y`. The structure `Facts` contains the properties of the corrections, and the last
inequality allows to drop those beyond `y`. The circuits use this form, since they treat the corrections one
by one. -/
def AmplitudesAtLength (q r₀ : ℕ) [NeZero q] (m : ℝ → ℝ) : Prop :=
  ∃ (k C C₁ : ℕ) (c c₁ p₀ : ℝ), 0 < c ∧ 0 < c₁ ∧ 1 ≤ C ∧ 1 ≤ C₁ ∧ 0 < p₀ ∧
    ∀ (L : ℕ) [NeZero L] (J β : ℝ) (H : Interaction L q r₀ J) (x : ℕ) (hβ : 0 ≤ β),
      m (1 + β * J) ^ p₀ ≤ x → C * x ≤ L →
      ∃ G : Scales L r₀, G.M = 10000 ∧ G.s ≤ x ∧ 1 ≤ x ∧
        LengthSteps.Facts C₁ c₁ G (LengthSteps.scaled H hβ) ∧
        ∀ y : ℕ, x ≤ y → 8 * ((C₁ : ℝ) + 1) * Real.exp (-(c₁ / 2) * (y * Real.log y)) ≤ 1 ∧
          (C * y ≤ L → BranchSum k (C * y) (Real.exp (-c * (y * Real.log y)))
            (LengthSteps.ampProd G (LengthSteps.scaled H hβ) (LengthSteps.cut G y) *
              (LengthSteps.ampProd G (LengthSteps.scaled H hβ) (LengthSteps.cut G y))ᴴ))

/-- **Proposition 1 with the amplitudes**, from the change of scale and from Theorem 2. The mesh spacing `m`
is the one of Theorem 2 for a sufficiently large power `a`. The proof follows the lengths of Eq. (407) with a
power `p₁` that is fixed before `a`. -/
theorem amplitudesAtLength_of_steps {q r₀ e : ℕ} [NeZero q]
    (hW : ∀ C c : ℝ, 1 ≤ C → 0 < c → WeakFormChange q C c) (h₀ : InitialEnsemble q r₀ e) :
    ∃ (m : ℝ → ℝ) (C₁ : ℝ), 0 ≤ C₁ ∧ (∀ y, 1 ≤ y → 1 ≤ m y ∧ m y ≤ Real.exp (C₁ * y ^ e)) ∧
      AmplitudesAtLength q r₀ m := by
  -- the constants, in the order of Section 17.2
  obtain ⟨Kf, C₁, c₁, hKf, hC₁, hc₁, hfacts⟩ := LengthSteps.exists_facts r₀ 10000
  obtain ⟨k₀, e₁, h₀⟩ := h₀
  obtain ⟨Ks, C', c', p₁, Y₀, hKs, hC', hc', hp₁, hstep⟩ :=
    LengthSteps.exists_step (r₀ := r₀) hW k₀ hC₁ hc₁
  set E := (e₁ + 1) * p₁ ^ 2 with hE
  set a : ℕ := Y₀ + 2 + 110 * E + ⌈110 * (E : ℝ) / c₁⌉₊ + ⌈220 * (p₁ : ℝ) / c'⌉₊ +
    ⌈220 * (p₁ : ℝ) / c₁⌉₊ + ⌈220 / c₁⌉₊ + 8 * (C₁ + 1) with ha
  obtain ⟨c₃, C₂, m, s, hms, hinit⟩ := h₀ a (Kf + Ks + 1000 * (r₀ + 1))
  refine ⟨fun y => m y, max C₂ 0, le_max_right _ _, fun y hy => ⟨?_, ?_⟩, ?_⟩
  · have h1 : 1 ≤ m y := le_trans (by omega) (hms y hy).2.2.1
    beta_reduce
    exact_mod_cast h1
  · refine (hms y hy).2.2.2.1.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨103, C', C₁, c', c₁, ((c₃ + (e₁ + 1) * p₁ + 1 : ℕ) : ℝ), hc', hc₁, hC', hC₁, by positivity, ?_⟩
  intro L _ J β H x hβ hmx hxL
  have hJ := H.strength_nonneg
  set b := β * J with hb
  have hb0 : 0 ≤ b := mul_nonneg hβ hJ
  obtain ⟨hs1, hs2, hs3, -, hs4⟩ := hms (1 + b) (by linarith)
  set S := s (1 + b) with hS
  set N := m (1 + b) with hN
  -- the target length is a power of the mesh spacing
  rw [Real.rpow_natCast] at hmx
  have hNx : N ^ (c₃ + (e₁ + 1) * p₁ + 1) ≤ x := by
    have h1 : (N : ℝ) ^ (c₃ + (e₁ + 1) * p₁ + 1) ≤ x := hmx
    exact_mod_cast h1
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNx1 : N ≤ x := le_trans (Nat.le_self_pow (by omega) N) hNx
  have hxCx : x ≤ C' * x := Nat.le_mul_of_pos_left x hC'
  have hxL1 : x ≤ L := hxCx.trans hxL
  have hr₀ : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hlogS : ∀ K : ℝ, K ≤ Kf + Ks + 1000 * (r₀ + 1) → K * (1 + b) ≤ Real.log S := fun K hK =>
    (mul_le_mul_of_nonneg_right hK (by linarith)).trans hs1
  have hS0 : 1000 * (r₀ + 1) ≤ S := Restoration.le_of_log (by linarith) hb0 (hlogS _ le_rfl)
  have hS1 : 1 ≤ S := le_trans (by omega) hS0
  -- the lengths of the corrections for the interaction `β H` without scalar term
  set H' := LengthSteps.scaled H hβ with hH'
  let G : Scales L r₀ := Scales.ofSize le_rfl hS0 (hs2.trans (hNx1.trans hxL1))
  have hGM : G.M = 10000 := rfl
  have hGs : G.s = S := rfl
  have hF : LengthSteps.Facts C₁ c₁ G H' := hfacts H' G hGM (LengthSteps.scaled_term_empty H hβ)
    (by rw [hGs]; exact hlogS _ (by linarith))
  have hKsG : Ks * (1 + b) ≤ Real.log G.s := by rw [hGs]; exact hlogS _ (by linarith)
  have hbS : 1 + b ≤ S := by
    have h1 := hlogS 1 (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (by exact_mod_cast hS1 : (0 : ℝ) < S)
    linarith
  -- the first length `y₀ = m ^ (e₁ + 1)`
  set y₀ := N ^ (e₁ + 1) with hy₀
  have hNy₀ : N ≤ y₀ := Nat.le_self_pow (by omega) N
  have hay₀ : a ≤ y₀ := hs3.trans hNy₀
  have hSy₀ : S ≤ y₀ := hs2.trans hNy₀
  have hinit' := hinit H' G hGM hGs
    ((Nat.pow_le_pow_right hN1 (by omega)).trans (hNx.trans hxL1))
  have hceil : ∀ {u : ℝ} {v : ℕ}, ⌈u⌉₊ ≤ v → u ≤ v := fun h => (Nat.le_ceil _).trans (by exact_mod_cast h)
  -- the resolution at all lengths up to `x`
  have hP : ∀ x : ℕ, y₀ ^ p₁ ≤ x → C' * x ≤ L →
      BranchSum 103 (C' * x) (Real.exp (-c' * (x * Real.log x)))
        (LengthSteps.ampProd G H' (LengthSteps.cut G x) *
          (LengthSteps.ampProd G H' (LengthSteps.cut G x))ᴴ) := by
    refine LengthSteps.lengths_induction (p₁ := p₁) (by omega) hp₁ (fun x hx1 hx2 hxL => ?_)
      fun y x hy hyx hxy ih hxL => ?_
    · -- the first step
      have hyx : y₀ ≤ x := (Nat.le_self_pow (by omega) y₀).trans hx1
      have hx2' : x ≤ N ^ E := by rw [hE, pow_mul]; exact hx2
      refine hstep hGM hF hKsG (y := y₀) (X := x) (s := S) (n := 0) (n' := LengthSteps.cut G x)
        (by omega) hx1 hxL hSy₀ (hbS.trans (by exact_mod_cast hSy₀)) (Nat.zero_le _)
        (LengthSteps.cut_le G x) (fun j hj => absurd hj (Nat.not_lt_zero j))
        (LengthSteps.len_le_of_lt_cut G) hS1 (hSy₀.trans hyx) (fun _ => G.len_zero.symm)
        (LengthSteps.exp_slogs_le hc₁ hN1 (by omega) hx2' (hceil (by omega)) hs4)
        (LengthSteps.inv_pow_le hN1 (by omega) hx2' (by omega))
        (hinit'.mono (le_max_left _ _) ?_ le_rfl)
      calc N ^ e₁ ≤ N ^ (e₁ + 1) := Nat.pow_le_pow_right hN1 (Nat.le_succ e₁)
        _ ≤ C' * y₀ := Nat.le_mul_of_pos_left _ hC'
    · -- the later steps
      have hy₀y : y₀ ≤ y := (Nat.le_self_pow (by omega) y₀).trans hy
      have hyx' : y ≤ x := (Nat.le_self_pow (by omega) y).trans hyx
      have hy1 : 1 ≤ y := by omega
      have hgap : ∀ {κ : ℝ}, 0 < κ → ⌈220 * (p₁ : ℝ) / κ⌉₊ ≤ y →
          Real.exp (-κ * (y * Real.log y)) ≤ (x : ℝ) ^ (-110 : ℝ) := fun {κ} hκ h => by
        refine LengthSteps.exp_rlogr_le hy1 (hy1.trans hyx') hxy ?_
        have h1 := hceil h
        rw [div_le_iff₀ hκ] at h1
        push_cast
        linarith
      have hsy : y ≤ if LengthSteps.cut G y < LengthSteps.cut G x then G.len (LengthSteps.cut G y)
          else y := by
        split_ifs with h
        · exact (LengthSteps.lt_len_cut G (h.trans_le (LengthSteps.cut_le G x))).le
        · exact le_rfl
      refine hstep hGM hF hKsG (y := y) (X := x)
        (s := if LengthSteps.cut G y < LengthSteps.cut G x then G.len (LengthSteps.cut G y) else y)
        (n := LengthSteps.cut G y) (n' := LengthSteps.cut G x) (by omega) hyx hxL (hSy₀.trans hy₀y)
        (hbS.trans (by exact_mod_cast hSy₀.trans hy₀y)) (LengthSteps.cut_mono G hyx')
        (LengthSteps.cut_le G x) (LengthSteps.len_le_of_lt_cut G) (LengthSteps.len_le_of_lt_cut G)
        (hy1.trans hsy) ?_ (fun h => if_pos h)
        ((LengthSteps.exp_rlogr_anti hc₁.le hy1 hsy).trans (hgap hc₁ (by omega)))
        (hgap hc' (by omega))
        ((ih ((Nat.mul_le_mul_left C' hyx').trans hxL)).mono (le_max_right _ _) le_rfl le_rfl)
      split_ifs with h
      · exact LengthSteps.len_le_of_lt_cut G _ h
      · exact hyx'
  -- all lengths from `x` on
  have hy₀x : y₀ ^ p₁ ≤ x := by
    rw [hy₀, ← pow_mul]
    exact (Nat.pow_le_pow_right hN1 (by omega)).trans hNx
  have hx1 : 1 ≤ x := hN1.trans hNx1
  have hax : a ≤ x := hs3.trans hNx1
  refine ⟨G, hGM, hs2.trans hNx1, hx1, hF, fun y hxy => ⟨?_, fun hyL => hP y (hy₀x.trans hxy) hyL⟩⟩
  have hy1 : 1 ≤ y := hx1.trans hxy
  have hy1' : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have h1 : Real.exp (-(c₁ / 2) * (y * Real.log y)) ≤ (y : ℝ) ^ (-110 : ℝ) := by
    refine LengthSteps.exp_rlogr_le hy1 hy1 (pow_one y).ge ?_
    have h2 := hceil (show ⌈220 / c₁⌉₊ ≤ y by omega)
    rw [div_le_iff₀ hc₁] at h2
    push_cast
    linarith
  have h2 : (y : ℝ) ^ (-110 : ℝ) ≤ (y : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hy1' (by norm_num)
  have h3 : 8 * ((C₁ : ℝ) + 1) ≤ y := by exact_mod_cast (show 8 * (C₁ + 1) ≤ y by omega)
  have h4 : (0 : ℝ) ≤ 8 * ((C₁ : ℝ) + 1) := by positivity
  calc _ ≤ 8 * ((C₁ : ℝ) + 1) * (y : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (h1.trans h2) h4
    _ ≤ y * (y : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 1 := mul_inv_cancel₀ (by linarith)

/-- The amplitudes give the ensembles of Proposition 1. The corrections beyond the length `x` are collected in
the operator `T`. -/
theorem AmplitudesAtLength.ensembleAtLength {q r₀ : ℕ} [NeZero q] {m : ℝ → ℝ}
    (h : AmplitudesAtLength q r₀ m) : EnsembleAtLength q r₀ m := by
  obtain ⟨k, C', C₁, c', c₁, p₀, hc', hc₁, hC', -, hp₀, h⟩ := h
  refine ⟨k, C', min c' (c₁ / 2), p₀, lt_min hc' (half_pos hc₁), hC', hp₀, ?_⟩
  intro L _ J β H x hβ hmx hxL
  obtain ⟨G, -, -, hx1, hF, hy⟩ := h L J β H x hβ hmx hxL
  obtain ⟨hsmall, hP⟩ := hy x le_rfl
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  set H' := LengthSteps.scaled H hβ with hH'
  obtain ⟨T, Ti, t, ht, hT, hTi, hexp⟩ := hF.exists_tail hc₁ (LengthSteps.cut_le G x) hx1
    (fun h => (LengthSteps.lt_len_cut G h).le) hsmall
  obtain ⟨t', ht', hexp'⟩ := LengthSteps.exp_scaled H hβ
  have hxl : 0 ≤ (x : ℝ) * Real.log x := mul_nonneg (by linarith) (Real.log_nonneg hx1')
  refine ⟨T, Ti, ((t' * t : ℝ) : ℂ) • (LengthSteps.ampProd G H' (LengthSteps.cut G x) *
    (LengthSteps.ampProd G H' (LengthSteps.cut G x))ᴴ), hT, hTi.trans ?_, ?_, ?_⟩
  · refine sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))) 1
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hxl)
    exact neg_le_neg (min_le_right _ _)
  · rw [hexp', ← hH', hexp, Complex.ofReal_mul, ← smul_smul, Matrix.mul_smul (M := T) (t' : ℂ),
      Matrix.smul_mul (t' : ℂ)]
  · refine LengthSteps.branchSum_smul (mul_pos ht' ht).le ((hP hxL).mono le_rfl le_rfl ?_)
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hxl)
    exact neg_le_neg (min_le_left _ _)

/-- **Proposition 1 (Ensemble at a larger length)**, geometric form, from the change of scale and from
Theorem 2. -/
theorem ensembleAtLength_of_steps {q r₀ e : ℕ} [NeZero q]
    (hW : ∀ C c : ℝ, 1 ≤ C → 0 < c → WeakFormChange q C c) (h₀ : InitialEnsemble q r₀ e) :
    ∃ (m : ℝ → ℝ) (C₁ : ℝ), 0 ≤ C₁ ∧ (∀ y, 1 ≤ y → 0 ≤ m y ∧ m y ≤ Real.exp (C₁ * y ^ e)) ∧
      EnsembleAtLength q r₀ m := by
  obtain ⟨m, C₁, hC₁, hm, h⟩ := amplitudesAtLength_of_steps hW h₀
  exact ⟨m, C₁, hC₁, fun y hy => ⟨zero_le_one.trans (hm y hy).1, (hm y hy).2⟩, h.ensembleAtLength⟩

/-- **Corollary 1 (Diameter with unrestricted block gates)**, with the exponent `e` of the mesh spacing, from
the change of scale and from Theorem 2. -/
theorem blockDiameter_of_steps {q r₀ e : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hW : ∀ C c : ℝ, 1 ≤ C → 0 < c → WeakFormChange q C c) (h₀ : InitialEnsemble q r₀ e) :
    BlockDiameterTheorem q r₀ e := by
  obtain ⟨m, C₁, hC₁, hm, h⟩ := ensembleAtLength_of_steps hW h₀
  exact block_diameter hC₁ hm h

/-- For local dimension one there is only one state, and Corollary 1 is trivial. -/
theorem blockDiameter_one (r₀ e : ℕ) : BlockDiameterTheorem 1 r₀ e := by
  refine ⟨1, one_pos, fun L _ J β ε H _ hε _ => ?_⟩
  have h : H.gibbs β = wordState 0 := by
    have h1 := (gibbs_density H β).2
    rw [trace, Fintype.sum_subsingleton _ (0 : Word (Site L) 1), diag_apply] at h1
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h1, wordState, Matrix.single_apply_same]
  refine ⟨1, fun _ => 1, fun _ => 1, fun _ => zero_le_one, by simp, fun _ =>
    ⟨1, 1, 1, IsBlockLayer.one _, IsBlockLayer.one _, IsBlockLayer.one _, by simp⟩, ?_⟩
  rw [h]
  simp only [univ_unique, sum_const, card_singleton, Complex.ofReal_one, one_smul, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, dtr, sub_self, (CkgGap.trNorm_eq_zero_iff _).mpr rfl, zero_div]
  exact hε.le

/-- **Corollary 1 for every local dimension.** The two hypotheses are only needed for `q ≥ 2`. -/
theorem blockDiameter_of_steps_all {q r₀ e : ℕ} [NeZero q]
    (hW : 2 ≤ q → ∀ C c : ℝ, 1 ≤ C → 0 < c → WeakFormChange q C c)
    (h₀ : 2 ≤ q → InitialEnsemble q r₀ e) : BlockDiameterTheorem q r₀ e := by
  rcases Nat.lt_or_ge q 2 with hq | hq
  · obtain rfl : q = 1 := by have := NeZero.ne q; omega
    exact blockDiameter_one r₀ e
  · exact blockDiameter_of_steps hq (hW hq) (h₀ hq)

end GibbsDepth
