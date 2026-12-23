import GibbsDepth.SlowBlocks
import GibbsDepth.WeightConcentration
import GibbsDepth.MeshTheorem

/-!
# Circuits of polylogarithmic depth for the Gibbs state

`PolylogDepthTheorem q r₀ e` is the bound `exp (exp (C (1 + β J)^e)) + C E^k` for the minimum depth, for all
budgets `E = log (2 L / ε)` up to a power `L ^ c₀` of the side. This file proves it from two inputs.
* `InitialEnsemble q r₀ e`, Theorem 2 with the exponent `e`. For `e = 4` this is `initialEnsemble_four`.
* `ThermalStepBlocks q r₀ M`: the steps of the thermal list have blocks with polynomial cost. It is a hypothesis
  in this file, and it is proved in `ThermalBlocks.lean`, see `thermalStepBlocks` in `PolylogTheorem.lean`.

**Results.**
* `polylogEnsemble_of_steps`: exact ensembles as in Eq. (23), for every exponent `e`.
* `polylogDepth_of_steps`: the bound for the minimum depth, for every exponent `e`.
* `polylogDepth_four`: the exponent `4`, with `ThermalStepBlocks` as the only hypothesis.

**The proof.** Let `m` be the mesh spacing of Theorem 2.
1. The base length is `ℓ = m ^ p₀ + ℓ₀`. It does not depend on the budget. All lengths are at most
   `X = ℓ + ⌈A E⌉`, and all errors are `e^{-6 X}`, see `PolylogDepth.error_bound`. The inputs are used with
   the error `e^{-A₂ X²}`, since the errors of the blocks grow by the factor `e^{O((1 + β J) X)}`.
2. The local updates of `exists_gibbs_circuit` need circuits for phases and work space. The circuits come from
   `SlowBlocks.lean`, and the work space comes from Lemma 46. Everything fits into squares whose side is a
   polynomial `Q X`. The depth is a polynomial in `X` times the depth `e^{O(ℓ²)}` of the exact synthesis at
   the base length (`PolylogDepth.exists_updates`).
3. If `L < Q X` and `E ≤ L ^ c₀`, then `L` is below a power of `ℓ`. Exact synthesis on the whole torus then
   has the depth `e^{O(L²)} ≤ exp (exp (C (1 + β J)^e))`.
4. The product of `e^{O(ℓ²)}` and a power of `E` is at most the sum of their squares.

**Why depth and work are separate.** The blocks of the gates of the base length have the depth `e^{O(ℓ²)}`. If
this number also bounds the work, step 2 needs `L ≥ e^{O(ℓ²)}`. For tori of side between a power of `ℓ` and
`e^{O(ℓ²)}`, and for budgets above a power of `ℓ`, neither step 2 nor step 3 would give the bound.

**The cell size.** The blocks need `log s ≥ C (1 + β J)` for the cell size `s` of the thermal list. This is
not a part of `AmplitudesAtLength`, so `PolylogDepth.exists_amplitudes` proves Proposition 1 with this
conclusion.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open LocalUpdates LocalProjection GateBlocks LengthSteps WordPhase Blocks

/-- **The steps of the thermal list have blocks of polynomial cost.** This is proved in `ThermalBlocks.lean`. There are
constants such that the following holds for all interactions of strength `b` and all scales `G` with the ratio `M` and with
`log s ≥ C₀ (1 + b)`. Let `r = G.len j` be the length of the stage `j`, let `0 < δ ≤ 1`, and let `T` be at
least `C (r + (1 + b) + log (1 / δ) + 1) ^ k`. Then, for every term `Z` that is restored after the stage `j`,
the steps at the levels `j` and `j + 1` and their inverses have blocks at the scale `e^{C₁ (1 + b)}`, and the
relative change has a block at the scale `e^{-c r log r}`, all with cost `T` and error `δ`. These are the
hypotheses of `exists_blockGate_lengthLayers`. -/
def ThermalStepBlocks (q r₀ M : ℕ) [NeZero q] : Prop :=
  ∃ (C₀ C₁ c : ℝ) (C k : ℕ), 0 ≤ C₁ ∧ 0 < c ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {j T : ℕ} {δ : ℝ}, j < G.p → 0 < δ → δ ≤ 1 →
      C * (G.len j + (1 + b) + Real.log (1 / δ) + 1) ^ k ≤ (T : ℝ) →
      ∀ Z ∈ G.late j, H.term Z ≠ 0 →
        StepBlocks G H j Z T δ (Real.exp (C₁ * (1 + b))) ∧
        StepBlocks G H (j + 1) Z T δ (Real.exp (C₁ * (1 + b))) ∧
        DiffBlocks G H j Z T δ (Real.exp (-(c * (G.len j * Real.log (G.len j)))))

namespace PolylogDepth

/-! ### The amplitudes with a lower bound for the cell size -/

/-- **Proposition 1 with the amplitudes and with large cells.** This is `amplitudesAtLength_of_steps` with one
more conclusion: the cell size `s` of the thermal list obeys `log s ≥ K₀ (1 + β J)` and `s ≤ x`. The constants of
the resolution do not depend on `K₀`. Only the mesh spacing `m` and the power `p₀` depend on it. -/
theorem exists_amplitudes {q r₀ e : ℕ} [NeZero q]
    (hW : ∀ C c : ℝ, 1 ≤ C → 0 < c → WeakFormChange q C c) (h₀ : InitialEnsemble q r₀ e) :
    ∃ (k C C₁ : ℕ) (c c₁ : ℝ), 0 < c ∧ 0 < c₁ ∧ 1 ≤ C ∧ 1 ≤ C₁ ∧ ∀ K₀ : ℝ, ∃ (m : ℝ → ℕ) (C₂ : ℝ) (p₀ : ℕ),
      0 ≤ C₂ ∧ (∀ y, 1 ≤ y → 1 ≤ m y ∧ (m y : ℝ) ≤ Real.exp (C₂ * y ^ e)) ∧
      ∀ (L : ℕ) [NeZero L] (J β : ℝ) (H : Interaction L q r₀ J) (x : ℕ) (hβ : 0 ≤ β),
        m (1 + β * J) ^ p₀ ≤ x → C * x ≤ L →
        ∃ G : Scales L r₀, G.M = 10000 ∧ K₀ * (1 + β * J) ≤ Real.log G.s ∧ G.s ≤ x ∧ 1 ≤ x ∧
          1 + β * J ≤ x ∧ Facts C₁ c₁ G (scaled H hβ) ∧
          ∀ y : ℕ, x ≤ y → 8 * ((C₁ : ℝ) + 1) * Real.exp (-(c₁ / 2) * (y * Real.log y)) ≤ 1 ∧
            (C * y ≤ L → BranchSum k (C * y) (Real.exp (-c * (y * Real.log y)))
              (ampProd G (scaled H hβ) (cut G y) * (ampProd G (scaled H hβ) (cut G y))ᴴ)) := by
  -- the constants, in the order of Section 17.2
  obtain ⟨Kf, C₁, c₁, hKf, hC₁, hc₁, hfacts⟩ := exists_facts r₀ 10000
  obtain ⟨k₀, e₁, h₀⟩ := h₀
  obtain ⟨Ks, C', c', p₁, Y₀, hKs, hC', hc', hp₁, hstep⟩ := exists_step (r₀ := r₀) hW k₀ hC₁ hc₁
  refine ⟨103, C', C₁, c', c₁, hc', hc₁, hC', hC₁, fun K₀ => ?_⟩
  set E := (e₁ + 1) * p₁ ^ 2 with hE
  set a : ℕ := Y₀ + 2 + 110 * E + ⌈110 * (E : ℝ) / c₁⌉₊ + ⌈220 * (p₁ : ℝ) / c'⌉₊ +
    ⌈220 * (p₁ : ℝ) / c₁⌉₊ + ⌈220 / c₁⌉₊ + 8 * (C₁ + 1) with ha
  obtain ⟨c₃, C₂, m, s, hms, hinit⟩ := h₀ a (Kf + Ks + |K₀| + 1000 * (r₀ + 1))
  refine ⟨m, max C₂ 0, c₃ + (e₁ + 1) * p₁ + 1, le_max_right _ _, fun y hy => ⟨?_, ?_⟩, ?_⟩
  · exact le_trans (by omega) (hms y hy).2.2.1
  · refine (hms y hy).2.2.2.1.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  intro L _ J β H x hβ hNx hxL
  have hJ := H.strength_nonneg
  set b := β * J with hb
  have hb0 : 0 ≤ b := mul_nonneg hβ hJ
  obtain ⟨hs1, hs2, hs3, -, hs4⟩ := hms (1 + b) (by linarith)
  set S := s (1 + b) with hS
  set N := m (1 + b) with hN
  -- the target length is a power of the mesh spacing
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNx1 : N ≤ x := le_trans (Nat.le_self_pow (by omega) N) hNx
  have hxCx : x ≤ C' * x := Nat.le_mul_of_pos_left x hC'
  have hxL1 : x ≤ L := hxCx.trans hxL
  have hr₀ : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hK₀ := abs_nonneg K₀
  have hlogS : ∀ K : ℝ, K ≤ Kf + Ks + |K₀| + 1000 * (r₀ + 1) → K * (1 + b) ≤ Real.log S := fun K hK =>
    (mul_le_mul_of_nonneg_right hK (by linarith)).trans hs1
  have hS0 : 1000 * (r₀ + 1) ≤ S := Restoration.le_of_log (by linarith) hb0 (hlogS _ le_rfl)
  have hS1 : 1 ≤ S := le_trans (by omega) hS0
  -- the lengths of the corrections for the interaction `β H` without scalar term
  set H' := scaled H hβ with hH'
  let G : Scales L r₀ := Scales.ofSize le_rfl hS0 (hs2.trans (hNx1.trans hxL1))
  have hGM : G.M = 10000 := rfl
  have hGs : G.s = S := rfl
  have hF : Facts C₁ c₁ G H' := hfacts H' G hGM (scaled_term_empty H hβ)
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
        (ampProd G H' (cut G x) * (ampProd G H' (cut G x))ᴴ) := by
    refine lengths_induction (p₁ := p₁) (by omega) hp₁ (fun x hx1 hx2 hxL => ?_)
      fun y x hy hyx hxy ih hxL => ?_
    · -- the first step
      have hyx : y₀ ≤ x := (Nat.le_self_pow (by omega) y₀).trans hx1
      have hx2' : x ≤ N ^ E := by rw [hE, pow_mul]; exact hx2
      refine hstep hGM hF hKsG (y := y₀) (X := x) (s := S) (n := 0) (n' := cut G x)
        (by omega) hx1 hxL hSy₀ (hbS.trans (by exact_mod_cast hSy₀)) (Nat.zero_le _)
        (cut_le G x) (fun j hj => absurd hj (Nat.not_lt_zero j))
        (len_le_of_lt_cut G) hS1 (hSy₀.trans hyx) (fun _ => G.len_zero.symm)
        (exp_slogs_le hc₁ hN1 (by omega) hx2' (hceil (by omega)) hs4)
        (inv_pow_le hN1 (by omega) hx2' (by omega))
        (hinit'.mono (le_max_left _ _) ?_ le_rfl)
      calc N ^ e₁ ≤ N ^ (e₁ + 1) := Nat.pow_le_pow_right hN1 (Nat.le_succ e₁)
        _ ≤ C' * y₀ := Nat.le_mul_of_pos_left _ hC'
    · -- the later steps
      have hy₀y : y₀ ≤ y := (Nat.le_self_pow (by omega) y₀).trans hy
      have hyx' : y ≤ x := (Nat.le_self_pow (by omega) y).trans hyx
      have hy1 : 1 ≤ y := by omega
      have hgap : ∀ {κ : ℝ}, 0 < κ → ⌈220 * (p₁ : ℝ) / κ⌉₊ ≤ y →
          Real.exp (-κ * (y * Real.log y)) ≤ (x : ℝ) ^ (-110 : ℝ) := fun {κ} hκ h => by
        refine exp_rlogr_le hy1 (hy1.trans hyx') hxy ?_
        have h1 := hceil h
        rw [div_le_iff₀ hκ] at h1
        push_cast
        linarith
      have hsy : y ≤ if cut G y < cut G x then G.len (cut G y) else y := by
        split_ifs with h
        · exact (lt_len_cut G (h.trans_le (cut_le G x))).le
        · exact le_rfl
      refine hstep hGM hF hKsG (y := y) (X := x)
        (s := if cut G y < cut G x then G.len (cut G y) else y)
        (n := cut G y) (n' := cut G x) (by omega) hyx hxL (hSy₀.trans hy₀y)
        (hbS.trans (by exact_mod_cast hSy₀.trans hy₀y)) (cut_mono G hyx')
        (cut_le G x) (len_le_of_lt_cut G) (len_le_of_lt_cut G)
        (hy1.trans hsy) ?_ (fun h => if_pos h)
        ((exp_rlogr_anti hc₁.le hy1 hsy).trans (hgap hc₁ (by omega)))
        (hgap hc' (by omega))
        ((ih ((Nat.mul_le_mul_left C' hyx').trans hxL)).mono (le_max_right _ _) le_rfl le_rfl)
      split_ifs with h
      · exact len_le_of_lt_cut G _ h
      · exact hyx'
  -- all lengths from `x` on
  have hy₀x : y₀ ^ p₁ ≤ x := by
    rw [hy₀, ← pow_mul]
    exact (Nat.pow_le_pow_right hN1 (by omega)).trans hNx
  have hx1 : 1 ≤ x := hN1.trans hNx1
  have hax : a ≤ x := hs3.trans hNx1
  refine ⟨G, hGM, ?_, hs2.trans hNx1, hx1, hbS.trans (by exact_mod_cast hs2.trans hNx1), hF,
    fun y hxy => ⟨?_, fun hyL => hP y (hy₀x.trans hxy) hyL⟩⟩
  · rw [hGs]
    exact (mul_le_mul_of_nonneg_right (le_abs_self K₀) (by linarith)).trans (hlogS _ (by linarith))
  have hy1 : 1 ≤ y := hx1.trans hxy
  have hy1' : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have h1 : Real.exp (-(c₁ / 2) * (y * Real.log y)) ≤ (y : ℝ) ^ (-110 : ℝ) := by
    refine exp_rlogr_le hy1 hy1 (pow_one y).ge ?_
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

/-! ### Work space -/

/-- **Work space for the local updates**, the second hypothesis of `exists_gibbs_circuit`, from Lemma 46
without the frame. In squares of side `N ≥ D X₀` beside the data any number `T ≤ κ N²` of blank sites can be
produced at depth `C' N`, with the error `e^{-a' X₀}`. -/
theorem exists_workSpace : ∃ κ : ℝ, 0 < κ ∧ ∀ (K M : ℕ) {c : ℝ}, 0 < c → ∃ ℓ₀ : ℕ, 3 ≤ ℓ₀ ∧
    ∀ a' : ℝ, ∃ D : ℕ, 1 ≤ D ∧ ∀ (q : ℕ) [NeZero q], ∃ C' : ℕ,
      ∀ (L : ℕ) [NeZero L] (w : Word (Site L) q) {ℓ X₀ Xd Xw N T : ℕ}
        {Ls : List (ℕ × List (Gate (Site L) q))}, ℓ₀ ≤ ℓ →
        PreparationList Site.dist K M ℓ c Ls → (∀ p ∈ Ls, p.1 ≤ X₀) → D * X₀ ≤ N →
        N + 2 * Xd + 1 ≤ L → Xd + 2 * N ≤ Xw → (T : ℝ) ≤ κ * (N : ℝ) ^ 2 → T ≤ N ^ 2 →
        ∀ l : List (Gate (Site L) q), l.Sublist (framedGates ℓ Ls) →
          WorkSpace w Xd Xw T (C' * N) (Real.exp (-(a' * X₀))) l := by
  obtain ⟨κ, hκ, h⟩ := exists_blank_circuit_rate
  refine ⟨κ, hκ, fun K M c hc => ?_⟩
  obtain ⟨ℓ₀, h1, h2⟩ := h K M hc
  refine ⟨ℓ₀, h1, fun a' => ?_⟩
  obtain ⟨D, hD, h3⟩ := h2 a'
  refine ⟨D, hD, fun q _ => ?_⟩
  obtain ⟨C', h4⟩ := h3 q
  refine ⟨C', fun L _ w {ℓ X₀ Xd Xw N T Ls} hℓ hLs hX hN hL hXw hT hTN l hl => ?_⟩
  refine workSpace_of_blank_circuits hL hXw hT hTN fun a b A hA hAc => ?_
  obtain ⟨U, hU, hU'⟩ := h4 L a b N (by omega) A hA hAc w
  exact ⟨U, hU, hU' hℓ hLs hX hN hl (vnorm_gateVec w l) (exists_gateVec_eq_smul w l)⟩

/-! ### Exact ensembles on small tori -/

section Whole
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- **Exact synthesis on the whole torus.** The eigenvectors of a density matrix are prepared exactly by
circuits of depth `(144 q²) ^ (L²)`. -/
theorem exactEnsemble_whole {ρ : Op (Site L) q} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ExactEnsemble ((144 * q ^ 2) ^ (L * L)) δ ρ := by
  classical
  set W : Op (Site L) q := (hρ.1.eigenvectorUnitary : Op (Site L) q) with hW
  have hWu : W ∈ unitary (Op (Site L) q) := hρ.1.eigenvectorUnitary.2
  have hspec : ρ = W * diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * Wᴴ := hρ.1.spectral_theorem
  choose X hX hXv using BlockEnsemble.exists_word_rotation (L := L) (q := q)
  have hU : ∀ v, W * X v ∈ unitary (Op (Site L) q) := fun v => mul_mem hWu (hX v).unitary
  have h0 : vnorm (Pi.single (0 : Word (Site L) q) (1 : ℂ)) = 1 := by simp [vnorm]
  have hterm : ∀ v, ket ((W * X v) *ᵥ Pi.single 0 1) = W * wordState v * Wᴴ := by
    intro v
    rw [← mulVec_mulVec, hXv, ← mul_ket_mul, ← wordState_eq_ket]
  have hdiag : diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) =
      ∑ v, (hρ.1.eigenvalues v : ℂ) • wordState v := by
    ext i j
    rw [Matrix.sum_apply, diagonal_apply]
    simp only [Matrix.smul_apply, wordState, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, sum_eq_zero]
      intro v _
      refine if_neg fun h' => h (h'.1.symm.trans h'.2)
  let ι := Fintype.equivFin (Word (Site L) q)
  refine ⟨_, fun i => hρ.1.eigenvalues (ι.symm i), fun i => (W * X (ι.symm i)) *ᵥ Pi.single 0 1,
    fun i => W * X (ι.symm i), fun i => hρ.eigenvalues_nonneg _, ?_, fun i => ?_, fun i => ?_, ?_,
    fun i => ?_⟩
  · rw [ι.symm.sum_comp hρ.1.eigenvalues]
    have h1 := hρ.1.trace_eq_sum_eigenvalues
    rw [htr] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.one_re, Complex.re_sum] at h2
    exact h2.symm
  · refine depthOn_univ.mp ?_
    have h1 := depthOn_of_supportedOn_box (a := (0 : ZMod L)) (b := 0) le_rfl le_rfl (NeZero.pos L)
      (NeZero.pos L) (hU (ι.symm i)) (by rw [box_eq_univ]; exact SupportedOn.univ _)
    rwa [box_eq_univ] at h1
  · rw [vnorm_unitary_mulVec (hU _), h0]
  · rw [ι.symm.sum_comp fun v => (hρ.1.eigenvalues v : ℂ) • ket ((W * X v) *ᵥ Pi.single 0 1)]
    refine hspec.trans ?_
    rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [hterm, Matrix.mul_smul, Matrix.smul_mul]
  · exact ⟨1, norm_one, by rw [one_smul, sub_self, vnorm_zero]; exact hδ⟩

end Whole

/-- For local dimension one there is only one state. -/
theorem exactEnsemble_one {L r₀ : ℕ} [NeZero L] {J : ℝ} (H : Interaction L 1 r₀ J) (β : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) : ExactEnsemble 0 δ (H.gibbs β) := by
  have h : H.gibbs β = wordState 0 := by
    have h1 := (gibbs_density H β).2
    rw [trace, Fintype.sum_subsingleton _ (0 : Word (Site L) 1), diag_apply] at h1
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h1, wordState, Matrix.single_apply_same]
  refine ⟨1, fun _ => 1, fun _ => Pi.single 0 1, fun _ => 1, fun _ => zero_le_one, by simp, fun _ =>
    (DepthOn.one univ 0).hasDepth, fun _ => by simp [vnorm], ?_, fun _ => ⟨1, norm_one, ?_⟩⟩
  · rw [h, wordState_eq_ket]; simp
  · rw [Matrix.one_mulVec, one_smul, sub_self, vnorm_zero]; exact hδ

/-! ### Numbers -/

/-- Bounds of the form `2 ^ poly (x)`. -/
def ExpBound (f : ℕ → ℕ) : Prop := ∃ C n : ℕ, ∀ x, f x ≤ 2 ^ (C * (x + 1) ^ n)

namespace ExpBound
variable {f g : ℕ → ℕ}

theorem mono (h : ExpBound g) (hf : ∀ x, f x ≤ g x) : ExpBound f := by
  obtain ⟨C, n, h⟩ := h
  exact ⟨C, n, fun x => (hf x).trans (h x)⟩

theorem of_poly (h : PolyBound id f) : ExpBound f := by
  obtain ⟨C, n, h⟩ := h
  exact ⟨C, n, fun x => (h x).trans Nat.lt_two_pow_self.le⟩

theorem mul (hf : ExpBound f) (hg : ExpBound g) : ExpBound fun x => f x * g x := by
  obtain ⟨C, n, hf⟩ := hf
  obtain ⟨C', n', hg⟩ := hg
  refine ⟨C + C', n + n', fun x => (Nat.mul_le_mul (hf x) (hg x)).trans ?_⟩
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h1 : (x + 1) ^ n ≤ (x + 1) ^ (n + n') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (x + 1) ^ n' ≤ (x + 1) ^ (n + n') := Nat.pow_le_pow_right (by omega) (by omega)
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left C h1) (Nat.mul_le_mul_left C' h2)

theorem add_one (hf : ExpBound f) : ExpBound fun x => f x + 1 := by
  obtain ⟨C, n, hf⟩ := hf
  refine ⟨C + 1, n, fun x => ?_⟩
  have h1 : 1 ≤ (x + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos x)
  have h2 : 1 ≤ 2 ^ (C * (x + 1) ^ n) := Nat.one_le_two_pow
  calc f x + 1 ≤ 2 ^ (C * (x + 1) ^ n) + 2 ^ (C * (x + 1) ^ n) := Nat.add_le_add (hf x) h2
    _ = 2 ^ (C * (x + 1) ^ n + 1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by rw [add_mul, one_mul]; omega)

theorem add (hf : ExpBound f) (hg : ExpBound g) : ExpBound fun x => f x + g x := by
  refine (hf.add_one.mul hg.add_one).mono fun x => ?_
  dsimp only
  nlinarith [Nat.zero_le (f x * g x)]

theorem const_pow (b : ℕ) (h : PolyBound id f) : ExpBound fun x => b ^ f x := by
  obtain ⟨C, n, h⟩ := h
  refine ⟨b * C, n, fun x => ?_⟩
  calc b ^ f x ≤ (2 ^ b) ^ f x := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (b * f x) := (pow_mul 2 b (f x)).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by rw [mul_assoc]; exact Nat.mul_le_mul_left b (h x))

/-- **Two exponentials.** If `x + 1 ≤ C e^{C' y ^ e}` with `y ≥ 1`, then `f x ≤ exp (exp (C'' y ^ e))`. -/
theorem le_exp_exp (h : ExpBound f) {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') : ∃ C'' : ℝ, 0 < C'' ∧
    ∀ {x e : ℕ} {y : ℝ}, 1 ≤ y → (x : ℝ) + 1 ≤ C * Real.exp (C' * y ^ e) →
      ∀ {A : ℝ}, C'' ≤ A → (f x : ℝ) ≤ Real.exp (Real.exp (A * y ^ e)) := by
  obtain ⟨C₁, n, h⟩ := h
  refine ⟨C₁ * C ^ n + n * C' + 1, by positivity, fun {x e y} hy hx {A} hA => ?_⟩
  have hy1 : 1 ≤ y ^ e := one_le_pow₀ hy
  have h1 : (f x : ℝ) ≤ Real.exp (C₁ * (x + 1) ^ n) := by
    calc (f x : ℝ) ≤ ((2 ^ (C₁ * (x + 1) ^ n) : ℕ) : ℝ) := by exact_mod_cast h x
      _ = 2 ^ (C₁ * (x + 1) ^ n) := by push_cast; ring
      _ ≤ Real.exp 1 ^ (C₁ * (x + 1) ^ n) :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  calc (C₁ : ℝ) * (x + 1) ^ n ≤ C₁ * (C * Real.exp (C' * y ^ e)) ^ n := by gcongr
    _ = C₁ * C ^ n * Real.exp (n * C' * y ^ e) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (C₁ * C ^ n) * Real.exp (n * C' * y ^ e) := by
        gcongr
        linarith [Real.add_one_le_exp ((C₁ : ℝ) * C ^ n)]
    _ = Real.exp (C₁ * C ^ n + n * C' * y ^ e) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (A * y ^ e) := by
        refine Real.exp_le_exp.mpr (le_trans ?_ (mul_le_mul_of_nonneg_right hA (by positivity)))
        have h2 : (C₁ : ℝ) * C ^ n * 1 ≤ C₁ * C ^ n * y ^ e := mul_le_mul_of_nonneg_left hy1 (by positivity)
        nlinarith

end ExpBound

/-- Polynomials are below the exponential function. -/
theorem exists_le_exp {f : ℕ → ℕ} (h : PolyBound id f) : ∃ X₀ : ℕ, ∀ X, X₀ ≤ X → (f X : ℝ) ≤ Real.exp X := by
  obtain ⟨C, n, h⟩ := h
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (C * Real.exp 1)).comp
    (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  rw [mul_zero] at h1
  obtain ⟨X₀, h2⟩ := Filter.eventually_atTop.mp (h1.eventually_le_const (show (0 : ℝ) < 1 by norm_num))
  refine ⟨X₀, fun X hX => ?_⟩
  have h3 := h2 X hX
  simp only [Function.comp_apply] at h3
  have h4 : (f X : ℝ) ≤ C * ((X + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast h X
  refine h4.trans ?_
  have e1 : Real.exp (-((X + 1 : ℕ) : ℝ)) * Real.exp 1 * Real.exp X = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; push_cast; simp
  calc (C : ℝ) * ((X + 1 : ℕ) : ℝ) ^ n
      = C * ((X + 1 : ℕ) : ℝ) ^ n * (Real.exp (-((X + 1 : ℕ) : ℝ)) * Real.exp 1 * Real.exp X) := by
        rw [e1, mul_one]
    _ = C * Real.exp 1 * (((X + 1 : ℕ) : ℝ) ^ n * Real.exp (-((X + 1 : ℕ) : ℝ))) * Real.exp X := by ring
    _ ≤ 1 * Real.exp X := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = _ := one_mul _

/-- **The total error of the local updates.** All errors of one update are `e^{-6 X}`, where `X` is the
largest length, and `X` is at least a multiple of the budget `E`. The torus has side at most `e^E`. -/
theorem error_bound (k B : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : ∃ X₀ : ℕ, ∀ {X n ρ r ℓ : ℕ}
    {L E : ℝ}, X₀ ≤ X → 1 ≤ E → (14 / c₁ + 1) * E ≤ X → 0 ≤ L → L ≤ Real.exp E → n ≤ 256 * X + k →
      ρ ≤ B * X → 3 ≤ ℓ → ℓ ≤ X → 6 * (X : ℝ) ≤ c₂ * r →
      (n : ℝ) * (L ^ 2 * (4 * Real.exp (-(6 * X)) + 4 * Real.exp (-(6 * X)) + 10 * lineError c₂ ρ r ℓ)) +
        2 * (Real.exp (L ^ 2 * Real.exp (-(c₁ / 2) * (X * Real.log X))) - 1) ≤ Real.exp (-2 * E) := by
  have hpoly : PolyBound id fun X => (256 * X + k) * (8 + 10 * (2 + 64 * (2 * (B * X) + 1) ^ 2)) := by
    have h1 : PolyBound id fun X : ℕ => X := .of_le fun X => le_rfl
    exact (((PolyBound.const 256).mul h1).add (.const k)).mul ((PolyBound.const 8).add
      ((PolyBound.const 10).mul ((PolyBound.const 2).add ((PolyBound.const 64).mul
        ((((PolyBound.const 2).mul ((PolyBound.const B).mul h1)).add (.const 1)).pow 2)))))
  obtain ⟨X₀, hX₀⟩ := exists_le_exp hpoly
  refine ⟨X₀, fun {X n ρ r ℓ L E} hX hE hEX hL hLE hn hρ hℓ hℓX hr => ?_⟩
  have h14 : 0 < 14 / c₁ := by positivity
  have hEX' : E ≤ X := by nlinarith
  have hlog : ∀ {y : ℕ}, 3 ≤ y → 1 ≤ Real.log y := fun {y} hy => by
    have h1 : (3 : ℝ) ≤ y := by exact_mod_cast hy
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hL2 : L ^ 2 ≤ Real.exp (2 * E) := by
    calc L ^ 2 ≤ Real.exp E ^ 2 := pow_le_pow_left₀ hL hLE 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  -- the updates
  have h1 : lineError c₂ ρ r ℓ ≤ (2 + 64 * (2 * (B * X) + 1) ^ 2) * Real.exp (-(6 * X)) := by
    unfold lineError
    have h2 : (ρ : ℝ) ≤ B * X := by exact_mod_cast hρ
    have h3 : 6 * (X : ℝ) ≤ c₂ * (r * Real.log ℓ) := by
      calc 6 * (X : ℝ) ≤ c₂ * r * 1 := by linarith
        _ ≤ c₂ * r * Real.log ℓ := mul_le_mul_of_nonneg_left (hlog hℓ) (by positivity)
        _ = _ := by ring
    have h4 := Real.exp_le_exp.mpr (neg_le_neg h3)
    gcongr
  have h2 : (n : ℝ) * (L ^ 2 * (4 * Real.exp (-(6 * X)) + 4 * Real.exp (-(6 * X)) +
      10 * lineError c₂ ρ r ℓ)) ≤ Real.exp (-2 * E) * (1 / 2) := by
    have h3 : (n : ℝ) ≤ 256 * X + k := by exact_mod_cast hn
    have h4 : 0 ≤ lineError c₂ ρ r ℓ := by unfold lineError; positivity
    have h5 := hX₀ X hX
    push_cast at h5
    calc _ ≤ (256 * X + k : ℝ) * (Real.exp (2 * E) * (4 * Real.exp (-(6 * X)) + 4 * Real.exp (-(6 * X)) +
          10 * ((2 + 64 * (2 * (B * X) + 1) ^ 2) * Real.exp (-(6 * X))))) := by gcongr
      _ = (256 * X + k : ℝ) * (8 + 10 * (2 + 64 * (2 * (B * X) + 1) ^ 2)) *
          (Real.exp (2 * E) * Real.exp (-(6 * X))) := by ring
      _ ≤ Real.exp X * (Real.exp (2 * E) * Real.exp (-(6 * X))) := by gcongr
      _ = Real.exp (-2 * E) * Real.exp (4 * E - 5 * X) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-2 * E) * (1 / 2) := by
          gcongr
          have h6 : 4 * E - 5 * X ≤ -1 := by linarith
          refine (Real.exp_le_exp.mpr h6).trans ?_
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  -- the long corrections
  set u := L ^ 2 * Real.exp (-(c₁ / 2) * (X * Real.log X)) with hu
  have h3 : u ≤ Real.exp (-2 * E) * (1 / 8) := by
    have h4 : 7 * E ≤ c₁ / 2 * (X * Real.log X) := by
      have h5 : 14 / c₁ * E ≤ X := by linarith
      calc 7 * E = c₁ / 2 * (14 / c₁ * E) := by field_simp; ring
        _ ≤ c₁ / 2 * (X * 1) := by rw [mul_one]; gcongr
        _ ≤ _ := by gcongr; exact hlog (hℓ.trans hℓX)
    calc u ≤ Real.exp (2 * E) * Real.exp (-(7 * E)) := by
          rw [hu]
          gcongr
          linarith
      _ = Real.exp (-2 * E) * Real.exp (-(3 * E)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := by
          gcongr
          rw [Real.exp_neg, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h5 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h4 : Real.exp (-2 * E) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 := GateCalculus.exp_sub_one_le_two_mul (x := u) (by positivity) (by linarith)
  linarith

/-- Circuits may be deeper. -/
theorem ExactEnsemble.mono_depth {L q D D' : ℕ} [NeZero L] [NeZero q] {δ : ℝ} {ρ : Op (Site L) q}
    (h : ExactEnsemble D δ ρ) (hD : D ≤ D') : ExactEnsemble D' δ ρ := by
  obtain ⟨n, p, φ, U, h1, h2, h3, h4⟩ := h
  exact ⟨n, p, φ, U, h1, h2, fun z => ((depthOn_univ.mpr (h3 z)).mono_depth hD).hasDepth, h4⟩

/-! ### The choice of all lengths -/

theorem one_le_budget {L : ℕ} [NeZero L] {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) : 1 ≤ budget L ε := by
  have h := four_le_ratio (L := L) hε hε1
  rw [budget, Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem side_le_exp_budget {L : ℕ} [NeZero L] {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    (L : ℝ) ≤ Real.exp (budget L ε) := by
  have h := four_le_ratio (L := L) hε hε1
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [budget, Real.exp_log (by linarith), le_div_iff₀ hε]
  nlinarith

/-- The error `e^{-A X²}` of the blocks beats the growth `e^{C (1 + b) X}` and the number `N` of borrowed
sites. -/
theorem block_error_le {X N A : ℕ} {C b : ℝ} (hC : 0 ≤ C) (hA : C + 7 ≤ A) (hX : 1 ≤ X) (hb : 1 + b ≤ X)
    (hN : (N : ℝ) ≤ Real.exp X) :
    Real.exp (-((A : ℝ) * (X : ℝ) ^ 2)) * Real.exp (C * (1 + b) * X) * N ≤ Real.exp (-(6 * X)) := by
  have h1 : Real.exp (-((A : ℝ) * (X : ℝ) ^ 2)) * Real.exp (C * (1 + b) * X) ≤ Real.exp (-(7 * X)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 : C * (1 + b) * X ≤ C * X * X := by gcongr
    have h3 : C * X * X + 7 * (X : ℝ) ^ 2 ≤ A * (X : ℝ) ^ 2 :=
      (show _ = (C + 7) * (X : ℝ) ^ 2 by ring).trans_le (mul_le_mul_of_nonneg_right hA (by positivity))
    have h4 : (X : ℝ) ≤ (X : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hX) two_ne_zero
    linarith
  calc _ ≤ Real.exp (-(7 * X)) * Real.exp X := mul_le_mul h1 hN (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- A square of side `S ≥ N / κ` has room for `N` blank sites. -/
theorem le_square {N S V : ℕ} {κ : ℝ} (hκ : 0 < κ) (hV : 1 / κ ≤ V) (hS : V * N ≤ S) (hN : N ≤ S) :
    (N : ℝ) ≤ κ * (S : ℝ) ^ 2 := by
  have h1 : (V : ℝ) * N ≤ S := by exact_mod_cast hS
  have h2 : (N : ℝ) ≤ (N : ℝ) * S := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.cast_zero, zero_mul]
    · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast h.trans_le hN)
  have h3 : 1 ≤ κ * V := by
    rw [div_le_iff₀ hκ] at hV
    linarith
  calc (N : ℝ) ≤ 1 * ((N : ℝ) * S) := by rw [one_mul]; exact h2
    _ ≤ κ * V * ((N : ℝ) * S) := by gcongr
    _ = κ * (V * N * S) := by ring
    _ ≤ κ * (S * S) := by gcongr
    _ = _ := by ring

/-- **The Gibbs state by local updates, for all lengths at once.** The base length is `ℓ = m ^ p₀ + ℓ₀`, and
`X = ℓ + ⌈A E⌉` bounds all lengths, where `E` is the budget. If the side of the torus is at least the
polynomial `Q X`, then there is an exact ensemble with circuits of depth `U ℓ (P X + 1)`. Here `P` is a
polynomial, and `U ℓ = e^{poly (ℓ)}` is the depth of the exact synthesis at the base length. The number of
sites that are used does not contain `U ℓ`. -/
theorem exists_updates {q r₀ e : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hW : ∀ C c : ℝ, 1 ≤ C → 0 < c → WeakFormChange q C c) (h₀ : InitialEnsemble q r₀ e)
    (hT : ThermalStepBlocks q r₀ 10000) :
    ∃ (m : ℝ → ℕ) (Cm A : ℝ) (p₀ ℓ₀ : ℕ) (U P Q : ℕ → ℕ), 0 ≤ Cm ∧ 0 ≤ A ∧
      (∀ y, 1 ≤ y → 1 ≤ m y ∧ (m y : ℝ) ≤ Real.exp (Cm * y ^ e)) ∧
      ExpBound U ∧ PolyBound id P ∧ PolyBound id Q ∧
      ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J), 0 ≤ β → 0 < ε → ε < 1 / 2 →
        ∀ {ℓ X : ℕ}, ℓ = m (1 + β * J) ^ p₀ + ℓ₀ → X = ℓ + ⌈A * budget L ε⌉₊ → Q X ≤ L →
          ExactEnsemble (U ℓ * P X + U ℓ) (Real.exp (-2 * budget L ε)) (H.gibbs β) := by
  -- the constants
  obtain ⟨k, C, C₁, c, c₁, hc, hc₁, hC, hC₁, hamp⟩ := exists_amplitudes hW h₀
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = max C C₁ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = min c c₁ := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; exact lt_min hc hc₁
  have hCK : C ≤ K := hK ▸ le_max_left _ _
  have hC₁K : C₁ ≤ K := hK ▸ le_max_right _ _
  have hc₀c : c₀ ≤ c := hc₀ ▸ min_le_left _ _
  have hc₀c₁ : c₀ ≤ c₁ := hc₀ ▸ min_le_right _ _
  obtain ⟨ℓ₁, c₂, hℓ₁, hc₂, hgibbs⟩ := exists_gibbs_circuit K k hc₀0
  obtain ⟨Ca, Cb, c', Cs, ks, hCb, hc', hsteps⟩ := hT
  obtain ⟨Cc, Cd, Cg, Ng, hCc, hCd, hgates⟩ := exists_slowGate_branch q hq r₀ 10000 K k hCb hc'
  obtain ⟨m, Cm, p₀, hCm, hm, hamp⟩ := hamp (|Ca| + Cc)
  obtain ⟨Cp, np, hphase⟩ := SlowBlocks.exists_phaseCircuits_framed_slow q K (2 * 256 + k) hq
  obtain ⟨ℓ₂, hℓ₂, hphase⟩ := hphase hc₀0 (lt_min (half_pos hc') hc₀0)
  obtain ⟨κ, hκ, hwork⟩ := exists_workSpace
  obtain ⟨ℓ₃, hℓ₃, hwork⟩ := hwork K (2 * 256 + k) hc₀0
  obtain ⟨Dw, hDw, hwork⟩ := hwork 6
  obtain ⟨Cw, hwork⟩ := hwork q
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 6 / c₂ ≤ R := ⟨_, Nat.le_ceil _⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℕ, Cd + 7 ≤ A₂ := ⟨_, Nat.le_ceil _⟩
  obtain ⟨V, hV, hV1⟩ : ∃ V : ℕ, 1 / κ ≤ V ∧ 1 ≤ V :=
    ⟨⌈1 / κ⌉₊ + 1, (Nat.le_ceil _).trans (by push_cast; linarith), Nat.le_add_left _ _⟩
  -- the lengths and costs as functions of `X`
  obtain ⟨B₁, eB₁⟩ : ∃ B₁, B₁ = K + K * (2 * 256 + k) + R := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B, B = B₁ + coneConst K (2 * 256 + k) := ⟨_, rfl⟩
  obtain ⟨Ti, eTi⟩ : ∃ f : ℕ → ℕ, f = fun X => Cs * (X + X + A₂ * X ^ 2 + 1) ^ ks := ⟨_, rfl⟩
  obtain ⟨N, eN⟩ : ∃ f : ℕ → ℕ, f = fun X =>
    Cp * (B * X + Cg * (X + Ti X + 1) ^ Ng + 6 * X + 1) ^ np := ⟨_, rfl⟩
  obtain ⟨Sq, eSq⟩ : ∃ f : ℕ → ℕ, f = fun X => Dw * X + V * N X := ⟨_, rfl⟩
  obtain ⟨Xw, eXw⟩ : ∃ f : ℕ → ℕ, f = fun X => B * X + 2 * Sq X := ⟨_, rfl⟩
  obtain ⟨P, eP⟩ : ∃ f : ℕ → ℕ, f = fun X => (256 * X + k) * ((4 * (2 * Xw X) + 1) ^ 2 *
    (2 * (N X * (16 * Xw X + 10)) + 2 * (Cw * Sq X))) := ⟨_, rfl⟩
  obtain ⟨Q, eQ⟩ : ∃ f : ℕ → ℕ, f = fun X => Sq X + 2 * (B * X) + 1 := ⟨_, rfl⟩
  obtain ⟨U, eU⟩ : ∃ f : ℕ → ℕ, f = fun ℓ => synthDepth q ((2 * (K * ℓ) + 1) ^ 2 + 1) +
    (frameDepth q K (2 * 256 + k) ℓ + 1) := ⟨_, rfl⟩
  have pX : PolyBound id fun X : ℕ => X := .of_le fun X => le_rfl
  have pTi : PolyBound id Ti := eTi ▸ (PolyBound.const Cs).mul ((((pX.add pX).add
    ((PolyBound.const A₂).mul (pX.pow 2))).add (.const 1)).pow ks)
  have pN : PolyBound id N := eN ▸ (PolyBound.const Cp).mul (((((PolyBound.const B).mul pX).add
    ((PolyBound.const Cg).mul (((pX.add pTi).add (.const 1)).pow Ng))).add
      ((PolyBound.const 6).mul pX)).add (.const 1) |>.pow np)
  have pSq : PolyBound id Sq := eSq ▸ ((PolyBound.const Dw).mul pX).add ((PolyBound.const V).mul pN)
  have pXw : PolyBound id Xw := eXw ▸ ((PolyBound.const B).mul pX).add ((PolyBound.const 2).mul pSq)
  have pP : PolyBound id P := eP ▸ (((PolyBound.const 256).mul pX).add (.const k)).mul
    ((((PolyBound.const 4).mul ((PolyBound.const 2).mul pXw)).add (.const 1)).pow 2 |>.mul
      (((PolyBound.const 2).mul (pN.mul (((PolyBound.const 16).mul pXw).add (.const 10)))).add
        ((PolyBound.const 2).mul ((PolyBound.const Cw).mul pSq))))
  have pQ : PolyBound id Q :=
    eQ ▸ (pSq.add ((PolyBound.const 2).mul ((PolyBound.const B).mul pX))).add (.const 1)
  have pU : ExpBound U := by
    rw [eU]
    refine .add (.const_pow (144 * q ^ 2) ?_) (.add_one (.mul (.of_poly (.const 3))
      (.const_pow (144 * q ^ 2) ?_)))
    · exact ((((PolyBound.const 2).mul ((PolyBound.const K).mul pX)).add (.const 1)).pow 2).add (.const 1)
    · exact ((PolyBound.const 12).mul ((PolyBound.const 1).add
        ((PolyBound.const (K * (2 * 256 + k))).mul pX))).pow 2
  obtain ⟨X₁, herror⟩ := error_bound k B₁ hc₁ hc₂
  obtain ⟨X₂, hNexp⟩ := exists_le_exp pN
  refine ⟨m, Cm, 14 / c₁ + 1, p₀, ℓ₁ + ℓ₂ + ℓ₃ + X₁ + X₂, U, P, Q, hCm, by positivity, hm, pU, pP, pQ, ?_⟩
  intro L _ J β ε H hβ hε hε1 ℓ X hℓ hX hQL
  -- the lengths
  have hJ := H.strength_nonneg
  have hb0 : 0 ≤ β * J := mul_nonneg hβ hJ
  have hE1 := one_le_budget (L := L) hε hε1
  have hLE := side_le_exp_budget (L := L) hε hε1
  set E := budget L ε with hE
  have hℓX : ℓ ≤ X := by omega
  have hEX : (14 / c₁ + 1) * E ≤ X := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈(14 / c₁ + 1) * E⌉₊ ≤ X by omega)
  have hℓ3 : 3 ≤ ℓ := by omega
  have hX1 : 1 ≤ X := by omega
  replace eN := congrFun eN X
  replace eTi := congrFun eTi X
  replace eSq := congrFun eSq X
  replace eXw := congrFun eXw X
  replace eP := congrFun eP X
  replace eQ := congrFun eQ X
  replace eU := congrFun eU ℓ
  have hBX : B * X ≤ L := by omega
  have hKB : K ≤ B := by omega
  have hCL : ∀ {y : ℕ}, y ≤ X → C * y ≤ L := fun hy =>
    (Nat.mul_le_mul (hCK.trans hKB) hy).trans hBX
  set x := m (1 + β * J) ^ p₀ with hx
  have hxℓ : x ≤ ℓ := by omega
  obtain ⟨G, hGM, hGs, -, hx1, hbx, hF, hy⟩ := hamp L J β H x hβ le_rfl (hCL (hxℓ.trans hℓX))
  obtain ⟨hsmall, -⟩ := hy X (hxℓ.trans hℓX)
  have hlogℓ : 0 ≤ (ℓ : ℝ) * Real.log ℓ :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ ℓ by omega)))
  have hbranch := ((hy ℓ hxℓ).2 (hCL hℓX)).mono le_rfl (Nat.mul_le_mul_right ℓ hCK)
    (η' := Real.exp (-(c₀ * (ℓ * Real.log ℓ)))) (Real.exp_le_exp.mpr (by
      rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right hc₀c hlogℓ)))
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hbX : 1 + β * J ≤ X := hbx.trans (by exact_mod_cast hxℓ.trans hℓX)
  have hlogs : ∀ {u : ℝ}, u ≤ |Ca| + Cc → u * (1 + β * J) ≤ Real.log G.s := fun hu =>
    (mul_le_mul_of_nonneg_right hu (by linarith)).trans hGs
  have hCa := abs_nonneg Ca
  -- the inputs, with the error `δ = e^{-A₂ X²}`
  set δ := Real.exp (-((A₂ : ℝ) * (X : ℝ) ^ 2)) with hδ
  have hin : ∀ j < G.p, ℓ < G.len j → G.len j ≤ X → ∀ Z ∈ G.late j, (scaled H hβ).term Z ≠ 0 →
      StepBlocks G (scaled H hβ) j Z (Ti X) δ (Real.exp (Cb * (1 + β * J))) ∧
      StepBlocks G (scaled H hβ) (j + 1) Z (Ti X) δ (Real.exp (Cb * (1 + β * J))) ∧
      DiffBlocks G (scaled H hβ) j Z (Ti X) δ (Real.exp (-(c' * (G.len j * Real.log (G.len j))))) := by
    intro j hj _ hjX
    refine hsteps (scaled H hβ) G hGM (hlogs (by linarith [le_abs_self Ca])) hj (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) ?_
    have h1 : Real.log (1 / δ) = A₂ * (X : ℝ) ^ 2 := by
      rw [one_div, hδ, ← Real.exp_neg, Real.log_exp, neg_neg]
    have h2 : (G.len j : ℝ) ≤ X := by exact_mod_cast hjX
    rw [h1, eTi]
    push_cast
    gcongr
  -- the framed list
  have hprep : ∀ Gs : List (List (Gate (Site L) q)),
      IsBranch k (K * ℓ) (Real.exp (-(c₀ * (ℓ * Real.log ℓ)))) Gs →
        PreparationList Site.dist K (2 * 256 + k) ℓ c₀
          (correctionList G (scaled H hβ) ℓ X ++ Gs.map fun m => (ℓ, m)) := fun Gs hGs =>
    (hF.preparationList hC₁K hc₀c₁).append_branch hGs
  have hlen : ∀ Gs : List (List (Gate (Site L) q)),
      ∀ p ∈ correctionList G (scaled H hβ) ℓ X ++ Gs.map fun m => (ℓ, m), p.1 ≤ X := fun Gs p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact correctionList_len_le hp
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
      exact hℓX
  set F := synthDepth q ((2 * (K * ℓ) + 1) ^ 2 + 1) with hFdef
  have hgate := fun (Gs : List (List (Gate (Site L) q))) hGs =>
    hgates (scaled H hβ) G hGM (hlogs (by linarith)) hF hC₁K hc₀c₁ (T := Ti X) (Gs := Gs)
      (show 1 ≤ ℓ by omega) hℓX (Real.exp_pos _).le hGs hin
  -- the errors
  have hδN : δ * Real.exp (Cd * (1 + β * J) * X) * N X ≤ Real.exp (-(6 * X)) :=
    block_error_le hCd hA₂ hX1 hbX (hNexp X (by omega))
  have hNS : V * N X ≤ Sq X := by omega
  have hNS1 : N X ≤ Sq X := (Nat.le_mul_of_pos_left _ hV1).trans hNS
  have hNκ : (N X : ℝ) ≤ κ * (Sq X : ℝ) ^ 2 := le_square hκ hV hNS hNS1
  have hXd : B₁ * X + coneConst K (2 * 256 + k) * X ≤ B * X := by rw [eB, add_mul]
  have hcut : 256 * (cut G X - cut G ℓ) + k ≤ 256 * X + k := by
    have h1 := le_of_len_le G (len_le_of_lt_cut G (y := X))
    omega
  -- all hypotheses of the local updates
  refine ExactEnsemble.mono_depth (hgibbs (X₀ := X) (r := R * X) (X₁ := B₁ * X) (Xd := B * X) (Xw := Xw X)
    (X₂ := 2 * Xw X) (T := N X) (d₁ := F * N X * (16 * Xw X + 10)) (d₂ := Cw * Sq X) (ε := ε)
    (ε₁ := Real.exp (-(6 * X))) (ε₂ := Real.exp (-(6 * X))) H hβ hF hC₁K hc₀c₁ (by omega) hℓX hsmall hbranch
    ?_ hXd (by omega) (Real.exp_pos _).le (fun Gs hGs w l hl => ?_) (fun Gs hGs w l hl => ?_) ?_) ?_
  · -- the radius of the rows that are kept
    have h1 : B₁ * X = K * X + K * (2 * 256 + k) * X + R * X := by rw [eB₁]; ring
    rw [h1]
    gcongr
  · -- the phases
    refine hphase (one_le_synthDepth q _) (by omega) hℓX (hprep Gs hGs) (hlen Gs) (hgate Gs hGs) hXd
      (by omega) le_rfl (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) ?_ hδN le_rfl le_rfl w l hl
    have h1 : Real.log (1 / Real.exp (-(6 * (X : ℝ)))) = 6 * X := by
      rw [one_div, ← Real.exp_neg, Real.log_exp, neg_neg]
    rw [h1, eN]
    push_cast
    exact le_rfl
  · -- the work space
    exact hwork L w (by omega) (hprep Gs hGs) (hlen Gs) (by omega) (by omega) (by omega) hNκ
      (hNS1.trans (Nat.le_self_pow two_ne_zero _)) l hl
  · -- the error
    refine herror (by omega) hE1 hEX (Nat.cast_nonneg L) hLE hcut ?_ hℓ3 hℓX ?_
    · have h1 : B₁ * X = K * X + K * (2 * 256 + k) * X + R * X := by rw [eB₁]; ring
      have h2 : K * (2 * 256 + k) * ℓ ≤ K * (2 * 256 + k) * X := Nat.mul_le_mul_left _ hℓX
      omega
    · rw [div_le_iff₀ hc₂] at hR
      push_cast
      calc 6 * (X : ℝ) ≤ R * c₂ * X := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg X)
        _ = _ := by ring
  · -- the depth
    have h2 : 2 * (F * N X * (16 * Xw X + 10)) + 2 * (Cw * Sq X) ≤
        F * (2 * (N X * (16 * Xw X + 10)) + 2 * (Cw * Sq X)) :=
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (one_le_synthDepth q _)) _).trans_eq (by ring)
    have h1 : (256 * (cut G X - cut G ℓ) + k) * ((4 * (2 * Xw X) + 1) ^ 2 *
        (2 * (F * N X * (16 * Xw X + 10)) + 2 * (Cw * Sq X))) ≤ F * P X :=
      (Nat.mul_le_mul hcut (Nat.mul_le_mul_left _ h2)).trans_eq (by rw [eP]; ring)
    have h4 : F * P X ≤ U ℓ * P X := Nat.mul_le_mul_right _ (by omega)
    omega

end PolylogDepth

/-! ### The theorem -/

/-- **Ensembles with polylogarithmic depth.** For fixed `q` and `r₀` there are constants `C, c₀ > 0` and `k`
such that for all `β ≥ 0` and `0 < ε < 1/2` with `E = log (2 L / ε) ≤ L ^ c₀` the Gibbs state has an exact
ensemble as in Eq. (23), with vector error `e^{-2 E}` and with circuits of depth at most
`exp (exp (C (1 + β J)^e)) + C E ^ k`. The condition on `E` replaces the precision condition (5). -/
def PolylogEnsembleTheorem (q r₀ e : ℕ) [NeZero q] : Prop :=
  ∃ (C c₀ : ℝ) (k : ℕ), 0 < C ∧ 0 < c₀ ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → budget L ε ≤ (L : ℝ) ^ c₀ →
      ∃ D : ℕ, (D : ℝ) ≤ Real.exp (Real.exp (C * (1 + β * J) ^ e)) + C * budget L ε ^ k ∧
        ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β)

/-- **Polylogarithmic depth of the Gibbs state.** For fixed `q` and `r₀` there are constants `C, c₀ > 0` and
`k` such that for all `β ≥ 0` and `0 < ε < 1/2` with `E = log (2 L / ε) ≤ L ^ c₀` the minimum depth is finite
and `D_ε(ρ_β) ≤ exp (exp (C (1 + β J)^e)) + C E ^ k`. Theorem 1 has the exponent `e = 3`, and
`E / log (2 + E)` in place of `E ^ k`. -/
def PolylogDepthTheorem (q r₀ e : ℕ) [NeZero q] : Prop :=
  ∃ (C c₀ : ℝ) (k : ℕ), 0 < C ∧ 0 < c₀ ∧
    ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
      0 ≤ β → 0 < ε → ε < 1 / 2 → budget L ε ≤ (L : ℝ) ^ c₀ →
      ∃ D : ℕ, minDepth ε (H.gibbs β) = D ∧
        (D : ℝ) ≤ Real.exp (Real.exp (C * (1 + β * J) ^ e)) + C * budget L ε ^ k

/-- An ensemble bounds the minimum depth. -/
theorem PolylogEnsembleTheorem.depth {q r₀ e : ℕ} [NeZero q] (h : PolylogEnsembleTheorem q r₀ e) :
    PolylogDepthTheorem q r₀ e := by
  obtain ⟨C, c₀, k, hC, hc₀, h⟩ := h
  refine ⟨C, c₀, k, hC, hc₀, fun L _ J β ε H hβ hε hε1 hE => ?_⟩
  obtain ⟨D, hD, hens⟩ := h L J β ε H hβ hε hε1 hE
  have hle : minDepth ε (H.gibbs β) ≤ (D : ℕ∞) := (hens.preparable (exp_budget_le hε hε1)).minDepth_le
  obtain ⟨D', hD'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.coe_ne_top D) hle)
  refine ⟨D', hD'.symm, le_trans ?_ hD⟩
  rw [← hD'] at hle
  exact_mod_cast hle

namespace PolylogDepth

/-- A torus whose side is below a polynomial in `ℓ` and `E` has a side below a polynomial in `ℓ`, if `E` is at
most a small power of the side. -/
theorem side_le {L C k B : ℕ} {E : ℝ} (hL : 1 ≤ L) (hE : 0 ≤ E)
    (hEL : E ≤ (L : ℝ) ^ (1 / (2 * ((k : ℝ) + 1)))) (h : (L : ℝ) ≤ C * (B * E) ^ k) :
    L ≤ (C * B ^ k) ^ 2 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : E ^ k ≤ √(L : ℝ) := by
    calc E ^ k ≤ ((L : ℝ) ^ (1 / (2 * ((k : ℝ) + 1)))) ^ k := pow_le_pow_left₀ hE hEL k
      _ = (L : ℝ) ^ (1 / (2 * ((k : ℝ) + 1)) * k) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ (L : ℝ) ^ (1 / 2 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hL' ?_
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ = √(L : ℝ) := (Real.sqrt_eq_rpow _).symm
  have h2 : 0 < √(L : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have h3 : √(L : ℝ) ≤ C * B ^ k := by
    refine le_of_mul_le_mul_right ?_ h2
    calc √(L : ℝ) * √(L : ℝ) = L := Real.mul_self_sqrt (by linarith)
      _ ≤ C * (B * E) ^ k := h
      _ = C * B ^ k * E ^ k := by rw [mul_pow]; ring
      _ ≤ C * B ^ k * √(L : ℝ) := by gcongr
  have h4 : (L : ℝ) ≤ (C * B ^ k) ^ 2 := by
    calc (L : ℝ) = √(L : ℝ) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ _ := pow_le_pow_left₀ h2.le h3 2
  exact_mod_cast h4

/-- The depth of the local updates is a number `U P + U`, where `P` is a polynomial in `Y E`. The part with
the budget `E` separates, since a product is at most the sum of the squares. -/
theorem depth_le {U P C Y k : ℕ} {x E : ℝ} (hx : 0 ≤ x) (hP : (P : ℝ) ≤ C * x ^ k) (hxE : x ≤ Y * E) :
    ((U * P + U : ℕ) : ℝ) ≤ (U * (C * Y ^ k) * (U * (C * Y ^ k)) + U : ℕ) + E ^ (2 * k) := by
  have h1 : (P : ℝ) ≤ C * Y ^ k * E ^ k := by
    calc (P : ℝ) ≤ C * (Y * E) ^ k := hP.trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  have h2 : (U : ℝ) * P ≤ U * (C * Y ^ k) * E ^ k := by
    calc (U : ℝ) * P ≤ U * (C * Y ^ k * E ^ k) := by gcongr
      _ = _ := by ring
  have h3 : E ^ (2 * k) = E ^ k * E ^ k := by rw [two_mul, pow_add]
  push_cast
  rw [h3]
  generalize (U : ℝ) * (C * Y ^ k) = a at *
  nlinarith [sq_nonneg (a - E ^ k), mul_self_nonneg a, mul_self_nonneg (E ^ k)]

/-- The ensembles for local dimension `q ≥ 2`. -/
theorem polylogEnsemble_of_two_le {q r₀ e : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hW : ∀ C c : ℝ, 1 ≤ C → 0 < c → WeakFormChange q C c) (h₀ : InitialEnsemble q r₀ e)
    (hT : ThermalStepBlocks q r₀ 10000) : PolylogEnsembleTheorem q r₀ e := by
  obtain ⟨m, Cm, A, p₀, ℓ₀, U, P, Q, hCm, hA, hm, hU, ⟨C₁, k₁, hP⟩, ⟨C₂, k₂, hQ⟩, h⟩ :=
    exists_updates hq hW h₀ hT
  obtain ⟨A', hA'⟩ : ∃ A' : ℕ, 1 + A ≤ A' := ⟨_, Nat.le_ceil _⟩
  -- the parts of the depth that do not depend on the budget
  obtain ⟨Y, eY⟩ : ∃ Y : ℕ → ℕ, Y = fun ℓ => (ℓ + 2) * A' := ⟨_, rfl⟩
  have pY : PolyBound id Y := eY ▸ ((PolyBound.of_le fun ℓ => le_rfl).add (.const 2)).mul (.const A')
  have hW₁ : ExpBound fun ℓ => U ℓ * (C₁ * Y ℓ ^ k₁) * (U ℓ * (C₁ * Y ℓ ^ k₁)) + U ℓ := by
    have h1 := hU.mul (.of_poly ((PolyBound.const C₁).mul (pY.pow k₁)))
    exact (h1.mul h1).add hU
  have hW₂ : ExpBound fun ℓ => (144 * q ^ 2) ^ ((C₂ * Y ℓ ^ k₂) ^ 2 * (C₂ * Y ℓ ^ k₂) ^ 2) := by
    have h1 := ((PolyBound.const C₂).mul (pY.pow k₂)).pow 2
    exact .const_pow _ (h1.mul h1)
  obtain ⟨C, hC, hbound⟩ := (hW₁.add hW₂).le_exp_exp (C := ℓ₀ + 2) (C' := p₀ * Cm) (by positivity)
    (by positivity)
  refine ⟨C + 1, 1 / (2 * ((k₂ : ℝ) + 1)), 2 * k₁, by linarith, by positivity, ?_⟩
  intro L _ J β ε H hβ hε hε1 hEL
  have hE1 := one_le_budget (L := L) hε hε1
  have hy : 1 ≤ 1 + β * J := by linarith [mul_nonneg hβ H.strength_nonneg]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = m (1 + β * J) ^ p₀ + ℓ₀ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ℓ + ⌈A * budget L ε⌉₊ := ⟨_, rfl⟩
  have h1 := h L J β ε H hβ hε hε1 hℓ hX
  set E := budget L ε with hE
  have hbound := hbound (x := ℓ) (e := e) hy (by
    have h2 : (m (1 + β * J) : ℝ) ^ p₀ ≤ Real.exp (p₀ * Cm * (1 + β * J) ^ e) := by
      calc (m (1 + β * J) : ℝ) ^ p₀ ≤ Real.exp (Cm * (1 + β * J) ^ e) ^ p₀ :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hm _ hy).2 p₀
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : 1 ≤ Real.exp (p₀ * Cm * (1 + β * J) ^ e) := Real.one_le_exp (by positivity)
    rw [hℓ]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ₀]) (show C ≤ C + 1 by linarith)
  rw [Nat.cast_add] at hbound
  -- the length `X` in terms of `ℓ` and `E`
  have hXE : (X : ℝ) + 1 ≤ Y ℓ * E := by
    have h2 : (⌈A * E⌉₊ : ℝ) ≤ A * E + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    rw [hX, eY]
    push_cast
    calc (ℓ : ℝ) + ⌈A * E⌉₊ + 1 ≤ (ℓ + 2) * 1 + 1 * (A * E) := by linarith
      _ ≤ (ℓ + 2) * E + (ℓ + 2) * (A * E) := by gcongr; linarith
      _ = (ℓ + 2) * (1 + A) * E := by ring
      _ ≤ (ℓ + 2) * A' * E := by gcongr
  rcases le_or_gt (Q X) L with hL | hL
  · -- large tori: local updates
    refine ⟨_, (depth_le (by positivity) (by exact_mod_cast hP X) hXE).trans ?_, h1 hL⟩
    have h2 : (0 : ℝ) ≤ ((144 * q ^ 2) ^ ((C₂ * Y ℓ ^ k₂) ^ 2 * (C₂ * Y ℓ ^ k₂) ^ 2) : ℕ) := Nat.cast_nonneg _
    have h3 : 0 ≤ C * E ^ (2 * k₁) := by positivity
    linarith
  · -- small tori: exact synthesis
    have h2 : L ≤ (C₂ * Y ℓ ^ k₂) ^ 2 := by
      refine side_le NeZero.one_le (by linarith) hEL ?_
      calc (L : ℝ) ≤ Q X := by exact_mod_cast hL.le
        _ ≤ C₂ * ((X : ℝ) + 1) ^ k₂ := by exact_mod_cast hQ X
        _ ≤ _ := by gcongr
    obtain ⟨h3, h4⟩ := gibbs_density H β
    refine ⟨_, ?_, exactEnsemble_whole h3 h4 (Real.exp_pos _).le⟩
    have h5 : (((144 * q ^ 2) ^ (L * L) : ℕ) : ℝ) ≤
        ((144 * q ^ 2) ^ ((C₂ * Y ℓ ^ k₂) ^ 2 * (C₂ * Y ℓ ^ k₂) ^ 2) : ℕ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul h2 h2))
    have h6 : 0 ≤ (C + 1) * E ^ (2 * k₁) := by positivity
    have h7 : (0 : ℝ) ≤ (U ℓ * (C₁ * Y ℓ ^ k₁) * (U ℓ * (C₁ * Y ℓ ^ k₁)) + U ℓ : ℕ) := Nat.cast_nonneg _
    linarith

end PolylogDepth

open PolylogDepth

/-- **Ensembles with polylogarithmic depth**, from Theorem 2 with the exponent `e` and from blocks of
polynomial cost for the steps of the thermal list. Both hypotheses are only needed for `q ≥ 2`. -/
theorem polylogEnsemble_of_steps {q r₀ e : ℕ} [NeZero q] (h₀ : 2 ≤ q → InitialEnsemble q r₀ e)
    (hT : 2 ≤ q → ThermalStepBlocks q r₀ 10000) : PolylogEnsembleTheorem q r₀ e := by
  rcases Nat.lt_or_ge q 2 with hq | hq
  · obtain rfl : q = 1 := by have := NeZero.ne q; omega
    refine ⟨1, 1, 0, one_pos, one_pos, fun L _ J β ε H _ _ _ _ =>
      ⟨0, ?_, exactEnsemble_one H β (Real.exp_pos _).le⟩⟩
    rw [Nat.cast_zero]
    positivity
  · exact polylogEnsemble_of_two_le hq (fun C c hC hc => weakFormChange q hq hC hc) (h₀ hq) (hT hq)

/-- **Polylogarithmic depth**, from Theorem 2 with the exponent `e` and from blocks of polynomial cost for the
steps of the thermal list. -/
theorem polylogDepth_of_steps {q r₀ e : ℕ} [NeZero q] (h₀ : 2 ≤ q → InitialEnsemble q r₀ e)
    (hT : 2 ≤ q → ThermalStepBlocks q r₀ 10000) : PolylogDepthTheorem q r₀ e :=
  (polylogEnsemble_of_steps h₀ hT).depth

/-- **Polylogarithmic depth with the exponent `4`**, from `ThermalStepBlocks`. -/
theorem polylogDepth_four (q r₀ : ℕ) [NeZero q] (hT : 2 ≤ q → ThermalStepBlocks q r₀ 10000) :
    PolylogDepthTheorem q r₀ 4 :=
  polylogDepth_of_steps (fun hq => initialEnsemble_four q r₀ hq) hT

end GibbsDepth
