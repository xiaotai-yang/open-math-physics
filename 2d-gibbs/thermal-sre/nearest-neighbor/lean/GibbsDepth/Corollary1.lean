import GibbsDepth.BlockEnsemble
import GibbsDepth.Reduction
import GibbsDepth.PressureMove

/-!
# Corollary 1: the diameter with unrestricted block gates

`EnsembleAtLength q r₀ m` is the geometric content of Proposition 1, for a mesh spacing `m` as a function of
`1 + βJ`. `BlockDiameterTheorem q r₀` is Corollary 1. The implication `block_diameter` chooses the length as
in Eq. (21) and treats the small tori with the spectral decomposition.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-- **Proposition 1 (Ensemble at a larger length)**, geometric form. For every length `x` above a fixed
power of the mesh spacing and tori of side at least `C x`, the Gibbs operator is `T A T†`, where `T`
collects the corrections beyond the length `x` and `A` has an exact resolution with at most `k` layers of
diameter `C x` and weak changes of size `exp(-c x log x)`. -/
def EnsembleAtLength (q r₀ : ℕ) [NeZero q] (m : ℝ → ℝ) : Prop :=
  ∃ (k C : ℕ) (c p₀ : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < p₀ ∧
    ∀ (L : ℕ) [NeZero L] (J β : ℝ) (H : Interaction L q r₀ J) (x : ℕ), 0 ≤ β →
      m (1 + β * J) ^ p₀ ≤ x → C * x ≤ L →
      ∃ T Ti A : Op (Site L) q, Ti * T = 1 ∧
        ‖Ti - 1‖ ≤ Real.exp ((L : ℝ) ^ 2 * Real.exp (-c * (x * Real.log x))) - 1 ∧
        NormedSpace.exp (-((β : ℂ) • H.energy)) = T * A * Tᴴ ∧
        BranchSum k (C * x) (Real.exp (-c * (x * Real.log x))) A

/-- **Corollary 1 (Diameter with unrestricted block gates).** At every accuracy, three layers of arbitrary
unitary blocks in a mixture on the original spins suffice with diameter
`C min {L, exp(C (1 + βJ)³) + R}`, Eq. (20). The exponent `a` is `3` in the paper. -/
def BlockDiameterTheorem (q r₀ : ℕ) [NeZero q] (a : ℕ := 3) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (J β ε : ℝ) (H : Interaction L q r₀ J),
    0 ≤ β → 0 < ε → ε < 1 / 2 →
    BlockPreparable ⌈C * min (L : ℝ) (Real.exp (C * (1 + β * J) ^ a) + reach L ε)⌉₊ ε (H.gibbs β)

section
variable {L q : ℕ} [NeZero L] [NeZero q]

theorem BlockPreparable.mono {D D' : ℕ} {ε ε' : ℝ} {ρ : Op (Site L) q} (h : BlockPreparable D ε ρ)
    (hD : D ≤ D') (hε : ε ≤ ε') : BlockPreparable D' ε' ρ := by
  obtain ⟨n, p, U, h0, h1, h2, h3⟩ := h
  refine ⟨n, p, U, h0, h1, fun z => ?_, h3.trans hε⟩
  obtain ⟨B₁, B₂, B₃, b₁, b₂, b₃, e⟩ := h2 z
  exact ⟨B₁, B₂, B₃, b₁.mono hD, b₂.mono hD, b₃.mono hD, e⟩

/-- With one gate on the whole torus every state is prepared exactly. -/
theorem blockPreparable_whole {ρ : Op (Site L) q} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    BlockPreparable L 0 ρ := by
  classical
  set W : Op (Site L) q := (hρ.1.eigenvectorUnitary : Op (Site L) q) with hW
  have hWu : W ∈ unitary (Op (Site L) q) := hρ.1.eigenvectorUnitary.2
  have hspec : ρ = W * diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * Wᴴ := hρ.1.spectral_theorem
  choose X hX hXv using BlockEnsemble.exists_word_rotation (L := L) (q := q)
  have hword : ∀ v : Word (Site L) q, wordState v = ket (Pi.single v 1) := by
    intro v
    ext i j
    simp only [wordState, ket, vecMulVec_apply, Pi.star_apply, Matrix.single_apply, Pi.single_apply,
      @eq_comm _ i v, @eq_comm _ j v]
    by_cases hi : v = i <;> by_cases hj : v = j <;> simp [hi, hj]
  have hterm : ∀ v, W * X v * wordState 0 * (W * X v)ᴴ = W * wordState v * Wᴴ := by
    intro v
    rw [hword 0, mul_ket_mul, ← mulVec_mulVec, hXv, ← mul_ket_mul, ← hword]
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
  refine ⟨_, fun i => hρ.1.eigenvalues (ι.symm i), fun i => W * X (ι.symm i),
    fun i => hρ.eigenvalues_nonneg _, ?_, fun i => ?_, ?_⟩
  · rw [ι.symm.sum_comp hρ.1.eigenvalues]
    have h1 := hρ.1.trace_eq_sum_eigenvalues
    rw [htr] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.one_re, Complex.re_sum] at h2
    exact h2.symm
  · refine ⟨W * X (ι.symm i), 1, 1, ⟨[(univ, W * X (ι.symm i))], List.pairwise_singleton _ _, ?_, ?_⟩,
      IsBlockLayer.one _, IsBlockLayer.one _, by rw [Matrix.mul_one, Matrix.mul_one]⟩
    · intro g hg
      rw [List.mem_singleton] at hg
      rw [hg]
      exact ⟨diamLE_self _, SupportedOn.univ _, mul_mem hWu (hX _).unitary⟩
    · simp
  · rw [ι.symm.sum_comp fun v => (hρ.1.eigenvalues v : ℂ) • (W * X v * wordState 0 * (W * X v)ᴴ)]
    have h1 : ∑ v, (hρ.1.eigenvalues v : ℂ) • (W * X v * wordState 0 * (W * X v)ᴴ) = ρ := by
      refine Eq.trans ?_ hspec.symm
      rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [hterm, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, dtr, sub_self, (trNorm_eq_zero_iff _).mpr rfl, zero_div]

omit [NeZero q] in
theorem Interaction.energy_isHermitian {r₀ : ℕ} {J : ℝ} (H : Interaction L q r₀ J) :
    H.energy.IsHermitian := by
  rw [Interaction.energy, IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun Z _ => H.hermitian Z

omit [NeZero q] in
theorem isHermitian_smul_energy {r₀ : ℕ} {J : ℝ} (H : Interaction L q r₀ J) (β : ℝ) :
    ((β : ℂ) • H.energy).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, H.energy_isHermitian.eq, Complex.star_def, Complex.conj_ofReal]

theorem gibbs_density {r₀ : ℕ} {J : ℝ} (H : Interaction L q r₀ J) (β : ℝ) :
    (H.gibbs β).PosSemidef ∧ (H.gibbs β).trace = 1 := by
  have hp := posSemidef_exp (isHermitian_smul_energy H β).neg
  have ht : trace (NormedSpace.exp (-((β : ℂ) • H.energy))) ≠ 0 := (hp.trace_pos).ne'
  constructor
  · rw [Interaction.gibbs]
    exact hp.posSemidef.smul (inv_nonneg.mpr hp.trace_pos.le)
  · rw [Interaction.gibbs, trace_smul, smul_eq_mul, inv_mul_cancel₀ ht]

end

/-! ### The choice of the length -/

/-- If `x ≥ 8 A R` with `R = E / log(2 + E)` then `x log x ≥ 2 A E`. -/
theorem length_ge {A E x : ℝ} (hA : 1 ≤ A) (hE : 1 ≤ E) (hx : 8 * A * (E / Real.log (2 + E)) ≤ x) :
    2 * A * E ≤ x * Real.log x := by
  have h2 : 1 ≤ Real.log (2 + E) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hl : 0 < Real.log (2 + E) := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  rcases le_or_gt (Real.log (2 + E) / 4) (Real.log x) with h | h
  · calc 2 * A * E = 8 * A * (E / Real.log (2 + E)) * (Real.log (2 + E) / 4) := by field_simp; ring
      _ ≤ x * Real.log x := mul_le_mul hx h (by positivity) hx0.le
  · exfalso
    -- then `x < (2 + E)^(1/4)`, which is too small
    set y := Real.exp (Real.log (2 + E) / 4) with hy
    have hxy : x < y := (Real.log_lt_iff_lt_exp hx0).mp h
    have hy1 : 1 ≤ y := Real.one_le_exp (by positivity)
    have hy4 : y ^ 4 = 2 + E := by
      rw [hy, ← Real.exp_nat_mul]
      rw [show ((4 : ℕ) : ℝ) * (Real.log (2 + E) / 4) = Real.log (2 + E) by push_cast; ring,
        Real.exp_log (by linarith)]
    have hlog : Real.log (2 + E) ≤ 4 * y := by
      have h1 := Real.add_one_le_exp (Real.log (2 + E) / 4)
      rw [← hy] at h1; linarith
    have h3 : 8 * A * E ≤ x * Real.log (2 + E) := by
      have := mul_le_mul_of_nonneg_right hx hl.le
      calc 8 * A * E = 8 * A * (E / Real.log (2 + E)) * Real.log (2 + E) := by field_simp
        _ ≤ _ := this
    have h4 : 8 * E ≤ y * (4 * y) := by
      calc 8 * E ≤ 8 * A * E := by nlinarith
        _ ≤ x * Real.log (2 + E) := h3
        _ ≤ y * (4 * y) := mul_le_mul hxy.le hlog hl.le (by linarith)
    have h5 : 2 * E ≤ y ^ 2 := by nlinarith
    have h6 : (2 * E) ^ 2 ≤ y ^ 4 := by
      calc (2 * E) ^ 2 ≤ (y ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h5 2
        _ = y ^ 4 := by ring
    rw [hy4] at h6
    nlinarith

/-- The error budget of the length: `K x² L² exp(-c x log x) ≤ ε / 4`. -/
theorem length_error {K c A E x L ε : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hA : (3 + K) / c ≤ A) (hE : 1 ≤ E)
    (hL : 1 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1) (hEε : Real.exp (-E) = ε / (2 * L)) (hx1 : 1 ≤ x)
    (hxc : 4 / c ≤ x) (hx : 2 * A * E ≤ x * Real.log x) :
    K * x ^ 2 * (L ^ 2 * Real.exp (-c * (x * Real.log x))) ≤ ε / 4 := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hcx : 4 ≤ c * x := by rwa [div_le_iff₀' hc] at hxc
  have hcA : 3 + K ≤ c * A := by rwa [div_le_iff₀' hc] at hA
  have h1 : x ^ 2 * Real.exp (-(c / 2) * (x * Real.log x)) ≤ 1 := by
    have e : x ^ 2 = Real.exp (2 * Real.log x) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hx0]; norm_cast
    rw [e, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith
  have h2 : Real.exp (-(c / 2) * (x * Real.log x)) ≤ (ε / (2 * L)) ^ 3 / K := by
    have h3 : Real.exp (-(c / 2) * (x * Real.log x)) ≤ Real.exp (-E) ^ 3 * Real.exp (-K) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      have h4 : (c / 2) * (2 * A * E) ≤ (c / 2) * (x * Real.log x) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have h5 : (3 + K) * E ≤ c * A * E := mul_le_mul_of_nonneg_right hcA (by linarith)
      nlinarith
    rw [hEε] at h3
    refine h3.trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp K])
  have e : Real.exp (-c * (x * Real.log x)) =
      Real.exp (-(c / 2) * (x * Real.log x)) * Real.exp (-(c / 2) * (x * Real.log x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  set g := Real.exp (-(c / 2) * (x * Real.log x)) with hg
  have hg0 : 0 < g := Real.exp_pos _
  calc K * x ^ 2 * (L ^ 2 * (g * g)) = (x ^ 2 * g) * (K * L ^ 2 * g) := by ring
    _ ≤ 1 * (K * L ^ 2 * ((ε / (2 * L)) ^ 3 / K)) := by gcongr
    _ = ε ^ 3 / (8 * L) := by
        have : K ≠ 0 := by linarith
        have : L ≠ 0 := by linarith
        field_simp; ring
    _ ≤ ε / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h6 : ε ^ 3 ≤ ε := by
          calc ε ^ 3 = ε * ε ^ 2 := by ring
            _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε1) hε.le
            _ = ε := mul_one _
        nlinarith

/-- The total error of `blockPreparable_of_branchSum` for `r = C x`. -/
theorem final_error {k C : ℕ} {x L η ε : ℝ} (hx1 : 1 ≤ x) (hη0 : 0 ≤ η) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (herr : (1 + k * (2 * (k * C) + 1) ^ 2 : ℝ) * x ^ 2 * (L ^ 2 * η) ≤ ε / 4) :
    2 * ((1 + (Real.exp (L ^ 2 * η) - 1)) *
      Real.exp (k * L ^ 2 * (2 * (k * (C * x)) + 1) ^ 2 * η) - 1) ≤ ε := by
  have hS : L ^ 2 * η + k * L ^ 2 * (2 * (k * (C * x)) + 1) ^ 2 * η ≤
      (1 + k * (2 * (k * C) + 1) ^ 2 : ℝ) * x ^ 2 * (L ^ 2 * η) := by
    have h1 : (2 * ((k : ℝ) * (C * x)) + 1) ^ 2 ≤ ((2 * (k * C) + 1) * x) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h0 : (0 : ℝ) ≤ k * C := by positivity
      calc 2 * ((k : ℝ) * (C * x)) + 1 ≤ 2 * ((k : ℝ) * (C * x)) + x := by linarith
        _ = _ := by ring
    have h2 : (1 : ℝ) ≤ x ^ 2 := one_le_pow₀ hx1
    have h3 : 0 ≤ L ^ 2 * η := by positivity
    have h4 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    calc L ^ 2 * η + k * L ^ 2 * (2 * (k * (C * x)) + 1) ^ 2 * η
        = (1 + k * (2 * (k * (C * x)) + 1) ^ 2) * (L ^ 2 * η) := by ring
      _ ≤ (x ^ 2 + k * ((2 * (k * C) + 1) * x) ^ 2) * (L ^ 2 * η) :=
          mul_le_mul_of_nonneg_right (add_le_add h2 (mul_le_mul_of_nonneg_left h1 h4)) h3
      _ = _ := by ring
  set S := L ^ 2 * η + k * L ^ 2 * (2 * (k * (C * x)) + 1) ^ 2 * η with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hS4 : S ≤ ε / 4 := hS.trans herr
  have e1 : (1 + (Real.exp (L ^ 2 * η) - 1)) *
      Real.exp (k * L ^ 2 * (2 * (k * (C * x)) + 1) ^ 2 * η) = Real.exp S := by
    rw [hSdef, Real.exp_add]; ring
  rw [e1]
  have h1 : Real.exp S * (1 - S) ≤ 1 := by
    have h2 := Real.add_one_le_exp (-S)
    have h3 : Real.exp S * Real.exp (-S) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp S * (1 - S) ≤ Real.exp S * Real.exp (-S) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos S).le
      _ = 1 := h3
  have h2 : Real.exp S ≤ 2 := by nlinarith [Real.exp_pos S]
  have h3 : Real.exp S * S ≤ 2 * S := mul_le_mul_of_nonneg_right h2 hS0
  linarith [h1, h3, show Real.exp S * (1 - S) = Real.exp S - Real.exp S * S by ring]

/-- The chosen length is at most a constant times `exp(C y^a) + R`. -/
theorem length_upper {μ e A R c : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ e) (he : 1 ≤ e) (hA : 1 ≤ A) (hR : 0 ≤ R)
    (hc : 0 < c) : (⌈μ + 8 * A * R + 4 / c⌉₊ : ℝ) ≤ (2 + 4 / c + 8 * A) * (e + R) := by
  have hc4 : 0 < 4 / c := by positivity
  have hAR : 0 ≤ 8 * A * R := by positivity
  have h1 := (Nat.ceil_lt_add_one (show 0 ≤ μ + 8 * A * R + 4 / c by linarith)).le
  have h2 : (2 + 4 / c + 8 * A) * (e + R) =
      e + e + (4 / c) * e + 8 * A * e + 2 * R + (4 / c) * R + 8 * A * R := by ring
  rw [h2]
  have h3 : 4 / c ≤ 4 / c * e := le_mul_of_one_le_right hc4.le he
  have h4 : 0 ≤ 8 * A * e := by positivity
  have h5 : 0 ≤ 4 / c * R := by positivity
  linarith

/-- The diameter of the blocks when the torus is large. -/
theorem diameter_le {k C x L : ℕ} {M W C' : ℝ} (hx : 1 ≤ x) (hCx : C * x ≤ L) (hL : 1 ≤ L)
    (hxM : (x : ℝ) ≤ M * W) (hW : 0 ≤ W) (h1 : 24 * (1 + k * C) * M ≤ C') (h2 : 24 * (1 + (k : ℝ)) ≤ C') :
    24 * (1 + k * (C * x)) ≤ ⌈C' * min (L : ℝ) W⌉₊ := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hCx' : (C : ℝ) * x ≤ L := by exact_mod_cast hCx
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hC0 : 0 ≤ C' := le_trans (by positivity) h2
  refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (Nat.le_ceil _))
  push_cast
  rw [mul_min_of_nonneg _ _ hC0]
  refine le_min ?_ ?_
  · calc 24 * (1 + (k : ℝ) * (C * x)) ≤ 24 * (L + k * L) :=
          mul_le_mul_of_nonneg_left (add_le_add hL1 (mul_le_mul_of_nonneg_left hCx' hk)) (by norm_num)
      _ = 24 * (1 + k) * L := by ring
      _ ≤ C' * L := mul_le_mul_of_nonneg_right h2 (by linarith)
  · calc 24 * (1 + (k : ℝ) * (C * x)) ≤ 24 * (x + k * (C * x)) :=
          mul_le_mul_of_nonneg_left (add_le_add hx1 le_rfl) (by norm_num)
      _ = 24 * (1 + k * C) * x := by ring
      _ ≤ 24 * (1 + k * C) * (M * W) := mul_le_mul_of_nonneg_left hxM (by positivity)
      _ = 24 * (1 + k * C) * M * W := by ring
      _ ≤ C' * W := mul_le_mul_of_nonneg_right h1 hW

/-- The constant of Corollary 1. -/
theorem exists_constant (k C : ℕ) {M P : ℝ} (hM : 0 ≤ M) (hP : 0 ≤ P) : ∃ C' : ℝ, 1 ≤ C' ∧ P ≤ C' ∧
    24 * (1 + k * C) * M ≤ C' ∧ 24 * (1 + (k : ℝ)) ≤ C' ∧ C * M ≤ C' := by
  have h1 : 0 ≤ 24 * (1 + (k : ℝ) * C) * M := by positivity
  have h2 : 0 ≤ (24 : ℝ) * (1 + k) := by positivity
  have h3 : 0 ≤ (C : ℝ) * M := by positivity
  exact ⟨24 * (1 + k * C) * M + 24 * (1 + k) + P + C * M + 1, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

/-- **Proposition 1 implies Corollary 1.** The length is `m^{p₀} + C' R`, as in Eq. (21). On tori that are
smaller than a constant times this length, the spectral decomposition with one gate is used. -/
theorem block_diameter {q r₀ a : ℕ} [NeZero q] {m : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hm : ∀ y, 1 ≤ y → 0 ≤ m y ∧ m y ≤ Real.exp (C₁ * y ^ a)) (h : EnsembleAtLength q r₀ m) :
    BlockDiameterTheorem q r₀ a := by
  obtain ⟨k, C, c, p₀, hc, hC, hp₀, h⟩ := h
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hK1 : (1 : ℝ) ≤ 1 + k * (2 * (k * C) + 1) ^ 2 := by
    linarith [show 0 ≤ (k : ℝ) * (2 * (k * C) + 1) ^ 2 by positivity]
  obtain ⟨A, hA1, hA2⟩ : ∃ A : ℝ, 1 ≤ A ∧ (3 + (1 + k * (2 * (k * C) + 1) ^ 2 : ℝ)) / c ≤ A :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hM0 : 0 < 2 + 4 / c + 8 * A := by positivity
  obtain ⟨C', hC'1, hC'P, hC'2, hC'3, hC'4⟩ := exists_constant k C hM0.le (show 0 ≤ C₁ * p₀ by positivity)
  refine ⟨C', by linarith, fun L _ J β ε H hβ hε hε2 => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hy : 1 ≤ 1 + β * J := by linarith [mul_nonneg hβ H.strength_nonneg]
  have hya : 0 ≤ (1 + β * J) ^ a := by positivity
  -- the budget
  have hquot : 4 ≤ 2 * L / ε := by rw [le_div_iff₀ hε]; linarith
  have hE1 : 1 ≤ budget L ε := by
    rw [budget, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hEε : Real.exp (-budget L ε) = ε / (2 * L) := by
    rw [budget, Real.exp_neg, Real.exp_log (by linarith), inv_div]
  have hR0 : 0 < reach L ε := div_pos (by linarith) (Real.log_pos (by linarith))
  -- the length
  have hmy := hm _ hy
  have hmp0 : 0 ≤ m (1 + β * J) ^ p₀ := Real.rpow_nonneg hmy.1 _
  have hmp : m (1 + β * J) ^ p₀ ≤ Real.exp (C₁ * p₀ * (1 + β * J) ^ a) := by
    refine (Real.rpow_le_rpow hmy.1 hmy.2 hp₀.le).trans_eq ?_
    rw [← Real.exp_mul]; congr 1; ring
  have hAR : 0 < 8 * A * reach L ε := by positivity
  have hc4 : 0 < 4 / c := by positivity
  obtain ⟨x, hxge, hxle⟩ : ∃ x : ℕ, m (1 + β * J) ^ p₀ + 8 * A * reach L ε + 4 / c ≤ x ∧
      (x : ℝ) ≤ (2 + 4 / c + 8 * A) * (Real.exp (C' * (1 + β * J) ^ a) + reach L ε) :=
    ⟨_, Nat.le_ceil _, length_upper hmp0
      (hmp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC'P hya)))
      (Real.one_le_exp (by positivity)) hA1 hR0.le hc⟩
  have hx0 : 0 < x := by
    have : (0 : ℝ) < x := by linarith
    exact_mod_cast this
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx0
  have hW0 : 0 < Real.exp (C' * (1 + β * J) ^ a) + reach L ε := by positivity
  by_cases hCx : C * x ≤ L
  · obtain ⟨T, Ti, Am, hT, hτ, hexp, hB⟩ := h L J β H x hβ (by linarith) hCx
    have hmain := blockPreparable_of_branchSum (Real.exp_pos _).le hT hτ hexp hB
    refine hmain.mono (diameter_le hx0 hCx NeZero.one_le hxle hW0.le hC'2 hC'3) ?_
    have hlen : 2 * A * budget L ε ≤ x * Real.log x := length_ge hA1 hE1 (by
      change 8 * A * reach L ε ≤ x
      linarith)
    have herr := length_error hK1 hc hA2 hE1 hL1 hε (by linarith) hEε hx1 (by linarith) hlen
    have hfin := final_error (k := k) (C := C) hx1 (Real.exp_pos _).le hε (by linarith) herr
    push_cast
    exact hfin
  · have hD := gibbs_density H β
    refine (blockPreparable_whole hD.1 hD.2).mono ?_ hε.le
    refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (Nat.le_ceil _))
    rw [mul_min_of_nonneg _ _ (by linarith)]
    refine le_min (le_mul_of_one_le_left (by linarith) hC'1) ?_
    have h1 : (L : ℝ) ≤ C * x := by exact_mod_cast (not_le.mp hCx).le
    calc (L : ℝ) ≤ C * x := h1
      _ ≤ C * ((2 + 4 / c + 8 * A) * (Real.exp (C' * (1 + β * J) ^ a) + reach L ε)) :=
          mul_le_mul_of_nonneg_left hxle (by linarith)
      _ = C * (2 + 4 / c + 8 * A) * (Real.exp (C' * (1 + β * J) ^ a) + reach L ε) := by ring
      _ ≤ C' * _ := mul_le_mul_of_nonneg_right hC'4 hW0.le

end GibbsDepth
