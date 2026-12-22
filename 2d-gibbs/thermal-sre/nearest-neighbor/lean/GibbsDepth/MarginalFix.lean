import GibbsDepth.RegisterChannels

/-!
# Section 13.1: changing one marginal

A state on many registers has the marginal `ρA` on the region `A`, and we want `σA` instead. Put
`N = ρA + (σA - ρA)₊` and `V = √σA N^{-1/2}`. Then `V` is a contraction, `V ρA V† ≤ σA`, and the channel
`X ↦ V X V† + Tr[(1 - V† V) X] ω` of Eq. (307) takes `ρA` to `σA`.

* `Reg.exists_chan_marg_eq`: Eqs. (305)-(309). The channel acts on the registers in `A` only and costs
  `2 √d + d` in trace norm, where `d` is the trace distance (half the trace norm) of the two marginals.
* `Reg.exists_marg_eq`: marginals on finitely many disjoint regions are imposed successively.

Both theorems also bound the loss of entropy by `d log dim + 2 √d` for each region. Equation (52) applied
to Eq. (309) would only give the fourth root of `d`. The better bound holds since the branch `V` misses the
weight `d` only, and `V ρ V†` has the spectrum of `√ρ V† V √ρ ≤ ρ`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth

/-! ### Technical lemmas -/

namespace MarginalFix
open Reg Registers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The absolute value of a Hermitian matrix in the functional calculus. -/
theorem matAbs_eq_hermFn {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    matAbs A = hermFn hA fun x => |x| := by
  refine posSemidef_sqrt_unique (hermFn_posSemidef hA fun i => abs_nonneg _) (matAbs_posSemidef A) ?_
  rw [matAbs_sq, hA.eq, hermFn_mul]
  conv_lhs => rw [← hermFn_eq_spectral hA]
  rw [hermFn_mul]
  exact hermFn_congr_eig hA fun i => (abs_mul_abs_self _).symm

theorem trNorm_neg (A : Matrix n n ℂ) : trNorm (-A) = trNorm A := by
  have h := trNorm_smul (-1 : ℂ) A
  rwa [neg_one_smul, norm_neg, norm_one, one_mul] at h

theorem trNorm_sub_comm (A B : Matrix n n ℂ) : trNorm (A - B) = trNorm (B - A) := by
  rw [← trNorm_neg, neg_sub]

/-- The positive and the negative part of a Hermitian matrix without trace. -/
theorem exists_jordan {A : Matrix n n ℂ} (hA : A.IsHermitian) (h0 : A.trace = 0) :
    ∃ P Q : Matrix n n ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ A = P - Q ∧
      P.trace.re = trNorm A / 2 ∧ Q.trace.re = trNorm A / 2 := by
  set P := hermFn hA fun x => max x 0
  set Q := hermFn hA fun x => max (-x) 0
  have h1 : A = P - Q := by
    rw [← hermFn_sub]
    conv_lhs => rw [← hermFn_eq_spectral hA]
    refine hermFn_congr_eig hA fun i => ?_
    rcases le_total (hA.eigenvalues i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; simp
    · rw [max_eq_left h, max_eq_right (by linarith)]; simp
  have h2 : matAbs A = P + Q := by
    rw [matAbs_eq_hermFn hA, ← hermFn_add]
    refine hermFn_congr_eig hA fun i => ?_
    rcases le_total (hA.eigenvalues i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
  have h3 : trNorm A = P.trace.re + Q.trace.re := by
    have h := congrArg Complex.re (trNorm_eq_trace_matAbs A)
    rwa [h2, trace_add, Complex.add_re, Complex.ofReal_re] at h
  have h4 : P.trace.re = Q.trace.re := by
    have h := congrArg Complex.re h0
    rw [h1, trace_sub, Complex.sub_re, Complex.zero_re] at h
    linarith
  exact ⟨P, Q, hermFn_posSemidef hA fun i => le_max_right _ _,
    hermFn_posSemidef hA fun i => le_max_right _ _, h1, by linarith, by linarith⟩

theorem sum_single_conj (X : Matrix n n ℂ) :
    ∑ p : n × n, single p.1 p.2 (1 : ℂ) * X * (single p.1 p.2 (1 : ℂ))ᴴ = X.trace • 1 := by
  rw [Fintype.sum_prod_type]
  simp only [conjTranspose_single, star_one, single_mul_mul_single, one_mul, mul_one]
  rw [sum_comm]
  simp only [sum_single_eq_diagonal]
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, one_apply, trace]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem sum_conj_single (X : Matrix n n ℂ) :
    ∑ p : n × n, (single p.1 p.2 (1 : ℂ))ᴴ * X * single p.1 p.2 (1 : ℂ) = X.trace • 1 := by
  rw [← sum_single_conj X, ← (Equiv.prodComm n n).sum_comp]
  refine sum_congr rfl fun p _ => ?_
  simp [conjTranspose_single]

/-- A positive matrix is a multiple of a density. -/
theorem exists_density {D σ : Matrix n n ℂ} (hD : D.PosSemidef) (hσ : IsDensity σ) :
    ∃ W : Matrix n n ℂ, (Wᴴ * W).trace = 1 ∧ D.trace • (W * Wᴴ) = D := by
  by_cases h : D.trace = 0
  · obtain ⟨W, hW⟩ := exists_mul_conjTranspose hσ.psd
    refine ⟨W, ?_, ?_⟩
    · rw [trace_mul_comm, ← hW, hσ.tr]
    · rw [h, zero_smul, (hD.trace_eq_zero_iff).mp h]
  · have ht : D.trace = (D.trace.re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp hD.trace_nonneg).2.symm)
    have h1 : (D.trace⁻¹ • D).PosSemidef := by
      rw [ht, ← Complex.ofReal_inv]
      exact posSemidef_smul_nonneg hD (inv_nonneg.mpr (Complex.nonneg_iff.mp hD.trace_nonneg).1)
    obtain ⟨W, hW⟩ := exists_mul_conjTranspose h1
    refine ⟨W, ?_, ?_⟩
    · rw [trace_mul_comm, ← hW, trace_smul, smul_eq_mul, inv_mul_cancel₀ h]
    · rw [← hW, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- Eqs. (305)-(308). A channel that takes the density `ρ` to `σ`. Its first Kraus matrix is
`√σ N^{-1/2}`, and it nearly fixes every purification of `ρ`. -/
theorem exists_kraus {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    ∃ K : Option (n × n) → Matrix n n ℂ, ∑ a, (K a)ᴴ * K a = 1 ∧ ∑ a, K a * ρ * (K a)ᴴ = σ ∧
      ((K none - 1) * ρ * (K none - 1)ᴴ).trace.re ≤ trNorm (ρ - σ) / 2 ∧
      1 - trNorm (ρ - σ) / 2 ≤ (K none * ρ * (K none)ᴴ).trace.re := by
  obtain ⟨P, Q, hP, hQ, hPQ, tP, tQ⟩ := exists_jordan (hσ.psd.1.sub hρ.psd.1)
    (by rw [trace_sub, hσ.tr, hρ.tr, sub_self])
  rw [trNorm_sub_comm σ ρ] at tP tQ
  -- the common upper bound `N` and its square roots
  set N := ρ + P with hNdef
  have hN : N.PosSemidef := hρ.psd.add hP
  have hN2 : N = σ + Q := by
    rw [hNdef, add_comm]
    exact (sub_eq_sub_iff_add_eq_add.mp hPQ).symm
  set T := hermFn hN.1 Real.sqrt
  set S := hermFn hN.1 fun x => (√x)⁻¹
  set E := hermFn hN.1 fun x => (√x)⁻¹ * √x
  set r := hermFn hσ.psd.1 Real.sqrt
  have hT : Tᴴ = T := (hermFn_isHermitian hN.1 _).eq
  have hS : Sᴴ = S := (hermFn_isHermitian hN.1 _).eq
  have hE : Eᴴ = E := (hermFn_isHermitian hN.1 _).eq
  have hr : rᴴ = r := (hermFn_isHermitian hσ.psd.1 _).eq
  have hTT : T * T = N := hermFn_sqrt_sq hN
  have hrr : r * r = σ := hermFn_sqrt_sq hσ.psd
  have hST : S * T = E := hermFn_mul hN.1 _ _
  have hTS : T * S = E := by
    rw [hermFn_mul]
    exact hermFn_congr_eig hN.1 fun i => mul_comm _ _
  have hTE : T * E = T := by
    rw [hermFn_mul]
    refine hermFn_congr_eig hN.1 fun i => ?_
    by_cases h : √(hN.1.eigenvalues i) = 0
    · rw [h, zero_mul]
    · rw [inv_mul_cancel₀ h, mul_one]
  have hEE : E * E = E := by
    calc E * E = S * (T * E) := by rw [← Matrix.mul_assoc, hST]
      _ = E := by rw [hTE, hST]
  -- the support of `σ` lies in that of `N`
  have hrE : r * E = r := by
    have h0 : (1 - E) * N * (1 - E) = 0 := by
      rw [← hTT, Matrix.mul_assoc, Matrix.mul_assoc T, Matrix.mul_sub, Matrix.mul_one, hTE, sub_self,
        Matrix.mul_zero, Matrix.mul_zero]
    have hZ : (1 - E)ᴴ = 1 - E := by rw [conjTranspose_sub, conjTranspose_one, hE]
    have h1 : ((1 - E) * σ * (1 - E)).PosSemidef := by
      have := hσ.psd.mul_mul_conjTranspose_same (1 - E)
      rwa [hZ] at this
    have h2 : ((1 - E) * Q * (1 - E)).PosSemidef := by
      have := hQ.mul_mul_conjTranspose_same (1 - E)
      rwa [hZ] at this
    have h3 : (1 - E) * σ * (1 - E) = 0 := by
      rw [hN2, Matrix.mul_add, Matrix.add_mul] at h0
      have h4 := congrArg trace h0
      rw [trace_add, trace_zero] at h4
      refine h1.trace_eq_zero_iff.mp ?_
      exact ((add_eq_zero_iff_of_nonneg h1.trace_nonneg h2.trace_nonneg).mp h4).1
    have h5 : (r * (1 - E))ᴴ * (r * (1 - E)) = 0 := by
      rw [conjTranspose_mul, hZ, hr, ← h3, ← hrr]
      simp only [Matrix.mul_assoc]
    have h6 := conjTranspose_mul_self_eq_zero.mp h5
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h6
    exact h6.symm
  set V := r * S with hV
  have hVh : Vᴴ = S * r := by rw [hV, conjTranspose_mul, hS, hr]
  have hVT : V * T = r := by rw [hV, Matrix.mul_assoc, hST, hrE]
  have hVN : V * N * Vᴴ = σ := by
    calc V * N * Vᴴ = V * T * (T * S) * r := by rw [hVh, ← hTT]; simp only [Matrix.mul_assoc]
      _ = σ := by rw [hVT, hTS, hrE, hrr]
  -- the defect of `V` as an isometry
  have hG : (1 - Vᴴ * V).PosSemidef := by
    have h1 : 1 - Vᴴ * V = (1 - E) + S * Q * Sᴴ := by
      have h2 : S * N * S = E := by
        calc S * N * S = S * T * (T * S) := by rw [← hTT]; simp only [Matrix.mul_assoc]
          _ = E := by rw [hST, hTS, hEE]
      have h3 : Vᴴ * V = S * σ * S := by rw [hVh, hV, ← hrr]; simp only [Matrix.mul_assoc]
      rw [hS, h3, ← h2, hN2, Matrix.mul_add, Matrix.add_mul]
      abel
    rw [h1]
    refine PosSemidef.add ?_ (hQ.mul_mul_conjTranspose_same S)
    rw [← hermFn_one hN.1, ← hermFn_sub]
    refine hermFn_posSemidef hN.1 fun i => sub_nonneg.mpr ?_
    by_cases h : √(hN.1.eigenvalues i) = 0
    · rw [h, mul_zero]; exact zero_le_one
    · rw [inv_mul_cancel₀ h]
  obtain ⟨G, hG0, hGG⟩ : ∃ G : Matrix n n ℂ, Gᴴ = G ∧ G * G = 1 - Vᴴ * V :=
    ⟨hermFn hG.1 Real.sqrt, (hermFn_isHermitian hG.1 _).eq, hermFn_sqrt_sq hG⟩
  -- the missing part of `σ`
  have hD : σ - V * ρ * Vᴴ = V * P * Vᴴ := by
    conv_lhs => rw [← hVN, hNdef, Matrix.mul_add, Matrix.add_mul]
    abel
  have hDp : (V * P * Vᴴ).PosSemidef := hP.mul_mul_conjTranspose_same V
  have tD : (V * P * Vᴴ).trace = (G * ρ * Gᴴ).trace := by
    rw [← hD, trace_sub, hσ.tr, hG0, trace_mul_cycle G, hGG, Matrix.sub_mul, Matrix.one_mul, trace_sub,
      hρ.tr, trace_mul_cycle V]
  have tD2 : (V * P * Vᴴ).trace.re ≤ P.trace.re := by
    have h1 : P.trace = (V * P * Vᴴ).trace + (G * P * Gᴴ).trace := by
      rw [hG0, trace_mul_cycle G, hGG, Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_mul_cycle V]
      ring
    have h2 := (Complex.nonneg_iff.mp (hP.mul_mul_conjTranspose_same G).trace_nonneg).1
    rw [h1, Complex.add_re]
    linarith
  obtain ⟨W, hW1, hW2⟩ := exists_density hDp hσ
  refine ⟨fun a => a.elim V fun p => W * single p.1 p.2 1 * G, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    have h1 : ∀ p : n × n, (W * single p.1 p.2 (1 : ℂ) * G)ᴴ * (W * single p.1 p.2 (1 : ℂ) * G) =
        Gᴴ * ((single p.1 p.2 (1 : ℂ))ᴴ * (Wᴴ * W) * single p.1 p.2 (1 : ℂ)) * G := fun p => by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [h1, ← Matrix.mul_sum, ← Matrix.sum_mul]
    rw [sum_conj_single, hW1, one_smul, Matrix.mul_one, hG0, hGG]
    abel
  · rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    have h1 : ∀ p : n × n, W * single p.1 p.2 (1 : ℂ) * G * ρ * (W * single p.1 p.2 (1 : ℂ) * G)ᴴ =
        W * (single p.1 p.2 (1 : ℂ) * (G * ρ * Gᴴ) * (single p.1 p.2 (1 : ℂ))ᴴ) * Wᴴ := fun p => by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [h1, ← Matrix.mul_sum, ← Matrix.sum_mul]
    rw [sum_single_conj, ← tD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hW2, ← hD]
    abel
  · change ((V - 1) * ρ * (V - 1)ᴴ).trace.re ≤ _
    have h1 : ((V - 1) * N * (V - 1)ᴴ).trace.re =
        ((V - 1) * ρ * (V - 1)ᴴ).trace.re + ((V - 1) * P * (V - 1)ᴴ).trace.re := by
      rw [hNdef, Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]
    have h2 := (Complex.nonneg_iff.mp (hP.mul_mul_conjTranspose_same (V - 1)).trace_nonneg).1
    have h3 : ((V - 1) * N * (V - 1)ᴴ).trace.re = matHsNormSq (r - T) := by
      have h4 : (V - 1) * T = r - T := by rw [Matrix.sub_mul, hVT, Matrix.one_mul]
      have h5 : (V - 1) * N * (V - 1)ᴴ = (r - T) * (r - T)ᴴ := by
        rw [← h4, conjTranspose_mul, hT, ← hTT]; simp only [Matrix.mul_assoc]
      rw [h5, trace_mul_comm]
      rfl
    have h4 := powers_stormer hσ.psd hN
    have h5 : trNorm (σ - N) = trNorm (ρ - σ) / 2 := by
      rw [trNorm_sub_comm, hN2, add_sub_cancel_left, trNorm_of_posSemidef hQ, tQ]
    rw [h5] at h4
    linarith
  · change _ ≤ (V * ρ * Vᴴ).trace.re
    have h1 := congrArg (fun M => (trace M).re) hD
    simp only [trace_sub, Complex.sub_re, hσ.tr, Complex.one_re] at h1
    linarith

omit [DecidableEq n] in
theorem matHsNorm_eq (A : Matrix n n ℂ) : matHsNorm A = √((A * Aᴴ).trace.re) := by
  rw [matHsNorm, matHsNormSq, matInner, trace_mul_comm]

/-- An operator that nearly fixes a density in the quadratic sense nearly fixes it in trace norm. -/
theorem trNorm_conj_sub_le {ρ W : Matrix n n ℂ} (hρ : IsDensity ρ) {u : ℝ}
    (h1 : ((W - 1) * ρ * (W - 1)ᴴ).trace.re ≤ u) (h2 : (W * ρ * Wᴴ).trace.re ≤ 1) :
    trNorm (W * ρ * Wᴴ - ρ) ≤ 2 * √u := by
  obtain ⟨B, hB⟩ := exists_mul_conjTranspose hρ.psd
  have e : W * ρ * Wᴴ - ρ = (W - 1) * B * (W * B)ᴴ + B * ((W - 1) * B)ᴴ := by
    rw [hB]
    simp only [conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, conjTranspose_sub, Matrix.one_mul,
      Matrix.mul_assoc]
    abel
  have n1 : matHsNorm ((W - 1) * B) ≤ √u := by
    rw [matHsNorm_eq]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) h1)
    rw [hB, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have n2 : matHsNorm (W * B) ≤ 1 := by
    rw [matHsNorm_eq]
    refine Real.sqrt_le_one.mpr (le_trans (le_of_eq ?_) h2)
    rw [hB, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have n3 : matHsNorm B = 1 := by
    rw [matHsNorm_eq, ← hB, hρ.tr, Complex.one_re, Real.sqrt_one]
  rw [e]
  refine (trNorm_add_le _ _).trans ?_
  have k1 := trNorm_mul_le_hsNorm_mul_hsNorm ((W - 1) * B) (W * B)ᴴ
  have k2 := trNorm_mul_le_hsNorm_mul_hsNorm B ((W - 1) * B)ᴴ
  rw [matHsNorm_conjTranspose] at k1 k2
  rw [n3, one_mul] at k2
  have k3 := mul_le_mul n1 n2 (matHsNorm_nonneg _) (Real.sqrt_nonneg u)
  linarith

/-- The entropy of a positive matrix of trace `t`. -/
theorem ent_le_of_trace {X : Matrix n n ℂ} (hX : X.PosSemidef) {t : ℝ} (ht : X.trace = t) :
    Real.negMulLog t ≤ ent X ∧ ent X ≤ t * Real.log (Fintype.card n) + Real.negMulLog t := by
  have h0 : 0 ≤ t := by
    have := (Complex.nonneg_iff.mp hX.trace_nonneg).1
    rwa [ht, Complex.ofReal_re] at this
  by_cases h : t = 0
  · have h1 : X = 0 := hX.trace_eq_zero_iff.mp (by rw [ht, h, Complex.ofReal_zero])
    rw [h1, h, ent_zero]; simp
  · have hd : IsDensity (((t⁻¹ : ℝ) : ℂ) • X) :=
      ⟨posSemidef_smul_nonneg hX (inv_nonneg.mpr h0), by
        rw [trace_smul, ht, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one]⟩
    have h1 := ent_smul hd h0
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul] at h1
    rw [h1]
    exact ⟨le_add_of_nonneg_left (mul_nonneg h0 (ent_nonneg hd)),
      add_le_add_left (mul_le_mul_of_nonneg_left (ent_le_log_card hd) h0) _⟩

/-- Concavity of the entropy for two positive matrices whose traces add to one. -/
theorem ent_add_ge {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h1 : (X + Y).trace = 1) :
    ent X - Real.negMulLog X.trace.re + (ent Y - Real.negMulLog Y.trace.re) ≤ ent (X + Y) := by
  let e : n × Unit ≃ n := Equiv.prodPUnit n
  let M : Bool → Matrix (n × Unit) (n × Unit) ℂ := fun b => (if b then X else Y).submatrix e e
  have hM : ∀ b, (M b).PosSemidef := fun b => by cases b; exacts [hY.submatrix e, hX.submatrix e]
  have h := condEnt_concave hM
  have hu : ∀ Z : Matrix n n ℂ, Z.PosSemidef →
      ent (matPtrace1 (Z.submatrix e e)) = Real.negMulLog Z.trace.re := by
    intro Z hZ
    have h2 : matPtrace1 (Z.submatrix e e) = diagonal fun _ => ((Z.trace.re : ℝ) : ℂ) := by
      ext ⟨⟩ ⟨⟩
      have h3 : Z.trace = (Z.trace.re : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp hZ.trace_nonneg).2.symm)
      rw [diagonal_apply_eq, ← h3]
      rfl
    rw [h2, ent_diagonal fun _ => (Complex.nonneg_iff.mp hZ.trace_nonneg).1]
    simp
  have hs : ∑ b, M b = (X + Y).submatrix e e := by
    rw [Fintype.sum_bool]; rfl
  rw [hs, hu _ (hX.add hY), h1, Complex.one_re, Real.negMulLog_one, sub_zero, ent_submatrix,
    Fintype.sum_bool] at h
  change ent (X.submatrix e e) - ent (matPtrace1 (X.submatrix e e)) +
    (ent (Y.submatrix e e) - ent (matPtrace1 (Y.submatrix e e))) ≤ _ at h
  rwa [hu X hX, hu Y hY, ent_submatrix, ent_submatrix] at h

theorem negMulLog_add_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    Real.negMulLog p + Real.negMulLog q ≤ 2 * √q := by
  have h1 : Real.negMulLog p ≤ q := by
    rcases hp.eq_or_lt with rfl | hp'
    · rw [Real.negMulLog_zero]; exact hq
    · have := Real.one_sub_inv_le_log_of_pos hp'
      have h2 := mul_le_mul_of_nonneg_left this hp
      rw [mul_sub, mul_one, mul_inv_cancel₀ hp'.ne'] at h2
      rw [Real.negMulLog]; linarith
  have h2 : Real.negMulLog q ≤ 2 * √q - 2 * q := by
    rcases hq.eq_or_lt with rfl | hq'
    · simp
    · have hs : 0 < √q := Real.sqrt_pos.mpr hq'
      have hsq : √q * √q = q := Real.mul_self_sqrt hq
      have h3 := Real.one_sub_inv_le_log_of_pos hs
      have h4 : Real.log q = 2 * Real.log √q := by
        conv_lhs => rw [← hsq]
        rw [Real.log_mul hs.ne' hs.ne']; ring
      have h5 := mul_le_mul_of_nonneg_left h3 hq
      have h6 : q * (√q)⁻¹ = √q := by rw [← div_eq_mul_inv, Real.div_sqrt]
      rw [mul_sub, mul_one, h6] at h5
      rw [Real.negMulLog, h4]; linarith
  linarith

/-- A channel with one Kraus matrix that has nearly the full weight loses little entropy. The loss is
linear in the missing weight up to the entropy of the branch. -/
theorem ent_le_ent_kraus {κ : Type*} [Fintype κ] [DecidableEq κ] {L : κ → Matrix n n ℂ}
    (hL : ∑ a, (L a)ᴴ * L a = 1) {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) (a : κ) {u : ℝ}
    (hu : 1 - u ≤ (L a * ρ * (L a)ᴴ).trace.re) :
    ent ρ ≤ ent (∑ b, L b * ρ * (L b)ᴴ) + (u * Real.log (Fintype.card n) + 2 * √u) := by
  obtain ⟨B, hB⟩ := exists_mul_conjTranspose hρ.psd
  have hlog : 0 ≤ Real.log (Fintype.card n) := Real.log_natCast_nonneg _
  have hcoe : ∀ {Z : Matrix n n ℂ}, Z.PosSemidef → Z.trace = (Z.trace.re : ℂ) := fun hZ =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp hZ.trace_nonneg).2.symm)
  -- the output
  set X := L a * ρ * (L a)ᴴ
  set Y := ∑ b ∈ univ.erase a, L b * ρ * (L b)ᴴ
  have hX : X.PosSemidef := hρ.psd.mul_mul_conjTranspose_same _
  have hY : Y.PosSemidef := posSemidef_sum _ fun b _ => hρ.psd.mul_mul_conjTranspose_same _
  have hXY : ∑ b, L b * ρ * (L b)ᴴ = X + Y := (add_sum_erase _ _ (mem_univ a)).symm
  have ht : (X + Y).trace = 1 := by
    rw [← hXY, trace_sum, sum_congr rfl fun b _ => trace_mul_cycle (L b) ρ (L b)ᴴ, ← trace_sum,
      ← Matrix.sum_mul, hL, Matrix.one_mul, hρ.tr]
  -- the splitting of the conjugate density
  set M := (L a * B)ᴴ * (L a * B)
  set M' := ∑ b ∈ univ.erase a, (L b * B)ᴴ * (L b * B)
  have hM : M.PosSemidef := posSemidef_conjTranspose_mul_self _
  have hM' : M'.PosSemidef := posSemidef_sum _ fun b _ => posSemidef_conjTranspose_mul_self _
  have hMM : Bᴴ * B = M + M' := by
    rw [add_sum_erase _ (fun b => (L b * B)ᴴ * (L b * B)) (mem_univ a)]
    have h1 : ∀ b, (L b * B)ᴴ * (L b * B) = Bᴴ * ((L b)ᴴ * L b) * B := fun b => by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [h1, ← Matrix.mul_sum, ← Matrix.sum_mul]
    rw [hL, Matrix.mul_one]
  have e1 : ent ρ = ent (M + M') := by rw [← hMM, hB, ent_mul_conjTranspose]
  have e2 : ent M = ent X := by
    rw [← ent_mul_conjTranspose]
    congr 1
    change L a * B * (L a * B)ᴴ = L a * ρ * (L a)ᴴ
    rw [hB, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have e3 : ent (M + M') ≤ ent M + ent M' := by
    have := ent_sum_le (M := fun b : Bool => if b then M else M')
      fun b => by cases b; exacts [hM', hM]
    simpa [Fintype.sum_bool] using this
  have t1 : M.trace = X.trace := by
    change ((L a * B)ᴴ * (L a * B)).trace = (L a * ρ * (L a)ᴴ).trace
    rw [trace_mul_comm, hB, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have t2 : M'.trace.re = 1 - X.trace.re := by
    have h1 := congrArg (fun Z => Z.trace.re) hMM
    simp only [trace_add, Complex.add_re, t1] at h1
    rw [trace_mul_comm, ← hB, hρ.tr, Complex.one_re] at h1
    linarith
  have hp : 0 ≤ X.trace.re := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  have hq : 0 ≤ M'.trace.re := (Complex.nonneg_iff.mp hM'.trace_nonneg).1
  have k1 := (ent_le_of_trace hM' (hcoe hM')).2
  have k2 := (ent_le_of_trace hY (hcoe hY)).1
  have k3 := ent_add_ge hX hY ht
  have k4 := negMulLog_add_le hp hq (by rw [t2]; ring)
  have hqu : M'.trace.re ≤ u := by rw [t2]; linarith
  have k5 := mul_le_mul_of_nonneg_right hqu hlog
  have k6 := Real.sqrt_le_sqrt hqu
  rw [hXY]
  linarith

end MarginalFix

/-! ### Main results -/

namespace Reg
open MarginalFix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)]

/-- **Eqs. (305)-(309), changing one marginal.** For two densities `ρA`, `σA` on the registers in `A` at
trace distance `d` there is a channel on `A` that takes every state with the marginal `ρA` to one with the
marginal `σA`, at a cost `2 √d + d` in trace norm. Reductions to regions off `A` do not change.

The last estimate is not in the paper. The entropy of a region that contains `A` decreases by at most
`d log dim + 2 √d`, while Eq. (52) and the trace norm bound together would only give a fourth root. -/
theorem exists_chan_marg_eq (A : Finset ι) {ρA σA : Matrix (Part R A) (Part R A) ℂ}
    (hρA : IsDensity ρA) (hσA : IsDensity σA) :
    ∃ K : Option (Part R A × Part R A) → Matrix (Part R A) (Part R A) ℂ, ∑ a, (K a)ᴴ * K a = 1 ∧
      ∀ ρ : Matrix (Joint R) (Joint R) ℂ, IsDensity ρ → marg A ρ = ρA →
        marg A (chan A K ρ) = σA ∧ (∀ T, Disjoint T A → marg T (chan A K ρ) = marg T ρ) ∧
        trNorm (chan A K ρ - ρ) ≤ 2 * √(trNorm (ρA - σA) / 2) + trNorm (ρA - σA) / 2 ∧
        ∀ S, A ⊆ S → H ρ S ≤ H (chan A K ρ) S +
          (trNorm (ρA - σA) / 2 * ∑ i ∈ S, Real.log (Fintype.card (R i)) +
            2 * √(trNorm (ρA - σA) / 2)) := by
  obtain ⟨K, hK, hKσ, h1, h2⟩ := exists_kraus hρA hσA
  refine ⟨K, hK, fun ρ hρ hm => ?_⟩
  set d := trNorm (ρA - σA) / 2
  have hloc : ∀ X : Matrix (Part R A) (Part R A) ℂ,
      marg A (place A X * ρ * (place A X)ᴴ) = X * ρA * Xᴴ := fun X => by
    rw [← place_conjTranspose, marg_mul_place, marg_place_mul, hm]
  have htr : ∀ X : Matrix (Part R A) (Part R A) ℂ,
      (place A X * ρ * (place A X)ᴴ).trace = (X * ρA * Xᴴ).trace := fun X => by
    rw [← hloc, trace_marg]
  have hdens := isDensity_chan (D := A) hρ hK
  refine ⟨?_, fun T hT => marg_chan_of_disjoint hK hT ρ, ?_, fun S hS => ?_⟩
  · rw [chan_apply, map_sum, ← hKσ]
    exact sum_congr rfl fun a _ => hloc _
  · -- the main branch and the others
    set X := place A (K none) * ρ * (place A (K none))ᴴ with hX
    set Y := ∑ p, place A (K (some p)) * ρ * (place A (K (some p)))ᴴ with hY
    have hXY : chan A K ρ = X + Y := by rw [chan_apply, Fintype.sum_option]
    have hYp : Y.PosSemidef := posSemidef_sum _ fun p _ => hρ.psd.mul_mul_conjTranspose_same _
    have t1 : 1 - d ≤ X.trace.re := by rw [hX, htr]; exact h2
    have t2 : X.trace.re + Y.trace.re = 1 := by
      rw [← Complex.add_re, ← trace_add, ← hXY, hdens.tr, Complex.one_re]
    have t3 := (Complex.nonneg_iff.mp hYp.trace_nonneg).1
    have k1 : trNorm (X - ρ) ≤ 2 * √d := by
      refine trNorm_conj_sub_le hρ ?_ (by linarith)
      rw [← map_one (place (R := R) A), ← map_sub, htr]
      exact h1
    have k2 : trNorm Y ≤ d := by
      rw [trNorm_of_posSemidef hYp]; linarith
    have e : chan A K ρ - ρ = (X - ρ) + Y := by rw [hXY]; abel
    rw [e]
    exact (trNorm_add_le _ _).trans (add_le_add k1 k2)
  · have hL : ∑ a, (placeSub hS (K a))ᴴ * placeSub hS (K a) = 1 := by
      simp only [← placeSub_conjTranspose, ← map_mul, ← map_sum, hK, map_one]
    have h3 := ent_le_ent_kraus hL (hρ.marg S) none (u := d) (by
      rw [← marg_place_conj hS, trace_marg, htr]; exact h2)
    rwa [← marg_chan hS, log_card_part hρ] at h3

/-- **Section 13.1, imposing disjoint marginals successively.** A density has a counterpart with prescribed
marginals on finitely many disjoint regions. The errors of Eq. (309) add up, and the reductions to other
regions do not change. -/
theorem exists_marg_eq {J : Type*} (s : Finset J) (A : J → Finset ι)
    (hA : (s : Set J).PairwiseDisjoint A) {σ : ∀ j, Matrix (Part R (A j)) (Part R (A j)) ℂ}
    (hσ : ∀ j ∈ s, IsDensity (σ j)) {ρ : Matrix (Joint R) (Joint R) ℂ} (hρ : IsDensity ρ) :
    ∃ ρ' : Matrix (Joint R) (Joint R) ℂ, IsDensity ρ' ∧ (∀ j ∈ s, marg (A j) ρ' = σ j) ∧
      (∀ T, (∀ j ∈ s, Disjoint T (A j)) → marg T ρ' = marg T ρ) ∧
      trNorm (ρ' - ρ) ≤ ∑ j ∈ s, (2 * √(trNorm (marg (A j) ρ - σ j) / 2) +
        trNorm (marg (A j) ρ - σ j) / 2) ∧
      (∀ S, (∀ j ∈ s, A j ⊆ S) → H ρ S ≤ H ρ' S + ∑ j ∈ s, (trNorm (marg (A j) ρ - σ j) / 2 *
        ∑ i ∈ S, Real.log (Fintype.card (R i)) + 2 * √(trNorm (marg (A j) ρ - σ j) / 2))) ∧
      ∀ i, (∀ j ∈ s, i ∉ A j) → Classical i ρ → Classical i ρ' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ρ, hρ, by simp, fun _ _ => rfl, by simp [(trNorm_eq_zero_iff _).mpr], by simp,
      fun _ _ h => h⟩
  | insert j s hj ih =>
    rw [coe_insert] at hA
    obtain ⟨τ, h1, h2, h3, h4, h5, h6⟩ := ih (hA.subset (Set.subset_insert _ _))
      fun k hk => hσ k (mem_insert_of_mem hk)
    have hd : ∀ k ∈ s, Disjoint (A k) (A j) := fun k hk =>
      hA (Set.mem_insert_of_mem _ hk) (Set.mem_insert _ _) fun h => hj (h ▸ hk)
    have e : marg (A j) τ = marg (A j) ρ := h3 _ fun k hk => (hd k hk).symm
    obtain ⟨K, hK, hK'⟩ := exists_chan_marg_eq (A j) (hρ.marg (A j)) (hσ j (mem_insert_self j s))
    obtain ⟨g1, -, g2, g3⟩ := hK' τ h1 e
    refine ⟨chan (A j) K τ, isDensity_chan h1 hK, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact g1
      · rw [marg_chan_of_disjoint hK (hd k hk), h2 k hk]
    · intro T hT
      rw [marg_chan_of_disjoint hK (hT j (mem_insert_self j s)),
        h3 T fun k hk => hT k (mem_insert_of_mem hk)]
    · rw [sum_insert hj]
      have e : chan (A j) K τ - ρ = (chan (A j) K τ - τ) + (τ - ρ) := by abel
      rw [e]
      exact (trNorm_add_le _ _).trans (add_le_add g2 h4)
    · intro S hS
      rw [sum_insert hj]
      have k1 := g3 S (hS j (mem_insert_self j s))
      have k2 := h5 S fun k hk => hS k (mem_insert_of_mem hk)
      linarith
    · intro i hi hc
      exact (h6 i (fun k hk => hi k (mem_insert_of_mem hk)) hc).chan (hi j (mem_insert_self j s)) K

end Reg
end GibbsDepth
