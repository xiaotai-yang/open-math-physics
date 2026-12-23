import LocalExpectations.Measurement
import LocalExpectations.Model
import Gibbs.Quantum.Columns
import Gibbs.Reference.Schatten

/-!
# From a change in the label weights to a change in the mean

This file proves Eqs. (1), (11), (13), (15) and Lemma 1 of *Classical estimation of local observables in
two-dimensional quantum Gibbs states* for any finite system. `D` is the energy (with the inverse temperature
included), `ρ = D.gibbs.mat` is the Gibbs state, `S = √ρ`, and `𝒬_t = flow (generator D P) t` is the semigroup
of Chen, Kastoryano and Gilyén for a list `P` of Hermitian jumps.

* `onStates Q` is the map `Φ` on states that is dual to a map `Q` on observables, `Tr (Φ(ω) X) = Tr (ω Q(X))`.
* `ThermalMap D Q` collects the only properties of `Q = 𝒬_t` that enter: a Kraus form, `Q(1) = 1`, and
  symmetry for the form `(X, Y)_s = Tr (S X S Y)`. The semigroup has them for `t ≥ 0` (`thermalMap_flow`).
* `Measurement.sum_law`, `sum_law_smul_branch`, `gibbs_mean_eq`: the weights `π_z` sum to one,
  `ρ = ∑ π_z σ_z`, and the thermal mean of an observable is the mean of `Tr (σ_z O)`.
* `Measurement.quantumStep` is the second transition of Fig. 1: evolve `σ_z` and read a new label. It is
  stochastic, reversible for `π`, and `half_mean_sq_evolve` is the second identity of Eq. (15).
* `Measurement.monotoneOn_one_sub_overlap`: `1 - (F, 𝒬_t F)_s` is nondecreasing in `t ≥ 0`.
* `Measurement.abs_mean_sq_mul_le` is Lemma 1.
* `norm_heis_sub_le_of_relaxTime_le`: a bound `τ_O(a) ≤ T` on the time (4) gives the hypothesis of Lemma 1.

**Idea of the proof of Lemma 1.** A change of the weights `π_z` into `π_z f(z)²` changes `ρ` into the state
`ω = ∑ π_z f(z)² σ_z`. By the time `T` the evolution has removed the bias, so the bias of `ω` is at most `a`
plus the trace distance of `ω` and `Φ_T(ω)`. Both states are close to `F ρ F` with `F = ∑ f(z) M_z`, because
`Φ_t(ω)` and `F ρ F` are the Gram matrices of two lists of matrices that differ little when `(F, 𝒬_t F)_s` is
close to one.

The weights `π_z` may vanish here. The state `σ_z` is then zero by convention, and nothing changes.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder NNReal ENNReal

namespace LocalExpectations

/-! ### Maps on observables and on states -/

section Dual
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The action `Φ = Q*` on the matrices of states of a map `Q` on observables: `Tr (Φ(ω) X) = Tr (ω Q(X))`. -/
def onStates (Q : Gibbs.Generator ι) (ω : Gibbs.Op ι) : Gibbs.Op ι :=
  Matrix.of fun i j => trace (ω * Q (Matrix.single j i 1))

theorem trace_onStates_mul (Q : Gibbs.Generator ι) (ω X : Gibbs.Op ι) :
    trace (onStates Q ω * X) = trace (ω * Q X) := by
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, Matrix.mul_sum, trace_sum]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, onStates, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    mul_comm]

end Dual

namespace BiasBound

/-! ### Kraus forms -/

section Kraus
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eq_of_trace_mul {A B : Gibbs.Op ι} (h : ∀ X, trace (A * X) = trace (B * X)) : A = B := by
  ext i j
  have k := h (Matrix.single j i 1)
  simpa only [trace_mul_comm _ (Matrix.single _ _ _), trace_single_mul, one_smul] using k

/-- A completely positive map has a Kraus form. -/
theorem exists_kraus {Q : Gibbs.Generator ι} (h : Gibbs.Positive (Gibbs.amplify Q ι)) :
    ∃ V : ι × ι → Gibbs.Op ι, ∀ X, Q X = ∑ j, (V j)ᴴ * X * V j := by
  let w : ι × ι → ℂ := fun x => if x.1 = x.2 then 1 else 0
  have hw := h _ (posSemidef_vecMulVec_self_star w)
  obtain ⟨R, hR⟩ := Gibbs.CKG.psd_factor hw
  have hs (a b : ι) : Gibbs.blockMap a b (vecMulVec w (star w)) = Matrix.single a b 1 := by
    ext i j
    simp only [Gibbs.blockMap_apply, vecMulVec_apply, w, Pi.star_apply, Matrix.single_apply]
    rcases eq_or_ne i a with rfl | h1 <;> rcases eq_or_ne j b with rfl | h2
    · simp
    · simp [h2, h2.symm]
    · simp [h1, h1.symm]
    · simp [h1, h1.symm]
  have hq (a b i j : ι) : Q (Matrix.single a b 1) i j = ∑ k, star (R k (i, a)) * R k (j, b) := by
    rw [← hs a b, ← Gibbs.amplify_block, hR, Gibbs.blockMap_apply, Matrix.mul_apply]
    rfl
  refine ⟨fun k => Matrix.of fun a i => R k (i, a), fun X => ?_⟩
  ext i j
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, conjTranspose_apply,
    Matrix.of_apply]
  rw [Finset.sum_comm (s := univ (α := ι × ι))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show Matrix.single a b (X a b) = X a b • Matrix.single a b (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, hq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul]
  ring

end Kraus

/-! ### The square root of the Gibbs state -/

section Root
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (D : Gibbs.Energy ι)

theorem eval_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Gibbs.State ι) (f : ℝ → ℝ) :
    (ρ.eval f).IsHermitian := by
  unfold Matrix.IsHermitian Gibbs.State.eval
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  congr 3
  funext i
  simp

theorem eval_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Gibbs.State ι) (f g : ℝ → ℝ) :
    ρ.eval f * ρ.eval g = ρ.eval fun x => f x * g x := by
  unfold Gibbs.State.eval
  calc _ = ρ.U * diagonal (fun i => (f (ρ.p i) : ℂ)) * (ρ.Uᴴ * ρ.U) *
        diagonal (fun i => (g (ρ.p i) : ℂ)) * ρ.Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [ρ.star_mul_U, mul_one, Matrix.mul_assoc ρ.U, diagonal_mul_diagonal]
      simp only [Complex.ofReal_mul]

theorem eval_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Gibbs.State ι) {f g : ℝ → ℝ}
    (h : ∀ i, f (ρ.p i) = g (ρ.p i)) : ρ.eval f = ρ.eval g := by
  unfold Gibbs.State.eval
  simp only [h]

theorem root_isHermitian : (gibbsRoot D).IsHermitian := eval_isHermitian _ _

theorem root_mul_root : gibbsRoot D * gibbsRoot D = D.gibbs.mat := by
  rw [gibbsRoot, eval_mul]
  exact eval_congr _ fun i => Real.mul_self_sqrt (D.gibbs.pos i)

/-- The fourth root of the Gibbs state. -/
def quarter : Gibbs.Op ι := D.gibbs.eval fun x => √√x

theorem quarter_isHermitian : (quarter D).IsHermitian := eval_isHermitian _ _

theorem quarter_mul_quarter : quarter D * quarter D = gibbsRoot D := by
  rw [quarter, eval_mul, gibbsRoot]
  exact eval_congr _ fun i => Real.mul_self_sqrt (Real.sqrt_nonneg _)

/-- The inverse of `√ρ`. -/
def rootInv : Gibbs.Op ι := D.gibbs.eval fun x => (√x)⁻¹

theorem root_mul_inv : gibbsRoot D * rootInv D = 1 := by
  rw [gibbsRoot, rootInv, eval_mul, eval_congr (g := fun _ => 1)]
  · unfold Gibbs.State.eval
    simp
  · exact fun i => mul_inv_cancel₀ (Real.sqrt_pos.mpr (D.faithful i)).ne'

theorem inv_mul_root : rootInv D * gibbsRoot D = 1 := by
  have h := congrArg conjTranspose (root_mul_inv D)
  rwa [conjTranspose_mul, (root_isHermitian D).eq, rootInv, (eval_isHermitian _ _).eq,
    conjTranspose_one] at h

/-- The square root in the Gibbs library is not normalized. -/
theorem root_eq : D.root = (√D.Z : ℂ) • gibbsRoot D := by
  have hZ : (0 : ℝ) < √D.Z := Real.sqrt_pos.mpr D.Z_pos
  unfold Gibbs.Energy.root Gibbs.Energy.fromBasis gibbsRoot Gibbs.State.eval Gibbs.CKG.W
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  congr 3
  funext i
  simp only [Gibbs.CKG.w, Pi.smul_apply, smul_eq_mul]
  rw [← Complex.ofReal_mul]
  congr 1
  change _ = √D.Z * √(Real.exp (-D.E i) / D.Z)
  rw [Real.sqrt_div (Real.exp_pos _).le, mul_div_cancel₀ _ hZ.ne', Real.exp_half]

theorem kms_root (A B : Gibbs.Op ι) :
    Gibbs.kms D.root A B = (D.Z : ℂ) * trace (gibbsRoot D * Aᴴ * gibbsRoot D * B) := by
  have hZ : (√D.Z : ℂ) * (√D.Z : ℂ) = (D.Z : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt D.Z_pos.le]
  rw [Gibbs.kms, root_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [← mul_assoc, hZ]
  congr 1
  rw [← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Symmetry of the generator for the form `(X, Y)_s`. -/
theorem generator_symm {κ : Type*} [Fintype κ] {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian)
    (A B : Gibbs.Op ι) :
    trace (gibbsRoot D * Aᴴ * gibbsRoot D * Gibbs.CKG.generator D P B) =
      trace (gibbsRoot D * (Gibbs.CKG.generator D P A)ᴴ * gibbsRoot D * B) := by
  have h := Gibbs.CKG.balance D P hP A B
  rw [kms_root, kms_root] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr D.Z_pos.ne') h

end Root

end BiasBound

/-! ### Thermal maps -/

/-- The properties of `Q = 𝒬_t` that are used below: a Kraus form, `Q(1) = 1`, and self-adjointness for the
form `(X, Y)_s = Tr (S X S Y)`. -/
structure ThermalMap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (D : Gibbs.Energy ι)
    (Q : Gibbs.Generator ι) : Prop where
  kraus : ∃ V : ι × ι → Gibbs.Op ι, ∀ X, Q X = ∑ j, (V j)ᴴ * X * V j
  unital : Q 1 = 1
  symm : ∀ X Y, trace (gibbsRoot D * X * gibbsRoot D * Q Y) = trace (gibbsRoot D * Q X * gibbsRoot D * Y)

section Thermal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {D : Gibbs.Energy ι} {Q : Gibbs.Generator ι}

open BiasBound

namespace BiasBound

omit [Nonempty ι] in
/-- The exponential series under a linear functional. -/
theorem hasSum_trace_flow (L : Gibbs.Generator ι) (t : ℝ) (C E X : Gibbs.Op ι) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * trace (C * (((t : ℂ) • L) ^ n) X * E))
      (trace (C * Gibbs.flow L t X * E)) := by
  let T : Gibbs.Op ι →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun Y => trace (C * Y * E)
      map_add' := fun Y Z => by rw [Matrix.mul_add, Matrix.add_mul, trace_add]
      map_smul' := fun z Y => by rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, RingHom.id_apply] }
  have h := T.hasSum (Gibbs.exp_apply_hasSum ((t : ℂ) • L) X)
  simp only [map_smul, smul_eq_mul] at h
  exact h

theorem flow_symm {κ : Type*} [Fintype κ] {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian) (t : ℝ)
    (A B : Gibbs.Op ι) :
    trace (gibbsRoot D * Aᴴ * gibbsRoot D * Gibbs.flow (Gibbs.CKG.generator D P) t B) =
      trace (gibbsRoot D * (Gibbs.flow (Gibbs.CKG.generator D P) t A)ᴴ * gibbsRoot D * B) := by
  have hS : (gibbsRoot D)ᴴ = gibbsRoot D := (root_isHermitian D).eq
  have h1 (A B : Gibbs.Op ι) :
      trace (gibbsRoot D * Aᴴ * gibbsRoot D * ((t : ℂ) • Gibbs.CKG.generator D P) B) =
      trace (gibbsRoot D * (((t : ℂ) • Gibbs.CKG.generator D P) A)ᴴ * gibbsRoot D * B) := by
    simp only [ContinuousLinearMap.smul_apply, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, Complex.star_def, Complex.conj_ofReal]
    rw [generator_symm D hP]
  have h2 := hasSum_trace_flow (Gibbs.CKG.generator D P) t (gibbsRoot D * Aᴴ * gibbsRoot D) 1 B
  have h3 := (hasSum_trace_flow (Gibbs.CKG.generator D P) t (Bᴴ * gibbsRoot D) (gibbsRoot D) A).star
  generalize (t : ℂ) • Gibbs.CKG.generator D P = M at h1 h2 h3
  have pw (n : ℕ) (A B : Gibbs.Op ι) : trace (gibbsRoot D * Aᴴ * gibbsRoot D * (M ^ n) B) =
      trace (gibbsRoot D * ((M ^ n) A)ᴴ * gibbsRoot D * B) := by
    induction n generalizing A B with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, h1, ih, ← ContinuousLinearMap.mul_apply, ← pow_succ,
        pow_succ']
  have flip (X : Gibbs.Op ι) : star (trace (Bᴴ * gibbsRoot D * X * gibbsRoot D)) =
      trace (gibbsRoot D * Xᴴ * gibbsRoot D * B) := by
    rw [← trace_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hS, Matrix.mul_assoc]
  simp only [Matrix.mul_one, pw] at h2
  simp only [star_mul', star_inv₀, star_natCast, flip] at h3
  exact h2.unique h3

end BiasBound

theorem ThermalMap.star (h : ThermalMap D Q) (X : Gibbs.Op ι) : Q Xᴴ = (Q X)ᴴ := by
  obtain ⟨V, hV⟩ := h.kraus
  simp only [hV, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The maps `𝒬_t` have these properties. -/
theorem thermalMap_flow {κ : Type*} [Fintype κ] {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian) {t : ℝ}
    (ht : 0 ≤ t) :
    ThermalMap D (Gibbs.flow (Gibbs.CKG.generator D P) t) := by
  have hk := exists_kraus (Gibbs.CKG.completely_positive D P (κ := ι) ht)
  refine ⟨hk, Gibbs.flow_unital _ (Gibbs.CKG.unital D P) t, fun X Y => ?_⟩
  have h := flow_symm (D := D) hP t Xᴴ Y
  obtain ⟨V, hV⟩ := hk
  rw [conjTranspose_conjTranspose] at h
  rw [h]
  congr 4
  simp only [hV, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem thermalMap_one : ThermalMap D 1 := by
  have h := thermalMap_flow (D := D) (P := fun _ : Fin 0 => (1 : Gibbs.Op ι)) (fun _ => isHermitian_one)
    le_rfl
  rwa [Gibbs.flow_zero] at h

/-- `‖Q(X)‖ ≤ ‖X‖`. -/
theorem ThermalMap.norm_apply_le (h : ThermalMap D Q) (X : Gibbs.Op ι) : ‖Q X‖ ≤ ‖X‖ := by
  obtain ⟨V, hV⟩ := h.kraus
  have h1 : ‖Gibbs.column V‖ ^ 2 = 1 := by
    rw [Gibbs.column_norm]
    have := h.unital
    rw [hV] at this
    simp only [Matrix.mul_one] at this
    rw [this, norm_one]
  rw [hV]
  refine (Gibbs.column_cauchy V V X).trans (le_of_eq ?_)
  rw [mul_right_comm, ← sq, h1, one_mul]

/-- **Eq. (11).** `Φ(S X S) = S Q(X) S`. -/
theorem ThermalMap.onStates_root (h : ThermalMap D Q) (X : Gibbs.Op ι) :
    onStates Q (gibbsRoot D * X * gibbsRoot D) = gibbsRoot D * Q X * gibbsRoot D := by
  refine eq_of_trace_mul fun Y => ?_
  rw [trace_onStates_mul, h.symm]

/-! ### Monotonicity of the form -/

namespace BiasBound

/-- A bounded sequence with `a n ^ 2 ≤ a 0 * a (2 n)` does not grow in the first step. -/
theorem le_of_sq_le_mul {a : ℕ → ℝ} {M : ℝ} (h0 : 0 ≤ a 0) (h : ∀ n, a n ^ 2 ≤ a 0 * a (2 * n))
    (hM : ∀ n, a n ≤ M) : a 1 ≤ a 0 := by
  by_contra hlt
  push Not at hlt
  rcases h0.eq_or_lt with h00 | hpos
  · have h1 := h 1
    rw [← h00, zero_mul] at h1
    nlinarith
  · have hr : 1 < a 1 / a 0 := (one_lt_div hpos).mpr hlt
    have hk (k : ℕ) : a 0 * (a 1 / a 0) ^ 2 ^ k ≤ a (2 ^ k) := by
      induction k with
      | zero => rw [pow_zero, pow_one, mul_div_cancel₀ _ hpos.ne']
      | succ k ih =>
        have h1 := h (2 ^ k)
        have h2 : (a 0 * (a 1 / a 0) ^ 2 ^ k) ^ 2 ≤ a (2 ^ k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih 2
        have h3 : a 0 * (a 0 * (a 1 / a 0) ^ 2 ^ (k + 1)) ≤ a 0 * a (2 ^ (k + 1)) := by
          rw [pow_succ 2 k, mul_comm (2 ^ k) 2] at *
          calc _ = (a 0 * (a 1 / a 0) ^ 2 ^ k) ^ 2 := by rw [mul_comm 2 (2 ^ k), pow_mul]; ring
            _ ≤ _ := h2.trans h1
        exact le_of_mul_le_mul_left h3 hpos
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / a 0) hr
    have h1 : (a 1 / a 0) ^ n ≤ (a 1 / a 0) ^ 2 ^ n := pow_le_pow_right₀ hr.le Nat.lt_two_pow_self.le
    have h2 := (hk n).trans (hM _)
    have h3 : M < a 0 * (a 1 / a 0) ^ n := by
      rwa [div_lt_iff₀ hpos, mul_comm] at hn
    nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]

theorem trace_form_eq (X Y : Gibbs.Op ι) : trace (gibbsRoot D * X * gibbsRoot D * Y) =
    trace ((quarter D * X * quarter D) * (quarter D * Y * quarter D)) := by
  rw [← quarter_mul_quarter, Matrix.mul_assoc (quarter D), Matrix.mul_assoc (quarter D),
    Matrix.mul_assoc (quarter D), trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem quarter_sq {X : Gibbs.Op ι} (hX : X.IsHermitian) :
    matHsNorm (quarter D * X * quarter D) ^ 2 = (trace (gibbsRoot D * X * gibbsRoot D * X)).re := by
  rw [matHsNorm_sq, matHsNormSq, matInner, trace_form_eq]
  simp only [conjTranspose_mul, (quarter_isHermitian D).eq, hX.eq, Matrix.mul_assoc]

theorem form_self_nonneg {X : Gibbs.Op ι} (hX : X.IsHermitian) :
    0 ≤ (trace (gibbsRoot D * X * gibbsRoot D * X)).re := by
  rw [← quarter_sq hX]
  positivity

/-- The Cauchy--Schwarz inequality for the form `(X, Y)_s`. -/
theorem form_sq_le {X Y : Gibbs.Op ι} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (trace (gibbsRoot D * X * gibbsRoot D * Y)).re ^ 2 ≤
      (trace (gibbsRoot D * X * gibbsRoot D * X)).re * (trace (gibbsRoot D * Y * gibbsRoot D * Y)).re := by
  rw [← quarter_sq hX, ← quarter_sq hY, ← mul_pow, trace_form_eq]
  refine sq_le_sq' ?_ ?_
  · exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_trace_mul_le_hsNorm _ _))).1
  · exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_trace_mul_le_hsNorm _ _))).2

theorem isHermitian_apply (h : ThermalMap D Q) {X : Gibbs.Op ι} (hX : X.IsHermitian) :
    (Q X).IsHermitian := by
  rw [Matrix.IsHermitian, ← h.star, hX.eq]

theorem isHermitian_pow (h : ThermalMap D Q) {X : Gibbs.Op ι} (hX : X.IsHermitian) (n : ℕ) :
    ((Q ^ n) X).IsHermitian := by
  induction n with
  | zero => simpa using hX
  | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply]; exact isHermitian_apply h ih

theorem symm_pow (h : ThermalMap D Q) (n : ℕ) (X Y : Gibbs.Op ι) :
    trace (gibbsRoot D * X * gibbsRoot D * (Q ^ n) Y) =
      trace (gibbsRoot D * (Q ^ n) X * gibbsRoot D * Y) := by
  induction n generalizing X Y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, h.symm, ih, ← ContinuousLinearMap.mul_apply, ← pow_succ,
      pow_succ']

theorem norm_pow_apply_le (h : ThermalMap D Q) (n : ℕ) (X : Gibbs.Op ι) : ‖(Q ^ n) X‖ ≤ ‖X‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply]; exact (h.norm_apply_le _).trans ih

end BiasBound

/-- `(F, Q F)_s ≤ (F, F)_s`. -/
theorem ThermalMap.overlap_le (h : ThermalMap D Q) {F : Gibbs.Op ι} (hF : F.IsHermitian) :
    overlap D Q F ≤ overlap D 1 F := by
  have key := le_of_sq_le_mul
    (a := fun n => (trace (gibbsRoot D * F * gibbsRoot D * (Q ^ n) F)).re)
    (M := matHsNorm (gibbsRoot D * F * gibbsRoot D) * (‖F‖ * matHsNorm (1 : Gibbs.Op ι)))
    (by simpa using form_self_nonneg (D := D) hF) ?_ ?_
  · simpa [overlap] using key
  · intro n
    have h1 := form_sq_le (D := D) hF (isHermitian_pow h hF n)
    rw [← symm_pow h, ← ContinuousLinearMap.mul_apply, ← pow_add, ← two_mul] at h1
    simpa using h1
  · intro n
    refine (Complex.re_le_norm _).trans ((norm_trace_mul_le_hsNorm _ _).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (matHsNorm_nonneg _)
    have h1 := matHsNorm_mul_le_opNorm_mul_hsNorm ((Q ^ n) F) (1 : Gibbs.Op ι)
    rw [Matrix.mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (norm_pow_apply_le h n F) (matHsNorm_nonneg _))

/-- `1 - (F, 𝒬_t F)_s` is nondecreasing in `t ≥ 0`. -/
theorem overlap_flow_antitone {κ : Type*} [Fintype κ] {P : κ → Gibbs.Op ι}
    (hP : ∀ k, (P k).IsHermitian) {F : Gibbs.Op ι} (hF : F.IsHermitian) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    overlap D (Gibbs.flow (Gibbs.CKG.generator D P) t) F ≤
      overlap D (Gibbs.flow (Gibbs.CKG.generator D P) s) F := by
  have h2 := thermalMap_flow (D := D) hP (show 0 ≤ s / 2 by linarith)
  have h3 := thermalMap_flow (D := D) hP (show 0 ≤ t - s by linarith)
  have h4 := h3.overlap_le (isHermitian_apply h2 hF)
  unfold overlap at h4 ⊢
  rw [ContinuousLinearMap.one_apply, ← h2.symm, ← h2.symm, ← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← Gibbs.flow_add, ← Gibbs.flow_add,
    ← Gibbs.flow_add] at h4
  convert h4 using 5 <;> ring_nf

/-- The largest error `‖𝒬_t(O) - μ‖` over all initial states does not increase in time. -/
theorem norm_flow_sub_antitone {κ : Type*} [Fintype κ] {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian)
    (O : Gibbs.Op ι) (μ : ℂ) {s t : ℝ} (hst : s ≤ t) :
    ‖Gibbs.flow (Gibbs.CKG.generator D P) t O - μ • 1‖ ≤
      ‖Gibbs.flow (Gibbs.CKG.generator D P) s O - μ • 1‖ := by
  have h := (thermalMap_flow (D := D) hP (show 0 ≤ t - s by linarith))
  have h1 := h.norm_apply_le (Gibbs.flow (Gibbs.CKG.generator D P) s O - μ • 1)
  rwa [map_sub, map_smul, h.unital, ← ContinuousLinearMap.mul_apply, ← Gibbs.flow_add, sub_add_cancel] at h1

end Thermal

/-! ### The weights and the states of a measurement -/

namespace Measurement
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] (ℳ : Measurement ι I 𝒜)
  (D : Gibbs.Energy ι) {Q : Gibbs.Generator ι} {κ : Type*} [Fintype κ] {P : κ → Gibbs.Op ι}

open BiasBound

theorem posSemidef_root_mul (z : I → 𝒜) : (gibbsRoot D * ℳ.M z * gibbsRoot D).PosSemidef := by
  have h := (ℳ.psd z).conjTranspose_mul_mul_same (gibbsRoot D)
  rwa [(root_isHermitian D).eq] at h

theorem ofReal_law (z : I → 𝒜) : (ℳ.law D z : ℂ) = trace (gibbsRoot D * ℳ.M z * gibbsRoot D) := by
  have h1 : trace (gibbsRoot D * ℳ.M z * gibbsRoot D) = trace (D.gibbs.mat * ℳ.M z) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, root_mul_root]
  have h2 := (Complex.nonneg_iff.mp (ℳ.posSemidef_root_mul D z).trace_nonneg).2
  rw [h1] at h2 ⊢
  exact Complex.ext rfl (by simpa using h2)

theorem law_nonneg (z : I → 𝒜) : 0 ≤ ℳ.law D z := by
  have h := (ℳ.posSemidef_root_mul D z).trace_nonneg
  rw [← ofReal_law] at h
  exact_mod_cast h

/-- The weights `π_z` have sum one. -/
theorem sum_law : ∑ z, ℳ.law D z = 1 := by
  have h : ((∑ z, ℳ.law D z : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    simp only [ofReal_law]
    rw [← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, ℳ.sum_eq, Matrix.mul_one, root_mul_root,
      D.gibbs.trace_mat]
  exact_mod_cast h

/-- `π_z σ_z = S M_z S`, also for a label of weight zero. -/
theorem law_smul_branch (z : I → 𝒜) :
    (ℳ.law D z : ℂ) • ℳ.branch D z = gibbsRoot D * ℳ.M z * gibbsRoot D := by
  rcases eq_or_ne (ℳ.law D z) 0 with h | h
  · have h1 : trace (gibbsRoot D * ℳ.M z * gibbsRoot D) = 0 := by rw [← ofReal_law, h, Complex.ofReal_zero]
    rw [h, Complex.ofReal_zero, zero_smul, (ℳ.posSemidef_root_mul D z).trace_eq_zero_iff.mp h1]
  · rw [branch, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h), one_smul]

/-- **Eq. (1).** The Gibbs state is the mixture `∑ π_z σ_z`. -/
theorem sum_law_smul_branch : ∑ z, (ℳ.law D z : ℂ) • ℳ.branch D z = D.gibbs.mat := by
  simp only [law_smul_branch]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ℳ.sum_eq, Matrix.mul_one, root_mul_root]

theorem branch_posSemidef (z : I → 𝒜) : (ℳ.branch D z).PosSemidef := by
  have h := (ℳ.posSemidef_root_mul D z).smul (α := ℂ) (a := ((ℳ.law D z : ℂ))⁻¹) ?_
  · exact h
  · rw [← Complex.ofReal_inv]
    exact_mod_cast inv_nonneg.mpr (ℳ.law_nonneg D z)

theorem trace_branch {z : I → 𝒜} (hz : 0 < ℳ.law D z) : trace (ℳ.branch D z) = 1 := by
  rw [branch, trace_smul, ← ofReal_law, smul_eq_mul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hz.ne')]

/-- **Eq. (1).** `Tr (ρ O) = E_π Tr (σ_z O)`. -/
theorem trace_gibbs_mul (O : Gibbs.Op ι) :
    trace (D.gibbs.mat * O) = ∑ z, (ℳ.law D z : ℂ) * trace (ℳ.branch D z * O) := by
  rw [← ℳ.sum_law_smul_branch D, Finset.sum_mul, trace_sum]
  exact sum_congr rfl fun z _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul]

/-- **Eq. (1)** for the real parts. -/
theorem gibbs_mean_eq (O : Gibbs.Op ι) :
    (trace (D.gibbs.mat * O)).re = mean (ℳ.law D) fun z => (trace (ℳ.branch D z * O)).re := by
  rw [ℳ.trace_gibbs_mul D, Complex.re_sum]
  exact sum_congr rfl fun z _ => by rw [Complex.re_ofReal_mul]

omit [Nonempty ι] in
theorem obs_isHermitian (f : (I → 𝒜) → ℝ) : (ℳ.obs f).IsHermitian := by
  rw [Matrix.IsHermitian, obs, conjTranspose_sum]
  exact sum_congr rfl fun z _ => by
    rw [conjTranspose_smul, (ℳ.psd z).isHermitian.eq, Complex.star_def, Complex.conj_ofReal]

/-- `Tr (ρ ∑ f(z) M_z) = E_π f`. -/
theorem trace_gibbs_obs (f : (I → 𝒜) → ℝ) :
    trace (gibbsRoot D * ℳ.obs f * gibbsRoot D) = (mean (ℳ.law D) f : ℂ) := by
  simp only [obs, Finset.mul_sum, Finset.sum_mul, trace_sum, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    ← ofReal_law, mean, Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul]
  exact sum_congr rfl fun z _ => mul_comm _ _

omit ℳ in
/-- **Eq. (13), converse.** Every decomposition of the Gibbs state into states with positive weights comes
from a measurement. -/
theorem exists_of_decomposition {p : (I → 𝒜) → ℝ} {σ : (I → 𝒜) → Gibbs.Op ι}
    (hp : ∀ z, 0 < p z) (hσ : ∀ z, (σ z).PosSemidef) (htr : ∀ z, trace (σ z) = 1)
    (hsum : ∑ z, (p z : ℂ) • σ z = D.gibbs.mat) :
    ∃ ℳ : Measurement ι I 𝒜, (∀ z, ℳ.law D z = p z) ∧ ∀ z, ℳ.branch D z = σ z := by
  have hinv : (rootInv D)ᴴ = rootInv D := (eval_isHermitian _ _).eq
  let ℳ : Measurement ι I 𝒜 :=
    { M := fun z => rootInv D * ((p z : ℂ) • σ z) * rootInv D
      psd := fun z => by
        have h0 : (0 : ℂ) ≤ p z := by exact_mod_cast (hp z).le
        have h := ((hσ z).smul h0).conjTranspose_mul_mul_same (rootInv D)
        rwa [hinv] at h
      sum_eq := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, ← root_mul_root, ← Matrix.mul_assoc, inv_mul_root,
          Matrix.one_mul, root_mul_inv] }
  have h1 (z : I → 𝒜) : gibbsRoot D * ℳ.M z * gibbsRoot D = (p z : ℂ) • σ z := by
    change gibbsRoot D * (rootInv D * ((p z : ℂ) • σ z) * rootInv D) * gibbsRoot D = _
    rw [Matrix.mul_assoc (rootInv D), ← Matrix.mul_assoc (gibbsRoot D), root_mul_inv, Matrix.one_mul,
      Matrix.mul_assoc, inv_mul_root, Matrix.mul_one]
  have h2 (z : I → 𝒜) : ℳ.law D z = p z := by
    have h := ℳ.ofReal_law D z
    rw [h1, trace_smul, htr, smul_eq_mul, mul_one] at h
    exact_mod_cast h
  refine ⟨ℳ, h2, fun z => ?_⟩
  rw [branch, h1, h2, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hp z).ne'), one_smul]

/-! ### The second transition -/

/-- **The lower route in Fig. 1**: the probability `Tr (M_y Φ(σ_z))` of reading the label `y` after the
evolution of the state `σ_z`. -/
def quantumStep (Q : Gibbs.Generator ι) (z y : I → 𝒜) : ℝ := (trace (ℳ.M y * onStates Q (ℳ.branch D z))).re

theorem law_mul_quantumStep (h : ThermalMap D Q) (z y : I → 𝒜) :
    ℳ.law D z * ℳ.quantumStep D Q z y =
      (trace (gibbsRoot D * Q (ℳ.M z) * gibbsRoot D * ℳ.M y)).re := by
  rw [quantumStep, trace_mul_comm, trace_onStates_mul, ← Complex.re_ofReal_mul, ← smul_eq_mul, ← trace_smul,
    ← Matrix.smul_mul, law_smul_branch, h.symm]

/-- The second transition satisfies detailed balance for `π`. -/
theorem quantumStep_reversible (h : ThermalMap D Q) (z y : I → 𝒜) :
    ℳ.law D z * ℳ.quantumStep D Q z y = ℳ.law D y * ℳ.quantumStep D Q y z := by
  rw [law_mul_quantumStep ℳ D h, law_mul_quantumStep ℳ D h, ← h.symm]
  congr 1
  rw [Matrix.mul_assoc (gibbsRoot D * ℳ.M z), trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem quantumStep_nonneg (h : ThermalMap D Q) (z y : I → 𝒜) : 0 ≤ ℳ.quantumStep D Q z y := by
  obtain ⟨V, hV⟩ := h.kraus
  rw [quantumStep, trace_mul_comm, trace_onStates_mul]
  have h1 : (Q (ℳ.M y)).PosSemidef := by
    rw [hV]
    exact posSemidef_sum _ fun j _ => (ℳ.psd y).conjTranspose_mul_mul_same _
  obtain ⟨R, hR⟩ := Gibbs.CKG.psd_factor h1
  rw [hR, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp ((ℳ.branch_posSemidef D z).mul_mul_conjTranspose_same R).trace_nonneg).1

theorem sum_quantumStep (h : ThermalMap D Q) {z : I → 𝒜} (hz : 0 < ℳ.law D z) :
    ∑ y, ℳ.quantumStep D Q z y = 1 := by
  simp only [quantumStep]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ℳ.sum_eq, trace_mul_comm, trace_onStates_mul,
    h.unital, Matrix.mul_one, trace_branch ℳ D hz, Complex.one_re]

/-- The second transition preserves `π`. -/
theorem sum_law_mul_quantumStep (h : ThermalMap D Q) (y : I → 𝒜) :
    ∑ z, ℳ.law D z * ℳ.quantumStep D Q z y = ℳ.law D y := by
  simp only [law_mul_quantumStep ℳ D h]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum,
    ℳ.sum_eq, h.unital, Matrix.mul_one, root_mul_root, law]

theorem sum_mul_quantumStep (h : ThermalMap D Q) (f : (I → 𝒜) → ℝ) :
    ∑ z, ∑ y, ℳ.law D z * ℳ.quantumStep D Q z y * (f z * f y) = overlap D Q (ℳ.obs f) := by
  rw [overlap, h.symm]
  simp only [law_mul_quantumStep ℳ D h, obs, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, trace_sum,
    Complex.re_sum, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

/-- **Eq. (15), second identity** for a general function: for `z ∼ π` and `y` drawn by the second transition,
`½ E (f(y) - f(z))² = E_π f² - (F, Q F)_s`. -/
theorem half_mean_sq_quantumStep (h : ThermalMap D Q) (f : (I → 𝒜) → ℝ) :
    1 / 2 * ∑ z, ∑ y, ℳ.law D z * ℳ.quantumStep D Q z y * (f y - f z) ^ 2 =
      mean (ℳ.law D) (fun z => f z ^ 2) - overlap D Q (ℳ.obs f) := by
  have h1 : ∑ z, ∑ y, ℳ.law D z * ℳ.quantumStep D Q z y * f y ^ 2 =
      mean (ℳ.law D) (fun z => f z ^ 2) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_law_mul_quantumStep ℳ D h, mean]
  have h2 : ∑ z, ∑ y, ℳ.law D z * ℳ.quantumStep D Q z y * f z ^ 2 =
      mean (ℳ.law D) (fun z => f z ^ 2) := by
    refine sum_congr rfl fun z _ => ?_
    have h2 := congrArg (· * f z ^ 2) (sum_law_mul_quantumStep ℳ D h z)
    simp only [Finset.sum_mul] at h2
    rw [← h2]
    exact sum_congr rfl fun y _ => by rw [quantumStep_reversible ℳ D h]
  have h3 := sum_mul_quantumStep ℳ D h f
  have h4 : ∑ z, ∑ y, ℳ.law D z * ℳ.quantumStep D Q z y * (f y - f z) ^ 2 =
      ∑ z, ∑ y, ℳ.law D z * ℳ.quantumStep D Q z y * f y ^ 2 +
      ∑ z, ∑ y, ℳ.law D z * ℳ.quantumStep D Q z y * f z ^ 2 -
      2 * ∑ z, ∑ y, ℳ.law D z * ℳ.quantumStep D Q z y * (f z * f y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [h4, h1, h2, h3]
  ring

/-- **Eq. (15), second identity.** Start at `z ∼ π`, evolve `σ_z` for the time `t` and read a new label `y`.
For `E_π f² = 1` the mean squared change `½ E (f(y) - f(z))²` is `1 - (F, 𝒬_t F)_s`. -/
theorem half_mean_sq_evolve (hP : ∀ k, (P k).IsHermitian) {t : ℝ} (ht : 0 ≤ t) {f : (I → 𝒜) → ℝ}
    (hf : mean (ℳ.law D) (fun z => f z ^ 2) = 1) :
    1 / 2 * ∑ z, ∑ y, ℳ.law D z *
        ℳ.quantumStep D (Gibbs.flow (Gibbs.CKG.generator D P) t) z y * (f y - f z) ^ 2 =
      1 - overlap D (Gibbs.flow (Gibbs.CKG.generator D P) t) (ℳ.obs f) := by
  rw [ℳ.half_mean_sq_quantumStep D (thermalMap_flow hP ht), hf]

/-- `1 - (F, 𝒬_t F)_s` is nondecreasing in `t ≥ 0`. -/
theorem monotoneOn_one_sub_overlap (hP : ∀ k, (P k).IsHermitian) (f : (I → 𝒜) → ℝ) :
    MonotoneOn (fun t => 1 - overlap D (Gibbs.flow (Gibbs.CKG.generator D P) t) (ℳ.obs f)) (Set.Ici 0) :=
  fun _ hs _ _ hst => sub_le_sub_left (overlap_flow_antitone hP (ℳ.obs_isHermitian f) hs hst) _

end Measurement

/-! ### The trace distance of two sums of squares -/

namespace BiasBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace distance of two sums of squares. -/
theorem trNorm_gram_sub_le {κ : Type*} [Fintype κ] (A B : κ → Gibbs.Op ι)
    (hA : (trace (∑ k, (A k)ᴴ * A k)).re ≤ 1) (hB : (trace (∑ k, (B k)ᴴ * B k)).re ≤ 1) :
    trNorm (∑ k, (A k)ᴴ * A k - ∑ k, (B k)ᴴ * B k) ≤
      2 * √((trace (∑ k, (A k - B k)ᴴ * (A k - B k))).re) := by
  have hs (F : κ → Gibbs.Op ι) : matHsNorm (Gibbs.column F) = √((trace (∑ k, (F k)ᴴ * F k)).re) := by
    rw [matHsNorm, matHsNormSq, matInner, Gibbs.column_product]
  have h1 (F : κ → Gibbs.Op ι) (hF : (trace (∑ k, (F k)ᴴ * F k)).re ≤ 1) :
      matHsNorm (Gibbs.column F) ≤ 1 := by rw [hs]; exact Real.sqrt_le_one.mpr hF
  have hsub : Gibbs.column (fun k => A k - B k) = Gibbs.column A - Gibbs.column B := by
    ext p j
    rfl
  rw [← hs, hsub, ← Gibbs.column_product, ← Gibbs.column_product]
  refine trNorm_le_of_forall_unitary fun U hU => ?_
  have hU' : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : U * ((Gibbs.column A)ᴴ * Gibbs.column A - (Gibbs.column B)ᴴ * Gibbs.column B) =
      (Gibbs.column A * Uᴴ)ᴴ * (Gibbs.column A - Gibbs.column B) +
        U * ((Gibbs.column A - Gibbs.column B)ᴴ * Gibbs.column B) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  rw [h2, trace_add]
  refine (norm_add_le _ _).trans ?_
  rw [two_mul]
  refine add_le_add ?_ ?_
  · refine (norm_trace_mul_le_hsNorm _ _).trans ?_
    rw [matHsNorm_conjTranspose, matHsNorm_mul_unitary_right hU']
    exact mul_le_of_le_one_left (matHsNorm_nonneg _) (h1 A hA)
  · rw [trace_mul_comm, Matrix.mul_assoc]
    refine (norm_trace_mul_le_hsNorm _ _).trans ?_
    rw [matHsNorm_conjTranspose, matHsNorm_mul_unitary_right hU]
    exact mul_le_of_le_one_right (matHsNorm_nonneg _) (h1 B hB)

omit [DecidableEq ι] in
theorem gram_sub_eq {κ : Type*} [Fintype κ] (A B : κ → Gibbs.Op ι) :
    ∑ k, (A k - B k)ᴴ * (A k - B k) =
      ∑ k, (A k)ᴴ * A k + ∑ k, (B k)ᴴ * B k - ∑ k, (A k)ᴴ * B k - (∑ k, (A k)ᴴ * B k)ᴴ := by
  rw [conjTranspose_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub]
  abel

end BiasBound

/-! ### Lemma 1 -/

namespace Measurement
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] (ℳ : Measurement ι I 𝒜)
  (D : Gibbs.Energy ι) {Q : Gibbs.Generator ι} {κ : Type*} [Fintype κ] {P : κ → Gibbs.Op ι}

open BiasBound

/-- The state `ω = ∑ π_z f(z)² σ_z` of the proof of Lemma 1. -/
def tilt (f : (I → 𝒜) → ℝ) : Gibbs.Op ι := ∑ z, ((ℳ.law D z * f z ^ 2 : ℝ) : ℂ) • ℳ.branch D z

theorem tilt_eq (f : (I → 𝒜) → ℝ) :
    ℳ.tilt D f = gibbsRoot D * ℳ.obs (fun z => f z ^ 2) * gibbsRoot D := by
  simp only [tilt, obs, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [Complex.ofReal_mul, mul_comm, ← smul_smul, law_smul_branch]

omit [Nonempty ι] in
/-- `F² ≤ ∑ f(z)² M_z` for `F = ∑ f(z) M_z`. -/
theorem obs_mul_obs_le (f : (I → 𝒜) → ℝ) :
    (ℳ.obs (fun z => f z ^ 2) - ℳ.obs f * ℳ.obs f).PosSemidef := by
  choose R hR using fun z => Gibbs.CKG.psd_factor (ℳ.psd z)
  have hF := (ℳ.obs_isHermitian f).eq
  have h1 : ℳ.obs (fun z => f z ^ 2) - ℳ.obs f * ℳ.obs f =
      ∑ z, (R z * ℳ.obs f - (f z : ℂ) • R z)ᴴ * (R z * ℳ.obs f - (f z : ℂ) • R z) := by
    have h2 (z : I → 𝒜) : (R z * ℳ.obs f - (f z : ℂ) • R z)ᴴ * (R z * ℳ.obs f - (f z : ℂ) • R z) =
        ℳ.obs f * ℳ.M z * ℳ.obs f - ℳ.obs f * ((f z : ℂ) • ℳ.M z) - ((f z : ℂ) • ℳ.M z) * ℳ.obs f +
          ((f z ^ 2 : ℝ) : ℂ) • ℳ.M z := by
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, hF, Complex.star_def, Complex.conj_ofReal,
        hR z]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_sub,
        sq, Complex.ofReal_mul, ← smul_smul]
      abel
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ℳ.sum_eq, Matrix.mul_one]
    change _ = ℳ.obs f * ℳ.obs f - ℳ.obs f * ℳ.obs f - ℳ.obs f * ℳ.obs f + ℳ.obs fun z => f z ^ 2
    abel
  rw [h1]
  exact posSemidef_sum _ fun z _ => posSemidef_conjTranspose_mul_self _

/-- `Tr (F ρ F) ≤ E_π f²`. -/
theorem trace_obs_gibbs_le (f : (I → 𝒜) → ℝ) :
    (trace (ℳ.obs f * D.gibbs.mat * ℳ.obs f)).re ≤ mean (ℳ.law D) fun z => f z ^ 2 := by
  have h1 := (ℳ.obs_mul_obs_le f).conjTranspose_mul_mul_same (gibbsRoot D)
  have h2 := (Complex.nonneg_iff.mp h1.trace_nonneg).1
  rw [(root_isHermitian D).eq, Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re, trace_gibbs_obs,
    Complex.ofReal_re] at h2
  have h3 : trace (ℳ.obs f * D.gibbs.mat * ℳ.obs f) =
      trace (gibbsRoot D * (ℳ.obs f * ℳ.obs f) * gibbsRoot D) := by
    calc _ = trace ((ℳ.obs f * gibbsRoot D) * (gibbsRoot D * ℳ.obs f)) := by
          rw [← root_mul_root]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
  rw [h3]
  linarith

theorem trNorm_onStates_tilt_sub_le (h : ThermalMap D Q) {f : (I → 𝒜) → ℝ}
    (hf : mean (ℳ.law D) (fun z => f z ^ 2) = 1) :
    trNorm (onStates Q (ℳ.tilt D f) - ℳ.obs f * D.gibbs.mat * ℳ.obs f) ≤
      2 * √(2 * (1 - overlap D Q (ℳ.obs f))) := by
  choose R hR using fun z => Gibbs.CKG.psd_factor (ℳ.psd z)
  obtain ⟨V, hV⟩ := h.kraus
  have hS := (root_isHermitian D).eq
  have hF := (ℳ.obs_isHermitian f).eq
  let A : (ι × ι) × (I → 𝒜) → Gibbs.Op ι := fun k => (f k.2 : ℂ) • (R k.2 * V k.1 * gibbsRoot D)
  let B : (ι × ι) × (I → 𝒜) → Gibbs.Op ι := fun k => R k.2 * V k.1 * gibbsRoot D * ℳ.obs f
  have hQ (c : (I → 𝒜) → ℝ) : ∑ j, ∑ z, (c z : ℂ) • ((V j)ᴴ * ℳ.M z * V j) = Q (ℳ.obs c) := by
    rw [hV]
    refine sum_congr rfl fun j _ => ?_
    simp only [obs, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hA : ∑ k, (A k)ᴴ * A k = onStates Q (ℳ.tilt D f) := by
    rw [tilt_eq, h.onStates_root, ← hQ, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
    simp only [A, conjTranspose_smul, conjTranspose_mul, hS, hR z, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, Complex.ofReal_pow, ← sq]
  have hone : Q (ℳ.obs fun _ => 1) = 1 := by
    have : ℳ.obs (fun _ => 1) = 1 := by simp [obs, ℳ.sum_eq]
    rw [this, h.unital]
  have hB : ∑ k, (B k)ᴴ * B k = ℳ.obs f * D.gibbs.mat * ℳ.obs f := by
    have h1 : ∑ k, (B k)ᴴ * B k = ℳ.obs f * (gibbsRoot D * Q (ℳ.obs fun _ => 1) * gibbsRoot D) * ℳ.obs f := by
      rw [← hQ, Fintype.sum_prod_type]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
      simp only [B, conjTranspose_mul, hS, hF, hR z, Complex.ofReal_one, one_smul, Matrix.mul_assoc]
    rw [h1, hone, Matrix.mul_one, root_mul_root]
  have hAB : (trace (∑ k, (A k)ᴴ * B k)) = trace (gibbsRoot D * ℳ.obs f * gibbsRoot D * Q (ℳ.obs f)) := by
    have h1 : ∑ k, (A k)ᴴ * B k = gibbsRoot D * Q (ℳ.obs f) * gibbsRoot D * ℳ.obs f := by
      rw [← hQ, Fintype.sum_prod_type]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
      simp only [A, B, conjTranspose_smul, conjTranspose_mul, hS, hR z, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [h1, h.symm]
  have hmix : trace (∑ k, (A k)ᴴ * A k) = 1 := by
    rw [hA, ← Matrix.mul_one (onStates Q _), trace_onStates_mul, h.unital, Matrix.mul_one, tilt_eq,
      trace_gibbs_obs, hf, Complex.ofReal_one]
  have h1 := trNorm_gram_sub_le A B (by rw [hmix, Complex.one_re])
    (by rw [hB]; exact (ℳ.trace_obs_gibbs_le D f).trans hf.le)
  rw [hA, hB] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
  have h2 := gram_sub_eq A B
  rw [h2, trace_sub, trace_sub, trace_add, trace_conjTranspose, Complex.sub_re, Complex.sub_re,
    Complex.add_re, hmix, hB, hAB, Complex.star_def, Complex.conj_re, Complex.one_re]
  have h3 := (ℳ.trace_obs_gibbs_le D f).trans hf.le
  unfold overlap
  linarith

/-- **Eq. (19)**, for any map `Q` and any real number `μ`. -/
theorem abs_mean_sq_mul_le_add_trNorm {O : Gibbs.Op ι} (hO : ‖O‖ ≤ 1) {μ a : ℝ}
    (ha : ‖Q O - (μ : ℂ) • 1‖ ≤ a) {f : (I → 𝒜) → ℝ} (hf : mean (ℳ.law D) (fun z => f z ^ 2) = 1) :
    |mean (ℳ.law D) fun z => f z ^ 2 * ((trace (ℳ.branch D z * O)).re - μ)| ≤
      a + trNorm (ℳ.tilt D f - onStates Q (ℳ.tilt D f)) := by
  have htr : trace (ℳ.tilt D f) = 1 := by rw [tilt_eq, trace_gibbs_obs, hf, Complex.ofReal_one]
  have hpsd : (ℳ.tilt D f).PosSemidef := by
    refine posSemidef_sum _ fun z _ => (ℳ.branch_posSemidef D z).smul ?_
    exact_mod_cast mul_nonneg (ℳ.law_nonneg D z) (sq_nonneg _)
  have h1 : trNorm (ℳ.tilt D f) = 1 := by rw [trNorm_of_posSemidef hpsd, htr, Complex.one_re]
  have h2 : (mean (ℳ.law D) fun z => f z ^ 2 * ((trace (ℳ.branch D z * O)).re - μ)) =
      (trace (ℳ.tilt D f * O) - μ).re := by
    have h3 : trace (ℳ.tilt D f * O) =
        ∑ z, ((ℳ.law D z * f z ^ 2 : ℝ) : ℂ) * trace (ℳ.branch D z * O) := by
      rw [tilt, Finset.sum_mul, trace_sum]
      exact sum_congr rfl fun z _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
    have h4 : μ = ∑ z, μ * (ℳ.law D z * f z ^ 2) := by
      rw [← Finset.mul_sum]
      exact (mul_one μ).symm.trans (congrArg (μ * ·) hf.symm)
    rw [h3, Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
    simp only [Complex.re_ofReal_mul]
    conv_rhs => rw [h4]
    rw [mean, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  have h3 : trace (ℳ.tilt D f * O) - μ = trace ((Q O - (μ : ℂ) • 1) * ℳ.tilt D f) +
      trace (O * (ℳ.tilt D f - onStates Q (ℳ.tilt D f))) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      htr, trace_mul_comm (Q O), trace_mul_comm O (onStates _ _), trace_onStates_mul, trace_mul_comm O,
      smul_eq_mul, mul_one]
    ring
  rw [h2, h3]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · refine (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_
    rw [h1, mul_one]
    exact ha
  · exact (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans (mul_le_of_le_one_left (trNorm_nonneg _) hO)

/-- **Lemma 1** for any map with the properties of `𝒬_T`. -/
theorem abs_mean_sq_mul_le_of_thermalMap (h : ThermalMap D Q) {O : Gibbs.Op ι} (hO : ‖O‖ ≤ 1) {μ a A : ℝ}
    (ha : ‖Q O - (μ : ℂ) • 1‖ ≤ a) (hA : ℳ.Comparison D Q A) {f : (I → 𝒜) → ℝ}
    (hf : mean (ℳ.law D) (fun z => f z ^ 2) = 1) :
    |mean (ℳ.law D) fun z => f z ^ 2 * ((trace (ℳ.branch D z * O)).re - μ)| ≤
      a + √(32 * A * dirichlet (ℳ.law D) f) := by
  refine (ℳ.abs_mean_sq_mul_le_add_trNorm D hO ha hf).trans (add_le_add le_rfl ?_)
  have h1 := ℳ.trNorm_onStates_tilt_sub_le D h hf
  have h0 := ℳ.trNorm_onStates_tilt_sub_le D (thermalMap_one (D := D)) hf
  have hid : onStates 1 (ℳ.tilt D f) = ℳ.tilt D f :=
    eq_of_trace_mul fun X => by rw [trace_onStates_mul, ContinuousLinearMap.one_apply]
  rw [hid] at h0
  have h2 : √(2 * (1 - overlap D 1 (ℳ.obs f))) ≤ √(2 * (1 - overlap D Q (ℳ.obs f))) :=
    Real.sqrt_le_sqrt (by linarith [h.overlap_le (ℳ.obs_isHermitian f)])
  have h3 : ℳ.tilt D f - onStates Q (ℳ.tilt D f) =
      (ℳ.tilt D f - ℳ.obs f * D.gibbs.mat * ℳ.obs f) +
        (-1 : Gibbs.Op ι) * (onStates Q (ℳ.tilt D f) - ℳ.obs f * D.gibbs.mat * ℳ.obs f) := by
    rw [Matrix.neg_mul, Matrix.one_mul]
    abel
  have h4 : trNorm (ℳ.tilt D f - onStates Q (ℳ.tilt D f)) ≤ 4 * √(2 * (1 - overlap D Q (ℳ.obs f))) := by
    rw [h3]
    refine (trNorm_add_le _ _).trans ?_
    have h5 := trNorm_mul_le_opNorm_mul_trNorm (-1 : Gibbs.Op ι)
      (onStates Q (ℳ.tilt D f) - ℳ.obs f * D.gibbs.mat * ℳ.obs f)
    have h6 : opNorm (-1 : Gibbs.Op ι) = 1 := by
      change ‖(-1 : Gibbs.Op ι)‖ = 1
      rw [norm_neg, norm_one]
    rw [h6, one_mul] at h5
    linarith
  refine h4.trans ?_
  have h5 : (4 : ℝ) = √16 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h5, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith [hA f hf])

/-- The trace distance bound in the proof of Lemma 1. With `ω = ∑ π_z f(z)² σ_z` and `F = ∑ f(z) M_z`,
`‖Φ_t(ω) - F ρ F‖₁ ≤ 2 √(2 (1 - (F, 𝒬_t F)_s))`. -/
theorem trNorm_evolve_tilt_sub_le (hP : ∀ k, (P k).IsHermitian) {t : ℝ} (ht : 0 ≤ t) {f : (I → 𝒜) → ℝ}
    (hf : mean (ℳ.law D) (fun z => f z ^ 2) = 1) :
    trNorm (onStates (Gibbs.flow (Gibbs.CKG.generator D P) t) (ℳ.tilt D f) -
        ℳ.obs f * D.gibbs.mat * ℳ.obs f) ≤
      2 * √(2 * (1 - overlap D (Gibbs.flow (Gibbs.CKG.generator D P) t) (ℳ.obs f))) :=
  ℳ.trNorm_onStates_tilt_sub_le D (thermalMap_flow hP ht) hf

/-- **Lemma 1.** Suppose that `‖𝒬_T(O) - μ‖ ≤ a`, and that Eq. (16) holds at the time `T` with the constant
`A`. Put `g(z) = Tr (σ_z O) - μ`. Then `|E_π f² g| ≤ a + √(32 A 𝒟(f))` for every `f` with `E_π f² = 1`. Here
`μ` can be any real number. -/
theorem abs_mean_sq_mul_le (hP : ∀ k, (P k).IsHermitian) {T : ℝ} (hT : 0 ≤ T) {O : Gibbs.Op ι} (hO : ‖O‖ ≤ 1)
    {μ a A : ℝ} (ha : ‖Gibbs.flow (Gibbs.CKG.generator D P) T O - (μ : ℂ) • 1‖ ≤ a)
    (hA : ℳ.Comparison D (Gibbs.flow (Gibbs.CKG.generator D P) T) A) (f : (I → 𝒜) → ℝ)
    (hf : mean (ℳ.law D) (fun z => f z ^ 2) = 1) :
    |mean (ℳ.law D) fun z => f z ^ 2 * ((trace (ℳ.branch D z * O)).re - μ)| ≤
      a + √(32 * A * dirichlet (ℳ.law D) f) :=
  ℳ.abs_mean_sq_mul_le_of_thermalMap D (thermalMap_flow hP hT) hO ha hA hf

end Measurement

/-! ### Spins, and the relaxation time of an observable -/

section Spins
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace BiasBound

theorem pauli_isHermitian (a : Fin 3) : (pauli a).IsHermitian := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]

theorem pauli_mul_self (a : Fin 3) : pauli a * pauli a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliAt_isHermitian (p : V × Fin 3) : (pauliAt p : GibbsDepth.Op V 2).IsHermitian := by
  rw [Matrix.IsHermitian, pauliAt, GibbsDepth.productOp_conjTranspose]
  congr 1
  funext y
  split_ifs
  · exact pauli_isHermitian _
  · exact conjTranspose_one

theorem pauliAt_mul_self (p : V × Fin 3) : (pauliAt p : GibbsDepth.Op V 2) * pauliAt p = 1 := by
  rw [pauliAt, GibbsDepth.productOp_mul, ← GibbsDepth.productOp_one]
  congr 1
  funext y
  split_ifs
  · exact pauli_mul_self _
  · exact Matrix.one_mul 1

theorem continuous_flow_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Gibbs.Generator ι)
    (X : Gibbs.Op ι) : Continuous fun t : ℝ => Gibbs.flow L t X := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Gibbs.Op ι →L[ℂ] Gibbs.Op ι)
  exact (NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)).clm_apply
    continuous_const

end BiasBound

open BiasBound

/-- The Gibbs state of `K` in the two libraries. -/
theorem gibbs_ofHermitian_mat (K : GibbsDepth.Op V 2) (hK : K.IsHermitian) :
    (Gibbs.Energy.ofHermitian K hK).gibbs.mat = thermal K := by
  have h1 := (Gibbs.Energy.ofHermitian K hK).boltzmann
  have h2 := (Gibbs.Energy.ofHermitian K hK).partition_mat
  rw [Gibbs.partition] at h2
  rw [Gibbs.Energy.ofHermitian_mat] at h1 h2
  rw [thermal, h2, ← h1, smul_smul, inv_mul_cancel₀, one_smul]
  exact Complex.ofReal_ne_zero.mpr (Gibbs.Energy.Z_pos _).ne'

/-- `𝒬_t` for the spins has the properties used in Lemma 1. -/
theorem thermalMap_heis (K : GibbsDepth.Op V 2) (hK : K.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ThermalMap (Gibbs.Energy.ofHermitian K hK) (heis K hK t) :=
  thermalMap_flow pauliAt_isHermitian ht

/-- **Eq. (4).** If the time `τ_O(a)` is at most `T`, then `𝒬_T(O)` is within `a` of the thermal mean. -/
theorem norm_heis_sub_le_of_relaxTime_le {K : GibbsDepth.Op V 2} {hK : K.IsHermitian} {O : GibbsDepth.Op V 2}
    {a T : ℝ} (hT : 0 ≤ T) (h : relaxTime K hK O a ≤ ENNReal.ofReal T) :
    ‖heis K hK T O - (thermalMean K O : ℂ) • 1‖ ≤ a := by
  have h1 (ε : ℝ) (hε : 0 < ε) : ‖heis K hK (T + ε) O - (thermalMean K O : ℂ) • 1‖ ≤ a := by
    have h2 : relaxTime K hK O a < ENNReal.ofReal (T + ε) :=
      h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    unfold relaxTime at h2
    simp only [iInf_lt_iff] at h2
    obtain ⟨t, ht, h3⟩ := h2
    refine (norm_flow_sub_antitone pauliAt_isHermitian O _ ?_).trans ht
    have h4 : (t : ℝ≥0∞) = ENNReal.ofReal t := (ENNReal.ofReal_coe_nnreal).symm
    rw [h4] at h3
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h3).le
  have hc : Continuous fun ε : ℝ => ‖heis K hK (T + ε) O - (thermalMean K O : ℂ) • 1‖ :=
    (((continuous_flow_apply (ckg K hK) O).comp (continuous_const.add continuous_id)).sub
      continuous_const).norm
  have h5 := hc.tendsto 0
  simp only [add_zero] at h5
  exact le_of_tendsto (h5.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => h1 ε hε)

end Spins

end LocalExpectations
