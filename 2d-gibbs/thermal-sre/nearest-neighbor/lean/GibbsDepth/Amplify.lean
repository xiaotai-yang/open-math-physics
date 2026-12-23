import GibbsDepth.OneAngle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Proposition 4: amplification of a block close to an isometry

`E` and `F` are the inclusions of the specified input and output spaces (with blank work), so the
hypothesis `Fᴴ W E = H / a` says that `W` is a block of `H` at scale `a`. If `H` is within `δ` of an
isometry `U` and `a = 1 / sin(π / (4j + 2))`, then `2j + 1` alternating uses of `W` and `W†`,
with reflections in the input and output spaces between them, implement `U` with error `O(δ)`,
including the return of the work.

The paper follows singular vectors. Here the same rotation is obtained from the recursion
`β' = 2xα - β`, `α' = 2β' - α`, which is solved by `√x α = ± sin((2j+1)θ)`, `β = ± cos(2jθ)`
for `x = sin² θ`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-- The pair `(α_j, β_j)` as functions of `x = sin² θ`. -/
def ampPair : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1, 1)
  | j + 1, x =>
    let β := 2 * x * (ampPair j x).1 - (ampPair j x).2
    (2 * β - (ampPair j x).1, β)

theorem ampPair_sin (j : ℕ) (θ : ℝ) :
    Real.sin θ * (ampPair j (Real.sin θ ^ 2)).1 = (-1) ^ j * Real.sin ((2 * j + 1) * θ) ∧
      (ampPair j (Real.sin θ ^ 2)).2 = (-1) ^ j * Real.cos (2 * j * θ) := by
  induction j with
  | zero => simp [ampPair]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have hβ : (ampPair (j + 1) (Real.sin θ ^ 2)).2 =
        (-1) ^ (j + 1) * Real.cos (2 * (j + 1 : ℕ) * θ) := by
      have e : (ampPair (j + 1) (Real.sin θ ^ 2)).2 =
          2 * Real.sin θ * (Real.sin θ * (ampPair j (Real.sin θ ^ 2)).1) -
            (ampPair j (Real.sin θ ^ 2)).2 := by
        simp only [ampPair]; ring
      rw [e, h1, h2]
      have e1 : 2 * ((j + 1 : ℕ) : ℝ) * θ = (2 * j + 1) * θ + θ := by push_cast; ring
      have e2 : 2 * (j : ℝ) * θ = (2 * j + 1) * θ - θ := by ring
      rw [e1, e2, Real.cos_add, Real.cos_sub, pow_succ]
      ring
    refine ⟨?_, hβ⟩
    have e : (ampPair (j + 1) (Real.sin θ ^ 2)).1 =
        2 * (ampPair (j + 1) (Real.sin θ ^ 2)).2 - (ampPair j (Real.sin θ ^ 2)).1 := rfl
    rw [e, hβ, mul_sub, h1]
    have e1 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = 2 * (j + 1 : ℕ) * θ + θ := by ring
    have e2 : (2 * (j : ℝ) + 1) * θ = 2 * (j + 1 : ℕ) * θ - θ := by push_cast; ring
    rw [e1, e2, Real.sin_add, Real.sin_sub, pow_succ]
    ring

variable {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
  [DecidableEq m] [DecidableEq k] [DecidableEq n]

/-- The reflection fixing the range of an isometry `E`. -/
def refl (E : Matrix n m ℂ) : Matrix n n ℂ := (2 : ℂ) • (E * Eᴴ) - 1

/-- The circuit after `j` rounds, applied to the input space. -/
def ampState (W : Matrix n n ℂ) (E : Matrix n m ℂ) (F : Matrix n k ℂ) : ℕ → Matrix n m ℂ
  | 0 => W * E
  | j + 1 => W * refl E * Wᴴ * refl F * ampState W E F j

theorem ampState_eq (W : Matrix n n ℂ) (E : Matrix n m ℂ) (F : Matrix n k ℂ) (j : ℕ) :
    ampState W E F j = (W * refl E * Wᴴ * refl F) ^ j * W * E := by
  induction j with
  | zero => simp [ampState]
  | succ j ih => rw [ampState, ih, pow_succ']; simp only [Matrix.mul_assoc]

theorem isHermitian_gram (A : Matrix k m ℂ) : (Aᴴ * A).IsHermitian :=
  isHermitian_conjTranspose_mul_self A

/-- The selected component and the return amplitude after `j` rounds, as functions of the Gram
matrix of `A = Fᴴ W E`. -/
theorem ampState_components {W : Matrix n n ℂ} (hW : W ∈ unitary (Matrix n n ℂ))
    {E : Matrix n m ℂ} {F : Matrix n k ℂ} (hE : Eᴴ * E = 1) (hF : Fᴴ * F = 1)
    {A : Matrix k m ℂ} (hA : Fᴴ * W * E = A) (j : ℕ) :
    Fᴴ * ampState W E F j = A * hermFn (isHermitian_gram A) (fun x => (ampPair j x).1) ∧
      Eᴴ * Wᴴ * ampState W E F j = hermFn (isHermitian_gram A) (fun x => (ampPair j x).2) := by
  have hWW : Wᴴ * W = 1 := hW.1
  have hAh : Eᴴ * Wᴴ * F = Aᴴ := by
    rw [← hA, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  induction j with
  | zero =>
    constructor
    · simp only [ampState, ampPair]
      rw [hermFn_one, Matrix.mul_one, ← Matrix.mul_assoc, hA]
    · simp only [ampState, ampPair]
      rw [hermFn_one, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hWW, Matrix.one_mul, hE]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    set X := ampState W E F j
    set S := isHermitian_gram A
    -- the amplitude before the second reflection
    have hY : Eᴴ * Wᴴ * (refl F * X) = hermFn S (fun x => (ampPair (j + 1) x).2) := by
      have e : (fun x => (ampPair (j + 1) x).2) =
          fun x => (2 * x) * (ampPair j x).1 - (ampPair j x).2 := by
        funext x; simp only [ampPair]
      have e2 : hermFn S (fun x => (2 * x) * (ampPair j x).1) =
          (2 : ℂ) • (Aᴴ * (A * hermFn S (fun x => (ampPair j x).1))) := by
        rw [← hermFn_mul, ← Matrix.mul_assoc]
        have : hermFn S (fun x => 2 * x) = (2 : ℂ) • (Aᴴ * A) := by
          have h3 : hermFn S (fun x => id x + id x) = Aᴴ * A + Aᴴ * A := by
            rw [hermFn_add, hermFn_eq_spectral]
          rw [two_smul, ← h3]
          congr 1; funext x; simp [two_mul]
        rw [this, Matrix.smul_mul]
      rw [e, hermFn_sub, e2, ← h1, ← h2, refl, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, ← hAh]
      simp only [Matrix.mul_assoc]
    have hstep : ampState W E F (j + 1) =
        (2 : ℂ) • (W * E * (Eᴴ * Wᴴ * (refl F * X))) - refl F * X := by
      rw [ampState]
      have hWW' : W * Wᴴ = 1 := hW.2
      calc W * refl E * Wᴴ * refl F * X
          = (2 : ℂ) • (W * (E * Eᴴ) * Wᴴ * (refl F * X)) - W * Wᴴ * (refl F * X) := by
            rw [refl]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by rw [hWW', Matrix.one_mul]; simp only [Matrix.mul_assoc]
    constructor
    · have hFR : Fᴴ * (refl F * X) = Fᴴ * X := by
        rw [refl, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_assoc F, ← Matrix.mul_assoc Fᴴ F, hF, Matrix.one_mul, two_smul,
          add_sub_cancel_right]
      have e : (fun x => (ampPair (j + 1) x).1) =
          fun x => ((ampPair (j + 1) x).2 + (ampPair (j + 1) x).2) - (ampPair j x).1 := by
        funext x; simp only [ampPair]; ring
      rw [hstep, hY, Matrix.mul_sub, hFR, h1, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hA, e, hermFn_sub, hermFn_add, Matrix.mul_sub, Matrix.mul_add, two_smul]
    · have h3 : Eᴴ * Wᴴ * (W * E * hermFn S (fun x => (ampPair (j + 1) x).2)) =
          hermFn S (fun x => (ampPair (j + 1) x).2) := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc Eᴴ, ← Matrix.mul_assoc Wᴴ, hWW, Matrix.one_mul, hE,
          Matrix.one_mul]
      rw [hstep, hY, Matrix.mul_sub, hY, Matrix.mul_smul, h3, two_smul, add_sub_cancel_right]

theorem hermFn_const_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    hermFn hA (fun x => c * f x) = (c : ℂ) • hermFn hA f := by
  rw [← hermFn_mul hA (fun _ => c) f, hermFn_const, Matrix.smul_mul, Matrix.one_mul]

/-- The angle of a singular value close to the reference one. If `sin θ₀ = 1/a ≤ 1/2`,
`(2j+1) θ₀ = π/2` and `sin θ = h / a` with `|h - 1| ≤ δ ≤ 1/4`, then `|cos((2j+1)θ)| ≤ 4δ`. -/
theorem angle_error {j : ℕ} {θ₀ θ h δ : ℝ} (hj : (2 * j + 1) * θ₀ = Real.pi / 2)
    (h0 : 0 < θ₀) (h1 : θ₀ ≤ Real.pi / 6) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2)
    (hs : Real.sin θ = Real.sin θ₀ * h) (hδ : |h - 1| ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    |(2 * j + 1) * (θ₀ - θ)| ≤ 4 * δ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hs0 : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hs0' : Real.sin θ₀ ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
  obtain ⟨hh1, hh2⟩ := abs_le.mp hδ
  -- the second angle is below `π/4`
  have hθ2 : θ ≤ Real.pi / 4 := by
    by_contra hcon
    push Not at hcon
    have h2 : Real.sin (Real.pi / 4) ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ1 hcon.le
    rw [Real.sin_pi_div_four, hs] at h2
    have h3 : (7 : ℝ) / 5 < √2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith
  have hy : |(θ₀ - θ) / 2| ≤ Real.pi / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hsin := Real.mul_abs_le_abs_sin hy
  have hcos : (7 : ℝ) / 10 ≤ Real.cos ((θ₀ + θ) / 2) := by
    have h2 : Real.cos (Real.pi / 4) ≤ Real.cos ((θ₀ + θ) / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_pi_div_four] at h2
    have h3 : (7 : ℝ) / 5 < √2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hdiff : |Real.sin θ₀ - Real.sin θ| ≤ Real.sin θ₀ * δ := by
    rw [hs, show Real.sin θ₀ - Real.sin θ₀ * h = -(Real.sin θ₀ * (h - 1)) by ring, abs_neg, abs_mul,
      abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left hδ hs0.le
  have hprod : |Real.sin θ₀ - Real.sin θ| =
      2 * |Real.sin ((θ₀ - θ) / 2)| * |Real.cos ((θ₀ + θ) / 2)| := by
    rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  rw [abs_of_pos (by linarith : 0 < Real.cos ((θ₀ + θ) / 2))] at hprod
  set y := |(θ₀ - θ) / 2| with hydef
  have hy0 : 0 ≤ y := abs_nonneg _
  have hmain : 2 * (2 / Real.pi * y) * (7 / 10) ≤ θ₀ * δ := by
    have h4 : 0 ≤ 2 / Real.pi * y := by positivity
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
    calc 2 * (2 / Real.pi * y) * (7 / 10)
        ≤ 2 * |Real.sin ((θ₀ - θ) / 2)| * Real.cos ((θ₀ + θ) / 2) := by
          apply mul_le_mul _ hcos (by norm_num) (by positivity)
          linarith
      _ ≤ Real.sin θ₀ * δ := by rw [← hprod]; exact hdiff
      _ ≤ θ₀ * δ := mul_le_mul_of_nonneg_right (Real.sin_le h0.le) hδ0
  have hj0 : (0 : ℝ) < 2 * j + 1 := by positivity
  have e : |(2 * (j : ℝ) + 1) * (θ₀ - θ)| = (2 * j + 1) * (2 * y) := by
    rw [abs_mul, abs_of_pos hj0, hydef, abs_div, abs_two]; ring
  rw [e]
  have h5 : y ≤ θ₀ * δ * Real.pi * (5 / 14) := by
    have : 2 * (2 / Real.pi * y) * (7 / 10) = y * (14 / 5) / Real.pi := by ring
    rw [this, div_le_iff₀ hpi] at hmain
    linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  calc (2 * (j : ℝ) + 1) * (2 * y) ≤ (2 * j + 1) * (2 * (θ₀ * δ * Real.pi * (5 / 14))) := by gcongr
    _ = ((2 * j + 1) * θ₀) * δ * Real.pi * (5 / 7) := by ring
    _ = Real.pi ^ 2 * (5 / 14) * δ := by rw [hj]; ring
    _ ≤ 4 * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ0
        nlinarith

theorem norm_isometry_le {B : Matrix n m ℂ} (hB : Bᴴ * B = 1) : ‖B‖ ≤ 1 := by
  have h2 : ‖B‖ * ‖B‖ = ‖Bᴴ * B‖ := (Matrix.l2_opNorm_conjTranspose_mul_self B).symm
  rw [hB] at h2
  have h3 : ‖(1 : Matrix m m ℂ)‖ ≤ 1 :=
    norm_le_of_quad isHermitian_one zero_le_one fun v => by
      rw [quad_one, one_mul, abs_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg B]

theorem isometry_mul {B : Matrix n n ℂ} (hB : Bᴴ * B = 1) {Y : Matrix n m ℂ} (hY : Yᴴ * Y = 1) :
    (B * Y)ᴴ * (B * Y) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul, hY]

theorem refl_conjTranspose (B : Matrix n m ℂ) : (refl B)ᴴ = refl B := by
  rw [refl, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_one]
  simp

theorem refl_isometry {B : Matrix n m ℂ} (hB : Bᴴ * B = 1) : (refl B)ᴴ * refl B = 1 := by
  have h4 : B * Bᴴ * (B * Bᴴ) = B * Bᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul]
  rw [refl_conjTranspose, refl, Matrix.mul_sub, Matrix.sub_mul, smul_mul_smul_comm, h4,
    Matrix.mul_one, Matrix.one_mul]
  have : (2 : ℂ) * 2 = 2 + 2 := by norm_num
  rw [this, add_smul]; abel

theorem ampState_isometry {W : Matrix n n ℂ} (hW : W ∈ unitary (Matrix n n ℂ))
    {E : Matrix n m ℂ} {F : Matrix n k ℂ} (hE : Eᴴ * E = 1) (hF : Fᴴ * F = 1) (j : ℕ) :
    (ampState W E F j)ᴴ * ampState W E F j = 1 := by
  have hWh : (Wᴴ)ᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hW.2
  induction j with
  | zero => exact isometry_mul hW.1 hE
  | succ i ih =>
    have e : ampState W E F (i + 1) = W * (refl E * (Wᴴ * (refl F * ampState W E F i))) := by
      rw [ampState]; simp only [Matrix.mul_assoc]
    rw [e]
    exact isometry_mul hW.1 (isometry_mul (refl_isometry hE)
      (isometry_mul hWh (isometry_mul (refl_isometry hF) ih)))

/-- The Gram matrix of the rejected component of an isometry. -/
theorem rejected_gram {F : Matrix n k ℂ} (hF : Fᴴ * F = 1) {X : Matrix n m ℂ} (hX : Xᴴ * X = 1) :
    (X - F * (Fᴴ * X))ᴴ * (X - F * (Fᴴ * X)) = 1 - (Fᴴ * X)ᴴ * (Fᴴ * X) := by
  have h3 : (F * (Fᴴ * X))ᴴ * (F * (Fᴴ * X)) = (Fᴴ * X)ᴴ * (Fᴴ * X) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ F, hF, Matrix.one_mul]
  have h4 : Xᴴ * (F * (Fᴴ * X)) = (Fᴴ * X)ᴴ * (Fᴴ * X) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h5 : (F * (Fᴴ * X))ᴴ * X = (Fᴴ * X)ᴴ * (Fᴴ * X) := by
    rw [conjTranspose_mul, Matrix.mul_assoc]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hX, h3, h4, h5]
  abel

/-- **Proposition 4 (Amplification)**, at an adjusted scale. Let `a = 1 / sin(π/(4j+2)) ≥ 2`, let `W` be
a unitary block of `H` at scale `a` between the input space `E` and the output space `F`, and let
`‖H - U‖ ≤ δ ≤ 1/4` for an isometry `U`. Then `2j + 1` alternating uses of `W`, `W†` and reflections
in the two spaces implement `U` on the whole input space with error at most `11 δ` in norm. -/
theorem amplification {W : Matrix n n ℂ} (hW : W ∈ unitary (Matrix n n ℂ))
    {E : Matrix n m ℂ} {F : Matrix n k ℂ} (hE : Eᴴ * E = 1) (hF : Fᴴ * F = 1)
    {j : ℕ} (hj : 1 ≤ j) {H U : Matrix k m ℂ}
    (hA : Fᴴ * W * E = ((Real.sin (Real.pi / (4 * j + 2)) : ℝ) : ℂ) • H) (hU : Uᴴ * U = 1)
    {δ : ℝ} (hHU : ‖H - U‖ ≤ δ) (hδ : δ ≤ 1 / 4) :
    ‖((-1 : ℂ) ^ j) • ((W * refl E * Wᴴ * refl F) ^ j * W * E) - F * U‖ ≤ 11 * δ := by
  have hpi := Real.pi_pos
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set θ₀ : ℝ := Real.pi / (4 * j + 2) with hθ₀
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hHU
  have hjθ : (2 * (j : ℝ) + 1) * θ₀ = Real.pi / 2 := by rw [hθ₀]; field_simp; ring
  have h0 : 0 < θ₀ := by positivity
  have h1 : θ₀ ≤ Real.pi / 6 := by
    rw [hθ₀]; exact div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
  have hs0 : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  set A : Matrix k m ℂ := ((Real.sin θ₀ : ℝ) : ℂ) • H with hAdef
  obtain ⟨hsel, -⟩ := ampState_components hW hE hF hA j
  have hAv : ∀ w, vnorm (A *ᵥ w) = Real.sin θ₀ * vnorm (H *ᵥ w) := fun w => by
    rw [hAdef, smul_mulVec, vnorm_smul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  have hAM : ∀ M : Matrix m m ℂ, A * M = ((Real.sin θ₀ : ℝ) : ℂ) • (H * M) := fun M => by
    rw [hAdef, Matrix.smul_mul]
  rw [← ampState_eq]
  set X := ampState W E F j with hX
  clear_value A X
  set S := isHermitian_gram A
  -- the singular value at each eigenvector of the Gram matrix
  have heig : ∀ i, ∃ θ h : ℝ, S.eigenvalues i = Real.sin θ ^ 2 ∧ |h - 1| ≤ δ ∧
      Real.sin θ = Real.sin θ₀ * h ∧ |(2 * (j : ℝ) + 1) * (θ₀ - θ)| ≤ 4 * δ := by
    intro i
    set v := eigvec S i with hv
    have hv1 : vnorm v = 1 := vnorm_eigvec S i
    set h := vnorm (H *ᵥ v) with hh
    have hUv : vnorm (U *ᵥ v) = 1 := by
      have h2 : vnorm (U *ᵥ v) ^ 2 = 1 := by rw [← quad_gram, hU, quad_one, hv1, one_pow]
      exact (pow_eq_one_iff_of_nonneg (vnorm_nonneg _) two_ne_zero).mp h2
    have hh1 : |h - 1| ≤ δ := by
      rw [← hUv]
      refine (abs_vnorm_sub_vnorm_le _ _).trans ?_
      rw [← sub_mulVec]
      exact (vnorm_mulVec_le _ _).trans (by rw [hv1, mul_one]; exact hHU)
    have hx : S.eigenvalues i = (Real.sin θ₀ * h) ^ 2 := by
      rw [← quad_eigvec S i, quad_gram, hAv]
    have hs1 : Real.sin θ₀ ≤ 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
    have hb := abs_le.mp hh1
    have hle : Real.sin θ₀ * h ≤ 1 := by nlinarith
    have hnn : 0 ≤ Real.sin θ₀ * h := mul_nonneg hs0.le (vnorm_nonneg _)
    refine ⟨Real.arcsin (Real.sin θ₀ * h), h, ?_, hh1, ?_, ?_⟩
    · rw [Real.sin_arcsin (by linarith) hle, hx]
    · exact Real.sin_arcsin (by linarith) hle
    · exact angle_error hjθ h0 h1 (Real.arcsin_nonneg.mpr hnn) (Real.arcsin_le_pi_div_two _)
        (Real.sin_arcsin (by linarith) hle) hh1 hδ
  have hcos : ∀ θ : ℝ, Real.sin ((2 * j + 1) * θ) = Real.cos ((2 * j + 1) * (θ₀ - θ)) := by
    intro θ
    rw [show (2 * (j : ℝ) + 1) * (θ₀ - θ) = Real.pi / 2 - (2 * j + 1) * θ by rw [mul_sub, hjθ],
      Real.cos_pi_div_two_sub]
  -- selected component
  have hsel2 : ‖((-1 : ℂ) ^ j) • (Fᴴ * X) - U‖ ≤ 7 * δ := by
    have e : ((-1 : ℂ) ^ j) • (Fᴴ * X) - H =
        H * hermFn S (fun x => (-1) ^ j * Real.sin θ₀ * (ampPair j x).1 - 1) := by
      rw [hsel, hermFn_sub, hermFn_const_mul, hermFn_one, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul, hAM, smul_smul]
      push_cast
      rfl
    have hn : ‖hermFn S (fun x => (-1) ^ j * Real.sin θ₀ * (ampPair j x).1 - 1)‖ ≤ 4.7 * δ := by
      refine norm_hermFn_le S (by positivity) fun i => ?_
      obtain ⟨θ, h, hx, hh, hsθ, hang⟩ := heig i
      have hb := abs_le.mp hh
      have hpos : 0 < h := by linarith
      rw [hx]
      have h2 := (ampPair_sin j θ).1
      have hval : (-1) ^ j * Real.sin θ₀ * (ampPair j (Real.sin θ ^ 2)).1 =
          Real.cos ((2 * j + 1) * (θ₀ - θ)) / h := by
        rw [eq_div_iff hpos.ne', ← hcos]
        have h3 : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
        calc (-1) ^ j * Real.sin θ₀ * (ampPair j (Real.sin θ ^ 2)).1 * h
            = (-1) ^ j * (Real.sin θ * (ampPair j (Real.sin θ ^ 2)).1) := by rw [hsθ]; ring
          _ = _ := by rw [h2, ← mul_assoc, h3, one_mul]
      rw [hval, div_sub_one hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have hc1 := Real.one_sub_sq_div_two_le_cos (x := (2 * (j : ℝ) + 1) * (θ₀ - θ))
      have hc2 := Real.cos_le_one ((2 * (j : ℝ) + 1) * (θ₀ - θ))
      have hsq : ((2 * (j : ℝ) + 1) * (θ₀ - θ)) ^ 2 ≤ (4 * δ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hang 2
      rw [abs_le]
      constructor <;> nlinarith
    have hH : ‖H‖ ≤ 5 / 4 := by
      have hU1 : ‖U‖ ≤ 1 := norm_isometry_le hU
      calc ‖H‖ = ‖(H - U) + U‖ := by rw [sub_add_cancel]
        _ ≤ ‖H - U‖ + ‖U‖ := norm_add_le _ _
        _ ≤ 5 / 4 := by linarith
    calc ‖((-1 : ℂ) ^ j) • (Fᴴ * X) - U‖
        = ‖(((-1 : ℂ) ^ j) • (Fᴴ * X) - H) + (H - U)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖((-1 : ℂ) ^ j) • (Fᴴ * X) - H‖ + ‖H - U‖ := norm_add_le _ _
      _ ≤ 5 / 4 * (4.7 * δ) + δ := by
          rw [e]
          refine add_le_add ((Matrix.l2_opNorm_mul _ _).trans ?_) hHU
          exact mul_le_mul hH hn (norm_nonneg _) (by norm_num)
      _ ≤ 7 * δ := by linarith
  -- rejected component
  have hXX : Xᴴ * X = 1 := by rw [hX]; exact ampState_isometry hW hE hF j
  have hrej : ‖X - F * (Fᴴ * X)‖ ≤ 4 * δ := by
    have hG : (X - F * (Fᴴ * X))ᴴ * (X - F * (Fᴴ * X)) =
        hermFn S (fun x => 1 - x * (ampPair j x).1 ^ 2) := by
      rw [rejected_gram hF hXX, hsel, conjTranspose_mul, (hermFn_isHermitian S _).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc Aᴴ]
      rw [show ∀ M : Matrix m m ℂ, Aᴴ * A * M = hermFn S id * M from
        fun M => by rw [hermFn_eq_spectral]]
      rw [hermFn_mul, hermFn_mul, ← hermFn_one S, ← hermFn_sub]
      congr 1; funext x; simp only [id]; ring
    have h2 : ‖X - F * (Fᴴ * X)‖ ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hG]
      refine norm_hermFn_le S (sq_nonneg _) fun i => ?_
      obtain ⟨θ, h, hx, -, -, hang⟩ := heig i
      rw [hx]
      have h3 := (ampPair_sin j θ).1
      have h4 : Real.sin θ ^ 2 * (ampPair j (Real.sin θ ^ 2)).1 ^ 2 =
          Real.cos ((2 * j + 1) * (θ₀ - θ)) ^ 2 := by
        rw [← mul_pow, h3, mul_pow, ← hcos]
        have : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
        rw [this, one_mul]
      rw [h4]
      have h5 := Real.sin_sq_add_cos_sq ((2 * (j : ℝ) + 1) * (θ₀ - θ))
      have h6 : 1 - Real.cos ((2 * j + 1) * (θ₀ - θ)) ^ 2 =
          Real.sin ((2 * j + 1) * (θ₀ - θ)) ^ 2 := by linarith
      rw [h6, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans hang) 2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have hF1 : ‖F‖ ≤ 1 := norm_isometry_le hF
  have e : ((-1 : ℂ) ^ j) • X - F * U =
      F * (((-1 : ℂ) ^ j) • (Fᴴ * X) - U) + ((-1 : ℂ) ^ j) • (X - F * (Fᴴ * X)) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h7 : ‖F * (((-1 : ℂ) ^ j) • (Fᴴ * X) - U)‖ ≤ 1 * (7 * δ) :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hF1 hsel2 (norm_nonneg _) zero_le_one)
  have h8 : ‖((-1 : ℂ) ^ j) • (X - F * (Fᴴ * X))‖ ≤ 4 * δ := by
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hrej
  linarith

end GibbsDepth
