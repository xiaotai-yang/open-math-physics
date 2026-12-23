import LocalExpectations.ThermalForms

/-!
# One local estimate for both terms (Section 6.3)

The measurement of Section 4 is read off the outputs of a unitary circuit `J` that acts on the physical system
and on blank registers. The blank registers are bits indexed by a finite set `E`, and the outputs carry labels
`lab x : I → 𝒜`. So the effects are `M_z = ⟨0| J† 1{lab = z} J |0⟩` (`ReadsOff`). An operator `T` on the
system with blanks is *blind to the labels off `B`* if `J T J†` commutes with every function of the labels
that does not depend on the coordinates in `B` (`Blind`). For a local circuit this follows from supports
(`blind_of_entries`).

The data of Section 6.3 enter in three groups of hypotheses.
* `EnergyTerms` (K): the energy is a finite sum of Hermitian terms `D_t`, blind off sets `B_t`, with
  `‖D_t‖, ‖θ(D_t)‖ ≤ η_t`. The weighted conditional variances on the sets `B_t` are bounded as in Eq. (51).
* `JumpParts` (A): every filtered jump `A_{k,v}` is a finite sum of parts `D_{k,ℓ,v}`, blind off sets
  `B_{k,ℓ}`, with the two bounds (48) at most `η_ℓ`, and again a bound of the type (51).
* `BlankParts` (R): the projection on the value one of a blank bit, and the flip of this bit, are blind off a
  set of at most `N₀` labels, with a bound of the type (51), and every conditional probability of one label is
  at least `e^{-Λ}`.

The conclusions, with `d(f) = ∑ᵢ E_π Var_π (f | z₋ᵢ)`:
* `jumpForm_local_le`: **Eq. (53)**, `ℰ(F) ≤ 2 (∑_ℓ η_ℓ √G_ℓ)² d(f)`.
* `timeZero_local_le`: **Eq. (56)**, `I₀(f) = E_π f² - (F, F)_s ≤ (4 G_K + (2 λ + 4) G_R) d(f)` with
  `λ = N₀ Λ + log (2 #E + 1)`.
* `comparison_of_local`: with Lemma 7 (`Measurement.one_sub_overlap_le`), the comparison (16) for `𝒬_t`.

Steps on the way: `LocalForms.comm_root_eq` is Eq. (52), `LocalForms.timeZero_eq` is Eq. (54),
`LocalForms.trace_excited_le` bounds the law of the labels under the excited state by `2 π`, and
`LocalForms.sqrt_sub_sq_le` is the inequality `(x - y)(log x - log y) ≥ 4 (√x - √y)²`.

**The jumps (Eq. (53)).** In `[D, F] S` the function `f` may be replaced by `h = f - E_π (f | z off B)`, since
the subtracted function commutes with the blind part. Then `[D, F] S = W† (D' h Ψ - h Ψ θ(D))` (Eq. (52)), and
both terms are controlled by the bounds (48) and by `‖h Ψ‖₂² = E_π h²`.

**Time zero (Eq. (56)).** Here the proof follows the paper. The blank bits are excited with odds `e^{-λ}`,
which gives a faithful state `τ` on the system with blanks. The square root of the output density is
`P₀ √τ / √p₀`. In an eigenbasis of `τ` the inequality `(x - y)(log x - log y) ≥ 4 (√x - √y)²` turns the
commutator with `√τ` into a double commutator with the energy, which is a sum of the blind terms. The law of
the labels under `τ` is at most twice `π`, because a flip of a blank bit does not change the marginal of the
labels off its set. The single commutators with the projections of the blank bits, and their double
commutators, are bounded entry by entry in this eigenbasis.
-/

noncomputable section
open Matrix Finset MeasureTheory CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace LocalExpectations

/-- The words of the blank bits. -/
abbrev Blanks (E : Type*) := E → Fin 2

/-! ### The circuit, the labels and blind operators -/

section Defs
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]

/-- The blank input `|x⟩ ↦ |x, 0⟩` of the circuit. -/
def blankIn : Matrix (ι × Blanks E) ι ℂ := Matrix.of fun p y => if p.1 = y ∧ p.2 = 0 then 1 else 0

/-- The isometry `W = J (· ⊗ |0⟩)`: the circuit applied to blank inputs. -/
def circuitIn (J : Gibbs.Op (ι × Blanks E)) : Matrix (ι × Blanks E) ι ℂ := J * blankIn

/-- The test `g(lab)` of a function of the labels: a diagonal operator on the outputs. -/
def labTest (lab : ι × Blanks E → I → 𝒜) (g : (I → 𝒜) → ℝ) : Gibbs.Op (ι × Blanks E) :=
  diagonal fun x => (g (lab x) : ℂ)

/-- The function `g` of the labels does not depend on the coordinates in `B`. -/
def Outside (B : Finset I) (g : (I → 𝒜) → ℝ) : Prop :=
  ∀ z z' : I → 𝒜, (∀ i, i ∉ B → z i = z' i) → g z = g z'

/-- **Blind operators.** After the circuit `J`, the operator `T` commutes with every test of the labels off
`B`. -/
def Blind (J : Gibbs.Op (ι × Blanks E)) (lab : ι × Blanks E → I → 𝒜) (B : Finset I)
    (T : Gibbs.Op (ι × Blanks E)) : Prop :=
  ∀ g, Outside B g → Commute (J * T * Jᴴ) (labTest lab g)

/-- The measurement reads the labels off the outputs of `J` on blank inputs:
`M_z = ⟨0| J† 1{lab = z} J |0⟩`. -/
def ReadsOff (ℳ : Measurement ι I 𝒜) (J : Gibbs.Op (ι × Blanks E)) (lab : ι × Blanks E → I → 𝒜) : Prop :=
  ∀ z, ℳ.M z = (circuitIn J)ᴴ * labTest lab (fun y => if y = z then 1 else 0) * circuitIn J

/-- The projection on the value one of the blank bit `e`. -/
def bitProj (e : E) : Gibbs.Op (Blanks E) := diagonal fun b => if b e = 1 then 1 else 0

/-- The flip of the blank bit `e`. -/
def flipAt (e : E) (b : Blanks E) : Blanks E := Function.update b e (1 - b e)

/-- The operator that flips the blank bit `e`. -/
def bitFlip (e : E) : Gibbs.Op (Blanks E) := Matrix.of fun b c => if b = flipAt e c then 1 else 0

end Defs

/-! ### The three groups of hypotheses -/

section Hypotheses
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  (D : Gibbs.Energy ι) (ℳ : Measurement ι I 𝒜) (J : Gibbs.Op (ι × Blanks E)) (lab : ι × Blanks E → I → 𝒜)

/-- **Hypotheses (K).** The energy is a finite sum of Hermitian terms `D_t`, each blind off a set `B_t`, with
`‖D_t‖, ‖θ(D_t)‖ ≤ η_t`, and `∑ η_t E_π Var_π (f | z off B_t) ≤ G d(f)` as in Eq. (51). -/
structure EnergyTerms {τ : Type*} [Fintype τ] (term : τ → Gibbs.Op ι) (box : τ → Finset I) (η : τ → ℝ)
    (G : ℝ) : Prop where
  sum_eq : D.mat = ∑ t, term t
  hermitian : ∀ t, (term t).IsHermitian
  blind : ∀ t, Blind J lab (box t) (term t ⊗ₖ (1 : Gibbs.Op (Blanks E)))
  norm_le : ∀ t, ‖term t‖ ≤ η t
  theta_le : ∀ t, ‖theta D (term t)‖ ≤ η t
  sum_le : ∀ f, ∑ t, η t * condVar (ℳ.law D) (box t) f ≤ G * ∑ i, condVar (ℳ.law D) {i} f

/-- **Hypotheses (A).** Every filtered jump `A_{k,v}` is a finite sum of parts `D_{k,ℓ,v}`, blind off sets
`B_{k,ℓ}`, with the two bounds (48) at most `η_ℓ`, and `∑ₖ E_π Var_π (f | z off B_{k,ℓ}) ≤ G_ℓ d(f)`. -/
structure JumpParts {κ Λ : Type*} [Fintype κ] [Fintype Λ] (P : κ → Gibbs.Op ι)
    (part : κ → Λ → ℝ → Gibbs.Op ι) (box : κ → Λ → Finset I) (η G : Λ → ℝ) : Prop where
  sum_eq : ∀ k v, jumpAt D (P k) v = ∑ ℓ, part k ℓ v
  blind : ∀ k ℓ v, Blind J lab (box k ℓ) (part k ℓ v ⊗ₖ (1 : Gibbs.Op (Blanks E)))
  bound : ∀ k ℓ, FilterBound D (part k ℓ) (η ℓ)
  sum_le : ∀ ℓ f, ∑ k, condVar (ℳ.law D) (box k ℓ) f ≤ G ℓ * ∑ i, condVar (ℳ.law D) {i} f

/-- **Hypotheses (R).** The projection on the value one of the blank bit `e` and the flip of this bit are
blind off a set `B_e` of at most `N₀` labels, `∑ₑ E_π Var_π (f | z off B_e) ≤ G d(f)`, and every conditional
probability of one label is at least `e^{-Λ}`. -/
structure BlankParts (box : E → Finset I) (N₀ : ℕ) (Λ G : ℝ) : Prop where
  blind_proj : ∀ e, Blind J lab (box e) ((1 : Gibbs.Op ι) ⊗ₖ bitProj e)
  blind_flip : ∀ e, Blind J lab (box e) ((1 : Gibbs.Op ι) ⊗ₖ bitFlip e)
  card_le : ∀ e, #(box e) ≤ N₀
  sum_le : ∀ f, ∑ e, condVar (ℳ.law D) (box e) f ≤ G * ∑ i, condVar (ℳ.law D) {i} f
  cond_ge : ∀ i z a, Real.exp (-Λ) ≤ heatBath (ℳ.law D) i z a

end Hypotheses

namespace LocalForms

/-! ### Blank inputs, tests of labels and blind operators -/

section Basic
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

omit [Fintype ι] [DecidableEq E] in
theorem blankIn_apply (p : ι × Blanks E) (y : ι) :
    (blankIn : Matrix (ι × Blanks E) ι ℂ) p y = if p.1 = y ∧ p.2 = 0 then 1 else 0 := rfl

theorem blankIn_star_mul :
    (blankIn : Matrix (ι × Blanks E) ι ℂ)ᴴ * (blankIn : Matrix (ι × Blanks E) ι ℂ) = 1 := by
  ext x y
  rw [mul_apply, Finset.sum_eq_single (x, 0)]
  · by_cases h : x = y <;> simp [blankIn_apply, one_apply, h]
  · rintro ⟨x', b⟩ _ hne
    have : ¬ (x' = x ∧ b = 0) := fun h => hne (Prod.ext h.1 h.2)
    simp [blankIn_apply, this]
  · simp

theorem kron_one_mul_blankIn (A : Gibbs.Op ι) :
    (A ⊗ₖ (1 : Gibbs.Op (Blanks E))) * (blankIn : Matrix (ι × Blanks E) ι ℂ) =
      (blankIn : Matrix (ι × Blanks E) ι ℂ) * A := by
  ext ⟨x, b⟩ y
  rw [mul_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y,
    Finset.sum_eq_single (0 : Blanks E), Finset.sum_eq_single x]
  · by_cases hb : b = 0 <;> simp [blankIn_apply, hb]
  · intro x' _ hx'
    simp [blankIn_apply, Ne.symm hx']
  · simp
  · intro b' _ hb'
    simp [blankIn_apply, hb']
  · simp
  · intro x' _ hx'
    simp [blankIn_apply, hx']
  · simp

theorem blankIn_star_mul_kron (A : Gibbs.Op ι) :
    (blankIn : Matrix (ι × Blanks E) ι ℂ)ᴴ * (A ⊗ₖ (1 : Gibbs.Op (Blanks E))) =
      A * (blankIn : Matrix (ι × Blanks E) ι ℂ)ᴴ := by
  have h := congrArg conjTranspose (kron_one_mul_blankIn (E := E) Aᴴ)
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose] at h

/-- `W† X` keeps only the rows of `X` with blank bits. -/
theorem hs_blankIn_star_mul_le {m : Type*} [Fintype m] (X : Matrix (ι × Blanks E) m ℂ) :
    matHsNormSq ((blankIn : Matrix (ι × Blanks E) ι ℂ)ᴴ * X) ≤ matHsNormSq X := by
  have e : ∀ y j, ((blankIn : Matrix (ι × Blanks E) ι ℂ)ᴴ * X) y j = X (y, 0) j := by
    intro y j
    rw [mul_apply, Finset.sum_eq_single (y, 0)]
    · simp [blankIn_apply]
    · rintro ⟨x', b⟩ _ hne
      have : ¬ (x' = y ∧ b = 0) := fun h => hne (Prod.ext h.1 h.2)
      simp [blankIn_apply, this]
    · simp
  rw [matHsNormSq_eq_sum, matHsNormSq_eq_sum, Fintype.sum_prod_type]
  simp only [e]
  refine Finset.sum_le_sum fun y _ => ?_
  exact Finset.single_le_sum (f := fun b => ∑ j, ‖X (y, b) j‖ ^ 2)
    (fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ 0)

variable (lab : ι × Blanks E → I → 𝒜)

theorem labTest_mul (g₁ g₂ : (I → 𝒜) → ℝ) :
    labTest lab g₁ * labTest lab g₂ = labTest lab (g₁ * g₂) := by
  rw [labTest, labTest, labTest, diagonal_mul_diagonal]
  congr 1
  funext x
  simp

omit [Fintype ι] [DecidableEq E] in
theorem labTest_sub (g₁ g₂ : (I → 𝒜) → ℝ) :
    labTest lab g₁ - labTest lab g₂ = labTest lab (g₁ - g₂) := by
  rw [labTest, labTest, labTest, diagonal_sub]
  congr 1
  funext x
  simp

omit [Fintype ι] [DecidableEq E] in
theorem labTest_conjTranspose (g : (I → 𝒜) → ℝ) : (labTest lab g)ᴴ = labTest lab g := by
  rw [labTest, diagonal_conjTranspose]
  congr 1
  funext x
  simp

omit [Fintype ι] [DecidableEq E] in
theorem labTest_sum {ζ : Type*} [Fintype ζ] (c : ζ → ℝ) (g : ζ → (I → 𝒜) → ℝ) :
    ∑ z, (c z : ℂ) • labTest lab (g z) = labTest lab (fun y => ∑ z, c z * g z y) := by
  ext x x'
  simp only [Matrix.sum_apply, Matrix.smul_apply, labTest, diagonal_apply, smul_eq_mul]
  by_cases h : x = x' <;> simp [h]

theorem labTest_commute (g₁ g₂ : (I → 𝒜) → ℝ) : Commute (labTest lab g₁) (labTest lab g₂) := by
  rw [Commute, SemiconjBy, labTest_mul, labTest_mul, mul_comm]

/-- The easy test for blindness: `J T J†` connects only outputs whose labels agree off `B`. -/
theorem _root_.LocalExpectations.blind_of_entries {J T : Gibbs.Op (ι × Blanks E)} {B : Finset I}
    (h : ∀ x y, (J * T * Jᴴ) x y ≠ 0 → ∀ i, i ∉ B → lab x i = lab y i) : Blind J lab B T := by
  intro g hg
  ext x y
  rw [mul_apply, mul_apply, labTest, Finset.sum_eq_single y, Finset.sum_eq_single x]
  · simp only [diagonal_apply_eq]
    by_cases hxy : (J * T * Jᴴ) x y = 0
    · rw [hxy, zero_mul, mul_zero]
    · rw [hg (lab x) (lab y) (h x y hxy), mul_comm]
  · intro k _ hk
    rw [diagonal_apply_ne _ (Ne.symm hk), zero_mul]
  · simp
  · intro k _ hk
    rw [diagonal_apply_ne _ hk, mul_zero]
  · simp

omit [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] in
/-- The conditional mean given the coordinates off `B` does not depend on the coordinates in `B`. -/
theorem outside_condMean [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] (π : (I → 𝒜) → ℝ)
    (B : Finset I) (f : (I → 𝒜) → ℝ) :
    Outside B (condMean π B f) := by
  intro z z' hz
  have : fiber B z = fiber B z' := by
    ext y
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i hi => (h i hi).trans (hz i hi), fun h i hi => (h i hi).trans (hz i hi).symm⟩
  rw [condMean, condMean, this]

end Basic

/-! ### The input picture -/

section Input
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {ℳ : Measurement ι I 𝒜} {J : Gibbs.Op (ι × Blanks E)} {lab : ι × Blanks E → I → 𝒜}

/-- The test of a function of the labels, pulled back through the circuit: `J† g(lab) J`. -/
def inTest (J : Gibbs.Op (ι × Blanks E)) (lab : ι × Blanks E → I → 𝒜) (g : (I → 𝒜) → ℝ) :
    Gibbs.Op (ι × Blanks E) :=
  Jᴴ * labTest lab g * J

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem circuitIn_test (g : (I → 𝒜) → ℝ) :
    (circuitIn J)ᴴ * labTest lab g * circuitIn J =
      (blankIn : Matrix (ι × Blanks E) ι ℂ)ᴴ * inTest J lab g * blankIn := by
  rw [circuitIn, conjTranspose_mul, inTest]
  simp only [Matrix.mul_assoc]

/-- **Eq. (14)** for a measurement read off the circuit: `F = W† f W`. -/
theorem obs_eq (hM : ReadsOff ℳ J lab) (f : (I → 𝒜) → ℝ) :
    ℳ.obs f = (blankIn : Matrix (ι × Blanks E) ι ℂ)ᴴ * inTest J lab f * blankIn := by
  have h1 : ∑ z, (f z : ℂ) • labTest lab (fun y => if y = z then 1 else 0) = labTest lab f := by
    rw [labTest_sum]
    congr 1
    funext y
    simp
  rw [← circuitIn_test, ← h1, Measurement.obs, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hM z, Matrix.mul_smul, Matrix.smul_mul]

/-- The mean of a function of the labels is a trace against the Gibbs state. -/
theorem mean_eq_trace [Nonempty ι] (D : Gibbs.Energy ι) (u : (I → 𝒜) → ℝ) :
    mean (ℳ.law D) u = (trace (D.gibbs.mat * ℳ.obs u)).re := by
  rw [mean, Measurement.obs, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Measurement.law, mul_comm]

variable (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E)))
include hJ

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem star_mul_J : Jᴴ * J = 1 := by
  have := hJ.1
  rwa [star_eq_conjTranspose] at this

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem J_mul_star : J * Jᴴ = 1 := by
  have := hJ.2
  rwa [star_eq_conjTranspose] at this

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem inTest_mul (g₁ g₂ : (I → 𝒜) → ℝ) :
    inTest J lab g₁ * inTest J lab g₂ = inTest J lab (g₁ * g₂) := by
  rw [inTest, inTest, inTest, ← labTest_mul]
  calc Jᴴ * labTest lab g₁ * J * (Jᴴ * labTest lab g₂ * J) =
      Jᴴ * labTest lab g₁ * (J * Jᴴ) * labTest lab g₂ * J := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [J_mul_star hJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

omit hJ [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem inTest_sub (g₁ g₂ : (I → 𝒜) → ℝ) :
    inTest J lab g₁ - inTest J lab g₂ = inTest J lab (g₁ - g₂) := by
  rw [inTest, inTest, inTest, ← labTest_sub, Matrix.mul_sub, Matrix.sub_mul]

omit hJ [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem inTest_conjTranspose (g : (I → 𝒜) → ℝ) : (inTest J lab g)ᴴ = inTest J lab g := by
  rw [inTest, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, labTest_conjTranspose]
  simp only [Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem inTest_commute (g₁ g₂ : (I → 𝒜) → ℝ) : Commute (inTest J lab g₁) (inTest J lab g₂) := by
  rw [Commute, SemiconjBy, inTest_mul hJ, inTest_mul hJ, mul_comm]

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
/-- A blind operator commutes with the pulled back tests of the labels off its set. -/
theorem Blind.commute {B : Finset I} {T : Gibbs.Op (ι × Blanks E)} (h : Blind J lab B T)
    {g : (I → 𝒜) → ℝ} (hg : Outside B g) : Commute T (inTest J lab g) := by
  have hc := (h g hg).eq
  rw [Commute, SemiconjBy, inTest]
  calc T * (Jᴴ * labTest lab g * J) = Jᴴ * (J * T * Jᴴ * labTest lab g) * J := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Jᴴ J, star_mul_J hJ, Matrix.one_mul]
    _ = Jᴴ * (labTest lab g * (J * T * Jᴴ)) * J := by rw [hc]
    _ = Jᴴ * labTest lab g * J * T := by
        simp only [Matrix.mul_assoc]
        rw [star_mul_J hJ, Matrix.mul_one]

end Input

/-! ### The jumps: Eqs. (52) and (53) -/

section Jumps
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {D : Gibbs.Energy ι} {ℳ : Measurement ι I 𝒜} {J : Gibbs.Op (ι × Blanks E)} {lab : ι × Blanks E → I → 𝒜}

/-- `Ψ = W S` in the input picture: the blank input times the square root of the Gibbs state. -/
abbrev rootIn (D : Gibbs.Energy ι) : Matrix (ι × Blanks E) ι ℂ := blankIn * gibbsRoot D

/-- The vector `h Ψ` of Eq. (52), for a function `u` of the labels. -/
def testRoot (J : Gibbs.Op (ι × Blanks E)) (lab : ι × Blanks E → I → 𝒜) (D : Gibbs.Energy ι)
    (u : (I → 𝒜) → ℝ) : Matrix (ι × Blanks E) ι ℂ :=
  inTest J lab u * rootIn D

/-- `‖h Ψ‖₂² = E_π h²`. -/
theorem hs_inTest (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (hM : ReadsOff ℳ J lab)
    (u : (I → 𝒜) → ℝ) :
    matHsNormSq (testRoot J lab D u) = mean (ℳ.law D) (fun z => u z ^ 2) := by
  have e1 : (fun z => u z ^ 2) = u * u := by funext z; simp [sq]
  rw [testRoot, e1, mean_eq_trace, obs_eq hM, ← inTest_mul hJ, matHsNormSq, matInner, conjTranspose_mul,
    inTest_conjTranspose, conjTranspose_mul, (BiasBound.root_isHermitian D).eq, ← BiasBound.root_mul_root]
  congr 1
  simp only [Matrix.mul_assoc]
  conv_rhs => rw [trace_mul_comm (gibbsRoot D)]
  simp only [Matrix.mul_assoc]

/-- Moving the blank index of the rows into the columns. -/
def colShift {m : Type*} (Z : Matrix (ι × Blanks E) m ℂ) : Matrix ι (Blanks E × m) ℂ :=
  Matrix.of fun x p => Z (x, p.1) p.2

omit [DecidableEq ι] [Nonempty ι] in
theorem hs_colShift {m : Type*} [Fintype m] (Z : Matrix (ι × Blanks E) m ℂ) :
    matHsNormSq (colShift Z) = matHsNormSq Z := by
  rw [matHsNormSq_eq_sum, matHsNormSq_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

omit [DecidableEq ι] [Nonempty ι] in
theorem hs_kron_mul {m : Type*} [Fintype m] (A : Gibbs.Op ι) (Z : Matrix (ι × Blanks E) m ℂ) :
    matHsNormSq ((A ⊗ₖ (1 : Gibbs.Op (Blanks E))) * Z) = matHsNormSq (A * colShift Z) := by
  have e : ∀ x b y, ((A ⊗ₖ (1 : Gibbs.Op (Blanks E))) * Z) (x, b) y = (A * colShift Z) x (b, y) := by
    intro x b y
    rw [mul_apply, mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [colShift]
    · intro b' _ hb'
      simp [Ne.symm hb']
    · simp
  rw [matHsNormSq_eq_sum, matHsNormSq_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [e]

/-- **Eq. (52).** For a part `A` that is blind off `B`, with `h = f - E_π (f | z off B)`:
`[A, F] S = W† (A' h Ψ - h Ψ θ(A))`. -/
theorem comm_root_eq (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (hM : ReadsOff ℳ J lab)
    {A : Gibbs.Op ι} {B : Finset I} (hA : Blind J lab B (A ⊗ₖ (1 : Gibbs.Op (Blanks E))))
    (f : (I → 𝒜) → ℝ) :
    (A * ℳ.obs f - ℳ.obs f * A) * gibbsRoot D =
      (blankIn : Matrix (ι × Blanks E) ι ℂ)ᴴ *
        ((A ⊗ₖ (1 : Gibbs.Op (Blanks E))) * testRoot J lab D (f - condMean (ℳ.law D) B f) -
          testRoot J lab D (f - condMean (ℳ.law D) B f) * theta D A) := by
  set g := condMean (ℳ.law D) B f with hg
  set K := A ⊗ₖ (1 : Gibbs.Op (Blanks E)) with hK
  set W := (blankIn : Matrix (ι × Blanks E) ι ℂ) with hW
  have hf : inTest J lab f = inTest J lab (f - g) + inTest J lab g := by
    rw [← inTest_sub, sub_add_cancel]
  have hc : K * inTest J lab g = inTest J lab g * K := (Blind.commute hJ hA (outside_condMean _ B f)).eq
  have h1 : A * Wᴴ = Wᴴ * K := (blankIn_star_mul_kron A).symm
  have h2 : W * A = K * W := (kron_one_mul_blankIn A).symm
  have h3 : A * gibbsRoot D = gibbsRoot D * theta D A := (root_mul_theta D A).symm
  rw [obs_eq hM, hf, testRoot]
  set H := inTest J lab (f - g)
  set G := inTest J lab g
  have hc' : ∀ X : Matrix (ι × Blanks E) ι ℂ, K * (G * X) = G * (K * X) := fun X => by
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  calc (A * (Wᴴ * (H + G) * W) - Wᴴ * (H + G) * W * A) * gibbsRoot D
      = (Wᴴ * K * (H + G) * W - Wᴴ * (H + G) * (K * W)) * gibbsRoot D := by
        rw [← h2, ← h1]
        simp only [Matrix.mul_assoc]
    _ = Wᴴ * (K * H * W - H * K * W) * gibbsRoot D := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        rw [hc']
        abel
    _ = Wᴴ * (K * (H * (W * gibbsRoot D)) - H * (W * gibbsRoot D) * theta D A) := by
        have h4 : K * (W * gibbsRoot D) = W * (gibbsRoot D * theta D A) := by
          rw [← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, h3]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        rw [h4]

/-- Both terms of Eq. (52), with the blank index moved into the columns in the first. -/
theorem part_pointwise (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (hM : ReadsOff ℳ J lab)
    {A : Gibbs.Op ι} {B : Finset I} (hA : Blind J lab B (A ⊗ₖ (1 : Gibbs.Op (Blanks E))))
    (f : (I → 𝒜) → ℝ) :
    matHsNormSq ((A * ℳ.obs f - ℳ.obs f * A) * gibbsRoot D) ≤
      2 * matHsNormSq (A * colShift (testRoot J lab D (f - condMean (ℳ.law D) B f))) +
        2 * matHsNormSq (testRoot J lab D (f - condMean (ℳ.law D) B f) * theta D A) := by
  rw [comm_root_eq hJ hM hA f, ← hs_kron_mul]
  exact (hs_blankIn_star_mul_le _).trans (ThermalForms.hsSq_sub_le _ _)

theorem hs_testRoot_condMean (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (hM : ReadsOff ℳ J lab)
    (B : Finset I) (f : (I → 𝒜) → ℝ) :
    matHsNormSq (testRoot J lab D (f - condMean (ℳ.law D) B f)) = condVar (ℳ.law D) B f := by
  rw [hs_inTest hJ hM]
  rfl

/-- The dominating function of one part of a filtered jump. -/
def partBound (D : Gibbs.Energy ι) (Bf : ℝ → Gibbs.Op ι) (Z : Matrix (ι × Blanks E) ι ℂ) (v : ℝ) : ℝ :=
  2 * (metroRate v * matHsNormSq (Bf v * colShift Z)) + 2 * (metroRate v * matHsNormSq (Z * theta D (Bf v)))

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem integrable_partBound {Bf : ℝ → Gibbs.Op ι} {η : ℝ} (hb : FilterBound D Bf η)
    (Z : Matrix (ι × Blanks E) ι ℂ) : Integrable (partBound D Bf Z) :=
  ((hb.integrable_mul (colShift Z)).const_mul 2).add ((hb.integrable_mul_theta Z).const_mul 2)

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem integral_partBound_le {Bf : ℝ → Gibbs.Op ι} {η : ℝ} (hb : FilterBound D Bf η)
    (Z : Matrix (ι × Blanks E) ι ℂ) : ∫ v, partBound D Bf Z v ≤ 4 * η ^ 2 * matHsNormSq Z := by
  have i1 := (hb.integrable_mul (colShift Z)).const_mul 2
  have i2 := (hb.integrable_mul_theta Z).const_mul 2
  unfold partBound
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  have h1 := hb.integral_mul_le (colShift Z)
  have h2 := hb.integral_mul_theta_le Z
  rw [hs_colShift] at h1
  linarith

/-- **Weighted Cauchy–Schwarz** for the Hilbert–Schmidt norm of a finite sum. -/
theorem hs_sum_le {m n Λ : Type*} [Fintype m] [Fintype n] [Fintype Λ] (X : Λ → Matrix m n ℂ)
    {w : Λ → ℝ} (hw : ∀ ℓ, 0 < w ℓ) :
    matHsNormSq (∑ ℓ, X ℓ) ≤ (∑ ℓ, w ℓ) * ∑ ℓ, matHsNormSq (X ℓ) / w ℓ := by
  have key : ∀ i j, ‖(∑ ℓ, X ℓ) i j‖ ^ 2 ≤ (∑ ℓ, w ℓ) * ∑ ℓ, ‖X ℓ i j‖ ^ 2 / w ℓ := by
    intro i j
    rw [Matrix.sum_apply]
    have h1 : ‖∑ ℓ, X ℓ i j‖ ≤ ∑ ℓ, ‖X ℓ i j‖ := norm_sum_le _ _
    have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (univ : Finset Λ) (r := fun ℓ => ‖X ℓ i j‖)
      (f := fun ℓ => ‖X ℓ i j‖ ^ 2 / w ℓ) (g := w) (fun ℓ _ => div_nonneg (sq_nonneg _) (hw ℓ).le)
      (fun ℓ _ => (hw ℓ).le) (fun ℓ _ => by field_simp [(hw ℓ).ne'])
    calc ‖∑ ℓ, X ℓ i j‖ ^ 2 ≤ (∑ ℓ, ‖X ℓ i j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ ℓ, ‖X ℓ i j‖ ^ 2 / w ℓ) * ∑ ℓ, w ℓ := h2
      _ = _ := mul_comm _ _
  rw [matHsNormSq_eq_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j).trans_eq ?_
  simp only [matHsNormSq_eq_sum, ← Finset.mul_sum, Finset.sum_div]
  congr 1
  calc ∑ i, ∑ j, ∑ ℓ, ‖X ℓ i j‖ ^ 2 / w ℓ = ∑ i, ∑ ℓ, ∑ j, ‖X ℓ i j‖ ^ 2 / w ℓ :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ ℓ, ∑ i, ∑ j, ‖X ℓ i j‖ ^ 2 / w ℓ := Finset.sum_comm

end Jumps

/-! ### Nonnegative weights -/

section Weights
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {D : Gibbs.Energy ι} {ℳ : Measurement ι I 𝒜} {J : Gibbs.Op (ι × Blanks E)} {lab : ι × Blanks E → I → 𝒜}

/-- The weights `π_z` of a measurement read off the circuit are nonnegative. -/
theorem law_nonneg (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (hM : ReadsOff ℳ J lab) (z : I → 𝒜) :
    0 ≤ ℳ.law D z := by
  have h1 : mean (ℳ.law D) (fun y => (if y = z then (1 : ℝ) else 0) ^ 2) = ℳ.law D z := by
    rw [mean, Finset.sum_eq_single z]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  rw [← h1, ← hs_inTest hJ hM]
  exact matHsNormSq_nonneg _

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E] in
theorem condVar_nonneg {π : (I → 𝒜) → ℝ} (hπ : ∀ z, 0 ≤ π z) (B : Finset I) (f : (I → 𝒜) → ℝ) :
    0 ≤ condVar π B f :=
  Finset.sum_nonneg fun z _ => mul_nonneg (hπ z) (sq_nonneg _)

end Weights

/-! ### Eq. (53) -/

section JumpForm
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {D : Gibbs.Energy ι} {ℳ : Measurement ι I 𝒜} {J : Gibbs.Op (ι × Blanks E)} {lab : ι × Blanks E → I → 𝒜}
  {κ Λ : Type*} [Fintype κ] [Fintype Λ] {P : κ → Gibbs.Op ι} {part : κ → Λ → ℝ → Gibbs.Op ι}
  {box : κ → Λ → Finset I} {η G : Λ → ℝ}

/-- Eq. (53) with arbitrary positive weights `w_ℓ` for the radii. -/
theorem jumpForm_le_weights (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (hM : ReadsOff ℳ J lab)
    (hA : JumpParts D ℳ J lab P part box η G) {w : Λ → ℝ} (hw : ∀ ℓ, 0 < w ℓ) (f : (I → 𝒜) → ℝ) :
    jumpForm D P (ℳ.obs f) ≤
      2 * (∑ ℓ, w ℓ) * (∑ ℓ, η ℓ ^ 2 * G ℓ / w ℓ) * ∑ i, condVar (ℳ.law D) {i} f := by
  set F := ℳ.obs f
  set Z : κ → Λ → Matrix (ι × Blanks E) ι ℂ := fun k ℓ =>
    testRoot J lab D (f - condMean (ℳ.law D) (box k ℓ) f) with hZ
  set d := ∑ i, condVar (ℳ.law D) {i} f
  have hW : 0 ≤ ∑ ℓ, w ℓ := Finset.sum_nonneg fun ℓ _ => (hw ℓ).le
  -- the dominating function for one jump
  set R : κ → ℝ → ℝ := fun k v => (∑ ℓ, w ℓ) * ∑ ℓ, partBound D (part k ℓ) (Z k ℓ) v / w ℓ with hR
  have hRi : ∀ k, Integrable (R k) := fun k =>
    (integrable_finset_sum _ fun ℓ _ =>
      (integrable_partBound (hA.bound k ℓ) (Z k ℓ)).div_const (w ℓ)).const_mul _
  have hpt : ∀ k v, metroRate v * gibbsNorm D (jumpAt D (P k) v * F - F * jumpAt D (P k) v) ^ 2 ≤
      R k v := by
    intro k v
    have e : (jumpAt D (P k) v * F - F * jumpAt D (P k) v) * gibbsRoot D =
        ∑ ℓ, (part k ℓ v * F - F * part k ℓ v) * gibbsRoot D := by
      rw [hA.sum_eq k v, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    rw [ThermalForms.gibbsNorm_sq, e]
    have hγ := (ThermalForms.metroRate_pos v).le
    refine (mul_le_mul_of_nonneg_left (hs_sum_le _ hw) hγ).trans ?_
    rw [hR]
    simp only
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_) hW
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (hw ℓ)]
    have h1 := part_pointwise (D := D) hJ hM (hA.blind k ℓ v) f
    unfold partBound
    nlinarith [mul_le_mul_of_nonneg_left h1 hγ]
  have hint : ∀ k, ∫ v, metroRate v * gibbsNorm D (jumpAt D (P k) v * F - F * jumpAt D (P k) v) ^ 2 ≤
      (∑ ℓ, w ℓ) * ∑ ℓ, 4 * η ℓ ^ 2 * condVar (ℳ.law D) (box k ℓ) f / w ℓ := by
    intro k
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun v =>
      mul_nonneg (ThermalForms.metroRate_pos v).le (sq_nonneg _)) (hRi k)
      (Filter.Eventually.of_forall (hpt k))).trans ?_
    rw [hR]
    simp only
    rw [integral_const_mul, integral_finset_sum _ fun ℓ _ =>
      (integrable_partBound (hA.bound k ℓ) (Z k ℓ)).div_const (w ℓ)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_) hW
    rw [integral_div, div_le_div_iff_of_pos_right (hw ℓ)]
    refine (integral_partBound_le (hA.bound k ℓ) (Z k ℓ)).trans_eq ?_
    rw [hZ]
    simp only
    rw [hs_testRoot_condMean hJ hM]
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => condVar_nonneg (law_nonneg hJ hM) _ f
  calc jumpForm D P F
      ≤ 1 / 2 * ∑ k, (∑ ℓ, w ℓ) * ∑ ℓ, 4 * η ℓ ^ 2 * condVar (ℳ.law D) (box k ℓ) f / w ℓ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hint k) (by norm_num)
    _ = 1 / 2 * (∑ ℓ, w ℓ) * ∑ ℓ, 4 * η ℓ ^ 2 / w ℓ * ∑ k, condVar (ℳ.law D) (box k ℓ) f := by
        rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
        congr 2
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ 1 / 2 * (∑ ℓ, w ℓ) * ∑ ℓ, 4 * η ℓ ^ 2 / w ℓ * (G ℓ * d) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hA.sum_le ℓ f)
          (div_nonneg (by positivity) (hw ℓ).le)
    _ = 2 * (∑ ℓ, w ℓ) * (∑ ℓ, η ℓ ^ 2 * G ℓ / w ℓ) * d := by
        have e : ∀ ℓ, 4 * η ℓ ^ 2 / w ℓ * (G ℓ * d) = 4 * d * (η ℓ ^ 2 * G ℓ / w ℓ) := fun ℓ => by ring
        simp only [e, ← Finset.mul_sum]
        ring

/-- **Eq. (53).** With the decomposition (A) of the filtered jumps into blind parts,
`ℰ(F) ≤ 2 (∑_ℓ η_ℓ √G_ℓ)² d(f)` with `d(f) = ∑ᵢ E_π Var_π (f | z₋ᵢ)`. -/
theorem _root_.LocalExpectations.jumpForm_local_le (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E)))
    (hM : ReadsOff ℳ J lab)
    (hA : JumpParts D ℳ J lab P part box η G) (hη : ∀ ℓ, 0 ≤ η ℓ) (hG : ∀ ℓ, 0 ≤ G ℓ)
    (f : (I → 𝒜) → ℝ) :
    jumpForm D P (ℳ.obs f) ≤ 2 * (∑ ℓ, η ℓ * √(G ℓ)) ^ 2 * ∑ i, condVar (ℳ.law D) {i} f := by
  set a : Λ → ℝ := fun ℓ => η ℓ * √(G ℓ) with ha_def
  have ha : ∀ ℓ, 0 ≤ a ℓ := fun ℓ => mul_nonneg (hη ℓ) (Real.sqrt_nonneg _)
  have ha2 : ∀ ℓ, η ℓ ^ 2 * G ℓ = a ℓ ^ 2 := fun ℓ => by
    rw [ha_def, mul_pow, Real.sq_sqrt (hG ℓ)]
  set d := ∑ i, condVar (ℳ.law D) {i} f
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => condVar_nonneg (law_nonneg hJ hM) _ f
  set A := ∑ ℓ, a ℓ
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun ℓ _ => ha ℓ
  set n : ℝ := (Fintype.card Λ : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (2 * n * A * d + 1) with hε_def
  have hpos : 0 < 2 * n * A * d + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hpos
  have hw : ∀ ℓ, 0 < a ℓ + ε := fun ℓ => by linarith [ha ℓ]
  have h1 := jumpForm_le_weights hJ hM hA hw f
  have h2 : ∑ ℓ, η ℓ ^ 2 * G ℓ / (a ℓ + ε) ≤ A := Finset.sum_le_sum fun ℓ _ => by
    rw [ha2, div_le_iff₀ (hw ℓ)]
    nlinarith [ha ℓ]
  have h3 : ∑ ℓ, (a ℓ + ε) = A + n * ε := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4 : 2 * n * ε * A * d ≤ δ := by
    have : 2 * n * ε * A * d = δ * (2 * n * A * d / (2 * n * A * d + 1)) := by
      rw [hε_def]; field_simp
    rw [this]
    refine mul_le_of_le_one_right hδ.le ((div_le_one hpos).mpr (by linarith))
  calc jumpForm D P (ℳ.obs f) ≤ 2 * (A + n * ε) * A * d := by
        refine h1.trans ?_
        rw [h3]
        have : 0 ≤ 2 * (A + n * ε) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 this) hd
    _ = 2 * A ^ 2 * d + 2 * n * ε * A * d := by ring
    _ ≤ 2 * A ^ 2 * d + δ := by linarith

end JumpForm

/-! ### Commutators with diagonal matrices -/

section Diagonal
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem comm_diag_apply (X : Matrix n n ℂ) (u : n → ℝ) (a a' : n) :
    (X * diagonal (fun c => (u c : ℂ)) - diagonal (fun c => (u c : ℂ)) * X) a a' =
      X a a' * ((u a' - u a : ℝ) : ℂ) := by
  rw [sub_apply, mul_diagonal, diagonal_mul]
  push_cast
  ring

/-- `‖[X, diag u]‖₂² = ∑ |X_{a a'}|² (u_{a'} - u_a)²`. -/
theorem hs_comm_diag (X : Matrix n n ℂ) (u : n → ℝ) :
    matHsNormSq (X * diagonal (fun c => (u c : ℂ)) - diagonal (fun c => (u c : ℂ)) * X) =
      ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (u a' - u a) ^ 2 := by
  rw [matHsNormSq_eq_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [comm_diag_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `‖[X, diag u] diag v‖₂² = ∑ |X_{a a'}|² (u_{a'} - u_a)² v_{a'}²`. -/
theorem hs_comm_diag_mul (X : Matrix n n ℂ) (u v : n → ℝ) :
    matHsNormSq ((X * diagonal (fun c => (u c : ℂ)) - diagonal (fun c => (u c : ℂ)) * X) *
        diagonal (fun c => (v c : ℂ))) =
      ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (u a' - u a) ^ 2 * v a' ^ 2 := by
  rw [matHsNormSq_eq_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [mul_diagonal, comm_diag_apply, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

omit [Fintype n] [DecidableEq n] in
theorem herm_entry_mul {X : Matrix n n ℂ} (hX : X.IsHermitian) (a a' : n) :
    X a a' * X a' a = ((‖X a a'‖ ^ 2 : ℝ) : ℂ) := by
  rw [← hX.apply a' a, mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]

/-- `Re Tr (diag t X²) = ∑ |X_{a a'}|² t_a` for Hermitian `X`. -/
theorem trace_diag_sq {X : Matrix n n ℂ} (hX : X.IsHermitian) (t : n → ℝ) :
    (trace (diagonal (fun c => (t c : ℂ)) * (X * X))).re = ∑ a, ∑ a', ‖X a a'‖ ^ 2 * t a := by
  rw [trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diag_apply, diagonal_mul, mul_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [herm_entry_mul hX, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- **The double commutator in an eigenbasis.** For Hermitian `X` and real `t`, `κ`:
`Re Tr (diag t [X, [diag κ, X]]) = ∑ |X_{a a'}|² (t_a - t_{a'}) (κ_{a'} - κ_a)`. -/
theorem trace_double_comm {X : Matrix n n ℂ} (hX : X.IsHermitian) (t κ : n → ℝ) :
    (trace (diagonal (fun c => (t c : ℂ)) *
        (X * (diagonal (fun c => (κ c : ℂ)) * X - X * diagonal (fun c => (κ c : ℂ))) -
          (diagonal (fun c => (κ c : ℂ)) * X - X * diagonal (fun c => (κ c : ℂ))) * X))).re =
      ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (t a - t a') * (κ a' - κ a) := by
  have h1 : (trace (diagonal (fun c => (t c : ℂ)) *
        (X * (diagonal (fun c => (κ c : ℂ)) * X - X * diagonal (fun c => (κ c : ℂ))) -
          (diagonal (fun c => (κ c : ℂ)) * X - X * diagonal (fun c => (κ c : ℂ))) * X))).re =
      ∑ a, ∑ a', 2 * (‖X a a'‖ ^ 2 * t a * (κ a' - κ a)) := by
    rw [trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [diag_apply, diagonal_mul, sub_apply, mul_apply, mul_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [sub_apply, diagonal_mul, mul_diagonal]
    have e := herm_entry_mul hX a a'
    have e2 : t a * (X a a' * (κ a' * X a' a - X a' a * κ a) - (κ a * X a a' - X a a' * κ a') * X a' a) =
        (2 : ℂ) * ((X a a' * X a' a) * t a * (κ a' - κ a)) := by ring
    rw [e2, e]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [h1]
  have h2 : ∑ a, ∑ a', ‖X a a'‖ ^ 2 * t a * (κ a' - κ a) =
      ∑ a, ∑ a', ‖X a a'‖ ^ 2 * t a' * (κ a - κ a') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [← norm_star (X a' a), hX.apply a a']
  have h3 : ∑ a, ∑ a', 2 * (‖X a a'‖ ^ 2 * t a * (κ a' - κ a)) =
      ∑ a, ∑ a', ‖X a a'‖ ^ 2 * t a * (κ a' - κ a) + ∑ a, ∑ a', ‖X a a'‖ ^ 2 * t a' * (κ a - κ a') := by
    rw [← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    ring
  rw [h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a' _ => ?_
  ring

end Diagonal

/-! ### The logarithmic inequality -/

/-- `2 (u - 1) ≤ (u + 1) log u` for `u ≥ 1`. -/
theorem two_mul_sub_le_log {u : ℝ} (hu : 1 ≤ u) : 2 * (u - 1) ≤ (u + 1) * Real.log u := by
  set g : ℝ → ℝ := fun x => (x + 1) * Real.log x - 2 * (x - 1) with hg
  have hd : ∀ x, 0 < x → HasDerivAt g (Real.log x + (x + 1) / x - 2) x := by
    intro x hx
    have h1 := ((hasDerivAt_id x).add_const 1).mul (Real.hasDerivAt_log hx.ne')
    have h2 := ((hasDerivAt_id x).sub_const 1).const_mul 2
    convert h1.sub h2 using 1
    simp only [id]
    field_simp
  have hmono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro x hx
      exact (hd x (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x (lt_trans one_pos hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := lt_trans one_pos hx
      rw [(hd x hx0).deriv]
      have h1 := Real.one_sub_inv_le_log_of_pos hx0
      have h2 : (x + 1) / x = 1 + x⁻¹ := by field_simp
      rw [h2]
      linarith
  have := hmono (Set.self_mem_Ici) hu hu
  simp only [hg, Real.log_one, mul_zero, sub_self] at this
  linarith

/-- **The inequality of Section 6.3**: `4 (√x - √y)² ≤ (x - y) (log x - log y)` for `x, y > 0`. -/
theorem sqrt_sub_sq_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 * (√x - √y) ^ 2 ≤ (x - y) * (Real.log x - Real.log y) := by
  have key : ∀ a b : ℝ, 0 < b → b ≤ a →
      4 * (a - b) ^ 2 ≤ (a ^ 2 - b ^ 2) * (2 * (Real.log a - Real.log b)) := by
    intro a b hb hab
    have ha : 0 < a := lt_of_lt_of_le hb hab
    have hu : 1 ≤ a / b := (one_le_div hb).mpr hab
    have h1 := two_mul_sub_le_log hu
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have h2 : 2 * (a - b) ≤ (a + b) * (Real.log a - Real.log b) := by
      have := mul_le_mul_of_nonneg_left h1 hb.le
      have e1 : b * (2 * (a / b - 1)) = 2 * (a - b) := by field_simp
      have e2 : b * ((a / b + 1) * (Real.log a - Real.log b)) = (a + b) * (Real.log a - Real.log b) := by
        field_simp
      linarith
    have h3 : 0 ≤ a - b := by linarith
    nlinarith
  have hsx := Real.sq_sqrt hx.le
  have hsy := Real.sq_sqrt hy.le
  have hlx : Real.log x = 2 * Real.log √x := by
    rw [← Real.log_rpow (Real.sqrt_pos.mpr hx), Real.rpow_two, hsx]
  have hly : Real.log y = 2 * Real.log √y := by
    rw [← Real.log_rpow (Real.sqrt_pos.mpr hy), Real.rpow_two, hsy]
  rcases le_total √y √x with h | h
  · have := key √x √y (Real.sqrt_pos.mpr hy) h
    rw [hsx, hsy] at this
    rw [hlx, hly]
    linarith
  · have := key √y √x (Real.sqrt_pos.mpr hx) h
    rw [hsx, hsy] at this
    rw [hlx, hly]
    nlinarith

/-! ### The rotation to an energy eigenbasis -/

section Rotation
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] (D : Gibbs.Energy ι)

/-- The rotation `U ⊗ 1` to an eigenbasis of the energy, with the blank bits unchanged. -/
def rot : Gibbs.Op (ι × Blanks E) := D.U ⊗ₖ (1 : Gibbs.Op (Blanks E))

theorem rot_star_mul : (rot (E := E) D)ᴴ * rot D = 1 := by
  rw [rot, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, D.star_mul_U, Matrix.one_mul,
    one_kronecker_one]

theorem rot_mul_star : rot (E := E) D * (rot D)ᴴ = 1 := by
  rw [rot, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, D.U_mul_star, Matrix.one_mul,
    one_kronecker_one]

theorem rot_conj_kron (A : Gibbs.Op ι) (B : Gibbs.Op (Blanks E)) :
    (rot D)ᴴ * (A ⊗ₖ B) * rot D = D.toBasis A ⊗ₖ B := by
  rw [rot, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rfl

theorem rot_conj_mul (A B : Gibbs.Op (ι × Blanks E)) :
    (rot D)ᴴ * (A * B) * rot D = ((rot D)ᴴ * A * rot D) * ((rot D)ᴴ * B * rot D) := by
  calc (rot D)ᴴ * (A * B) * rot D = (rot D)ᴴ * A * (rot D * (rot D)ᴴ) * B * rot D := by
        rw [rot_mul_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem rot_conj_sub (A B : Gibbs.Op (ι × Blanks E)) :
    (rot D)ᴴ * (A - B) * rot D = (rot D)ᴴ * A * rot D - (rot D)ᴴ * B * rot D := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem trace_rot_conj (A : Gibbs.Op (ι × Blanks E)) : trace ((rot D)ᴴ * A * rot D) = trace A := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, rot_mul_star, Matrix.one_mul]

theorem hs_rot_conj (A : Gibbs.Op (ι × Blanks E)) : matHsNormSq ((rot D)ᴴ * A * rot D) = matHsNormSq A := by
  have h : ((rot D)ᴴ * A * rot D)ᴴ = (rot D)ᴴ * Aᴴ * rot D := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [matHsNormSq, matInner, matHsNormSq, matInner, h, ← rot_conj_mul, trace_rot_conj]

theorem rot_conj_herm {A : Gibbs.Op (ι × Blanks E)} (hA : A.IsHermitian) :
    ((rot D)ᴴ * A * rot D).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
    Matrix.mul_assoc]

theorem rot_conj_commute {A B : Gibbs.Op (ι × Blanks E)} (h : Commute A B) :
    Commute ((rot D)ᴴ * A * rot D) ((rot D)ᴴ * B * rot D) := by
  rw [Commute, SemiconjBy, ← rot_conj_mul, ← rot_conj_mul, h.eq]

end Rotation

/-! ### The excited blanks -/

section Weights
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The number of ones in a blank word. -/
def ones (b : Blanks E) : ℕ := #{e | b e = 1}

/-- Independent excitations of the blank bits with odds `x`: the weight of the word `b`. -/
def blankWeight (x : ℝ) (b : Blanks E) : ℝ := ∏ e, (if b e = 1 then x else 1) / (1 + x)

omit [DecidableEq E] in
theorem prod_ite_one (x : ℝ) (b : Blanks E) : ∏ e, (if b e = 1 then x else 1) = x ^ ones b := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

omit [DecidableEq E] in
theorem blankWeight_eq (x : ℝ) (b : Blanks E) :
    blankWeight x b = x ^ ones b / (1 + x) ^ Fintype.card E := by
  rw [blankWeight, Finset.prod_div_distrib, prod_ite_one, Finset.prod_const, Finset.card_univ]

omit [DecidableEq E] in
theorem blankWeight_pos {x : ℝ} (hx : 0 < x) (b : Blanks E) : 0 < blankWeight x b := by
  rw [blankWeight_eq]
  positivity

omit [DecidableEq E] in
theorem blankWeight_zero (x : ℝ) : blankWeight x (0 : Blanks E) = ((1 + x) ^ Fintype.card E)⁻¹ := by
  rw [blankWeight, Finset.prod_div_distrib]
  simp

/-- `∑_b w(b) c^{ones b} = ((1 + x c) / (1 + x))^{#E}`. -/
theorem sum_blankWeight_mul {x : ℝ} (hx : 0 ≤ x) (c : ℝ) :
    ∑ b : Blanks E, blankWeight x b * c ^ ones b = ((1 + x * c) / (1 + x)) ^ Fintype.card E := by
  have e : ∀ b : Blanks E, blankWeight x b * c ^ ones b =
      ∏ e, (if b e = 1 then x * c else 1) / (1 + x) := by
    intro b
    rw [blankWeight, ← prod_ite_one c b, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    split_ifs <;> ring
  simp only [e]
  rw [← Fintype.prod_sum (fun (e : E) (v : Fin 2) => (if v = 1 then x * c else 1) / (1 + x)),
    Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, zero_ne_one, if_false, if_true]
  have : 1 + x ≠ 0 := by linarith
  field_simp

theorem sum_blankWeight {x : ℝ} (hx : 0 ≤ x) : ∑ b : Blanks E, blankWeight x b = 1 := by
  have h := sum_blankWeight_mul (E := E) hx 1
  simp only [one_pow, mul_one] at h
  rw [h, div_self (by linarith : (1 + x) ≠ 0), one_pow]

end Weights

/-! ### Blank words and flips -/

section Flips
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- The projection on one blank word. -/
def wordProj (b : Blanks E) : Gibbs.Op (Blanks E) := diagonal fun c => if c = b then 1 else 0

omit [Fintype E] in
theorem flipAt_flipAt (e : E) (b : Blanks E) : flipAt e (flipAt e b) = b := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

theorem bitFlip_apply (e : E) (b c : Blanks E) : bitFlip e b c = if b = flipAt e c then 1 else 0 := rfl

omit [Fintype E] in
theorem flipAt_eq_iff (e : E) (c d : Blanks E) : flipAt e c = d ↔ c = flipAt e d :=
  ⟨fun h => by rw [← h, flipAt_flipAt], fun h => by rw [h, flipAt_flipAt]⟩

theorem mul_bitFlip_apply (e : E) (A : Gibbs.Op (Blanks E)) (c d : Blanks E) :
    (A * bitFlip e) c d = A c (flipAt e d) := by
  rw [mul_apply, Finset.sum_eq_single (flipAt e d)]
  · rw [bitFlip_apply, if_pos rfl, mul_one]
  · intro k _ hk
    rw [bitFlip_apply, if_neg hk, mul_zero]
  · simp

theorem bitFlip_mul_apply (e : E) (A : Gibbs.Op (Blanks E)) (c d : Blanks E) :
    (bitFlip e * A) c d = A (flipAt e c) d := by
  rw [mul_apply, Finset.sum_eq_single (flipAt e c)]
  · rw [bitFlip_apply, if_pos (flipAt_flipAt e c).symm, one_mul]
  · intro k _ hk
    rw [bitFlip_apply, if_neg (fun h => hk (by rw [h, flipAt_flipAt])), zero_mul]
  · simp

theorem bitFlip_mul_self (e : E) : bitFlip e * bitFlip e = 1 := by
  ext c d
  rw [bitFlip_mul_apply, bitFlip_apply, one_apply]
  simp only [flipAt_eq_iff, flipAt_flipAt]

theorem bitFlip_conj_wordProj (e : E) (b : Blanks E) :
    bitFlip e * wordProj b * bitFlip e = wordProj (flipAt e b) := by
  ext c c'
  rw [mul_bitFlip_apply, bitFlip_mul_apply, wordProj, wordProj, diagonal_apply, diagonal_apply]
  by_cases h : c = c'
  · subst h
    simp only [if_true, flipAt_eq_iff]
  · have h' : flipAt e c ≠ flipAt e c' := fun h'' => h (by
      rw [← flipAt_flipAt e c, h'', flipAt_flipAt])
    rw [if_neg h', if_neg h]

/-- The indicator word of a set of blank bits. -/
def indWord (s : Finset E) : Blanks E := fun e => if e ∈ s then 1 else 0

omit [Fintype E] in
theorem indWord_insert {s : Finset E} {e : E} (he : e ∉ s) :
    indWord (insert e s) = flipAt e (indWord s) := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp [indWord, flipAt, he]
  · simp [indWord, flipAt, h]

theorem indWord_ones (b : Blanks E) : indWord {e | b e = 1} = b := by
  funext e
  simp only [indWord, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · exact h.symm
  · have : b e = 0 := by
      rcases Fin.exists_fin_two.mp ⟨b e, rfl⟩ with h' | h'
      · exact h'
      · exact absurd h' h
    exact this.symm

omit [DecidableEq E] in
/-- `W X W† = X ⊗ |0⟩⟨0|`. -/
theorem blankIn_conj (X : Gibbs.Op ι) :
    (blankIn : Matrix (ι × Blanks E) ι ℂ) * X * (blankIn : Matrix (ι × Blanks E) ι ℂ)ᴴ =
      X ⊗ₖ wordProj 0 := by
  ext ⟨x, b⟩ ⟨x', b'⟩
  rw [mul_apply, Finset.sum_eq_single x']
  · rw [mul_apply, Finset.sum_eq_single x, kronecker_apply, wordProj, diagonal_apply]
    · simp only [blankIn_apply, conjTranspose_apply, true_and]
      split_ifs <;> simp_all
    · intro y _ hy
      simp [blankIn_apply, Ne.symm hy]
    · simp
  · intro y _ hy
    rw [conjTranspose_apply, blankIn_apply, if_neg (fun h => hy h.1.symm), star_zero, mul_zero]
  · simp

end Flips

/-! ### The law of the labels with excited blanks -/

section LabelLaw
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {D : Gibbs.Energy ι} {ℳ : Measurement ι I 𝒜} {J : Gibbs.Op (ι × Blanks E)} {lab : ι × Blanks E → I → 𝒜}

/-- The mean of a function of the labels when the blank input is the word `b`. -/
def blankMean (D : Gibbs.Energy ι) (J : Gibbs.Op (ι × Blanks E)) (lab : ι × Blanks E → I → 𝒜)
    (b : Blanks E) (u : (I → 𝒜) → ℝ) : ℝ :=
  (trace ((D.gibbs.mat ⊗ₖ wordProj b) * inTest J lab u)).re

omit [Nonempty ι] in
theorem inTest_eq_sum (u : (I → 𝒜) → ℝ) :
    inTest J lab u = ∑ z, (u z : ℂ) • inTest J lab (fun y => if y = z then 1 else 0) := by
  have h : labTest lab u = ∑ z, (u z : ℂ) • labTest lab (fun y => if y = z then 1 else 0) := by
    rw [labTest_sum]
    congr 1
    funext y
    simp
  rw [inTest, h, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, inTest]

theorem blankMean_eq_sum (b : Blanks E) (u : (I → 𝒜) → ℝ) :
    blankMean D J lab b u = ∑ z, u z * blankMean D J lab b (fun y => if y = z then 1 else 0) := by
  rw [blankMean, inTest_eq_sum, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, blankMean]

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem blankMean_sub (b : Blanks E) (u v : (I → 𝒜) → ℝ) :
    blankMean D J lab b v - blankMean D J lab b u = blankMean D J lab b (v - u) := by
  rw [blankMean, blankMean, blankMean, ← inTest_sub, Matrix.mul_sub, trace_sub, Complex.sub_re]

theorem blankMean_zero (hM : ReadsOff ℳ J lab) (u : (I → 𝒜) → ℝ) :
    blankMean D J lab 0 u = mean (ℳ.law D) u := by
  rw [blankMean, ← blankIn_conj, mean_eq_trace, obs_eq hM]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem wordProj_mul_self (b : Blanks E) : wordProj b * wordProj b = wordProj b := by
  rw [wordProj, diagonal_mul_diagonal]
  congr 1
  funext c
  split_ifs <;> simp

omit [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem wordProj_conjTranspose (b : Blanks E) : (wordProj b)ᴴ = wordProj b := by
  rw [wordProj, diagonal_conjTranspose]
  congr 1
  funext c
  simp only [Pi.star_apply]
  split_ifs <;> simp

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem blankMean_nonneg (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (b : Blanks E)
    {u : (I → 𝒜) → ℝ} (hu : ∀ z, 0 ≤ u z) : 0 ≤ blankMean D J lab b u := by
  set v : (I → 𝒜) → ℝ := fun z => √(u z)
  have hv : u = v * v := by
    funext z
    simp only [v, Pi.mul_apply]
    rw [Real.mul_self_sqrt (hu z)]
  set Q := gibbsRoot D ⊗ₖ wordProj b with hQ
  have hQQ : D.gibbs.mat ⊗ₖ wordProj b = Q * Q := by
    rw [hQ, ← mul_kronecker_mul, BiasBound.root_mul_root, wordProj_mul_self]
  have hQh : Qᴴ = Q := by
    rw [hQ, conjTranspose_kronecker, (BiasBound.root_isHermitian D).eq, wordProj_conjTranspose]
  set H := inTest J lab v
  have hHh : Hᴴ = H := inTest_conjTranspose v
  rw [blankMean, hv, ← inTest_mul hJ, hQQ]
  have : (trace (Q * Q * (H * H))).re = matHsNormSq (H * Q) := by
    rw [matHsNormSq, matInner, conjTranspose_mul, hQh, hHh]
    congr 1
    rw [Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [this]
  exact matHsNormSq_nonneg _

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem blankMean_mono (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (b : Blanks E)
    {u v : (I → 𝒜) → ℝ} (h : ∀ z, u z ≤ v z) : blankMean D J lab b u ≤ blankMean D J lab b v := by
  have := blankMean_nonneg (D := D) (lab := lab) hJ b (u := v - u) fun z => by simp [h z]
  rw [← blankMean_sub] at this
  linarith

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
/-- A flip of a blank bit does not change the means of the labels off its set. -/
theorem blankMean_flip (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) {e : E} {B : Finset I}
    (hfl : Blind J lab B ((1 : Gibbs.Op ι) ⊗ₖ bitFlip e)) {u : (I → 𝒜) → ℝ} (hu : Outside B u)
    (b : Blanks E) : blankMean D J lab (flipAt e b) u = blankMean D J lab b u := by
  set X : Gibbs.Op (ι × Blanks E) := (1 : Gibbs.Op ι) ⊗ₖ bitFlip e with hX
  have hXX : X * X = 1 := by
    rw [hX, ← mul_kronecker_mul, Matrix.one_mul, bitFlip_mul_self, one_kronecker_one]
  have hconj : D.gibbs.mat ⊗ₖ wordProj (flipAt e b) = X * (D.gibbs.mat ⊗ₖ wordProj b) * X := by
    rw [hX, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      bitFlip_conj_wordProj]
  have hc : X * inTest J lab u = inTest J lab u * X := (Blind.commute hJ hfl hu).eq
  rw [blankMean, blankMean, hconj]
  congr 1
  calc trace (X * (D.gibbs.mat ⊗ₖ wordProj b) * X * inTest J lab u)
      = trace ((D.gibbs.mat ⊗ₖ wordProj b) * (X * inTest J lab u) * X) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    _ = trace ((D.gibbs.mat ⊗ₖ wordProj b) * inTest J lab u) := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, hXX, Matrix.mul_one]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype 𝒜] [DecidableEq 𝒜] in
theorem outside_mono {B B' : Finset I} {g : (I → 𝒜) → ℝ} (h : Outside B' g) (hB : B ⊆ B') :
    Outside B g :=
  fun z z' hz => h z z' fun i hi => hz i fun hiB => hi (hB hiB)

omit [Fintype I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem blankMean_indWord (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) {box : E → Finset I}
    (hfl : ∀ e, Blind J lab (box e) ((1 : Gibbs.Op ι) ⊗ₖ bitFlip e)) (s : Finset E)
    {u : (I → 𝒜) → ℝ} (hu : Outside (s.biUnion box) u) :
    blankMean D J lab (indWord s) u = blankMean D J lab 0 u := by
  induction s using Finset.induction_on with
  | empty =>
    have : indWord (∅ : Finset E) = 0 := by
      funext e
      simp [indWord]
    rw [this]
  | insert e s he ih =>
    rw [indWord_insert he, blankMean_flip hJ (hfl e) (outside_mono hu ?_) (indWord s),
      ih (outside_mono hu ?_)]
    · intro i hi
      obtain ⟨e', he', hi'⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_biUnion.mpr ⟨e', Finset.mem_insert_of_mem he', hi'⟩
    · intro i hi
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_insert_self e s, hi⟩

end LabelLaw

/-! ### Conditional probabilities and fibers -/

section Fiber
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]

/-- The indicator of the words that agree with `z` off `B`. -/
def fiberInd (B : Finset I) (z y : I → 𝒜) : ℝ := if ∀ i, i ∉ B → y i = z i then 1 else 0

omit [Fintype 𝒜] in
theorem outside_fiberInd (B : Finset I) (z : I → 𝒜) : Outside B (fiberInd B z) := by
  intro y y' hy
  have : (∀ i, i ∉ B → y i = z i) ↔ (∀ i, i ∉ B → y' i = z i) :=
    ⟨fun h i hi => (hy i hi).symm.trans (h i hi), fun h i hi => (hy i hi).trans (h i hi)⟩
  simp only [fiberInd, this]

theorem fiberInd_insert {i : I} {B : Finset I} (hi : i ∉ B) (z y : I → 𝒜) :
    fiberInd (insert i B) z y = ∑ a, fiberInd B (Function.update z i a) y := by
  rw [Finset.sum_eq_single (y i)]
  · simp only [fiberInd]
    congr 1
    apply propext
    constructor
    · intro h j hj
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact h j (by simp [hji, hj])
    · intro h j hj
      have hji : j ≠ i := fun h' => hj (by simp [h'])
      have hjB : j ∉ B := fun h' => hj (Finset.mem_insert_of_mem h')
      have := h j hjB
      rwa [Function.update_of_ne hji] at this
  · intro a _ ha
    simp only [fiberInd]
    rw [if_neg]
    intro h
    have := h i hi
    rw [Function.update_self] at this
    exact ha this.symm
  · simp

omit [Fintype I] [DecidableEq 𝒜] in
/-- The conditional probability bound gives `∑_a π(z with z_i = a) ≤ e^Λ π(z)`. -/
theorem sum_update_le {π : (I → 𝒜) → ℝ} (hπ : ∀ y, 0 ≤ π y) {Λ : ℝ} {i : I} {z : I → 𝒜}
    (hc : Real.exp (-Λ) ≤ heatBath π i z (z i)) :
    ∑ a, π (Function.update z i a) ≤ Real.exp Λ * π z := by
  rw [heatBath, Function.update_eq_self] at hc
  set T := ∑ b, π (Function.update z i b)
  have hT : 0 ≤ T := Finset.sum_nonneg fun b _ => hπ _
  rcases hT.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (Real.exp_pos _).le (hπ z)
  · rw [le_div_iff₀ h] at hc
    have h2 : Real.exp Λ * Real.exp (-Λ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc T = Real.exp Λ * (Real.exp (-Λ) * T) := by rw [← mul_assoc, h2, one_mul]
      _ ≤ Real.exp Λ * π z := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

omit [DecidableEq 𝒜] in
theorem mean_ind_sum {ζ : Type*} [Fintype ζ] (π : (I → 𝒜) → ℝ) (g : ζ → (I → 𝒜) → ℝ) :
    mean π (fun y => ∑ a, g a y) = ∑ a, mean π (g a) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The cost of fixing the labels off `B`.** If every conditional probability of one label is at least
`e^{-Λ}`, then `π(z_{Bᶜ}) ≤ e^{Λ |B|} π(z)`. -/
theorem mean_fiberInd_le {π : (I → 𝒜) → ℝ} (hπ : ∀ y, 0 ≤ π y) {Λ : ℝ}
    (hc : ∀ i z a, Real.exp (-Λ) ≤ heatBath π i z a) (B : Finset I) (z : I → 𝒜) :
    mean π (fiberInd B z) ≤ Real.exp (Λ * #B) * π z := by
  induction B using Finset.induction_on generalizing z with
  | empty =>
    have : fiberInd (∅ : Finset I) z = fun y => if y = z then 1 else 0 := by
      funext y
      simp only [fiberInd, Finset.notMem_empty, not_false_eq_true, forall_const]
      congr 1
      exact propext ⟨fun h => funext h, fun h i => h ▸ rfl⟩
    rw [this, mean, Finset.sum_eq_single z]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  | insert i B hi ih =>
    have e : fiberInd (insert i B) z = fun y => ∑ a, fiberInd B (Function.update z i a) y :=
      funext fun y => fiberInd_insert hi z y
    rw [e, mean_ind_sum]
    calc ∑ a, mean π (fiberInd B (Function.update z i a))
        ≤ ∑ a, Real.exp (Λ * #B) * π (Function.update z i a) := Finset.sum_le_sum fun a _ => ih _
      _ = Real.exp (Λ * #B) * ∑ a, π (Function.update z i a) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (Λ * #B) * (Real.exp Λ * π z) :=
          mul_le_mul_of_nonneg_left (sum_update_le hπ (hc i z (z i))) (Real.exp_pos _).le
      _ = Real.exp (Λ * #(insert i B)) * π z := by
          rw [Finset.card_insert_of_notMem hi, ← mul_assoc, ← Real.exp_add]
          push_cast
          ring_nf

end Fiber

/-! ### The law of the labels under the excited state -/

section Excited
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {D : Gibbs.Energy ι} {ℳ : Measurement ι I 𝒜} {J : Gibbs.Op (ι × Blanks E)} {lab : ι × Blanks E → I → 𝒜}

/-- With the blank input `b`, the mean of a nonnegative function of the labels is at most
`e^{Λ N₀ ones b}` times its mean under `π`. -/
theorem blankMean_le (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (hM : ReadsOff ℳ J lab)
    {box : E → Finset I} {N₀ : ℕ} {Λ G : ℝ} (hR : BlankParts D ℳ J lab box N₀ Λ G) (hΛ : 0 ≤ Λ)
    (b : Blanks E) {u : (I → 𝒜) → ℝ} (hu : ∀ z, 0 ≤ u z) :
    blankMean D J lab b u ≤ Real.exp (Λ * N₀ * ones b) * mean (ℳ.law D) u := by
  set s : Finset E := {e | b e = 1} with hs
  have hb : indWord s = b := indWord_ones b
  have hπ : ∀ y, 0 ≤ ℳ.law D y := law_nonneg hJ hM
  have hcard : (#(s.biUnion box) : ℝ) ≤ N₀ * ones b := by
    have h1 : #(s.biUnion box) ≤ ∑ e ∈ s, #(box e) := Finset.card_biUnion_le
    have h2 : ∑ e ∈ s, #(box e) ≤ ∑ _e ∈ s, N₀ := Finset.sum_le_sum fun e _ => hR.card_le e
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 : #s = ones b := rfl
    rw [h3] at h2
    have := h1.trans h2
    rw [mul_comm]
    exact_mod_cast this
  have hz : ∀ z, blankMean D J lab b (fun y => if y = z then 1 else 0) ≤
      Real.exp (Λ * N₀ * ones b) * ℳ.law D z := by
    intro z
    calc blankMean D J lab b (fun y => if y = z then 1 else 0)
        ≤ blankMean D J lab b (fiberInd (s.biUnion box) z) := by
          refine blankMean_mono hJ b fun y => ?_
          by_cases h : y = z
          · subst h; simp [fiberInd]
          · simp only [h, if_false, fiberInd]
            split_ifs <;> norm_num
      _ = mean (ℳ.law D) (fiberInd (s.biUnion box) z) := by
          have h1 := blankMean_indWord (D := D) hJ hR.blind_flip s (outside_fiberInd (s.biUnion box) z)
          rw [hb] at h1
          rw [h1, blankMean_zero hM]
      _ ≤ Real.exp (Λ * #(s.biUnion box)) * ℳ.law D z := mean_fiberInd_le hπ hR.cond_ge _ z
      _ ≤ Real.exp (Λ * N₀ * ones b) * ℳ.law D z := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hπ z)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hcard hΛ
  rw [blankMean_eq_sum, mean, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  calc u z * blankMean D J lab b (fun y => if y = z then 1 else 0)
      ≤ u z * (Real.exp (Λ * N₀ * ones b) * ℳ.law D z) := mul_le_mul_of_nonneg_left (hz z) (hu z)
    _ = Real.exp (Λ * N₀ * ones b) * (ℳ.law D z * u z) := by ring

/-- The state of the system with excited blanks, `ρ ⊗ ω`, with odds `x` for every blank bit. -/
def excited (D : Gibbs.Energy ι) (x : ℝ) : Gibbs.Op (ι × Blanks E) :=
  D.gibbs.mat ⊗ₖ diagonal fun b => (blankWeight x b : ℂ)

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem diagonal_eq_sum_wordProj (w : Blanks E → ℝ) :
    diagonal (fun b => (w b : ℂ)) = ∑ b, (w b : ℂ) • wordProj b := by
  ext c c'
  rw [Matrix.sum_apply, diagonal_apply]
  simp only [Matrix.smul_apply, wordProj, diagonal_apply, smul_eq_mul]
  by_cases h : c = c'
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · rw [if_neg h]
    simp [h]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype 𝒜] [DecidableEq 𝒜] in
theorem kron_sum {κ : Type*} [Fintype κ] (A : Gibbs.Op ι) (B : κ → Gibbs.Op (Blanks E)) :
    A ⊗ₖ (∑ k, B k) = ∑ k, A ⊗ₖ B k := by
  ext p p'
  simp [Matrix.sum_apply, Finset.mul_sum]

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem trace_excited (x : ℝ) (u : (I → 𝒜) → ℝ) :
    (trace (excited D x * inTest J lab u)).re = ∑ b, blankWeight x b * blankMean D J lab b u := by
  rw [excited, diagonal_eq_sum_wordProj, kron_sum, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [kronecker_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, blankMean]

/-- `(1 + y)^n ≤ 2` if `y ≤ 1 / (2 n + 1)`. -/
theorem one_add_pow_le_two {y : ℝ} {n : ℕ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / (2 * n + 1)) : (1 + y) ^ n ≤ 2 := by
  have h1 : (1 + y) ^ n ≤ Real.exp (n * y) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) n
  have h2 : (n : ℝ) * y ≤ 1 / 2 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (n : ℝ) * y ≤ n * (1 / (2 * n + 1)) := mul_le_mul_of_nonneg_left hy hn
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have h3 : Real.exp (1 / 2) ≤ 2 := by
    have h4 : 1 / 2 ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2))]
    have h5 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 2)]
  exact h1.trans ((Real.exp_le_exp.mpr h2).trans h3)

/-- **The law of the labels under the excited state is at most twice `π`.** -/
theorem trace_excited_le (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (hM : ReadsOff ℳ J lab)
    {box : E → Finset I} {N₀ : ℕ} {Λ G : ℝ} (hR : BlankParts D ℳ J lab box N₀ Λ G) (hΛ : 0 ≤ Λ)
    {x : ℝ} (hx : 0 < x) (hxc : x * Real.exp (Λ * N₀) ≤ 1 / (2 * Fintype.card E + 1))
    {u : (I → 𝒜) → ℝ} (hu : ∀ z, 0 ≤ u z) :
    (trace (excited D x * inTest J lab u)).re ≤ 2 * mean (ℳ.law D) u := by
  have hm : 0 ≤ mean (ℳ.law D) u := Finset.sum_nonneg fun z _ => mul_nonneg (law_nonneg hJ hM z) (hu z)
  rw [trace_excited]
  calc ∑ b, blankWeight x b * blankMean D J lab b u
      ≤ ∑ b, blankWeight x b * (Real.exp (Λ * N₀) ^ ones b * mean (ℳ.law D) u) := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (blankWeight_pos hx b).le
        rw [← Real.exp_nat_mul, mul_comm (ones b : ℝ)]
        exact blankMean_le hJ hM hR hΛ b hu
    _ = (∑ b, blankWeight x b * Real.exp (Λ * N₀) ^ ones b) * mean (ℳ.law D) u := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = ((1 + x * Real.exp (Λ * N₀)) / (1 + x)) ^ Fintype.card E * mean (ℳ.law D) u := by
        rw [sum_blankWeight_mul hx.le]
    _ ≤ 2 * mean (ℳ.law D) u := by
        refine mul_le_mul_of_nonneg_right ?_ hm
        have h1 : (1 + x * Real.exp (Λ * N₀)) / (1 + x) ≤ 1 + x * Real.exp (Λ * N₀) :=
          div_le_self (by positivity) (by linarith)
        have h2 : 0 ≤ (1 + x * Real.exp (Λ * N₀)) / (1 + x) := by positivity
        exact (pow_le_pow_left₀ h2 h1 _).trans (one_add_pow_le_two (by positivity) hxc)

end Excited

/-! ### Traces against the excited state -/

section Terms
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {D : Gibbs.Energy ι} {ℳ : Measurement ι I 𝒜} {J : Gibbs.Op (ι × Blanks E)} {lab : ι × Blanks E → I → 𝒜}

/-- The square root `√ρ ⊗ √ω` of the excited state. -/
def excitedRoot (D : Gibbs.Energy ι) (x : ℝ) : Gibbs.Op (ι × Blanks E) :=
  gibbsRoot D ⊗ₖ diagonal fun b => ((√(blankWeight x b) : ℝ) : ℂ)

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem excitedRoot_sq {x : ℝ} (hx : 0 ≤ x) : excitedRoot (E := E) D x * excitedRoot D x = excited D x := by
  rw [excitedRoot, ← mul_kronecker_mul, BiasBound.root_mul_root, diagonal_mul_diagonal, excited]
  congr 2
  funext b
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by rw [blankWeight_eq]; positivity)]

omit [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem excitedRoot_conjTranspose (x : ℝ) : (excitedRoot (E := E) D x)ᴴ = excitedRoot D x := by
  rw [excitedRoot, conjTranspose_kronecker, (BiasBound.root_isHermitian D).eq, diagonal_conjTranspose]
  congr 2
  funext b
  simp

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem excited_conjTranspose {x : ℝ} (hx : 0 ≤ x) : (excited (E := E) D x)ᴴ = excited D x := by
  rw [← excitedRoot_sq hx, conjTranspose_mul, excitedRoot_conjTranspose]

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] in
/-- `(A ⊗ 1) √τ = √τ (θ(A) ⊗ 1)`. -/
theorem kron_mul_excitedRoot (x : ℝ) (A : Gibbs.Op ι) :
    (A ⊗ₖ (1 : Gibbs.Op (Blanks E))) * excitedRoot D x = excitedRoot D x * (theta D A ⊗ₖ 1) := by
  rw [excitedRoot, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    root_mul_theta]

omit [Nonempty ι] [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] [DecidableEq ι] in
theorem kron_mul_apply {m : Type*} [Fintype m] (A : Gibbs.Op ι) (Z : Matrix (ι × Blanks E) m ℂ)
    (x : ι) (b : Blanks E) (y : m) :
    ((A ⊗ₖ (1 : Gibbs.Op (Blanks E))) * Z) (x, b) y = (A * colShift Z) x (b, y) := by
  rw [mul_apply, mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [colShift]
  · intro b' _ hb'
    simp [Ne.symm hb']
  · simp

omit [Nonempty ι] [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] [DecidableEq ι] in
theorem trace_kron_eq {m : Type*} [Fintype m] (A : Gibbs.Op ι) (Z : Matrix (ι × Blanks E) m ℂ) :
    trace (Zᴴ * (A ⊗ₖ (1 : Gibbs.Op (Blanks E))) * Z) = trace ((colShift Z)ᴴ * A * colShift Z) := by
  have lhs : trace (Zᴴ * (A ⊗ₖ (1 : Gibbs.Op (Blanks E))) * Z) =
      ∑ j, ∑ x, ∑ b, star (Z (x, b) j) * (A * colShift Z) x (b, j) := by
    rw [Matrix.mul_assoc, trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
    rw [conjTranspose_apply, kron_mul_apply]
  have rhs : trace ((colShift Z)ᴴ * A * colShift Z) =
      ∑ b, ∑ j, ∑ x, star (Z (x, b) j) * (A * colShift Z) x (b, j) := by
    rw [Matrix.mul_assoc, trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [conjTranspose_apply]
    rfl
  rw [lhs, rhs]
  calc ∑ j, ∑ x, ∑ b, star (Z (x, b) j) * (A * colShift Z) x (b, j)
      = ∑ j, ∑ b, ∑ x, star (Z (x, b) j) * (A * colShift Z) x (b, j) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] [Nonempty ι] in
theorem abs_re_trace_kron_le {m : Type*} [Fintype m] (A : Gibbs.Op ι) (Z : Matrix (ι × Blanks E) m ℂ) :
    |(trace (Zᴴ * (A ⊗ₖ (1 : Gibbs.Op (Blanks E))) * Z)).re| ≤ ‖A‖ * matHsNormSq Z := by
  rw [trace_kron_eq, ← hs_colShift Z]
  have h1 := ThermalForms.quadL_le (colShift Z) A
  have h2 := ThermalForms.quadL_le (colShift Z) (-A)
  rw [ThermalForms.quadL_apply] at h1 h2
  rw [norm_neg, Matrix.mul_neg, Matrix.neg_mul, trace_neg, Complex.neg_re] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **The bound for one term**, the paper's `|Tr τ [h, [D', h]]| ≤ 4 η Tr (τ h²)`. -/
theorem term_bound {x : ℝ} (hx : 0 ≤ x) {A H : Gibbs.Op (ι × Blanks E)} {B : Gibbs.Op ι}
    (hB : B.IsHermitian) (hA : A = B ⊗ₖ (1 : Gibbs.Op (Blanks E))) (hH : Hᴴ = H) {η : ℝ}
    (hn : ‖B‖ ≤ η) (ht : ‖theta D B‖ ≤ η) :
    |(trace (excited D x * (H * (A * H - H * A) - (A * H - H * A) * H))).re| ≤
      4 * η * (trace (excited D x * (H * H))).re := by
  have hR : (excitedRoot (E := E) D x)ᴴ = excitedRoot D x := excitedRoot_conjTranspose x
  have hRR : excitedRoot (E := E) D x * excitedRoot D x = excited D x := excitedRoot_sq hx
  set R := excitedRoot (E := E) D x
  have hY : (trace (excited D x * (H * H))).re = matHsNormSq (H * R) := by
    rw [matHsNormSq, matInner, conjTranspose_mul, hR, hH, ← hRR]
    congr 1
    rw [Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hAh : Aᴴ = A := by rw [hA, conjTranspose_kronecker, hB.eq, conjTranspose_one]
  have hAR : A * R = R * (theta D B ⊗ₖ (1 : Gibbs.Op (Blanks E))) := by
    rw [hA]; exact kron_mul_excitedRoot x B
  have t1 : trace (excited D x * (H * A * H)) = trace ((H * R)ᴴ * A * (H * R)) := by
    rw [conjTranspose_mul, hR, hH, ← hRR]
    rw [Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t2 : trace (excited D x * (H * H * A)) =
      trace (((H * R)ᴴ)ᴴ * (theta D B ⊗ₖ 1) * (H * R)ᴴ) := by
    rw [conjTranspose_conjTranspose, conjTranspose_mul, hR, hH, ← hRR]
    calc trace (R * R * (H * H * A)) = trace (R * H * H * (A * R)) := by
          rw [Matrix.mul_assoc, trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = trace (R * H * H * R * (theta D B ⊗ₖ 1)) := by
          rw [hAR]
          simp only [Matrix.mul_assoc]
      _ = trace (H * R * (theta D B ⊗ₖ 1) * (R * H)) := by
          rw [show R * H * H * R * (theta D B ⊗ₖ 1) = R * (H * H * R * (theta D B ⊗ₖ 1)) by
            simp only [Matrix.mul_assoc], trace_mul_comm R,
            show H * H * R * (theta D B ⊗ₖ 1) * R = H * (H * R * (theta D B ⊗ₖ 1) * R) by
            simp only [Matrix.mul_assoc]]
          conv_lhs => rw [trace_mul_comm H]
          simp only [Matrix.mul_assoc]
  have t3 : (trace (excited D x * (A * H * H))).re = (trace (excited D x * (H * H * A))).re := by
    have e : (excited D x * (A * H * H))ᴴ = H * H * A * excited D x := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hH, hAh, excited_conjTranspose hx]
      simp only [Matrix.mul_assoc]
    have e2 : trace (H * H * A * excited D x) = trace (excited D x * (H * H * A)) := trace_mul_comm _ _
    have e3 := Matrix.trace_conjTranspose (excited D x * (A * H * H))
    rw [e, e2] at e3
    rw [e3, Complex.star_def, Complex.conj_re]
  have expand : trace (excited D x * (H * (A * H - H * A) - (A * H - H * A) * H)) =
      2 * trace (excited D x * (H * A * H)) - trace (excited D x * (H * H * A)) -
        trace (excited D x * (A * H * H)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc]
    ring
  rw [expand, Complex.sub_re, Complex.sub_re, t3]
  have e1 : (2 * trace (excited D x * (H * A * H))).re = 2 * (trace ((H * R)ᴴ * A * (H * R))).re := by
    rw [t1]
    simp [Complex.mul_re]
  rw [e1, t2, hY]
  have b1 := abs_re_trace_kron_le B (H * R)
  have b2 := abs_re_trace_kron_le (theta D B) (H * R)ᴴ
  rw [← hA] at b1
  rw [ThermalForms.hsSq_conjTranspose] at b2
  have h0 := matHsNormSq_nonneg (H * R)
  have hb1 : ‖B‖ * matHsNormSq (H * R) ≤ η * matHsNormSq (H * R) := mul_le_mul_of_nonneg_right hn h0
  have hb2 : ‖theta D B‖ * matHsNormSq (H * R) ≤ η * matHsNormSq (H * R) :=
    mul_le_mul_of_nonneg_right ht h0
  rw [abs_le] at b1 b2 ⊢
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]

/-- Replacing `f` by `h = f - g` in the double commutator, if `g` commutes with `T` and with `h`. -/
theorem double_comm_replace {n : Type*} [Fintype n] [DecidableEq n] {F H G T : Matrix n n ℂ}
    (hF : F = H + G) (hGT : Commute G T) (hGH : Commute G H) :
    F * (T * F - F * T) - (T * F - F * T) * F = H * (T * H - H * T) - (T * H - H * T) * H := by
  have hK : T * F - F * T = T * H - H * T := by
    rw [hF, Matrix.mul_add, Matrix.add_mul, hGT.eq]
    abel
  have hGK : G * (T * H - H * T) = (T * H - H * T) * G := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hGT.eq, Matrix.mul_assoc, hGH.eq,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc G H T, hGH.eq, Matrix.mul_assoc H G T, hGT.eq]
    simp only [Matrix.mul_assoc]
  rw [hK, hF, Matrix.add_mul, Matrix.mul_add, hGK]
  abel

end Terms

/-! ### The rotated frame -/

section Rotated
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E]
  (D : Gibbs.Energy ι)

theorem rot_conj_root :
    (rot D)ᴴ * (gibbsRoot D ⊗ₖ wordProj (0 : Blanks E)) * rot D =
      diagonal (fun a : ι × Blanks E => ((ThermalForms.sv D a.1 * (if a.2 = 0 then 1 else 0) : ℝ) : ℂ)) := by
  rw [rot_conj_kron, ThermalForms.root_basis, wordProj, diagonal_kronecker_diagonal]
  congr 1
  funext a
  split_ifs <;> simp

theorem rot_conj_excited (x : ℝ) :
    (rot D)ᴴ * excited (E := E) D x * rot D =
      diagonal (fun a : ι × Blanks E => ((D.gibbs.p a.1 * blankWeight x a.2 : ℝ) : ℂ)) := by
  rw [excited, rot_conj_kron, ThermalForms.mat_basis, diagonal_kronecker_diagonal]
  congr 1
  funext a
  push_cast
  rfl

omit [Nonempty ι] in
theorem rot_conj_proj (e : E) :
    (rot D)ᴴ * ((1 : Gibbs.Op ι) ⊗ₖ bitProj e) * rot D =
      diagonal (fun a : ι × Blanks E => ((if a.2 e = 1 then 1 else 0 : ℝ) : ℂ)) := by
  rw [rot_conj_kron, D.toBasis_one, bitProj, ← diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  funext a
  split_ifs <;> simp

omit [Nonempty ι] in
theorem rot_conj_energy :
    (rot D)ᴴ * (D.mat ⊗ₖ (1 : Gibbs.Op (Blanks E))) * rot D =
      diagonal (fun a : ι × Blanks E => ((D.E a.1 : ℝ) : ℂ)) := by
  rw [rot_conj_kron, Gibbs.Energy.mat, show D.U * diagonal (fun i => (D.E i : ℂ)) * D.Uᴴ =
    D.fromBasis (diagonal fun i => (D.E i : ℂ)) from rfl, D.to_from, ← diagonal_one,
    diagonal_kronecker_diagonal]
  congr 1
  funext a
  simp

omit [Nonempty ι] [DecidableEq E] [Fintype ι] [DecidableEq ι] [Fintype E] in
theorem sum_kron {κ : Type*} [Fintype κ] (A : κ → Gibbs.Op ι) (B : Gibbs.Op (Blanks E)) :
    (∑ k, A k) ⊗ₖ B = ∑ k, A k ⊗ₖ B := by
  ext p p'
  simp [Matrix.sum_apply, Finset.sum_mul]

end Rotated

/-! ### Double commutators -/

section DoubleComm
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The double commutator `[X, [T, X]]`. -/
def dcomm (X T : Matrix n n ℂ) : Matrix n n ℂ := X * (T * X - X * T) - (T * X - X * T) * X

omit [DecidableEq n] in
theorem dcomm_add (X T₁ T₂ : Matrix n n ℂ) : dcomm X (T₁ + T₂) = dcomm X T₁ + dcomm X T₂ := by
  simp only [dcomm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul]
  abel

omit [DecidableEq n] in
theorem dcomm_smul (X T : Matrix n n ℂ) (c : ℂ) : dcomm X (c • T) = c • dcomm X T := by
  simp only [dcomm, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, smul_sub]

omit [DecidableEq n] in
theorem dcomm_finset_sum {κ : Type*} (X : Matrix n n ℂ) (T : κ → Matrix n n ℂ) (s : Finset κ) :
    dcomm X (∑ k ∈ s, T k) = ∑ k ∈ s, dcomm X (T k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dcomm]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, dcomm_add, ih]

omit [DecidableEq n] in
theorem dcomm_sum {κ : Type*} [Fintype κ] (X : Matrix n n ℂ) (T : κ → Matrix n n ℂ) :
    dcomm X (∑ k, T k) = ∑ k, dcomm X (T k) := dcomm_finset_sum X T Finset.univ

/-- If `G` commutes with `diag y`, then `G_{a a'} = 0` whenever `y_a ≠ y_{a'}`. -/
theorem entry_zero_of_commute {G : Matrix n n ℂ} {y : n → ℝ}
    (h : Commute G (diagonal fun c => (y c : ℂ))) {a a' : n} (hy : y a ≠ y a') : G a a' = 0 := by
  have e := congrFun (congrFun h.eq a) a'
  rw [mul_diagonal, diagonal_mul] at e
  have e2 : G a a' * ((y a' - y a : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination e
  rcases mul_eq_zero.mp e2 with h1 | h1
  · exact h1
  · exact absurd (by exact_mod_cast h1) (sub_ne_zero.mpr (Ne.symm hy))

omit [DecidableEq n] in
/-- For Hermitian `H`, `∑ |H_{a a'}|² w_{a'} = ∑ |H_{a a'}|² w_a`. -/
theorem sum_herm_swap {H : Matrix n n ℂ} (hH : H.IsHermitian) (w : n → ℝ) :
    ∑ a, ∑ a', ‖H a a'‖ ^ 2 * w a' = ∑ a, ∑ a', ‖H a a'‖ ^ 2 * w a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [← hH.apply a a', norm_star]

end DoubleComm

/-! ### A pointwise inequality -/

/-- The scalar core of Eqs. (55) and (56). -/
theorem pointwise_le {c z z' t t' κ κ' Y : ℝ} (hc : 0 < c) (hz : z = 0 ∨ z = 1)
    (hY : (z' - z) ^ 2 ≤ Y) (ht : 0 < t) (ht' : 0 < t') (hlog : Real.log t' - Real.log t = κ - κ') :
    (√c * √t' * z' - √c * √t * z) ^ 2 ≤ 2 * c * (Y * t' + 1 / 4 * ((t - t') * (κ' - κ))) := by
  have h1 := sqrt_sub_sq_le ht' ht
  rw [hlog] at h1
  have hst' := Real.sq_sqrt ht'.le
  have hcs := Real.sq_sqrt hc.le
  have e : √c * √t' * z' - √c * √t * z = √c * ((z' - z) * √t' + z * (√t' - √t)) := by ring
  rw [e, mul_pow, hcs]
  have h2 : ((z' - z) * √t' + z * (√t' - √t)) ^ 2 ≤
      2 * ((z' - z) ^ 2 * √t' ^ 2) + 2 * (z ^ 2 * (√t' - √t) ^ 2) := by
    nlinarith [sq_nonneg ((z' - z) * √t' - z * (√t' - √t))]
  have hz2 : z ^ 2 ≤ 1 := by rcases hz with h | h <;> rw [h] <;> norm_num
  have h3 : z ^ 2 * (√t' - √t) ^ 2 ≤ (√t' - √t) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hz2
  have h4 : (z' - z) ^ 2 * √t' ^ 2 ≤ Y * t' := by
    rw [hst']
    exact mul_le_mul_of_nonneg_right hY ht'.le
  have h5 : (t' - t) * (κ - κ') = (t - t') * (κ' - κ) := by ring
  rw [h5] at h1
  have h6 : 0 ≤ (√t' - √t) ^ 2 := sq_nonneg _
  nlinarith


/-! ### The two bounds for one blank bit, entrywise -/

section BlankEntries
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The single commutator and the double commutator with the projection of one blank bit, in an eigenbasis of
the excited state: `∑ |X_{a a'}|² (y_{a'} - y_a)² t_{a'} ≤ Tr (τ H²)` and
`Tr (τ [X, [diag y, X]]) ≤ 2 Tr (τ H²)`, where `X = H + G` and `G` commutes with `diag y`. -/
theorem blank_entry_bounds {X H G : Matrix n n ℂ} (hX : X.IsHermitian) (hH : H.IsHermitian)
    (hXHG : X = H + G) {y t : n → ℝ} (hG : Commute G (diagonal fun a => (y a : ℂ)))
    (hy : ∀ a, y a = 0 ∨ y a = 1) (ht : ∀ a, 0 < t a) :
    ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (y a' - y a) ^ 2 * t a' ≤
        (trace (diagonal (fun a => (t a : ℂ)) * (H * H))).re ∧
      (trace (diagonal (fun a => (t a : ℂ)) * dcomm X (diagonal fun a => (y a : ℂ)))).re ≤
        2 * (trace (diagonal (fun a => (t a : ℂ)) * (H * H))).re := by
  have hXH : ∀ a a', y a ≠ y a' → X a a' = H a a' := fun a a' hya => by
    rw [hXHG, add_apply, entry_zero_of_commute hG hya, add_zero]
  constructor
  · have hentry : ∀ a a', ‖X a a'‖ ^ 2 * (y a' - y a) ^ 2 * t a' ≤ ‖H a a'‖ ^ 2 * t a' := by
      intro a a'
      by_cases hya : y a = y a'
      · rw [hya, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul]
        exact mul_nonneg (sq_nonneg _) (ht a').le
      · rw [hXH a a' hya]
        have h1 : (y a' - y a) ^ 2 ≤ 1 := by
          rcases hy a with h | h <;> rcases hy a' with h' | h' <;> rw [h, h'] <;> norm_num
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖H a a'‖)
        have h3 := ht a'
        nlinarith
    calc ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (y a' - y a) ^ 2 * t a' ≤ ∑ a, ∑ a', ‖H a a'‖ ^ 2 * t a' :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => hentry a a'
      _ = ∑ a, ∑ a', ‖H a a'‖ ^ 2 * t a := sum_herm_swap hH t
      _ = (trace (diagonal (fun a => (t a : ℂ)) * (H * H))).re := (trace_diag_sq hH t).symm
  · rw [dcomm, trace_double_comm hX t y]
    have hentry : ∀ a a', ‖X a a'‖ ^ 2 * (t a - t a') * (y a' - y a) ≤
        ‖H a a'‖ ^ 2 * t a + ‖H a a'‖ ^ 2 * t a' := by
      intro a a'
      have hpos := add_nonneg (mul_nonneg (sq_nonneg ‖H a a'‖) (ht a).le)
        (mul_nonneg (sq_nonneg ‖H a a'‖) (ht a').le)
      by_cases hya : y a = y a'
      · rw [hya, sub_self, mul_zero]
        exact hpos
      · rw [hXH a a' hya]
        have h1 : (t a - t a') * (y a' - y a) ≤ t a + t a' := by
          have := ht a
          have := ht a'
          rcases hy a with h | h <;> rcases hy a' with h' | h' <;> rw [h, h'] <;> nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖H a a'‖)
        nlinarith
    calc ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (t a - t a') * (y a' - y a)
        ≤ ∑ a, ∑ a', (‖H a a'‖ ^ 2 * t a + ‖H a a'‖ ^ 2 * t a') :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => hentry a a'
      _ = 2 * ∑ a, ∑ a', ‖H a a'‖ ^ 2 * t a := by
          simp only [Finset.sum_add_distrib]
          rw [sum_herm_swap hH t]
          ring
      _ = 2 * (trace (diagonal (fun a => (t a : ℂ)) * (H * H))).re := by rw [trace_diag_sq hH t]

end BlankEntries

/-! ### Eq. (54) -/

/-- **Eq. (54)** in matrix form: for Hermitian `R`, `F`, `Re Tr (R² F²) - Re Tr (R F R F) = ½ ‖[F, R]‖₂²`. -/
theorem comm_hs_eq {n : Type*} [Fintype n] [DecidableEq n] {R F : Matrix n n ℂ} (hR : Rᴴ = R)
    (hF : Fᴴ = F) :
    (trace (R * R * (F * F))).re - (trace (R * F * R * F)).re = 1 / 2 * matHsNormSq (F * R - R * F) := by
  have e : (F * R - R * F)ᴴ * (F * R - R * F) =
      R * F * F * R - R * F * R * F - F * R * F * R + F * R * R * F := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hR, hF]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have t1 : trace (R * F * F * R) = trace (R * R * (F * F)) := by
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t2 : trace (F * R * F * R) = trace (R * F * R * F) := by
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t3 : trace (F * R * R * F) = trace (R * R * (F * F)) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (F * F), trace_mul_comm]
  rw [matHsNormSq, matInner, e, trace_add, trace_sub, trace_sub, t1, t2, t3]
  simp only [Complex.add_re, Complex.sub_re]
  ring

theorem trace_conj_one {m k : Type*} [Fintype m] [Fintype k] (A : Matrix m m ℂ) (B : Matrix k m ℂ)
    (X : Matrix k k ℂ) : trace (A * (Bᴴ * X * B)) = trace (B * A * Bᴴ * X) := by
  calc trace (A * (Bᴴ * X * B)) = trace ((A * Bᴴ * X) * B) := by simp only [Matrix.mul_assoc]
    _ = trace (B * (A * Bᴴ * X)) := trace_mul_comm _ _
    _ = trace (B * A * Bᴴ * X) := by simp only [Matrix.mul_assoc]

theorem trace_conj_two {m k : Type*} [Fintype m] [Fintype k] (A : Matrix m m ℂ) (B : Matrix k m ℂ)
    (X : Matrix k k ℂ) :
    trace (A * (Bᴴ * X * B) * A * (Bᴴ * X * B)) = trace (B * A * Bᴴ * X * (B * A * Bᴴ) * X) := by
  calc trace (A * (Bᴴ * X * B) * A * (Bᴴ * X * B)) = trace ((A * Bᴴ * X * B * A * Bᴴ * X) * B) := by
        simp only [Matrix.mul_assoc]
    _ = trace (B * (A * Bᴴ * X * B * A * Bᴴ * X)) := trace_mul_comm _ _
    _ = trace (B * A * Bᴴ * X * (B * A * Bᴴ) * X) := by simp only [Matrix.mul_assoc]

section TimeZero
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {D : Gibbs.Energy ι} {ℳ : Measurement ι I 𝒜} {J : Gibbs.Op (ι × Blanks E)} {lab : ι × Blanks E → I → 𝒜}

/-- **Eq. (54).** `I₀(f) = E_π f² - (F, F)_s = ½ ‖[f, √ρ₀]‖₂²` with `√ρ₀ = W S W† = S ⊗ |0⟩⟨0|`, in the input
picture. -/
theorem timeZero_eq (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (hM : ReadsOff ℳ J lab)
    (f : (I → 𝒜) → ℝ) :
    mean (ℳ.law D) (fun z => f z ^ 2) - overlap D 1 (ℳ.obs f) =
      1 / 2 * matHsNormSq (inTest J lab f * (gibbsRoot D ⊗ₖ wordProj 0) -
        (gibbsRoot D ⊗ₖ wordProj 0) * inTest J lab f) := by
  have hR : (gibbsRoot D ⊗ₖ wordProj (0 : Blanks E))ᴴ = gibbsRoot D ⊗ₖ wordProj 0 := by
    rw [conjTranspose_kronecker, (BiasBound.root_isHermitian D).eq, wordProj_conjTranspose]
  have hRR : (gibbsRoot D ⊗ₖ wordProj (0 : Blanks E)) * (gibbsRoot D ⊗ₖ wordProj 0) =
      D.gibbs.mat ⊗ₖ wordProj 0 := by
    rw [← mul_kronecker_mul, BiasBound.root_mul_root, wordProj_mul_self]
  have h1 : mean (ℳ.law D) (fun z => f z ^ 2) =
      (trace ((gibbsRoot D ⊗ₖ wordProj (0 : Blanks E)) * (gibbsRoot D ⊗ₖ wordProj 0) *
        (inTest J lab f * inTest J lab f))).re := by
    have e : (fun z => f z ^ 2) = f * f := by funext z; simp [sq]
    rw [e, mean_eq_trace, obs_eq hM, ← inTest_mul hJ, hRR, ← blankIn_conj, trace_conj_one]
  have h2 : overlap D 1 (ℳ.obs f) =
      (trace ((gibbsRoot D ⊗ₖ wordProj (0 : Blanks E)) * inTest J lab f * (gibbsRoot D ⊗ₖ wordProj 0) *
        inTest J lab f)).re := by
    rw [overlap, ContinuousLinearMap.one_apply, obs_eq hM, ← blankIn_conj, trace_conj_two]
  rw [h1, h2]
  exact comm_hs_eq hR (inTest_conjTranspose f)

omit [Nonempty ι] in
theorem rot_conj_dcomm (F T : Gibbs.Op (ι × Blanks E)) :
    dcomm ((rot D)ᴴ * F * rot D) ((rot D)ᴴ * T * rot D) = (rot D)ᴴ * dcomm F T * rot D := by
  simp only [dcomm, ← rot_conj_mul, ← rot_conj_sub]

omit [Nonempty ι] in
theorem trace_rot_conj_mul (A B : Gibbs.Op (ι × Blanks E)) :
    trace (((rot D)ᴴ * A * rot D) * ((rot D)ᴴ * B * rot D)) = trace (A * B) := by
  rw [← rot_conj_mul, trace_rot_conj]

omit [Nonempty ι] [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] [DecidableEq E] in
/-- Two blank words differ in the bit of some position if exactly one of them is blank. -/
theorem zero_word_sq_le (b b' : Blanks E) :
    ((if b' = 0 then (1 : ℝ) else 0) - (if b = 0 then 1 else 0)) ^ 2 ≤
      ∑ e, ((if b' e = 1 then (1 : ℝ) else 0) - (if b e = 1 then 1 else 0)) ^ 2 := by
  have key : ∀ c c' : Blanks E, c = 0 → c' ≠ 0 → ∃ e, c' e = 1 ∧ c e = 0 := by
    intro c c' hc hc'
    obtain ⟨e, he⟩ : ∃ e, c' e ≠ 0 := by
      by_contra hne
      exact hc' (funext fun e => by_contra fun h => hne ⟨e, h⟩)
    refine ⟨e, ?_, by rw [hc]; rfl⟩
    rcases Fin.exists_fin_two.mp ⟨c' e, rfl⟩ with h | h
    · exact absurd h he
    · exact h
  have hS : 0 ≤ ∑ e, ((if b' e = 1 then (1 : ℝ) else 0) - (if b e = 1 then 1 else 0)) ^ 2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg _
  have one : ∀ e, ((if b' e = 1 then (1 : ℝ) else 0) - (if b e = 1 then 1 else 0)) ^ 2 ≤
      ∑ e, ((if b' e = 1 then (1 : ℝ) else 0) - (if b e = 1 then 1 else 0)) ^ 2 := fun e =>
    Finset.single_le_sum (f := fun e => ((if b' e = 1 then (1 : ℝ) else 0) - (if b e = 1 then 1 else 0)) ^ 2)
      (fun e _ => sq_nonneg _) (Finset.mem_univ e)
  by_cases h1 : b' = 0 <;> by_cases h2 : b = 0
  · rw [if_pos h1, if_pos h2, sub_self, zero_pow two_ne_zero]
    exact hS
  · obtain ⟨e, he1, he0⟩ := key b' b h1 h2
    refine le_trans ?_ (one e)
    rw [if_pos h1, if_neg h2, if_pos he1, if_neg (by rw [he0]; decide)]
    norm_num
  · obtain ⟨e, he1, he0⟩ := key b b' h2 h1
    refine le_trans ?_ (one e)
    rw [if_neg h1, if_pos h2, if_pos he1, if_neg (by rw [he0]; decide)]
    norm_num
  · rw [if_neg h1, if_neg h2, sub_self, zero_pow two_ne_zero]
    exact hS

omit [Nonempty ι] [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] [DecidableEq ι] in
/-- The rotated form of Eq. (55): the square root of the output density is `√c √t` on the blank word and
zero elsewhere. -/
theorem rotated_sum_le (X : Gibbs.Op (ι × Blanks E)) {c : ℝ} (hc : 0 < c) {t κ : ι × Blanks E → ℝ}
    (ht : ∀ a, 0 < t a) (hlog : ∀ a a', Real.log (t a') - Real.log (t a) = κ a - κ a') :
    ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (√c * √(t a') * (if a'.2 = 0 then 1 else 0) -
        √c * √(t a) * (if a.2 = 0 then 1 else 0)) ^ 2 ≤
      2 * c * (∑ e, ∑ a, ∑ a', ‖X a a'‖ ^ 2 *
          ((if a'.2 e = 1 then (1 : ℝ) else 0) - (if a.2 e = 1 then 1 else 0)) ^ 2 * t a' +
        1 / 4 * ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (t a - t a') * (κ a' - κ a)) := by
  have hz01 : ∀ a : ι × Blanks E,
      (if a.2 = 0 then (1 : ℝ) else 0) = 0 ∨ (if a.2 = 0 then (1 : ℝ) else 0) = 1 :=
    fun a => by split_ifs <;> simp
  have hpt : ∀ a a', ‖X a a'‖ ^ 2 * (√c * √(t a') * (if a'.2 = 0 then 1 else 0) -
        √c * √(t a) * (if a.2 = 0 then 1 else 0)) ^ 2 ≤
      2 * c * (∑ e, ‖X a a'‖ ^ 2 * ((if a'.2 e = 1 then (1 : ℝ) else 0) - (if a.2 e = 1 then 1 else 0)) ^ 2 *
          t a' + 1 / 4 * (‖X a a'‖ ^ 2 * (t a - t a') * (κ a' - κ a))) := by
    intro a a'
    have h := pointwise_le hc (hz01 a) (zero_word_sq_le a.2 a'.2) (ht a) (ht a') (hlog a a')
    have hn := sq_nonneg ‖X a a'‖
    refine (mul_le_mul_of_nonneg_left h hn).trans_eq ?_
    have e : ∑ e, ‖X a a'‖ ^ 2 * ((if a'.2 e = 1 then (1 : ℝ) else 0) - (if a.2 e = 1 then 1 else 0)) ^ 2 *
        t a' = ‖X a a'‖ ^ 2 *
          (∑ e, ((if a'.2 e = 1 then (1 : ℝ) else 0) - (if a.2 e = 1 then 1 else 0)) ^ 2) *
          t a' := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [e]
    ring
  calc _ ≤ ∑ a, ∑ a', 2 * c * (∑ e, ‖X a a'‖ ^ 2 *
          ((if a'.2 e = 1 then (1 : ℝ) else 0) - (if a.2 e = 1 then 1 else 0)) ^ 2 * t a' +
          1 / 4 * (‖X a a'‖ ^ 2 * (t a - t a') * (κ a' - κ a))) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => hpt a a'
    _ = 2 * c * (∑ a, ∑ a', ∑ e, ‖X a a'‖ ^ 2 *
          ((if a'.2 e = 1 then (1 : ℝ) else 0) - (if a.2 e = 1 then 1 else 0)) ^ 2 * t a' +
          1 / 4 * ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (t a - t a') * (κ a' - κ a)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = _ := by
        congr 2
        calc ∑ a, ∑ a', ∑ e, ‖X a a'‖ ^ 2 *
              ((if a'.2 e = 1 then (1 : ℝ) else 0) - (if a.2 e = 1 then 1 else 0)) ^ 2 * t a'
            = ∑ a, ∑ e, ∑ a', ‖X a a'‖ ^ 2 *
              ((if a'.2 e = 1 then (1 : ℝ) else 0) - (if a.2 e = 1 then 1 else 0)) ^ 2 * t a' :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

omit [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] [Nonempty ι] in
/-- The energy in the rotated frame, with the excitation `λ` of every blank bit with value one. -/
theorem kappa_decomp {τ : Type*} [Fintype τ] {term : τ → Gibbs.Op ι} (hsum : D.mat = ∑ s, term s)
    (lam : ℝ) :
    diagonal (fun a : ι × Blanks E => ((D.E a.1 + lam * ones a.2 : ℝ) : ℂ)) =
      ∑ s, (rot D)ᴴ * (term s ⊗ₖ (1 : Gibbs.Op (Blanks E))) * rot D +
        (lam : ℂ) • ∑ e, diagonal (fun a : ι × Blanks E => ((if a.2 e = 1 then 1 else 0 : ℝ) : ℂ)) := by
  have h1 : ∑ s, (rot D)ᴴ * (term s ⊗ₖ (1 : Gibbs.Op (Blanks E))) * rot D =
      diagonal (fun a : ι × Blanks E => ((D.E a.1 : ℝ) : ℂ)) := by
    rw [← rot_conj_energy D, hsum, sum_kron, Matrix.mul_sum, Matrix.sum_mul]
  have h2 : ∑ e, diagonal (fun a : ι × Blanks E => ((if a.2 e = 1 then 1 else 0 : ℝ) : ℂ)) =
      diagonal (fun a : ι × Blanks E => ((ones a.2 : ℝ) : ℂ)) := by
    ext a a'
    rw [Matrix.sum_apply]
    simp only [diagonal_apply]
    by_cases h : a = a'
    · subst h
      simp only [if_true]
      have e : ∑ e, (if a.2 e = 1 then (1 : ℝ) else 0) = (ones a.2 : ℝ) := by
        rw [Finset.sum_boole]
        rfl
      rw [← Complex.ofReal_sum, e]
    · simp [h]
  rw [h1, h2, ← diagonal_smul, diagonal_add]
  congr 1
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Squares of functions of the labels under the excited state. -/
theorem excited_sq_le (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) (hM : ReadsOff ℳ J lab)
    {box : E → Finset I} {N₀ : ℕ} {Λ G : ℝ} (hR : BlankParts D ℳ J lab box N₀ Λ G) (hΛ : 0 ≤ Λ)
    {x : ℝ} (hx : 0 < x) (hxc : x * Real.exp (Λ * N₀) ≤ 1 / (2 * Fintype.card E + 1)) (u : (I → 𝒜) → ℝ) :
    (trace (excited D x * (inTest J lab u * inTest J lab u))).re ≤ 2 * mean (ℳ.law D) (fun z => u z ^ 2) := by
  rw [inTest_mul hJ]
  have e : (fun z => u z ^ 2) = u * u := by funext z; simp [sq]
  rw [e]
  exact trace_excited_le hJ hM hR hΛ hx hxc (fun z => mul_self_nonneg (u z))

/-- One energy term: `Re Tr (τ [f, [D ⊗ 1, f]]) ≤ 4 η Re Tr (τ h²)` with `h = f - E_π (f | z off B)`. -/
theorem energy_term_le (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E))) {x : ℝ} (hx : 0 < x) {T : Gibbs.Op ι}
    (hT : T.IsHermitian) {B : Finset I} (hB : Blind J lab B (T ⊗ₖ (1 : Gibbs.Op (Blanks E)))) {η : ℝ}
    (hn : ‖T‖ ≤ η) (hth : ‖theta D T‖ ≤ η) (f : (I → 𝒜) → ℝ) :
    (trace (excited D x * dcomm (inTest J lab f) (T ⊗ₖ (1 : Gibbs.Op (Blanks E))))).re ≤
      4 * η * (trace (excited D x * (inTest J lab (f - condMean (ℳ.law D) B f) *
        inTest J lab (f - condMean (ℳ.law D) B f)))).re := by
  have hF : inTest J lab f =
      inTest J lab (f - condMean (ℳ.law D) B f) + inTest J lab (condMean (ℳ.law D) B f) := by
    rw [← inTest_sub, sub_add_cancel]
  have hGT : Commute (inTest J lab (condMean (ℳ.law D) B f)) (T ⊗ₖ (1 : Gibbs.Op (Blanks E))) :=
    (Blind.commute hJ hB (outside_condMean (ℳ.law D) B f)).symm
  have hGH := inTest_commute (lab := lab) hJ (condMean (ℳ.law D) B f) (f - condMean (ℳ.law D) B f)
  have e : dcomm (inTest J lab f) (T ⊗ₖ (1 : Gibbs.Op (Blanks E))) =
      dcomm (inTest J lab (f - condMean (ℳ.law D) B f)) (T ⊗ₖ (1 : Gibbs.Op (Blanks E))) :=
    double_comm_replace hF hGT hGH
  rw [e]
  exact (le_abs_self _).trans (term_bound hx.le hT rfl (inTest_conjTranspose _) hn hth)

/-- **Eq. (56).** At time zero, `I₀(f) = E_π f² - (F, F)_s ≤ (4 G_K + (2 λ + 4) G_R) d(f)` with
`λ = N₀ Λ + log (2 #E + 1)` and `d(f) = ∑ᵢ E_π Var_π (f | z₋ᵢ)`. -/
theorem _root_.LocalExpectations.timeZero_local_le (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E)))
    (hM : ReadsOff ℳ J lab)
    {τ : Type*} [Fintype τ] {term : τ → Gibbs.Op ι} {tbox : τ → Finset I} {η : τ → ℝ} {GK : ℝ}
    (hK : EnergyTerms D ℳ J lab term tbox η GK)
    {box : E → Finset I} {N₀ : ℕ} {Λ GR : ℝ} (hR : BlankParts D ℳ J lab box N₀ Λ GR) (hΛ : 0 ≤ Λ)
    (f : (I → 𝒜) → ℝ) :
    mean (ℳ.law D) (fun z => f z ^ 2) - overlap D 1 (ℳ.obs f) ≤
      (4 * GK + (2 * (N₀ * Λ + Real.log (2 * Fintype.card E + 1)) + 4) * GR) *
        ∑ i, condVar (ℳ.law D) {i} f := by
  classical
  -- the odds `x = e^{-λ}` of the excited blanks
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = N₀ * Λ + Real.log (2 * Fintype.card E + 1) := ⟨_, rfl⟩
  rw [← hlam]
  have hn1 : (1 : ℝ) ≤ 2 * Fintype.card E + 1 := by
    have := (Nat.cast_nonneg (Fintype.card E) : (0 : ℝ) ≤ Fintype.card E)
    linarith
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    have := Real.log_nonneg hn1
    have : 0 ≤ (N₀ : ℝ) * Λ := mul_nonneg (Nat.cast_nonneg _) hΛ
    linarith
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = Real.exp (-lam) := ⟨_, rfl⟩
  have hx : 0 < x := by rw [hx_def]; exact Real.exp_pos _
  have hxc : x * Real.exp (Λ * N₀) = 1 / (2 * Fintype.card E + 1) := by
    rw [hx_def, ← Real.exp_add, hlam]
    have e : -(N₀ * Λ + Real.log (2 * Fintype.card E + 1)) + Λ * N₀ = -Real.log (2 * Fintype.card E + 1) := by
      ring
    rw [e, Real.exp_neg, Real.exp_log (by linarith), one_div]
  have hx1 : x ≤ 1 / (2 * Fintype.card E + 1) := by
    rw [← hxc]
    exact le_mul_of_one_le_right hx.le (Real.one_le_exp (by positivity))
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = (1 + x) ^ Fintype.card E := ⟨_, rfl⟩
  have hc2 : c ≤ 2 := hc_def ▸ one_add_pow_le_two hx.le hx1
  have hc0 : 0 < c := by rw [hc_def]; positivity
  -- the rotated frame
  have hFh : (inTest J lab f)ᴴ = inTest J lab f := inTest_conjTranspose f
  obtain ⟨X, hX_def⟩ : ∃ X, X = (rot (E := E) D)ᴴ * inTest J lab f * rot D := ⟨_, rfl⟩
  have hXh : X.IsHermitian := hX_def ▸ rot_conj_herm D hFh
  obtain ⟨t, ht_def⟩ : ∃ t : ι × Blanks E → ℝ, t = fun a => D.gibbs.p a.1 * blankWeight x a.2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ι × Blanks E → ℝ, κ = fun a => D.E a.1 + lam * ones a.2 := ⟨_, rfl⟩
  have htpos : ∀ a, 0 < t a := fun a => by
    rw [ht_def]
    exact mul_pos (D.faithful a.1) (blankWeight_pos hx a.2)
  have hlogt : ∀ a, Real.log (t a) = -κ a - Real.log (D.Z * c) := by
    intro a
    have hZ := D.Z_pos
    have e1 : t a = Real.exp (-κ a) / (D.Z * c) := by
      have hp : D.gibbs.p a.1 = Real.exp (-D.E a.1) / D.Z := rfl
      have hpow : x ^ ones a.2 = Real.exp (-(lam * ones a.2)) := by
        rw [hx_def, ← Real.exp_nat_mul]
        ring_nf
      rw [ht_def, hκ_def]
      simp only
      rw [hp, blankWeight_eq, hpow, ← hc_def, neg_add, Real.exp_add]
      field_simp
    rw [e1, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  have hlog : ∀ a a', Real.log (t a') - Real.log (t a) = κ a - κ a' := fun a a' => by
    rw [hlogt, hlogt]
    ring
  have hr : ∀ a : ι × Blanks E, ThermalForms.sv D a.1 * (if a.2 = 0 then 1 else 0) =
      √c * √(t a) * (if a.2 = 0 then 1 else 0) := by
    intro a
    by_cases h : a.2 = 0
    · rw [if_pos h, mul_one, mul_one, ht_def]
      simp only
      rw [h, blankWeight_zero, ← hc_def, Real.sqrt_mul (D.gibbs.pos _), Real.sqrt_inv, ThermalForms.sv]
      have hsc : 0 < √c := Real.sqrt_pos.mpr hc0
      field_simp
    · simp [h]
  have hI : mean (ℳ.law D) (fun z => f z ^ 2) - overlap D 1 (ℳ.obs f) =
      1 / 2 * ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (√c * √(t a') * (if a'.2 = 0 then 1 else 0) -
        √c * √(t a) * (if a.2 = 0 then 1 else 0)) ^ 2 := by
    rw [timeZero_eq hJ hM f, ← hs_rot_conj D, rot_conj_sub, rot_conj_mul, rot_conj_mul, rot_conj_root,
      hs_comm_diag, ← hX_def]
    simp only [hr]
  have hsum := rotated_sum_le X hc0 htpos hlog
  -- the excited state in the rotated frame
  have hdiag : diagonal (fun a => ((t a : ℝ) : ℂ)) = (rot D)ᴴ * excited D x * rot D := by
    rw [rot_conj_excited D x, ht_def]
  have hsq := excited_sq_le (D := D) hJ hM hR hΛ hx hxc.le
  -- the blank bits
  have hblank : ∀ e, ∑ a, ∑ a', ‖X a a'‖ ^ 2 *
        ((if a'.2 e = 1 then (1 : ℝ) else 0) - (if a.2 e = 1 then 1 else 0)) ^ 2 * t a' ≤
        2 * condVar (ℳ.law D) (box e) f ∧
      (trace (diagonal (fun a => ((t a : ℝ) : ℂ)) *
        dcomm X (diagonal fun a => ((if a.2 e = 1 then 1 else 0 : ℝ) : ℂ)))).re ≤
        4 * condVar (ℳ.law D) (box e) f := by
    intro e
    have hXHG : X = (rot D)ᴴ * inTest J lab (f - condMean (ℳ.law D) (box e) f) * rot D +
        (rot D)ᴴ * inTest J lab (condMean (ℳ.law D) (box e) f) * rot D := by
      have e1 : inTest J lab f = inTest J lab (f - condMean (ℳ.law D) (box e) f) +
          inTest J lab (condMean (ℳ.law D) (box e) f) := by
        rw [← inTest_sub, sub_add_cancel]
      rw [hX_def, e1, Matrix.mul_add, Matrix.add_mul]
    have hGc := rot_conj_commute D
      (Blind.commute hJ (hR.blind_proj e) (outside_condMean (ℳ.law D) (box e) f)).symm
    rw [rot_conj_proj] at hGc
    have hH := rot_conj_herm D (inTest_conjTranspose (J := J) (lab := lab) (f - condMean (ℳ.law D) (box e) f))
    have hy01 : ∀ a : ι × Blanks E, (if a.2 e = 1 then (1 : ℝ) else 0) = 0 ∨
        (if a.2 e = 1 then (1 : ℝ) else 0) = 1 := fun a => by split_ifs <;> simp
    obtain ⟨b1, b2⟩ := blank_entry_bounds hXh hH hXHG hGc hy01 htpos
    have htr : (trace (diagonal (fun a => ((t a : ℝ) : ℂ)) *
        (((rot D)ᴴ * inTest J lab (f - condMean (ℳ.law D) (box e) f) * rot D) *
          ((rot D)ᴴ * inTest J lab (f - condMean (ℳ.law D) (box e) f) * rot D)))).re ≤
        2 * condVar (ℳ.law D) (box e) f := by
      rw [hdiag, ← rot_conj_mul, trace_rot_conj_mul]
      exact hsq _
    exact ⟨b1.trans htr, b2.trans (by linarith)⟩
  -- the energy terms
  have hterm : ∀ s, (trace (diagonal (fun a => ((t a : ℝ) : ℂ)) *
      dcomm X ((rot D)ᴴ * (term s ⊗ₖ (1 : Gibbs.Op (Blanks E))) * rot D))).re ≤
        8 * η s * condVar (ℳ.law D) (tbox s) f := by
    intro s
    rw [hdiag, hX_def, rot_conj_dcomm, trace_rot_conj_mul]
    have hη : 0 ≤ η s := (norm_nonneg _).trans (hK.norm_le s)
    refine (energy_term_le (ℳ := ℳ) hJ hx (hK.hermitian s) (hK.blind s) (hK.norm_le s) (hK.theta_le s)
      f).trans ?_
    have := mul_le_mul_of_nonneg_left (hsq (f - condMean (ℳ.law D) (tbox s) f))
      (by positivity : (0 : ℝ) ≤ 4 * η s)
    refine this.trans_eq ?_
    have e : mean (ℳ.law D) (fun z => (f - condMean (ℳ.law D) (tbox s) f) z ^ 2) =
        condVar (ℳ.law D) (tbox s) f := rfl
    rw [e]
    ring
  -- the double commutator with the energy
  have hB : ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (t a - t a') * (κ a' - κ a) ≤
      8 * ∑ s, η s * condVar (ℳ.law D) (tbox s) f + 4 * lam * ∑ e, condVar (ℳ.law D) (box e) f := by
    rw [← trace_double_comm hXh t κ]
    change (trace (diagonal (fun a => ((t a : ℝ) : ℂ)) * dcomm X (diagonal fun a => ((κ a : ℝ) : ℂ)))).re ≤ _
    rw [hκ_def, kappa_decomp hK.sum_eq lam, dcomm_add, dcomm_sum, dcomm_smul, dcomm_sum, Matrix.mul_add,
      Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_sum, trace_add, trace_sum, trace_smul, trace_sum,
      Complex.add_re, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
    have h1 : ∑ s, (trace (diagonal (fun a => ((t a : ℝ) : ℂ)) *
        dcomm X ((rot D)ᴴ * (term s ⊗ₖ (1 : Gibbs.Op (Blanks E))) * rot D))).re ≤
        8 * ∑ s, η s * condVar (ℳ.law D) (tbox s) f := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => (hterm s).trans_eq (by ring)
    have h2 : ∑ e, (trace (diagonal (fun a => ((t a : ℝ) : ℂ)) *
        dcomm X (diagonal fun a => ((if a.2 e = 1 then 1 else 0 : ℝ) : ℂ)))).re ≤
        4 * ∑ e, condVar (ℳ.law D) (box e) f := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => (hblank e).2
    have h3 := mul_le_mul_of_nonneg_left h2 hlam0
    linarith
  -- assembly
  have hA : ∑ e, ∑ a, ∑ a', ‖X a a'‖ ^ 2 *
      ((if a'.2 e = 1 then (1 : ℝ) else 0) - (if a.2 e = 1 then 1 else 0)) ^ 2 * t a' ≤
      2 * ∑ e, condVar (ℳ.law D) (box e) f := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => (hblank e).1
  have hL0 : 0 ≤ ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (√c * √(t a') * (if a'.2 = 0 then 1 else 0) -
      √c * √(t a) * (if a.2 = 0 then 1 else 0)) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  set SA := ∑ e, ∑ a, ∑ a', ‖X a a'‖ ^ 2 *
      ((if a'.2 e = 1 then (1 : ℝ) else 0) - (if a.2 e = 1 then 1 else 0)) ^ 2 * t a'
  set SB := ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (t a - t a') * (κ a' - κ a)
  have hnn : 0 ≤ SA + 1 / 4 * SB := by
    by_contra hneg
    have : 2 * c * (SA + 1 / 4 * SB) < 0 := mul_neg_of_pos_of_neg (by positivity) (lt_of_not_ge hneg)
    linarith
  have hKs := hK.sum_le f
  have hRs := hR.sum_le f
  rw [hI]
  calc 1 / 2 * ∑ a, ∑ a', ‖X a a'‖ ^ 2 * (√c * √(t a') * (if a'.2 = 0 then 1 else 0) -
        √c * √(t a) * (if a.2 = 0 then 1 else 0)) ^ 2
      ≤ 1 / 2 * (2 * c * (SA + 1 / 4 * SB)) := by linarith
    _ = c * (SA + 1 / 4 * SB) := by ring
    _ ≤ 2 * (SA + 1 / 4 * SB) := mul_le_mul_of_nonneg_right hc2 hnn
    _ ≤ 4 * ∑ s, η s * condVar (ℳ.law D) (tbox s) f + (2 * lam + 4) * ∑ e, condVar (ℳ.law D) (box e) f := by
        linarith
    _ ≤ (4 * GK + (2 * lam + 4) * GR) * ∑ i, condVar (ℳ.law D) {i} f := by
        have h4 : (0 : ℝ) ≤ 2 * lam + 4 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hRs h4]

end TimeZero

/-! ### The comparison (16) -/

section Comparison
variable {ι E I 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {D : Gibbs.Energy ι} {ℳ : Measurement ι I 𝒜} {J : Gibbs.Op (ι × Blanks E)} {lab : ι × Blanks E → I → 𝒜}

/-- **Eq. (16) from Section 6.3.** Lemma 7 with Eqs. (53) and (56) gives the comparison
`1 - (F, 𝒬_t F)_s ≤ A_t 𝒟(f)` with `A_t = d ((1 + 4 t #κ) G₀ + 4 t (∑_ℓ η_ℓ √G_ℓ)²)`, where `d` is the
number of labels, `G₀ = 4 G_K + (2 λ + 4) G_R` and `λ = N₀ Λ + log (2 #E + 1)`. -/
theorem _root_.LocalExpectations.comparison_of_local (hJ : J ∈ unitary (Gibbs.Op (ι × Blanks E)))
    (hM : ReadsOff ℳ J lab)
    {κ Λ : Type*} [Fintype κ] [Fintype Λ] {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian)
    (hP2 : ∀ k, P k * P k = 1)
    {τ : Type*} [Fintype τ] {term : τ → Gibbs.Op ι} {tbox : τ → Finset I} {ηK : τ → ℝ} {GK : ℝ}
    (hK : EnergyTerms D ℳ J lab term tbox ηK GK)
    {part : κ → Λ → ℝ → Gibbs.Op ι} {jbox : κ → Λ → Finset I} {ηA GA : Λ → ℝ}
    (hA : JumpParts D ℳ J lab P part jbox ηA GA) (hηA : ∀ ℓ, 0 ≤ ηA ℓ) (hGA : ∀ ℓ, 0 ≤ GA ℓ)
    {box : E → Finset I} {N₀ : ℕ} {Λ₀ GR : ℝ} (hR : BlankParts D ℳ J lab box N₀ Λ₀ GR) (hΛ₀ : 0 ≤ Λ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ℳ.Comparison D (Gibbs.flow (Gibbs.CKG.generator D P) t)
      (Fintype.card I * ((1 + 4 * t * Fintype.card κ) *
          (4 * GK + (2 * (N₀ * Λ₀ + Real.log (2 * Fintype.card E + 1)) + 4) * GR) +
        4 * t * (∑ ℓ, ηA ℓ * √(GA ℓ)) ^ 2)) := by
  intro f hf
  set d := ∑ i, condVar (ℳ.law D) {i} f with hd
  have h7 := ℳ.one_sub_overlap_le D hP hP2 hf ht
  have h56 := timeZero_local_le hJ hM hK hR hΛ₀ f
  rw [hf] at h56
  have h53 := jumpForm_local_le hJ hM hA hηA hGA f
  have hk : 0 ≤ 1 + 4 * t * (Fintype.card κ : ℝ) := by positivity
  have hdir : (Fintype.card I : ℝ) * dirichlet (ℳ.law D) f = d := by
    rw [dirichlet, ← mul_assoc]
    rcases Nat.eq_zero_or_pos (Fintype.card I) with h | h
    · have : IsEmpty I := Fintype.card_eq_zero_iff.mp h
      rw [hd, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    · rw [mul_inv_cancel₀ (by exact_mod_cast h.ne'), one_mul]
  rw [mul_comm (Fintype.card I : ℝ), mul_assoc, hdir]
  calc 1 - overlap D (Gibbs.flow (Gibbs.CKG.generator D P) t) (ℳ.obs f)
      ≤ (1 + 4 * t * Fintype.card κ) * (1 - overlap D 1 (ℳ.obs f)) + 2 * t * jumpForm D P (ℳ.obs f) := h7
    _ ≤ (1 + 4 * t * Fintype.card κ) *
          ((4 * GK + (2 * (N₀ * Λ₀ + Real.log (2 * Fintype.card E + 1)) + 4) * GR) * d) +
        2 * t * (2 * (∑ ℓ, ηA ℓ * √(GA ℓ)) ^ 2 * d) := by
        gcongr
    _ = ((1 + 4 * t * Fintype.card κ) *
          (4 * GK + (2 * (N₀ * Λ₀ + Real.log (2 * Fintype.card E + 1)) + 4) * GR) +
        4 * t * (∑ ℓ, ηA ℓ * √(GA ℓ)) ^ 2) * d := by ring

end Comparison

end LocalForms

end LocalExpectations