import Gibbs.Quantum.Separation

/-!
# Observable evolution in finite dimension

Time evolution is the actual matrix exponential of a complex linear map.
The intertwining lemma also handles memory factors and changes of basis.
-/
noncomputable section
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Gibbs

section Banach

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

lemma exp_apply_hasSum (L : X →L[ℂ] X) (x : X) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((L ^ n) x)) (exp L x) := by
  simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] using
    (ContinuousLinearMap.apply ℂ X x).hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) L)

lemma exp_intertwine (T : X →L[ℂ] Y) {L : X →L[ℂ] X} {M : Y →L[ℂ] Y}
    (h : ∀ x, T (L x) = M (T x)) (x : X) : T (exp L x) = exp M (T x) := by
  have p (n : ℕ) : T ((L^n) x) = (M^n) (T x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.mul_apply, h, ih]
  apply (T.hasSum (exp_apply_hasSum L x)).unique
  simpa only [map_smul, p] using exp_apply_hasSum M (T x)

lemma exp_eigen {L : X →L[ℂ] X} {x : X} {z : ℂ} (h : L x = z • x) :
    exp L x = Complex.exp z • x := by
  have p (n : ℕ) : (L^n) x = z^n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  rw [Complex.exp_eq_exp_ℂ]
  apply (exp_apply_hasSum L x).unique
  simpa only [p, smul_smul, smul_eq_mul] using
    (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const x

def evolution (L : X →L[ℂ] X) (t : ℝ) : X →L[ℂ] X := exp ((t : ℂ) • L)

omit [CompleteSpace X] in
lemma evolution_zero (L : X →L[ℂ] X) : evolution L 0 = 1 := by simp [evolution]

lemma evolution_add (L : X →L[ℂ] X) (s t : ℝ) :
    evolution L (s+t) = evolution L s * evolution L t := by
  unfold evolution
  rw [Complex.ofReal_add, add_smul]
  letI := NormedAlgebra.restrictScalars ℚ ℂ (X →L[ℂ] X)
  exact NormedSpace.exp_add_of_commute (((Commute.refl L).smul_left _).smul_right _)

end Banach

abbrev Generator (ι : Type*) [Fintype ι] [DecidableEq ι] := Op ι →L[ℂ] Op ι

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def State.meanMap (ρ : State ι) : Op ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := ρ.mean, map_add' := ρ.mean_add, map_smul' := ρ.mean_smul }

@[simp] lemma State.meanMap_apply (ρ : State ι) (A : Op ι) : ρ.meanMap A = ρ.mean A := rfl

def flow (L : Generator ι) (t : ℝ) : Generator ι := evolution L t

def Evolves (L : Generator ι) (t : ℝ) (ρ σ : State ι) : Prop :=
  ∀ A, σ.mean A = ρ.mean (flow L t A)

def Stationary (L : Generator ι) (τ : State ι) : Prop := ∀ A, τ.mean (L A) = 0

variable (L : Generator ι)

@[simp] lemma flow_zero : flow L 0 = 1 := evolution_zero L

lemma flow_add (s t : ℝ) : flow L (s+t) = flow L s * flow L t := by
  exact evolution_add L s t

lemma flow_mode {A : Op ι} {z : ℂ} (h : L A = -z • A) (t : ℝ) :
    flow L t A = Complex.exp (-(t : ℂ)*z) • A := by
  unfold flow evolution
  apply exp_eigen
  rw [ContinuousLinearMap.smul_apply, h, smul_smul, mul_neg, neg_mul]

lemma flow_unital (h : L 1 = 0) (t : ℝ) : flow L t 1 = 1 := by
  simpa using flow_mode L (A := 1) (z := 0) (by simp [h]) t

lemma flow_stationary {τ : State ι} (h : Stationary L τ) (t : ℝ) (A : Op ι) :
    τ.mean (flow L t A) = τ.mean A := by
  have u : ∀ x, τ.meanMap (((t : ℂ) • L) x) = (0 : ℂ →L[ℂ] ℂ) (τ.meanMap x) := by
    intro x
    rw [ContinuousLinearMap.smul_apply, State.meanMap_apply, State.mean_smul, h, mul_zero]
    rfl
  simpa only [flow, evolution, exp_zero, ContinuousLinearMap.one_apply, State.meanMap_apply] using
    exp_intertwine τ.meanMap u A

lemma flow_signal {A : Op ι} {z : ℂ} (h : L A = -z • A) (t : ℝ) (ρ : State ι) :
    ‖ρ.mean (flow L t A)‖ = Real.exp (-t*z.re) * ‖ρ.mean A‖ := by
  rw [flow_mode L h, State.mean_smul, norm_mul, Complex.norm_exp]
  simp

lemma Evolves.add {L : Generator ι} {s t : ℝ} {ρ σ η : State ι}
    (h : Evolves L s ρ σ) (k : Evolves L t σ η) : Evolves L (s+t) ρ η := by
  intro A
  rw [k A, h, flow_add, ContinuousLinearMap.mul_apply]

end Gibbs
