import JointAreaLaws.Minors

/-!
Analytic families of Schatten tests, with a fixed zero on each zero singular
value. This convention makes each entry entire, including at Re z = 1.
-/
noncomputable section
namespace JointAreaLaws
open Matrix CkgGap Real Gibbs Finset
open scoped Matrix.Norms.L2Operator

variable {ι κ ν : Type}

def Entire (F : ℂ → Matrix ι κ ℂ) := ∀ i j, Differentiable ℂ (fun z => F z i j)

theorem Entire.const (A : Matrix ι κ ℂ) : Entire (fun _ => A) :=
  fun _ _ => differentiable_const _

theorem Entire.mul [Fintype κ] {F : ℂ → Matrix ι κ ℂ} {G : ℂ → Matrix κ ν ℂ}
    (h : Entire F) (k : Entire G) : Entire (fun z => F z * G z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun t _ => (h i t).mul (k t j)

theorem Entire.kron {F : ℂ → Op ι} {G : ℂ → Op κ} (h : Entire F) (k : Entire G) :
    Entire (fun z => matKron (F z) (G z)) :=
  fun i j => (h i.1 j.1).mul (k i.2 j.2)

theorem Entire.trace [Fintype ι] {F : ℂ → Op ι} (h : Entire F) :
    Differentiable ℂ (fun z => Matrix.trace (F z)) :=
  Differentiable.fun_sum (A := fun i z => F z i i) (fun i _ => h i i)

theorem Entire.det [Fintype ι] [DecidableEq ι] {F : ℂ → Op ι} (h : Entire F) :
    Differentiable ℂ (fun z => Matrix.det (F z)) := by
  simp only [Matrix.det_apply]
  refine Differentiable.fun_sum fun σ _ => ?_
  have hg := Differentiable.fun_finset_prod (u := univ)
    (f := fun i z => F z (σ i) i) (fun i _ => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
  · simpa [e] using hg
  · simpa [e] using hg.neg

/-- Exponent x corresponds to Schatten exponent 1/x, with x=0 denoting
the operator norm. -/
def unitBall [Fintype ι] [DecidableEq ι] (x : ℝ) (A : Op ι) : Prop :=
  if x = 0 then opNorm A ≤ 1 else schattenNorm (1/x) A ≤ 1

def powerEntry (s : ℝ) (z : ℂ) : ℂ :=
  if s = 0 then 0 else Complex.exp (log s * z)

theorem powerEntry_diff (s : ℝ) : Differentiable ℂ (powerEntry s) := by
  unfold powerEntry
  by_cases h : s = 0
  · simp only [if_pos h]; exact differentiable_const _
  · simp only [if_neg h]; fun_prop

theorem powerEntry_one (s : ℝ) (hs : 0 ≤ s) : powerEntry s 1 = s := by
  rcases hs.eq_or_lt with e|e
  · simp [powerEntry,← e]
  · simp [powerEntry,e.ne',← Complex.ofReal_exp,exp_log e]

theorem powerEntry_norm {s : ℝ} (h : 0 < s) (z : ℂ) :
    ‖powerEntry s z‖ = s ^ z.re := by
  rw [powerEntry,if_neg h.ne',Complex.norm_exp,Real.rpow_def_of_pos h]
  simp

theorem powerEntry_scaled {s q x : ℝ} (hs : 0 ≤ s) (hq : 0 < q) (hx : 0 < x)
    (z : ℂ) (hz : z.re = q*x) : ‖powerEntry s z‖ ^ (1/x) = s^q := by
  rcases hs.eq_or_lt with e|e
  · simp [← e,powerEntry,Real.zero_rpow hq.ne',Real.zero_rpow (by positivity : x⁻¹ ≠ 0)]
  · rw [powerEntry_norm e,hz,← Real.rpow_mul e.le]
    congr 1
    field_simp

variable [Fintype ι] [DecidableEq ι]

def curve (U V : Op ι) (s : ι → ℝ) (z : ℂ) :=
  U * diagonal (fun i => powerEntry (s i) z) * Vᴴ

theorem curve_entire (U V : Op ι) (s : ι → ℝ) : Entire (curve U V s) := by
  refine ((Entire.const U).mul (G := fun z => diagonal (fun i => powerEntry (s i) z)) ?_).mul
    (Entire.const Vᴴ)
  intro i j
  by_cases e : i = j
  · simpa [e] using powerEntry_diff (s j)
  · simp only [diagonal_apply, if_neg e]; exact differentiable_const _

theorem curve_ball {U V : Op ι} (hu : U ∈ unitaryGroup ι ℂ) (hv : V ∈ unitaryGroup ι ℂ)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x)
    (hb : (∑ i, s i ^ q) ≤ 1) (z : ℂ) (hz : z.re = q*x) :
    unitBall x (curve U V s z) := by
  unfold unitBall curve
  split
  · rename_i h
    rw [opNorm_mul_unitary_right (unitaryGroup_conjTranspose hv),opNorm_mul_unitary_left hu,
      opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rcases (hs i).eq_or_lt with e|e
    · simp [← e,powerEntry]
    · rw [powerEntry_norm e,hz,h,mul_zero,rpow_zero]
  · rename_i h
    have hxp := lt_of_le_of_ne hx (Ne.symm h)
    rw [schattenNorm_unitary_mul_right (unitaryGroup_conjTranspose hv),
      schattenNorm_unitary_mul_left hu, schattenNorm_diagonal]
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    exact (sum_congr rfl fun i _ => powerEntry_scaled (hs i) hq hxp z hz).trans_le hb

theorem schatten_sum_le {q : ℝ} (hq : 0 < q) {A : Op ι} (ha : schattenNorm q A ≤ 1) :
    ∑ i, singVals A i ^ q ≤ 1 := by
  rw [← schattenNorm_rpow_eq hq]
  exact Real.rpow_le_one (schattenNorm_nonneg _ _) ha hq.le

/-- Extend a test from one point to the whole strip. -/
theorem interpolate_test {x : ℝ} (hx : 0 < x) (A : Test (1/x) ι) :
    ∃ F : ℂ → Op ι, Entire F ∧ F x = A.val ∧
      ∀ z : ℂ, 0 ≤ z.re → unitBall z.re (F z) := by
  obtain ⟨U,V,hu,hv,e⟩ := exists_svd A.val
  let F := fun z : ℂ => curve U V (singVals A.val) (z / x)
  refine ⟨F,?_,?_,?_⟩
  · intro i j
    exact (curve_entire U V (singVals A.val) i j).comp (differentiable_id.div_const _)
  · unfold F curve
    rw [div_self (Complex.ofReal_ne_zero.mpr hx.ne')]
    simp only [powerEntry_one _ (singVals_nonneg _ _)]
    exact e.symm
  · intro z hz
    refine curve_ball hu hv _ (singVals_nonneg _) (by positivity : 0 < 1/x) hz
      (schatten_sum_le (by positivity) A.property) _ ?_
    simp [div_eq_mul_inv,mul_comm]
    left; field_simp

theorem interpolate_dual {x : ℝ} (hx : x < 1) (A : Test (1/(1-x)) ι) :
    ∃ F : ℂ → Op ι, Entire F ∧ F x = A.val ∧
      ∀ z : ℂ, z.re ≤ 1 → unitBall (1-z.re) (F z) := by
  obtain ⟨F,hf,he,hb⟩ := interpolate_test (sub_pos.mpr hx) A
  refine ⟨fun z => F (1-z),fun i j => (hf i j).comp (differentiable_const _ |>.sub
    differentiable_id),by simpa using he,?_⟩
  intro z hz
  simpa using hb (1-z) (by simpa using hz)

end JointAreaLaws
