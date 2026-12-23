import D1

noncomputable section
open Matrix Finset intervalIntegral MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace GibbsDepth

namespace IntervalDyson

/-! ### Letters with degrees -/

section Letters
variable {α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {deg : α → ℕ} {L : α → E →L[ℝ] E}
  {x₀ : E}

/-- Apply the maps `L a` for the letters `a` of a list, the first letter first. -/
def act (L : α → E →L[ℝ] E) (l : List α) (x : E) : E := l.foldl (fun y a => L a y) x

@[simp] theorem act_nil (x : E) : act L [] x = x := rfl

theorem act_concat (l : List α) (a : α) (x : E) : act L (l ++ [a]) x = L a (act L l x) := by
  rw [act, List.foldl_append]; rfl

theorem norm_act_le (l : List α) (x : E) : ‖act L l x‖ ≤ (l.map fun a => ‖L a‖).prod * ‖x‖ := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [act_concat, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    calc ‖L a (act L l x)‖ ≤ ‖L a‖ * ‖act L l x‖ := (L a).le_opNorm _
      _ ≤ ‖L a‖ * ((l.map fun a => ‖L a‖).prod * ‖x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = _ := by ring

/-- **The coefficient of a word** `l` at the time `t`. The letter `a` carries the monomial `s ^ deg a` in its time
variable, and the variables are ordered as the letters of the word. -/
def coef (deg : α → ℕ) (t : ℝ) (l : List α) : ℝ := t ^ (l.length + (l.map deg).sum) * simplexWeight (l.map deg)

@[simp] theorem coef_nil (t : ℝ) : coef deg t [] = 1 := by simp [coef]

theorem abs_coef (t : ℝ) (l : List α) : |coef deg t l| = coef deg |t| l := by
  rw [coef, coef, abs_mul, abs_pow, abs_of_nonneg (simplexWeight_nonneg _)]

theorem coef_nonneg {t : ℝ} (ht : 0 ≤ t) (l : List α) : 0 ≤ coef deg t l :=
  mul_nonneg (pow_nonneg ht _) (simplexWeight_nonneg _)

theorem coef_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (l : List α) : coef deg s l ≤ coef deg t l :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst _) (simplexWeight_nonneg _)

/-- The integral over the last time variable. -/
theorem integral_coef (t : ℝ) (l : List α) (a : α) :
    ∫ s in (0 : ℝ)..t, s ^ deg a * coef deg s l = coef deg t (l ++ [a]) := by
  have e : ∀ s : ℝ, s ^ deg a * coef deg s l =
      simplexWeight (l.map deg) * s ^ (l.length + (l.map deg).sum + deg a) := fun s => by
    rw [coef, pow_add s _ (deg a)]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_pow, coef, List.map_append, List.map_singleton, simplexWeight_concat,
    List.length_append, List.length_singleton, List.length_map, List.sum_append, List.sum_singleton,
    show l.length + 1 + ((l.map deg).sum + deg a) = l.length + (l.map deg).sum + deg a + 1 by ring]
  push_cast
  rw [zero_pow (Nat.succ_ne_zero _), sub_zero]
  ring

/-- A product of one factor for every letter. -/
theorem coef_le (t : ℝ) (l : List α) : |coef deg t l| ≤ (l.map fun a => |t| ^ (deg a + 1)).prod := by
  rw [abs_coef, coef]
  refine (mul_le_of_le_one_right (by positivity) (simplexWeight_le_one _)).trans (le_of_eq ?_)
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    rw [← ih, ← pow_add]
    congr 1
    ring

/-- The sum over the words of length `k` of a product of one factor for every letter. -/
theorem summable_prod {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (h : Summable f) (k : ℕ) :
    Summable fun a : Fin k → α => ((List.ofFn a).map f).prod := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k ih =>
    refine (Fin.snocEquiv fun _ => α).summable_iff.mp ?_
    refine (h.mul_of_nonneg ih hf fun a => List.prod_nonneg fun x hx => ?_).congr fun p => ?_
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      exact hf b
    · simp only [Function.comp_apply, Fin.snocEquiv_apply, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
        List.concat_eq_append, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      ring

/-- The letters define a generator that is an entire function of the time. -/
def gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (deg : α → ℕ) (G : α → F) (s : ℝ) : F :=
  ∑' a, s ^ deg a • G a

section Gen
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : α → F}

omit [CompleteSpace F] in
theorem summable_norm_gen (h : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) (s : ℝ) :
    Summable fun a => ‖s ^ deg a • G a‖ := by
  refine (h |s|).congr fun a => ?_
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]

theorem hasSum_gen (h : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) (s : ℝ) :
    HasSum (fun a => s ^ deg a • G a) (gen deg G s) := (summable_norm_gen h s).of_norm.hasSum

theorem continuous_gen (h : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) : Continuous (gen deg G) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  refine (continuousOn_tsum (s := Metric.ball s 1) (fun a => ((continuous_pow (deg a)).smul continuous_const).continuousOn)
    (h (|s| + 1)) fun a x hx => ?_).continuousAt (Metric.ball_mem_nhds s one_pos)
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (norm_nonneg _)
  have h₁ := abs_sub_abs_le_abs_sub x s
  rw [Metric.mem_ball, Real.dist_eq] at hx
  linarith

end Gen

end Letters

end IntervalDyson

end GibbsDepth
