import JointAreaLaws.Ordered

/-!
The factorial-tail form of Proposition 2. For short times one term at the
minimal path length suffices after optimizing the tilt. For longer times
use the term indexed by the ceiling of the dimensionless duration.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs Real Finset
open scoped Matrix.Norms.L2Operator

def pathSeries (R r : ℕ) (u : ℝ) : ℝ :=
  ∑' n : ℕ, if r ≤ n*R then u^n / n.factorial else 0

def RealTimeLaw : Prop :=
  ∀ D d R : ℕ,1 ≤ R → ∃ L C : ℝ,0 < L ∧ 0 < C ∧
    ∀ b : ℝ,0 < b → ∀ (Λ : Box D d) (H : Λ.Local R b)
      (A Z : Λ.Region) (r : ℕ),Λ.Gap A Z r → R < r → ∀ t : ℝ,
    log (Box.ordered A Z (cp H.σ (t*Complex.I))) ≤
      L * Λ.boundary A * pathSeries R r (C*b*|t|)

variable {n r R : ℕ} {x y u : ℝ}

theorem pathSeries_term (hu : 0 ≤ u) (hr : r ≤ n*R) :
    u^n / n.factorial ≤ pathSeries R r u := by
  let f (n : ℕ) := if r ≤ n*R then u^n / n.factorial else 0
  have hf (n) : 0 ≤ f n := by unfold f;split <;> positivity
  have hs : Summable f := Summable.of_nonneg_of_le hf (fun n => by
    unfold f;split
    · exact le_rfl
    exact div_nonneg (pow_nonneg hu _) (Nat.cast_nonneg _))
    (Real.summable_pow_div_factorial u)
  exact le_trans (le_of_eq (if_pos hr).symm) (hs.le_tsum n (fun j _ => hf j))

theorem steps_iff (h : 0 < R) : steps R r ≤ n ↔ r ≤ n*R := by
  rw [steps,Nat.ceil_le,div_le_iff₀ (by positivity : 0 < (R:ℝ))]
  exact_mod_cast Iff.rfl

theorem series_lb (hx : 0 ≤ x) (hr : r ≤ n*R) :
    exp n * (2*x/n)^n ≤ pathSeries R r (2*exp 1*x) := by
  apply le_trans _ (pathSeries_term (by positivity) hr)
  rw [show exp n = exp 1 ^ n by rw [← exp_nat_mul,mul_one],← mul_pow,
    show exp 1*(2*x/n)=2*exp 1*x/n by ring,div_pow]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.factorial_le_pow n

theorem tilted_series (hr : 0 < r) (hR : 0 < R) (hx : 0 ≤ x) :
    ∃ y : ℝ,1 ≤ y ∧
      (exp (x*y)-1-x*y) / y^(steps R r) ≤ pathSeries R r (2*exp 1*x) := by
  let m := steps R r
  have hm : 0 < m := Nat.ceil_pos.mpr (div_pos (by positivity) (by positivity))
  have hs : r ≤ m*R := (steps_iff hR).mp le_rfl
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rcases hx.eq_or_lt with he|h
  · subst x
    refine ⟨1,le_rfl,le_trans ?_ (series_lb (x := 0) le_rfl hs)⟩
    simp [hm.ne']
  rcases le_total x (m:ℝ) with hu|hu
  · let y := (m:ℝ)/x
    have hy : 1 ≤ y := (one_le_div h).mpr hu
    have he : x*y = m := mul_div_cancel₀ _ h.ne'
    refine ⟨y,hy,le_trans ?_ (series_lb hx hs)⟩
    rw [he]
    have hi : 1/y ≤ 2*x/m := by
      unfold y;rw [one_div,inv_div];gcongr;linarith
    rw [div_eq_mul_inv,← inv_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by simpa using hi) _)
      (by positivity) (exp_pos _).le
  let p := ⌈x⌉₊
  have hp : x ≤ p := Nat.le_ceil _
  have hl : m ≤ p := by exact_mod_cast hu.trans hp
  refine ⟨1,le_rfl,le_trans ?_ (series_lb hx (n := p)
    (hs.trans (Nat.mul_le_mul_right _ hl)))⟩
  have ht : (p:ℝ) < x+1 := Nat.ceil_lt_add_one h.le
  have hv : 1 ≤ 2*x/p := (one_le_div (h.trans_le hp)).mpr (by linarith)
  rw [mul_one,one_pow,div_one]
  exact (show exp x-1-x ≤ exp p by linarith [exp_le_exp.mpr hp]).trans
    (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hv))

open Box.Window in
/-- The ordered infimum and the factorial series with constants independent
of the geometry, the temperature, the time and the distance. -/
theorem real_time_locality : RealTimeLaw := by
  intro D d R hR
  let C := velocity D (max d 1) R
  have hc : 0 < C := velocity_pos _ _ (le_max_right _ _)
  refine ⟨volumeCost D R,2*exp 1*C,zero_lt_one.trans_le (volume_one _ _),by positivity,?_⟩
  intro b hb Λ H A Z r gap hr t
  let W := Box.window H A Z gap hr t
  let X := cp H.σ (t*Complex.I)
  obtain ⟨f,hf,he⟩ := Box.ordered_test W X
  obtain ⟨y,hy,ht⟩ := tilted_series (lt_trans hR hr) hR
    (show 0 ≤ C*b*|t| by positivity)
  have hu := Box.ordered_locality H hR hb gap hr t hy f hf
  have hv : Box.ordered A Z X ≤ exp (volumeCost D R * Λ.boundary A *
      pathSeries R r (2*exp 1*C*b*|t|)) := by
    refine (show Box.ordered A Z X = ‖f X‖ from he.symm).le.trans (hu.trans ?_)
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (zero_le_one.trans (volume_one _ _)) (by positivity))
    unfold tailBudget
    change (exp (velocity D d R*b*y*|t|)-1-velocity D d R*b*y*|t|)/y^steps R r ≤ _
    rw [show velocity D d R=C by unfold C;rw [max_eq_left Λ.size_pos],
      mul_right_comm (C*b) y |t|,show 2*exp 1*C*b*|t|=2*exp 1*(C*b*|t|) by ring]
    exact ht
  have hn := (norm_nonneg X).trans (Box.ordered_lower W.disjoint X)
  rcases hn.eq_or_lt with hz|hz
  · change log (Box.ordered W.A W.C X) ≤ _
    rw [← hz,Real.log_zero]
    have hh := (div_nonneg (pow_nonneg (show 0 ≤ 2*exp 1*C*b*|t| by positivity)
      (steps R r)) (Nat.cast_nonneg (Nat.factorial _))).trans
      (pathSeries_term (by positivity) ((steps_iff hR).mp le_rfl))
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (volume_one _ _)) (by positivity)) hh
  exact (log_le_iff_le_exp hz).mpr hv

end JointAreaLaws
