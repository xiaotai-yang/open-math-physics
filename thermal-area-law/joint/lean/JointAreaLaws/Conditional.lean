import JointAreaLaws.Tilt
import JointAreaLaws.Subadditivity

/-!
From a scalar analytic witness to the uniform estimate with the ceiling
in (6). The witness permits arbitrarily small loss in the derivative so
singular input states can be handled by approximation.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs Real

def tailBudget (n : ℕ) (C b y t : ℝ) :=
  let u := C*b*y*|t|
  (exp u - 1 - u) / y^n

def RectangleEstimate (R r : ℕ) (a C L b Δ : ℝ) : Prop :=
  ∀ (T y δ : ℝ), 1 ≤ T → 1 ≤ y → 0 < δ →
    ∃ (f : ℂ → ℂ) (d : ℂ), Differentiable ℂ f ∧ f 0 = 1 ∧ HasDerivAt f d 0 ∧
    Δ ≤ d.re + δ ∧ ∀ z ∈ frontier (rect T),
      ‖f z‖ ≤ exp (L*a * tailBudget (steps R r) C b y z.im +
        if |z.im| = T then L*a*scale b else 0)

theorem scale_le {b : ℝ} (_hb : 0 ≤ b) : scale b ≤ √(1+b) :=
  (min_le_right _ _).trans (sqrt_le_sqrt (by linarith))

theorem scale_near {b : ℝ} (hb : 0 < b) :
    scale b ≤ 2 * √(1+b) * (b/(1+b)) := by
  have h1 : 1 ≤ √(1+b) := Real.one_le_sqrt.mpr (by linarith)
  rcases le_total b 1 with h|h
  · refine (min_le_left _ _).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith
  · refine (scale_le hb.le).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith

theorem exp_cosh_barrier {t T : ℝ} (hT : 1 ≤ T) (ht : |t| = T) :
    1 ≤ 8 * exp (-T) * (cosh t - 1) := by
  have h := mul_le_mul_of_nonneg_left (cosh_large hT) (exp_pos (-T)).le
  rw [← exp_add, neg_add_cancel, exp_zero, ← ht, cosh_abs] at h
  rw [← ht]
  linarith

theorem far_bound {R r K : ℕ} {C L a b Δ : ℝ}
    (hK : 0 < K) (hk : 2*exp 2*C ≤ K) (hc : 0 ≤ C) (hl : 0 < L)
    (ha : 0 ≤ a) (hb : 0 < b) (hT : 1 ≤ cutoff K R r b)
    (h : RectangleEstimate R r a C L b Δ) :
    Δ ≤ 136 * L * a * √(1+b) * exp (-cutoff K R r b) := by
  let T := cutoff K R r b
  let B := 136 * L * a * √(1+b) * exp (-T)
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hB : 0 ≤ B := by unfold B; positivity
  have hs : 1 ≤ √(1+b) := one_le_sqrt.mpr (by linarith)
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨f,d,hf,h0,hd,he,front⟩ := h T (weight K b) δ hT (weight_ge_one hK hb) hδ
  refine he.trans (add_le_add (rectangle_derivative ht hB hf h0 hd ?_) le_rfl)
  intro z hz
  have him := (rect_frontier hz).1.2.2
  have hp : 0 ≤ cosh z.im - 1 := by nlinarith [cosh_growth z.im, sq_nonneg (exp (z.im/2)-1)]
  have h₁ : tailBudget (steps R r) C b (weight K b) z.im ≤
      exp (-T) * (128 * (cosh z.im - 1)) := by
    have e := time_weight hK hc hk hb (abs_nonneg z.im) hT him
    rw [cosh_abs] at e
    exact e
  have h₂ : (if |z.im| = T then L*a*scale b else 0) ≤
      L*a*√(1+b)*(8*exp (-T)*(cosh z.im-1)) := by
    split
    · rename_i hem
      exact (mul_le_mul_of_nonneg_left (scale_le hb.le) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (exp_cosh_barrier hT hem))
    · positivity
  refine (front z hz).trans (exp_le_exp.mpr ?_)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ L*a by positivity)
  have h₄ := le_mul_of_one_le_right (show 0 ≤ L*a*(exp (-T) * (128*(cosh z.im-1)))
    by positivity) hs
  unfold B
  linarith

theorem near_cutoff {K R r : ℕ} {b : ℝ} (hk : 0 < K) (hr : 0 < R) (hb : 0 < b)
    (h : r ≤ R) : scale b ≤ 2 * √(1+b) * exp (-cutoff K R r b) := by
  rw [cutoff_exp hk R r hb]
  apply (scale_near hb).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have he : b/(1+b) ≤ K*b/(1+K*b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hn : steps R r ≤ 1 := by
    rw [steps, Nat.ceil_le, Nat.cast_one, div_le_one (by positivity)]
    exact_mod_cast h
  apply he.trans
  simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ (K:ℝ)*b/(1+K*b))
    ((div_le_one (by positivity)).mpr (by linarith)) hn

def RectangleLaw : Prop :=
  ∀ D d R : ℕ, 1 ≤ R → ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
    ∀ b : ℝ, 0 < b → ∀ (Λ : Box D d) (H : Λ.Local R b)
      (A Z : Λ.Region) (r : ℕ), Disjoint A Z → Λ.Gap A Z r → R < r →
      ∀ ρ : State Λ.Config, RectangleEstimate R r (Λ.boundary A) C L b
        (Λ.cmi ρ A Z - ρ.entropy H.σ)

theorem conditional_of_rectangle (h : RectangleLaw) (mi : MutualInformationLaw) :
    ConditionalInformationLaw := by
  intro D d R hR
  obtain ⟨C,L,hc,hl,far⟩ := h D d R hR
  obtain ⟨U,hu,near⟩ := mi D d R hR
  obtain ⟨K,hk⟩ := exists_nat_gt (2*exp 2*C)
  have hK : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 2*exp 2*C).trans hk)
  let M := max (136*L) ((2 + exp 1)*U)
  have hm : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨M*K,rate K R,by positivity,by unfold rate; positivity,?_⟩
  intro b hb Λ H A Z r dis gap ρ
  let T := cutoff K R r b
  let a : ℝ := Λ.boundary A
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have e : Λ.cmi ρ A Z - ρ.entropy H.σ ≤ M*a*√(1+b)*exp (-T) := by
    by_cases hx : R < r ∧ 1 ≤ T
    · apply (far_bound hK hk.le hc.le hl ha hb hx.2 (far b hb Λ H A Z r dis gap hx.1 ρ)).trans
      have : 136*L ≤ M := le_max_left _ _
      gcongr
    have hs : scale b ≤ (2+exp 1)*√(1+b)*exp (-T) := by
      rcases le_or_gt r R with hr|hr
      · apply (near_cutoff hK hR hb hr).trans
        have : 2 ≤ 2+exp 1 := le_add_of_nonneg_right (exp_pos _).le
        unfold T
        gcongr
      · have ht : T < 1 := lt_of_not_ge (fun h => hx ⟨hr,h⟩)
        have he : 1 ≤ exp 1 * exp (-T) := by rw [← exp_add, one_le_exp_iff]; linarith
        apply (scale_le hb.le).trans
        nlinarith [mul_le_mul_of_nonneg_left he (sqrt_nonneg (1+b)),
          mul_nonneg (sqrt_nonneg (1+b)) (exp_pos (-T)).le]
    have hi := (Λ.cmi_le_mi ρ dis).trans (near b hb Λ H A ρ)
    have hu' : (2+exp 1)*U ≤ M := le_max_right _ _
    calc
      _ ≤ U*a*scale b := by unfold a; linarith
      _ ≤ U*a*((2+exp 1)*√(1+b)*exp (-T)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (2+exp 1)*U*a*√(1+b)*exp (-T) := by ring
      _ ≤ _ := by gcongr
  rw [add_comm, ← sub_le_iff_le_add]
  apply e.trans
  calc
    _ ≤ M*a*√(1+b)*(K*decay b (rate K R) r) :=
      mul_le_mul_of_nonneg_left (cutoff_decay hK hR r hb) (by positivity)
    _ = _ := by unfold a; ring

end JointAreaLaws
