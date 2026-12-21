import JointAreaLaws.Mutual

/-!
The canonical purification has amplitudes X = √σ. With AA' as the first
factor its reduced density is the Gram matrix of flatten X.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Matrix Real Finset
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def doubledLeft (X : Op (ι × κ)) : Op (ι × ι) := (flatten X)ᴴ * flatten X

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem doubledLeft_entry (X : Op (ι × κ)) (a a' : ι × ι) :
    doubledLeft X a a' = ∑ b : κ × κ,
      X (a.1,b.1) (a.2,b.2) * star (X (a'.1,b.1) (a'.2,b.2)) := by
  simp [doubledLeft, Matrix.mul_apply, flatten]

theorem root_sq (σ : State ι) : σ.eval sqrt * σ.eval sqrt = σ.mat := by
  rw [spectral_eval, hermFn_sqrt_sq σ.psd]

theorem root_hs (σ : State ι) : matHsNorm (σ.eval sqrt) = 1 := by
  have he : (σ.eval sqrt).IsHermitian := by rw [spectral_eval]; exact hermFn_isHermitian _ _
  rw [matHsNorm, matHsNormSq, matInner, he.eq, root_sq, State.trace_mat, Complex.one_re,
    Real.sqrt_one]

def reflectedState (σ : State (ι × κ)) : State (ι × ι) :=
  State.ofMatrix (doubledLeft (σ.eval sqrt)) (posSemidef_conjTranspose_mul_self _) (by
    have ht := (posSemidef_conjTranspose_mul_self (flatten (σ.eval sqrt))).trace_nonneg
    have he := matHsNorm_sq (flatten (σ.eval sqrt))
    rw [flatten_hs, root_hs, one_pow] at he
    exact Complex.ext he.symm (Complex.nonneg_iff.mp ht).2.symm)

def renyiHalf (ρ : State ι) := 2 * log (ρ.eval sqrt).trace.re
def reflected (σ : State (ι × κ)) := renyiHalf (reflectedState σ)

theorem reflected_eq (σ : State (ι × κ)) :
    reflected σ = 2 * log (projective 2 (σ.eval sqrt)) := by
  rw [reflected, renyiHalf, projective_two, schmidtSum]
  have h : (reflectedState σ).eval sqrt = matAbs (flatten (σ.eval sqrt)) := rfl
  rw [h, ← trNorm_eq_trace_matAbs, Complex.ofReal_re]

theorem sqrt_sum_pos (ρ : State ι) : 0 < ∑ i, √(ρ.p i) := by
  have h : ∃ i, 0 < ρ.p i := by
    by_contra! hn
    have e : ∑ i, ρ.p i ≤ 0 := sum_nonpos fun i _ => hn i
    rw [ρ.sum] at e
    linarith
  obtain ⟨i,hi⟩ := h
  exact sum_pos' (fun _ _ => sqrt_nonneg _) ⟨i,mem_univ _,sqrt_pos.mpr hi⟩

/-- No strictly positive spectrum assumption is needed. -/
theorem entropy_le_renyiHalf (ρ : State ι) : S ρ ≤ renyiHalf ρ := by
  let Z := ∑ i, √(ρ.p i)
  have hz : 0 < Z := sqrt_sum_pos ρ
  have h (i : ι) : -ρ.p i * log (ρ.p i) - ρ.p i * (2 * log Z)
      ≤ 2 * (√(ρ.p i) / Z - ρ.p i) := by
    rcases (ρ.pos i).eq_or_lt with hi|hi
    · simp [← hi]
    have ht := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr hi) (mul_pos hz hi))
    rw [log_div (sqrt_pos.mpr hi).ne' (mul_pos hz hi).ne', log_mul hz.ne' hi.ne',
      log_sqrt hi.le] at ht
    have hu := mul_le_mul_of_nonneg_right ht hi.le
    have he : √(ρ.p i) / (Z * ρ.p i) * ρ.p i = √(ρ.p i) / Z := by field_simp
    rw [sub_mul, sub_mul, he] at hu
    linarith
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [neg_mul, sum_sub_distrib, sum_neg_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← sum_div, ρ.sum, one_mul] at hh
  rw [show (∑ i, √(ρ.p i)) = Z from rfl, div_self hz.ne', sub_self, mul_zero] at hh
  rw [renyiHalf, State.trace_eval, Complex.ofReal_re, S, State.negEntropy]
  exact sub_nonpos.mp hh

/-- Proposition 1 in exponential form. -/
def ThermalLaw : Prop :=
  ∀ D d R : ℕ, 1 ≤ R → ∃ K : ℝ, 0 < K ∧
    ∀ b : ℝ, 0 < b → ∀ (Λ : Box D d) (H : Λ.Local R b) (A : Λ.Region)
      (x : ℝ), 0 < x → x ≤ 1 →
        projective (1/x) (Λ.across A (H.power x)) ≤ exp (K * Λ.boundary A * scale (b*x))

def HalfLaw : Prop :=
  ∀ D d R : ℕ, 1 ≤ R → ∃ K : ℝ, 0 < K ∧
    ∀ b : ℝ, 0 < b → ∀ (Λ : Box D d) (H : Λ.Local R b) (A : Λ.Region),
      log (projective 2 ((Λ.onCut A H.σ).eval sqrt)) ≤ K * Λ.boundary A * scale b

def ReflectedLaw : Prop :=
  ∀ D d R : ℕ, 1 ≤ R → ∃ K : ℝ, 0 < K ∧
    ∀ b : ℝ, 0 < b → ∀ (Λ : Box D d) (H : Λ.Local R b) (A : Λ.Region),
      reflected (Λ.onCut A H.σ) = 2 * log (projective 2 (Λ.across A H.root)) ∧
      reflected (Λ.onCut A H.σ) ≤ K * Λ.boundary A * scale b

theorem projective_root_pos (σ : State (ι × κ)) : 0 < projective 2 (σ.eval sqrt) := by
  have h := sqrt_sum_pos (reflectedState σ)
  have e := (reflectedState σ).trace_eval sqrt
  change (matAbs (flatten (σ.eval sqrt))).trace = _ at e
  rw [← trNorm_eq_trace_matAbs] at e
  rw [projective_two, schmidtSum, Complex.ofReal_injective e]
  exact h

theorem ThermalLaw.half (h : ThermalLaw) : HalfLaw := by
  intro D d R hR
  obtain ⟨K,hk,bound⟩ := h D d R hR
  refine ⟨K,hk,?_⟩
  intro b hb Λ H A
  have he := bound b hb Λ H A (1/2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ)/(1/2) = 2 by norm_num] at he
  have e : (Λ.onCut A H.σ).eval sqrt = Λ.across A (H.power (1/2)) := by
    simp only [Box.onCut, State.relabel_eval, Box.across, Box.Local.power,
      show sqrt = fun x : ℝ => x ^ (1/2 : ℝ) by funext x; exact sqrt_eq_rpow x]
  apply (log_le_iff_le_exp (projective_root_pos _)).mpr
  rw [e]
  exact he.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (min_le_min (by linarith) (sqrt_le_sqrt (by linarith))) (by positivity)))

theorem HalfLaw.mi (h : HalfLaw) : MutualInformationLaw := by
  intro D d R hR
  obtain ⟨K,hk,bound⟩ := h D d R hR
  refine ⟨2*K,by positivity,?_⟩
  intro b hb Λ H A ρ
  have hs : (Λ.onCut A H.σ).Faithful := fun i => H.E.faithful _
  have he := mutual_le_projective (Λ.onCut A ρ) (Λ.onCut A H.σ) hs
  unfold Box.mi Box.onCut
  unfold Box.onCut at he bound
  rw [State.relabel_entropy] at he
  linarith [bound b hb Λ H A]

theorem HalfLaw.reflected (h : HalfLaw) : ReflectedLaw := by
  intro D d R hR
  obtain ⟨K,hk,bound⟩ := h D d R hR
  refine ⟨2*K,by positivity,?_⟩
  intro b hb Λ H A
  rw [reflected_eq]
  constructor
  · rw [Box.onCut, State.relabel_eval]
    rfl
  · linarith [bound b hb Λ H A]

end JointAreaLaws
