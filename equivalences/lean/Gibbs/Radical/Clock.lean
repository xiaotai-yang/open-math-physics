import Gibbs.Pieces.Theorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # A rational change of variable removes both endpoint singularities -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
def den (s : ℝ) := s^2 + (1-s)^2
def time (s : ℝ) := s^2 / den s
def speed (s : ℝ) := 2*s*(1-s)/(den s)^2
def weight (s : ℝ) := (2/π)/den s

lemma lower (s : ℝ) : 1/2 ≤ den s := by
  unfold den
  nlinarith [sq_nonneg (s-1/2)]

lemma den_pos (s : ℝ) : 0 < den s := lt_of_lt_of_le (by norm_num) (lower s)

lemma time_zero : time 0 = 0 := by norm_num [time]
lemma time_one : time 1 = 1 := by norm_num [time,den]

lemma forward {s : ℝ} (h : s ∈ Set.Ioo (0:ℝ) 1) : time s ∈ Set.Ioo (0:ℝ) 1 := by
  refine ⟨div_pos (pow_pos h.1 _) (den_pos _),(div_lt_iff₀ (den_pos _)).mpr ?_⟩
  rw [one_mul,den]
  exact lt_add_of_pos_right _ (pow_pos (sub_pos.mpr h.2) _)

lemma weight_range (s : ℝ) : 0 ≤ weight s ∧ weight s ≤ 2 := by
  have d := den_pos s
  refine ⟨div_nonneg (by positivity) d.le,(div_le_iff₀ d).mpr ?_⟩
  exact (div_le_one_of_le₀ two_le_pi pi_pos.le).trans (by linarith [lower s])

lemma derivative (s : ℝ) : HasDerivAt time (speed s) s := by
  have h := (hasDerivAt_id' s).pow 2
  have e := ((hasDerivAt_id' s).const_sub 1).pow 2
  apply (h.div (h.add e) (den_pos s).ne').congr_deriv
  simp only [speed,den,Pi.pow_apply,Pi.add_apply]
  ring

lemma fast (h : s ∈ Set.Ioo (0:ℝ) 1) : 2*s*(1-s) ≤ speed s := by
  have d : den s ≤ 1 := by unfold den;nlinarith [h.1,h.2]
  have l := den_pos s
  unfold speed
  exact le_div_self (mul_nonneg (mul_nonneg (by norm_num) h.1.le) (sub_nonneg.mpr h.2.le))
    (pow_pos l _) (by nlinarith)

end Gibbs.Radical
