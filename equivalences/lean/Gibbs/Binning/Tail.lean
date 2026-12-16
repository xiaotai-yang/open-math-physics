import Gibbs.Binning.Paired

/-! # The continuous frequency envelope is small outside a compact interval -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}


open Filter
open scoped Topology

lemma tail_small (p : 0 < r) :
    Tendsto (fun x : ℝ => exp (-(r/2)*x)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

lemma retreats (p : 0 < r) (e : 0 < ε) :
    ∃ T : ℝ, ∀ v : ℝ, v ∉ Set.Icc (-T) T → envelopeR r v ≤ ε := by
  have f := front_pos r
  obtain ⟨N,h⟩ := eventually_atTop.mp
    ((tail_small p).eventually_le_const (show 0 < ε/(2*front r) by positivity))
  refine ⟨N+1,fun v q => ?_⟩
  have l : N ≤ |v| := by
    simp only [Set.mem_Icc,not_and_or,not_le] at q
    rcases q with y | y
    · linarith [neg_le_abs v]
    · linarith [le_abs_self v]
  have t : N ≤ |v+1| := by
    simp only [Set.mem_Icc,not_and_or,not_le] at q
    rcases q with y | y
    · linarith [neg_le_abs (v+1)]
    · linarith [le_abs_self (v+1)]
  have k (x : ℝ) (m : N ≤ |x|) : tail r x * (2*front r) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (h _ m)
  unfold envelopeR
  linarith [k v l,k (v+1) t]

lemma env_pos (r u : ℝ) : 0 < envelopeR r u :=
  mul_pos (front_pos _) (add_pos (exp_pos _) (exp_pos _))

lemma env_cont (r : ℝ) : Continuous (envelopeR r) := by
  unfold envelopeR tail
  fun_prop

end Gibbs.Binning
