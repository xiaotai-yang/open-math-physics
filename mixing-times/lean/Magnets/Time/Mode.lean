import Magnets.Time.Basic
import Gibbs.Quantum.Numerical

/-!
# A fixed-error mixing time bounds the relaxation time from below
Numerical radius avoids assuming that the slow mode is Hermitian.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

section
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def radius (A : Op ι) : ℝ := ⨆ ρ : State ι, ‖ρ.mean A‖

lemma le_radius (A : Op ι) (ρ : State ι) : ‖ρ.mean A‖ ≤ radius A :=
  le_ciSup (f := fun σ : State ι => ‖σ.mean A‖)
    (show BddAbove _ from ⟨‖A‖,by rintro _ ⟨σ,rfl⟩; exact σ.mean_bound A⟩) ρ

lemma radius_pos {A : Op ι} (h : A ≠ 0) : 0 < radius A := by
  obtain ⟨ρ,hρ⟩ := State.detects h
  exact (norm_pos_iff.mpr hρ).trans_le (le_radius _ ρ)

lemma half_signal {σ τ : State ι} (q : ∀ B, ‖σ.mean B - τ.mean B‖ ≤ 1/2 * ‖B‖)
    {A : Op ι} (h : τ.mean A = 0) : ‖σ.mean A‖ ≤ radius A / 2 := by
  have p := (norm_nonneg _).trans (le_radius A σ)
  by_cases hn : σ.mean A = 0
  · rw [hn,norm_zero]; positivity
  let z := σ.mean A
  let B := conj z • A
  have e (ρ : State ι) : ‖ρ.mean B‖ ≤ ‖z‖ * radius A := by
    rw [show B = conj z • A from rfl,State.mean_smul,norm_mul,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (le_radius A ρ) (norm_nonneg _)
  have b : ‖B+Bᴴ‖ ≤ ‖z‖ * radius A + ‖z‖ * radius A := by
    apply norm_of_hermitian_tests (by simp [IsHermitian,add_comm]) (by positivity)
    intro ρ
    rw [State.mean_add]
    apply (norm_add_le _ _).trans
    rw [State.mean_star,norm_star]
    exact add_le_add (e ρ) (e ρ)
  have k := (q (B + Bᴴ)).trans (mul_le_mul_of_nonneg_left b (by norm_num))
  have x : σ.mean B = (↑(‖z‖^2) : ℂ) := by
    rw [show B = conj z • A from rfl,State.mean_smul,Complex.ofReal_pow]
    exact Complex.conj_mul' z
  have y : τ.mean B = 0 := by simp [B,h]
  rw [State.mean_add,State.mean_add,State.mean_star,State.mean_star,x,y,star_zero,
    add_zero,sub_zero,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)] at k
  change ‖z‖ ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < ‖z‖ from norm_pos_iff.mpr hn)
  linarith

end

lemma At.gap (h : At S t) (ht : 0 < t) : GapAt S.sampler S.target (log 2 / t) := by
  intro O z hO hτ hz
  haveI : Nonempty (State S.Space) := ⟨S.target⟩
  have b : radius O ≤ radius O/2 * exp (t*z.re) := by
    apply ciSup_le
    intro ρ
    obtain ⟨σ,e⟩ := S.exists_output ρ h.1
    have k := half_signal (σ := σ) (τ := S.target)
      (fun B => by rw [e]; exact h.2 ρ B) hτ
    rw [e,flow_signal _ hz,neg_mul,exp_neg,← div_eq_inv_mul] at k
    exact (div_le_iff₀ (exp_pos _)).mp k
  rw [div_le_iff₀ ht,mul_comm,log_le_iff_le_exp (by norm_num)]
  apply le_of_mul_le_mul_left _ (radius_pos hO)
  linarith

/-- A bottleneck estimate in the KMS form suffices, at any volume. -/
theorem lower_of_form {A : Op S.Space} (h : S.target.mean A = 0)
    (p : 0 ≤ (S.energy.form A (-S.sampler A)).re)
    (b : u * (S.energy.form A (-S.sampler A)).re ≤
      log 2 * (S.energy.form A A).re) (n : 0 < (S.energy.form A A).re) : Lower S u := by
  intro t v
  by_contra! l
  let s := (t+u)/2
  have e : 0 < s := by dsimp [s]; linarith [v.1]
  have r := ((v.later (show t ≤ s by dsimp [s]; linarith)).gap e).poincare A h
  rw [div_mul_eq_mul_div,div_le_iff₀ e] at r
  rcases p.eq_or_lt with a|a
  · have c := mul_pos (log_pos (by norm_num : (1:ℝ) < 2)) n
    rw [← a,zero_mul] at r
    linarith
  · have f := mul_lt_mul_of_pos_right (show s < u by dsimp [s]; linarith) a
    linarith

end Magnets
