import Gibbs.Quantum.Flow
import Gibbs.Quantum.TestBound
import Gibbs.Analysis.Rates

/-!
# The dynamical arrows in both tables

The same constants work on every finite volume, including every open cube when
that is the chosen family. These proofs are independent of the particular
generator. The only volume bound used is on the initial divergence.
-/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entropy decay with a physical output for each input. The Gibbs reference
used below is faithful. -/
def MLSIAt (L : Generator ι) (τ : State ι) (α : ℝ) : Prop :=
  ∀ (ρ : State ι) (t : ℝ), 0 ≤ t →
    ∃ σ : State ι, Evolves L t ρ σ ∧ σ.entropy τ ≤ exp (-α*t) * ρ.entropy τ

/-- Trace error via the full operator-norm unit ball, written homogeneously. -/
def RapidAt (L : Generator ι) (τ : State ι) (n : ℕ) (A B : ℝ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1/2 → ∀ (t : ℝ), mixTime A B n ε ≤ t →
    ∀ (ρ : State ι) (O : Op ι), ‖ρ.mean (flow L t O) - τ.mean O‖ ≤ ε * ‖O‖

/-- Real-part gap of minus the generator on the centered observable space.
It excludes any extra zero mode. -/
def GapAt (L : Generator ι) (τ : State ι) (γ : ℝ) : Prop :=
  ∀ (O : Op ι) (z : ℂ), O ≠ 0 → τ.mean O = 0 → L O = -z • O → γ ≤ z.re

variable {L : Generator ι} {τ : State ι} {n : ℕ} {A B α C γ : ℝ}

theorem MLSIAt.toRapid (m : MLSIAt L τ α) (ha : 0 < α) (hf : τ.Faithful)
    (hc : 1 ≤ C) (hu : ∀ ρ : State ι, ρ.entropy τ ≤ C * (2+n)) :
    RapidAt L τ n (overhead C α) (2/α) := by
  intro ε he hε t ht ρ O
  have ht₀ : 0 ≤ t := (mixTime_nonneg n (overhead_pos hc ha).le
    (by positivity) he (by linarith)).trans ht
  obtain ⟨σ, hevol, hσ⟩ := m ρ t ht₀
  rw [← hevol O]
  have k : 2 * σ.entropy τ ≤ ε^2 := by
    apply le_trans _ (mixing_budget n hc ha he ht)
    exact mul_le_mul_of_nonneg_left (hσ.trans
      (mul_le_mul_of_nonneg_left (hu ρ) (exp_pos _).le)) (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (σ.pinsker_sharp τ hf O).trans (mul_le_mul_of_nonneg_right k (sq_nonneg _))

theorem RapidAt.toGap (h : RapidAt L τ n A B) (hb : 0 < B) : GapAt L τ B⁻¹ := by
  intro O z hO hτ hz
  obtain ⟨ρ, hρ⟩ := State.detects hO
  apply signal_rate (T := A * log (2+n)) (norm_pos_iff.mpr hO) (norm_pos_iff.mpr hρ) hb
  intro ε he hε
  have k := h ε he hε _ le_rfl ρ O
  rw [hτ, sub_zero, flow_signal L hz] at k
  exact k

/-- A gap bounds all nonzero eigenvalues. -/
lemma GapAt.eigenvalue (h : GapAt L τ γ) (stat : Stationary L τ)
    {O : Op ι} {z : ℂ} (hO : O ≠ 0) (nz : z ≠ 0) (hz : L O = -z • O) :
    γ ≤ z.re := by
  have k := stat O
  rw [hz, State.mean_smul] at k
  exact h O z hO ((mul_eq_zero.mp k).resolve_left (neg_ne_zero.mpr nz)) hz

/-- In the unital case the only fixed observables are scalar. -/
lemma GapAt.fixed (h : GapAt L τ γ) (hg : 0 < γ) (hu : L 1 = 0)
    {O : Op ι} (hO : L O = 0) : O = τ.mean O • (1 : Op ι) := by
  by_contra hc
  have k := h _ 0 (sub_ne_zero.mpr hc) (by simp) (by simp [hO, hu])
  exact hg.not_ge k

variable [Nonempty ι]

/-- Qubit volume enters only here. -/
lemma Energy.initial_bound (D : Energy ι) {J : ℝ}
    (hc : Fintype.card ι = 2^n) (hj : 0 ≤ J) (hd : ‖D.mat‖ ≤ J*n) (ρ : State ι) :
    ρ.entropy D.gibbs ≤ (1 + 2*J) * (2+n) := by
  apply (D.entropy_bound ρ).trans
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have h : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have k := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- Explicit all-volume mixing constants. -/
theorem qubit_mixing (D : Energy ι) {J : ℝ}
    (hc : Fintype.card ι = 2^n) (hj : 0 ≤ J) (hd : ‖D.mat‖ ≤ J*n)
    (ha : 0 < α) (m : MLSIAt L D.gibbs α) :
    RapidAt L D.gibbs n (overhead (1 + 2*J) α) (2/α) :=
  m.toRapid ha D.faithful (by linarith) (D.initial_bound hc hj hd)

/-- No locality or uniformity hypothesis is needed for this direction.
For a single finite system take C to bound its finite maximum divergence. -/
theorem mlsi_gap (D : Energy ι) (ha : 0 < α) (m : MLSIAt L D.gibbs α) :
    GapAt L D.gibbs (α/2) := by
  let C := max 1 (log (Fintype.card ι) + 2 * ‖D.mat‖)
  have hc : 1 ≤ C := le_max_left _ _
  have hu (ρ : State ι) : ρ.entropy D.gibbs ≤ C * (2 + (0 : ℕ)) := by
    have k : ρ.entropy D.gibbs ≤ C := (D.entropy_bound ρ).trans (le_max_right _ _)
    push_cast
    linarith
  have h := (m.toRapid ha D.faithful hc hu).toGap (by positivity)
  rwa [inv_div] at h

end Gibbs
