import Gibbs.Fourier.Comparison

/-!
# An exponential locality estimate transfers to an exact seed

The real-time speed v may be arbitrarily large. At large times use just
the trivial norm bound. This reduces growth to one exponential moment.
-/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG

namespace Modes

def blank (ι : Type*) : Modes ι := ⟨Unit, inferInstance, fun _ => 0, fun _ => 0⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma blank_signal (t : ℝ) : (blank ι).signal t = 0 := by simp [signal, blank]

lemma blank_action (A : Op ι) : (blank ι).action A = 0 := by
  simp [action, pair, loss, form, blank]

lemma UnitBound.action_bound [Nonempty ι] {X : Modes ι} (p : X.UnitBound) (A : Op ι) :
    ‖X.action A‖ ≤ seedCost * ‖A‖ := by
  have q : (blank ι).UnitBound := by intro t; simp [blank_signal]
  have h : Close X (blank ι) 1 := by
    intro t
    rw [blank_signal, sub_zero, one_mul]
    exact (p t).trans (one_le_exp (abs_nonneg _))
  simpa only [blank_action, sub_zero, mul_one] using action_difference zero_le_one p q h A

def reduced (v : ℝ) := (1/4) / (1+v)
lemma reduced_pos {v : ℝ} (hv : 0 ≤ v) : 0 < reduced v := by unfold reduced; positivity

theorem interpolate {X Y : Modes ι} (p : X.UnitBound) (q : Y.UnitBound)
    {K v : ℝ} (hK : 0 ≤ K) (hv : 0 ≤ v) {s : ℕ}
    (h : ∀ t, ‖X.signal t - Y.signal t‖ ≤ K * exp (-(1/4)*s) * exp (v*|t|)) :
    X.Close Y ((K+2) * exp (-(reduced v)*s)) := by
  intro t
  have e : (1+v) * reduced v = 1/4 := mul_div_cancel₀ _ (by positivity)
  rw [mul_assoc, ← exp_add]
  rcases le_total (reduced v * s) |t| with l|l
  · apply (norm_sub_le _ _).trans
    apply (add_le_add (p t) (q t)).trans
    have a : 1 ≤ exp (-(reduced v)*s + |t|) := one_le_exp (by linarith)
    exact (show (1:ℝ) + 1 ≤ K+2 by linarith).trans
      (le_mul_of_one_le_right (by positivity) a)
  · apply (h t).trans
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul (by linarith) _ (exp_nonneg _) (by positivity)
    rw [exp_le_exp]
    linarith [congrArg (fun z : ℝ => z*s) e, mul_le_mul_of_nonneg_left l hv, abs_nonneg t]

end Modes

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma modes_unit (H : Energy ι) {P : Op ι} (hp : ‖P‖ ≤ 1) :
    (H.modes P).UnitBound := by
  intro t
  rw [Energy.modes_signal]
  exact (H.rotate_norm _ _).trans hp

theorem single_norm [Nonempty ι] (H : Energy ι) {P : Op ι} (hp : ‖P‖ ≤ 1) :
    ‖single H P‖ ≤ Modes.seedCost := by
  apply ContinuousLinearMap.opNorm_le_bound _ Modes.seedCost_pos.le
  intro A
  rw [single_modes]
  exact (modes_unit H hp).action_bound _

theorem single_comparison [Nonempty κ] (H : Energy ι) (E : Energy κ)
    (f : Op ι →⋆ₐ[ℂ] Op κ) {P : Op ι} (hp : ‖P‖ ≤ 1) {K v : ℝ} {s : ℕ}
    (hK : 0 ≤ K) (hv : 0 ≤ v)
    (h : ∀ t, ‖f (H.rotate t P) - E.rotate t (f P)‖ ≤
      K * exp (-(1/4)*s) * exp (v*|t|)) (A : Op ι) :
    ‖f (single H P A) - single E (f P) (f A)‖ ≤
      Modes.seedCost * (K+2) * exp (-(Modes.reduced v)*s) * ‖A‖ := by
  have p : ((H.modes P).embed f).UnitBound := by
    intro t
    rw [Modes.signal_embed]
    exact (embed_norm _ _).trans (modes_unit H hp t)
  have q := modes_unit E ((embed_norm f P).trans hp)
  have e := Modes.interpolate (s := s) p q hK hv fun t => by
    rw [Modes.signal_embed, Energy.modes_signal, Energy.modes_signal]
    exact h t
  rw [single_modes, single_modes, ← Modes.action_embed, mul_assoc Modes.seedCost]
  exact Modes.action_difference (by positivity) p q e (f A) |>.trans
    (mul_le_mul_of_nonneg_left (embed_norm f A)
      (mul_nonneg Modes.seedCost_pos.le (by positivity)))

end Gibbs.CKG
