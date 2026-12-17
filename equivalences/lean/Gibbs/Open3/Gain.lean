import Gibbs.Open3.Intrinsic

/-! # Fixing the normalization and the tube sum for the sequence -/
noncomputable section
open Real Metric Filter
open scoped Classical
namespace Gibbs.Open3
variable {d n : ℕ} {b Q : ℝ}

open Slab
namespace Construction
variable (s : Construction d)

def loss (n : ℕ) := penalty s.g.e ((s.box n).side (s.box n).edges).card

def detectors (n : ℕ) :=
  (s.box n).detector ((s.box n).family (s.mesh n)) s.g s.ε
    (Classical.choose (cover (s.box n).cube_sites 2))

def factor (n : ℕ) :=
  let P := (s.box n).family (s.mesh n)
  (s.box n).normalizer P n s.g (s.detectors n) ((s.box n).conversion P n s.g)

/-- One quarter of the sum of the positive reference weights of the tubes. -/
def gain (n : ℕ) :=
  award (s.mesh n) s.g.e.T ((s.box n).reference ((s.box n).family (s.mesh n)) n s.g)
    (fun u => s.detectors n u 0) s.g.α

def normalized (n : ℕ) :=
  (s.wires n).normalized (s.original n) s.g.t (height n) (s.factor n)

def High (n : ℕ) (b : ℝ) := exp (s.gain n) ≤ ‖s.normalized n turn b‖

def Compared (n : ℕ) : Prop :=
  ∃ Γ, Comparison (s.original n) (s.wires n) s.g.t (height n) s.g.e.K
    (s.loss n) (s.gain n) growth Γ (s.factor n)

lemma comparison_at_loss (v : (pitch s.g.e.T:ℝ) ≤ height n)
    (y : Beats s.g.e s.g.α (s.box n) (s.mesh n) (max 1 Q)) :
    Q*height n*s.loss n < s.gain n ∧ s.Compared n := by
  have g := Classical.choose_spec (cover (s.box n).cube_sites 2)
  have h := s.valid v
  have a := (s.arrangement n).implement s.ready g
  have p := h.beam a.tests
  have k := p.beats y
  exact ⟨k.2,_,p.comparison a.samples (a.holo h) (a.valid h) (a.reading h) k.1⟩

lemma dominates (Q : ℝ) :
    ∀ᶠ n in atTop, Q*height n*s.loss n < s.gain n ∧ s.Compared n := by
  filter_upwards [s.pitch_eventually,s.wins Q] with n i h
  exact s.comparison_at_loss i h

theorem small_side :
    ∀ᶠ n in atTop, ∃ b : ℝ, |b| ≤ 1/height n ∧ s.High n b := by
  filter_upwards [s.dominates (cost s.g.e.K growth)] with n h
  obtain ⟨w,Γ,a⟩ := h
  have t := a.pressure (s.linear n)
  have k := height_one n
  have j := s.g.e.Kpos
  have l : 1 ≤ 2*(height n:ℝ)*s.g.e.K := one_le_mul_of_one_le_of_one_le (by linarith) j
  exact interpolate_side l (by linarith) (by linarith) t.error_pos.le
    (side_gap j k t.error_pos w t.gain) t.side_diff t.side_upper t.flip

end Construction
end Gibbs.Open3
