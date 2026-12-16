import Gibbs.Analysis.Speed

/-!
# Propagator words and tests read in the reverse order

A path has a finite number of segments with nonnegative durations and
instantaneous unitary pulses. The two ends of a Duhamel comparison can
follow different generators. Keep the test after the entire remaining
evolution inside the derivative estimate.
-/
noncomputable section
open Real Set
namespace Gibbs.Recovery

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

abbrev Endo (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] X
abbrev Probe (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] ℂ

structure Moves (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  step : Set (Endo X)
  pulse : Set (Endo X)

def Moves.below (C D : Moves X) := C.step ⊆ D.step ∧ C.pulse ⊆ D.pulse

inductive Path (D : Moves X) (A : Set X) : ℝ → X → Prop
  | start {x} (h : x ∈ A) : Path D A 0 x
  | step {t x L s} (p : Path D A t x) (l : L ∈ D.step) (h : 0 ≤ s) :
      Path D A (t+s) (evolution L s x)
  | pulse {t x P} (p : Path D A t x) (l : P ∈ D.pulse) :
      Path D A t (P x)

inductive Back (D : Moves X) (V : Set (Probe X)) : ℝ → Probe X → Prop
  | read {φ} (h : φ ∈ V) : Back D V 0 φ
  | step {t φ L s} (p : Back D V t φ) (l : L ∈ D.step) (h : 0 ≤ s) :
      Back D V (t+s) (φ.comp (evolution L s))
  | pulse {t φ P} (p : Back D V t φ) (l : P ∈ D.pulse) :
      Back D V t (φ.comp P)

variable {D C : Moves X} {A : Set X} {V : Set (Probe X)}
    {t u : ℝ} {x : X} {φ : Probe X}

lemma Path.time (p : Path D A t x) : 0 ≤ t := by
  induction p with
  | start _ => exact le_rfl
  | step _ _ h ih => exact add_nonneg ih h
  | pulse _ _ ih => exact ih

lemma Back.time (p : Back D V u φ) : 0 ≤ u := by
  induction p with
  | read _ => exact le_rfl
  | step _ _ h ih => exact add_nonneg ih h
  | pulse _ _ ih => exact ih

lemma Path.mono (p : Path C A t x) (h : C.below D) : Path D A t x := by
  induction p with
  | start hx => exact .start hx
  | step _ l hs ih => exact ih.step (h.1 l) hs
  | pulse _ l ih => exact ih.pulse (h.2 l)

/-- A bound on all complete words remains valid when splitting a word anywhere. -/
lemma Back.join (b : Back D V u φ) (p : Path D A t x) :
    ∃ ψ ∈ V, ∃ y, Path D A (t+u) y ∧ φ x = ψ y := by
  induction b generalizing t x with
  | read h => exact ⟨_,h,x,by rwa [add_zero],rfl⟩
  | pulse _ l ih => exact ih (p.pulse l)
  | step _ l h ih =>
    rw [← add_assoc, add_right_comm t]
    exact ih (p.step l h)

structure Controlled (D : Moves X) (A : Set X) (V : Set (Probe X)) : Prop where
  seed : ∀ x ∈ A, ‖x‖ ≤ 1
  step : ∀ L ∈ D.step, ∀ s : ℝ, 0 ≤ s → ∀ x, ‖evolution L s x‖ ≤ ‖x‖
  pulse : ∀ P ∈ D.pulse, ∀ x, ‖P x‖ ≤ ‖x‖
  read : ∃ H : ℝ, 0 ≤ H ∧ ∀ φ ∈ V, ∀ x, ‖x‖ ≤ 1 → ‖φ x‖ ≤ H

lemma Controlled.norm (d : Controlled D A V) (p : Path D A t x) : ‖x‖ ≤ 1 := by
  induction p with
  | start h => exact d.seed _ h
  | step _ l h ih => exact (d.step _ l _ h _).trans ih
  | pulse _ l ih => exact (d.pulse _ l _).trans ih

def Ceiling (D : Moves X) (A : Set X) (V : Set (Probe X)) (T M : ℝ) :=
  0 ≤ M ∧ ∀ ⦃t x⦄, Path D A t x → t ≤ T → ∀ φ ∈ V, ‖φ x‖ ≤ M

variable {T M : ℝ}

lemma Controlled.ceiling (d : Controlled D A V) (T : ℝ) : ∃ M, Ceiling D A V T M := by
  obtain ⟨H,h,g⟩ := d.read
  exact ⟨H,h,fun _ _ p _ _ m => g _ m _ (d.norm p)⟩

lemma Ceiling.join (h : Ceiling D A V T M) (p : Path D A t x) (b : Back D V u φ)
    (le : t+u ≤ T) : ‖φ x‖ ≤ M := by
  obtain ⟨ψ,v,y,q,e⟩ := b.join p
  rw [e]
  exact h.2 q le ψ v

end Gibbs.Recovery
