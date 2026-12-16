import Gibbs.Recovery.Paths

/-!
# A derivative test for all paths at once

At every intermediate point charge the time already spent and the
duration of the test yet to be applied. Their sum stays fixed.
-/
noncomputable section
open Real Set
namespace Gibbs.Recovery

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {D C : Moves X} {A : Set X} {V : Set (Probe X)}
  {t u T : ℝ} {x y : X} {φ : Probe X}

def Paid (D : Moves X) (V : Set (Probe X)) (T : ℝ) (B : ℝ → ℝ)
    (t : ℝ) (x : X) : Prop :=
  ∀ ⦃u φ⦄, Back D V u φ → t+u = T → ‖φ x‖ ≤ B t - B 0

variable {B b : ℝ → ℝ} {L M J : Endo X}

lemma paid_segment (db : ∀ r, HasDerivAt B (b r) r) (m : M ∈ D.step)
    (l : L ∈ C.step) (p : Path C A t x) (q : Paid D V T B t (J x-y))
    (src : ∀ ⦃r w u φ⦄, Path C A r w → Back D V u φ → r+u = T →
      ‖φ (defect L M J w)‖ ≤ b r)
    {s : ℝ} (hs : 0 ≤ s) :
    Paid D V T B (t+s) (J (evolution L s x) - evolution M s y) := by
  intro u φ a he
  have f (r : ℝ) :
      HasDerivAt (fun w : ℝ => φ (evolution M (s-w) (J (evolution L w x))))
        (φ (evolution M (s-r) (defect L M J (evolution L r x)))) r :=
    by
      have a := φ.hasFDerivAt.comp_hasDerivAt (r:ℂ) (duhamel_complex_deriv L M J x s r)
      simpa only [Function.comp_def, evolution, Complex.ofReal_sub] using a.comp_ofReal
  have k (r : ℝ) : HasDerivAt (fun w => B (t+w)) (b (t+r)) r := by
    simpa [Function.comp_def] using (db (t+r)).comp r ((hasDerivAt_id' r).const_add t)
  have n := norm_change hs f k (fun r hr => src (p.step l hr.1)
    (a.step m (sub_nonneg.mpr hr.2)) (by linarith))
  rw [sub_self, evolution_zero, ContinuousLinearMap.one_apply, sub_zero, add_zero,
    evolution_zero, ContinuousLinearMap.one_apply] at n
  have v := q (a.step m hs) (by linarith)
  rw [ContinuousLinearMap.comp_apply, map_sub, map_sub] at v
  rw [map_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (φ (evolution M s (J x))) _).trans
    ((add_le_add n v).trans (le_of_eq (by ring)))

theorem compare (p : Path D A t x) (db : ∀ r, HasDerivAt B (b r) r)
    (pulses : D.pulse ⊆ C.pulse)
    (cost : ∀ M ∈ D.step, ∃ L ∈ C.step,
      ∀ ⦃r w u φ⦄, Path C A r w → Back D V u φ → r+u = T →
        ‖φ (L w - M w)‖ ≤ b r) :
    ∃ y, Path C A t y ∧ Paid D V T B t (y-x) := by
  induction p with
  | start h => exact ⟨_,.start h,fun _ _ _ _ => by simp⟩
  | pulse _ l ih =>
    obtain ⟨y,p,q⟩ := ih
    refine ⟨_,p.pulse (pulses l),fun u φ a e => ?_⟩
    rw [← map_sub]
    exact q (a.pulse l) e
  | step _ m h ih =>
    obtain ⟨y,p,q⟩ := ih
    obtain ⟨L,l,c⟩ := cost _ m
    exact ⟨_,p.step l h,paid_segment (J := 1) db m l p q c h⟩

theorem track (p : Path C A t x) (db : ∀ r, HasDerivAt B (b r) r)
    (init : ∀ y ∈ A, J y = 0)
    (pulses : C.pulse ⊆ D.pulse)
    (jump : ∀ U ∈ C.pulse, ∀ y, J (U y) = U (J y))
    (cost : ∀ L ∈ C.step, ∃ M ∈ D.step,
      ∀ ⦃r w u φ⦄, Path C A r w → Back D V u φ → r+u = T →
        ‖φ (defect L M J w)‖ ≤ b r) :
    Paid D V T B t (J x) := by
  induction p with
  | start h => exact fun _ _ _ _ => by simp [init _ h]
  | pulse _ l ih =>
    intro u φ a e
    rw [jump _ l]
    exact ih (a.pulse (pulses l)) e
  | step _ l h ih =>
    obtain ⟨M,m,c⟩ := cost _ l
    rw [← sub_zero (J _)] at ih
    simpa only [map_zero,sub_zero] using paid_segment db m l ‹_› ih c h

end Gibbs.Recovery
