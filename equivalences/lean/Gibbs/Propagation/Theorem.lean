import Gibbs.Propagation.Trajectory

/-!
# Propagation theorem for the exact CKG sampler

This completes the analytic estimate used by both comparison arguments.
It needs bounded range and incident strength. No mixing estimate enters.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {d R r : ℕ} {J : ℝ} {F : Family d}

def runTime (k : Kinetics d R J) := (k.a/8) / (4*k.M+1)

lemma runTime_pos (k : Kinetics d R J) : 0 < runTime k := by
  have := k.a_pos
  have := k.M_pos
  unfold runTime
  positivity

lemma propagation_at_time (k : Kinetics d R J) (C : ℝ) (I : Region d) (r : ℕ) :
    propagationError k C I r (runTime k * r) = C * I.card * exp (-(k.a/8)*r) := by
  have p := k.M_pos
  have h : (4*k.M+1) * runTime k = k.a/8 := mul_div_cancel₀ _ (by positivity)
  rw [propagationError, ← mul_assoc (4*k.M+1), h]
  congr 2
  ring

theorem Regular.propagates (h : Regular F) : Propagates F := by
  obtain ⟨R,J,b⟩ := h
  obtain ⟨k⟩ := kinetics_exist d R b.nonneg
  have ha := k.a_pos
  have hw := k.W_pos
  have hc := k.C_pos
  obtain ⟨K,hK,q⟩ := decay_sum d (half_pos ha)
  obtain ⟨L,hL,p⟩ := localized_tail d ha
  refine ⟨runTime k, 2*(8*L) + 24*(k.C+k.W)*K, k.a/8,runTime_pos k,
    by positivity,by positivity,?_⟩
  intro S hs T I r w hI
  have ht := mul_nonneg (runTime_pos k).le (Nat.cast_nonneg r : (0:ℝ) ≤ r)
  have u := w.truncation k (b.range S hs) (b.incident S hs) hI ht hL.le
    (fun hb loc => p hI hb loc r)
  have v := w.motion k (b.range S hs) (b.incident S hs) hI ht hK.le (q hI T.sites)
  have z := w.tracks_of_estimates u v
  rw [propagation_at_time, propagation_at_time, ← mul_assoc, ← mul_assoc,
    ← add_mul, ← add_mul] at z
  exact z

end Gibbs
