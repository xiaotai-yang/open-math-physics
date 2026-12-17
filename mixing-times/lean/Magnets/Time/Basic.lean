import Gibbs.Interfaces.Trace
import Gibbs.Spectral.Center

/-!
# Worst-input trace-distance mixing for the per-Pauli CKG process
The threshold 1/4 for trace distance is 1/2 for the unhalved trace norm.
The lower predicate also makes sense before proving convergence.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

def At (S : Sample d) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ (ρ : State S.Space) (O : Op S.Space),
    ‖ρ.mean (flow S.sampler t O) - S.target.mean O‖ ≤ 1/2 * ‖O‖

def time (S : Sample d) := sInf {t | At S t}

def Lower (S : Sample d) (b : ℝ) := ∀ t : ℝ, At S t → b ≤ t

def Upper (S : Sample d) (b : ℝ) := ∃ t : ℝ, At S t ∧ t ≤ b

theorem at_iff (S : Sample d) (t : ℝ) :
    At S t ↔ 0 ≤ t ∧ ∀ ρ : State S.Space, ∃ σ, Evolves S.sampler t ρ σ ∧
      (1/2:ℝ) * CkgGap.trNorm (σ.mat - S.target.mat) ≤ 1/4 := by
  refine and_congr_right fun ht => ⟨fun h ρ => ?_,fun h ρ O => ?_⟩
  · obtain ⟨σ,v⟩ := S.exists_output ρ ht
    have z := (σ.tests_iff S.target (δ := 1/2)).mp (by intro A; rw [v]; exact h ρ A)
    exact ⟨σ,v,by linarith⟩
  · obtain ⟨σ,v,z⟩ := h ρ
    rw [← v]
    exact (σ.tests_iff S.target (δ := 1/2)).mpr (by linarith) O

lemma At.later (h : At S t) (e : t ≤ u) : At S u := by
  obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le e
  refine ⟨add_nonneg h.1 hs,fun ρ A => ?_⟩
  obtain ⟨σ,v⟩ := S.exists_output ρ hs
  rw [add_comm,flow_add,ContinuousLinearMap.mul_apply,← v]
  exact h.2 σ A

lemma Upper.at_time (h : Upper S t) : At S t := by
  obtain ⟨_,k,q⟩ := h
  exact k.later q

lemma At.upper (h : At S t) : Upper S t := ⟨t,h,le_rfl⟩

lemma Upper.time_le (h : Upper S t) : time S ≤ t :=
  csInf_le (s := {u | At S u}) ⟨0,fun _ e => e.1⟩ h.at_time

lemma Lower.le_time (h : Lower S t) (k : Upper S u) : t ≤ time S :=
  le_csInf (s := {u | At S u}) ⟨u,k.at_time⟩ (fun x => h x)

lemma Lower.mono (h : Lower S t) (k : u ≤ t) : Lower S u := fun s v => k.trans (h s v)

lemma Upper.mono (h : Upper S t) (k : t ≤ u) : Upper S u := (h.at_time.later k).upper

end Magnets
