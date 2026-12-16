import Gibbs.Entropy.MemoryCost
import Gibbs.Entropy.MemoryPinsker
import Gibbs.Tables.Dynamics

/-!
# Complete MLSI implies rapid mixing with any finite reference system

The trace norm is not divided by two. The clock depends on the physical
volume and the error, and it does not depend on the memory dimension.
-/
noncomputable section
open Matrix Real CkgGap
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {α J : ℝ} {n : ℕ} {L : Generator ι}

def CompleteRapidAt (L : Generator ι) (τ : State ι) (n : ℕ) (A B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ t : ℝ, mixTime A B n ε ≤ t →
    ∀ (m : ℕ) (ρ : State (ι × Fin m)), ∃ σ,
      Evolves (amplify L (Fin m)) t ρ σ ∧ σ.Marginal ρ.second ∧
      trNorm (σ.mat - (τ.prod ρ.second).mat) ≤ ε

theorem complete_qubit_mixing (D : Energy ι)
    (hc : Fintype.card ι = 2^n) (hj : 0 ≤ J) (hd : ‖D.mat‖ ≤ J*n)
    (ha : 0 < α) (m : CompleteAt L D.gibbs α) :
    CompleteRapidAt L D.gibbs n (overhead (2+2*J) α) (2/α) := by
  intro ε ep el t ht k ρ
  have h : 1 ≤ 2+2*J := by linarith
  have ht₀ : 0 ≤ t := (mixTime_nonneg n (overhead_pos h ha).le
    (by positivity) ep (by linarith)).trans ht
  obtain ⟨σ,u,v,w⟩ := m k ρ.second ρ ρ.marginal_second t ht₀
  refine ⟨σ,u,v,(σ.tests_iff _).mp fun A => ?_⟩
  have r : ρ.entropy (D.gibbs.prod ρ.second) ≤ (2+2*J) * (2+n) := by
    apply (D.complete_upper ρ.marginal_second).trans
    rw [hc,Nat.cast_pow, Nat.cast_ofNat,log_pow]
    have q : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) n)]
  have b : 2 * σ.entropy (D.gibbs.prod ρ.second) ≤ ε^2 := by
    apply le_trans _ (mixing_budget n h ha ep ht)
    exact mul_le_mul_of_nonneg_left
      (w.trans (mul_le_mul_of_nonneg_left r (exp_pos _).le)) zero_le_two
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (σ.covered_pinsker _ (v.covered D.faithful) A).trans
    (mul_le_mul_of_nonneg_right b (sq_nonneg _))

variable {d : ℕ} {F : Family d}

def CompleteRapid (F : Family d) := ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
  ∀ S ∈ F, CompleteRapidAt S.sampler S.target S.size A B

theorem CompleteMLSI.with_memory (h : CompleteMLSI F) (p : Regular F) : CompleteRapid F := by
  obtain ⟨α,ha,m⟩ := h
  obtain ⟨R,J,b⟩ := p
  exact ⟨overhead (2+2*J) α,2/α,overhead_pos (by linarith [b.nonneg]) ha,by positivity,
    fun S hs => complete_qubit_mixing S.energy S.card_space b.nonneg (b.energy hs) ha (m S hs)⟩

end Gibbs
