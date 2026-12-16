import Gibbs.Refinement.Uniform

/-! # A single test controls every stage -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}


variable {K : ℝ}

lemma rate_cap (h : 0 < K) (n : ℕ) : rate K n ≤ K :=
  mul_le_of_le_one_right h.le (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

lemma rate_drop (h : 0 < K) (n : ℕ) : rate K (n+1) ≤ rate K n * exp (-1) := by
  rw [rate,rate,mul_assoc,←exp_add,pow_succ]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)])) h.le

lemma rate_down (h : 0 < K) (n : ℕ) : rate K (n+1) ≤ rate K n :=
  (rate_drop h n).trans (mul_le_of_le_one_right (rate_pos h _).le
    (exp_le_one_iff.mpr (by norm_num)))

lemma Stage.relax (t : Stage F s δ ε) (p : 0 ≤ ε) (q : ε ≤ η) :
    Stage F s δ η := by
  refine ⟨t.spatial.relax q,fun H v => ?_,fun H v Ω a => ?_⟩
  · obtain ⟨Ω,k⟩ := t.start H v
    exact ⟨Ω,k.relax p q⟩
  · obtain ⟨Z,h,k⟩ := t.refine H v Ω a
    exact ⟨Z,h,k.relax p q⟩

def Stages (F : Family d) (s : ℕ) (K : ℝ) : Prop :=
  ∀ n : ℕ, Stage F (zoom d^n*s) (rate K n) (rate K (n+1))

theorem stages (d R : ℕ) (p : 0 ≤ J) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ K ≤ 1 ∧ 0 < N ∧ R ≤ N ∧
      ∀ s ≥ N, ∀ F : Family d, Bounds F R J →
        BoundaryAt F (input d) s (rate K 0) → Stages F s K := by
  obtain ⟨C,c,h,q,t⟩ := uniform d R p
  obtain ⟨K,N,u,v,l,g⟩ := scalar_capped h q (zoom_two d) (room_pos d)
  refine ⟨K,N+R+1,u,v,by omega,by omega,?_⟩
  intro s j F b a n
  have step (m : ℕ) (x : BoundaryAt F (input d) (zoom d^m*s) (rate K m)) :
      Stage F (zoom d^m*s) (rate K m) (rate K (m+1)) := by
    have y := lower d m s
    exact (t F b _ (by omega) (by omega) _ (rate_pos u m).le (rate_le u v m)
      ((rate_cap u m).trans l) x).relax (by positivity) (g s (by omega) m)
  induction n with
  | zero => exact step 0 (by simpa using a)
  | succ n ih =>
    apply step
    rw [pow_succ',mul_assoc]
    exact ih.spatial

end Refinement
end Gibbs
