import Magnets.Percolation.Pivotal

/-! # The derivative is large unless a finite set has fewer than one expected exit -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

lemma doors_mean (m : p ∈ Set.Icc (0:ℝ) 1) (K : Finset (Edge d)) (Q : Region d)
    (x : Site d) :
    expect p K (children Q x) ≤
      expect p (inside K Q) (fun F => ((doors Q x K F).card:ℝ)) := by
  rw [← expect_restrict p (inside_sub : inside K Q ⊆ K)]
  refine expect_le m fun F u => ?_
  rw [doors_inside u]
  exact Nat.cast_le.mpr (card_le_card (exits_le u _ _))

lemma local_score (h : Internal Λ K) (r : W ⊆ Λ) (i : x ∈ Λ) (m : p ∈ Set.Icc (0:ℝ) 1)
    (e : ∀ Q ⊆ Λ \ W, x ∈ Q → 1 ≤ expect p K (children Q x)) (l : F ⊆ K) :
    1 - flag (connects W x F) ≤ expect p (rest K Λ (reach Λ F W)) (fun G =>
      score K (connects W x) (replacePart (rest K Λ (reach Λ F W)) F G)) := by
  by_cases c : connects W x F
  · rw [flag_yes c,sub_self]
    exact (expect_const p _ 0).symm.trans_le
      (expect_le m fun _ _ => score_nonneg (connects_mono _ _) _ _)
  rw [flag_no c,sub_zero]
  apply (e _ (quiet_sub r F) ((safe_iff i).mpr c)).trans
  apply (doors_mean m K _ _).trans
  refine expect_le m fun G u => ?_
  have d : quiet Λ W (replacePart (rest K Λ (reach Λ F W)) F G) = quiet Λ W F := by
    rw [quiet,hide h r l u];rfl
  have b := pivotal_count h ((safe_iff i).mp (d.symm ▸ (safe_iff i).mpr c :
    x ∈ quiet Λ W (replacePart (rest K Λ (reach Λ F W)) F G)))
  rw [d] at b
  change ((doors _ _ _ _).card:ℝ) ≤ _
  rw [←doors_refresh l u]
  exact b

theorem score_estimate (h : Internal Λ K) (r : W ⊆ Λ) (i : x ∈ Λ)
    (m : p ∈ Set.Icc (0:ℝ) 1)
    (e : ∀ Q ⊆ Λ \ W, x ∈ Q → 1 ≤ expect p K (children Q x)) :
    1 - chance p K (connects W x) ≤ expect p K (score K (connects W x)) := by
  rw [(reach_fresh h r).resample p (score K (connects W x))]
  change 1 - expect p K (fun F => flag (connects W x F)) ≤ _
  rw [← expect_const p K 1,← expect_sub]
  exact expect_le m fun _ l => local_score h r i m e l

end Percolation
end Magnets
