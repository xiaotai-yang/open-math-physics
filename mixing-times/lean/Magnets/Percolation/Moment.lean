import Magnets.Percolation.Removal
import Magnets.Width.Sparse

/-!
# Uniform exponential moment for the population reached by many seeds

The induction is over remaining sites. At every step one seed is deleted,
the interior of its stopped cluster is charged to a fixed budget and
every exit generates at most one additional seed.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

lemma vacant (Λ : Region d) (p a b : ℝ) (K : Finset (Edge d)) :
    expect p K (population a Λ ∅) ≤ exp (b*(∅ : Region d).card) := by
  have t (F : Finset (Edge d)) : reach Λ F ∅ = ∅ := by ext; simp [mem_reach]
  unfold population
  simp [t,expect_const]

theorem Trial.reached (g : Trial d p a b) (h : p ∈ Set.Icc (0:ℝ) 1)
    (u : 0 ≤ a) (v : 0 ≤ b) (k : K ⊆ axial Λ) (w : W ⊆ Λ) :
    expect p K (population a Λ W) ≤ exp (b*W.card) := by
  induction Λ using Finset.strongInductionOn generalizing K W with
  | _ Λ ih =>
    rcases W.eq_empty_or_nonempty with rfl|⟨x,i⟩
    · exact vacant Λ p a b K
    obtain ⟨Q,m,q⟩ := g k x
    have l : Internal Λ K := fun e j => axial_internal Λ e (k j)
    apply le_trans _ (paid_seed p a b q i)
    apply (cluster_fresh m K Λ).bound h
    intro F f
    have r := remaining_strict (fun e j => l e (f j)) m (w i)
    have y : pending Λ W Q x F ⊆ Λ \ cluster Q F x := inter_subset_right
    have j := ih _ r (within_axial k _) y
    refine le_trans (expect_le h (fun G z => after_resample l m w f z u)) ?_
    rw [expect_scale]
    exact mul_le_mul_of_nonneg_left (j.trans (pay_children v Λ W Q x F)) (exp_nonneg _)

theorem Trial.seed (g : Trial d p a b) (h : p ∈ Set.Icc (0:ℝ) 1)
    (u : 0 ≤ a) (v : 0 ≤ b) (k : K ⊆ axial Λ) (i : x ∈ Λ) :
    expect p K (population a Λ {x}) ≤ exp b := by
  simpa using g.reached h u v k (singleton_subset_iff.mpr i)

end Percolation
end Magnets
