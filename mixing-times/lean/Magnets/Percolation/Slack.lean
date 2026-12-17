import Magnets.Percolation.Translate
import Magnets.Coins.Moment

/-! # Uniform cost of exploring one additional seed -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

def Trial (d : ℕ) (p a b : ℝ) : Prop :=
  ∀ {Λ : Region d} {K : Finset (Edge d)}, K ⊆ axial Λ → ∀ x : Site d,
    ∃ Q : Region d, x ∈ Q ∧
      exp (a * Q.card) * expect p K (fun F => exp (b*children Q x F)) ≤ exp b

theorem Witness.trial (g : Witness d p) (l : p ∈ Set.Icc (0:ℝ) 1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Trial d p a b := by
  obtain ⟨r,Q,t,i,h⟩ := g
  obtain ⟨a,b,u,v,e⟩ := moment_choice h Q.card
  refine ⟨a,b,u,v,?_⟩
  intro Λ K k x
  refine ⟨shift Q x,mem_shift.mpr (by rw [sub_self]; exact i),?_⟩
  rw [shift_card]
  refine le_trans ?_ e
  apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
  exact compare_image l (back_inj x).injOn fun _ m _ _ h =>
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (shift_exits t (m.trans k) h) v.le)

lemma cluster_hide (m : x ∈ Q) (k : G ⊆ rest K Λ (cluster Q F x)) :
    cluster Q (replacePart (rest K Λ (cluster Q F x)) F G) x = cluster Q F x := by
  apply same_reach inside_ok (singleton_subset_iff.mpr m)
  intro e u
  simp only [inside,mem_filter]
  exact and_congr_left' (refresh_same k F e u)

lemma cluster_fresh (m : x ∈ Q) (K : Finset (Edge d)) (Λ : Region d) :
    Fresh K (fun F => rest K Λ (cluster Q F x)) :=
  ⟨fun _ _ => inside_sub,fun _ _ _ h => congrArg (rest K Λ) (cluster_hide m h)⟩

lemma exits_hide (m : x ∈ Q) (k : G ⊆ rest K Λ (cluster Q F x)) :
    exits Q x (replacePart (rest K Λ (cluster Q F x)) F G) = exits Q x F := by
  ext e
  rw [exits,exits,mem_doors,mem_doors,cluster_hide m k]
  exact and_congr_left fun p => (refresh_same k F e p.2).symm

end Percolation
end Magnets
