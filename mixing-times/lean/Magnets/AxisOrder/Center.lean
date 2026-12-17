import Magnets.AxisOrder.Invert

/-! # The majority observable has zero Gibbs mean -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open scoped ComplexOrder
namespace AxisOrder
variable {E' I L : Finset (Edge d)} {K g h u₀ q : ℝ}
  {i j : Λ} {A B U V : Op (Bits Λ)}

variable [Nonempty Λ]

variable {D : Energy (Bits Λ)} {r : Anisotropy} {a : Site d} {n : ℕ} {Q : Region d}

variable {s s' : Bits Λ} {W : Region d} {ε : ℝ}
open Contour

lemma vote_invert (Q : Region d) (s : Bits Λ) : vote Q (invert Λ s) = -vote Q s := by
  have k (z : Bool) : side Q (spin (invert Λ s)) z = side Q (spin s) (!z) := by
    refine filter_congr fun x _ => ?_
    change ((!spin s x) ≠ z) ↔ _
    cases spin s x <;> cases z <;> decide
  have j := total_sides Q (spin s) false
  rw [Bool.not_false] at j
  simp only [vote,k,Bool.not_false,Bool.not_true]
  split_ifs <;> first | rfl | omega | simp

lemma majority_invert (Λ : Region d) [Nonempty Λ] (Q : Region d) :
    (majority Λ Q).submatrix (invert Λ) (invert Λ) = -majority Λ Q := by
  ext s t : 1
  simp only [majority,submatrix_apply,diagonal_apply,(invert Λ).injective.eq_iff,
    neg_apply,vote_invert]
  split <;> simp

lemma majority_center (p : E ⊆ axial Λ) (m : D.mat = total Λ (interaction Λ E r K g))
    (Q : Region d) : D.gibbs.mean (majority Λ Q) = 0 := by
  have h : (D.relabel (invert Λ)).mat = D.mat := by
    rw [Energy.relabel_mat,m]
    exact invert_ham p _ _ _
  have v := D.gibbs.relabel_mean (invert Λ) (majority Λ Q)
  rw [←Energy.relabel_gibbs,D.mean_eq_of_mat_eq h,majority_invert,←State.meanMap_apply,
    map_neg,State.meanMap_apply] at v
  exact neg_eq_self.mp v

end AxisOrder
end Magnets
