import Magnets.AxisOrder.Window

/-! # No ambient volume enters the Hamiltonian commutator bound -/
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

variable {H : Interaction d}

omit [Nonempty Λ] in
lemma brack_bound (h : Incident Λ H J) (l : Q ⊆ Λ) (b : Supported Q B)
    (y : ‖B‖ ≤ 1) : ‖brack (total Λ H) B‖ ≤ 2 * (J * Q.card) := by
  let T := (supports Λ).filter (fun X => ¬Disjoint X Q)
  have p : T ⊆ supports Λ := filter_subset _ _
  have f : brack (total Λ H) B = ∑ X ∈ T, brack (term Λ H X) B := by
    simp only [total,brack_apply,Finset.sum_mul,Finset.mul_sum,←sum_sub_distrib]
    symm
    apply sum_subset p
    intro X x v
    have k := (mem_supports.mp x).2
    have c : Disjoint X Q := by_contra fun g => v (mem_filter.mpr ⟨x,g⟩)
    rw [term_eq k]
    exact sub_eq_zero.mpr (SpatialGradient.commute k l (Supported.of_local k _) b c).eq
  rw [f]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.budget l T p fun _ m => (mem_filter.mp m).2)
    zero_le_two)
  rw [Finset.mul_sum]
  exact sum_le_sum fun X _ => (commutator_cost _ _).trans
    ((mul_le_of_le_one_right (by positivity) y).trans
      (mul_le_mul_of_nonneg_left (term_bound _ _ _) zero_le_two))

lemma ham_size (m : D.mat = total Λ H) (f : RangeOn Λ H R) (b : Incident Λ H J)
    (l : Q ⊆ Λ) (u : 4*(2*R+1)^d ≤ Q.card) :
    Barrier.size D (brack D.mat (majority Λ Q)) ≤
      2 * (J * Q.card) * Barrier.size D (window Λ Q) := by
  have k : brack (majority Λ Q) D.mat * window Λ Q = brack (majority Λ Q) D.mat := by
    rw [m,total,map_sum,Finset.sum_mul]
    refine sum_congr rfl fun X r => ?_
    have a := mem_supports.mp r
    rw [term_eq a.2]
    by_cases v : H X = 0
    · rw [v,map_zero,map_zero,Matrix.zero_mul]
    exact localized l (Supported.of_local a.2 _) ((Nat.mul_le_mul_left 4
      (small_card (f X r v) a.1)).trans u)
  have e : brack D.mat (majority Λ Q) * window Λ Q = brack D.mat (majority Λ Q) := by
    rw [show brack D.mat (majority Λ Q) = -brack (majority Λ Q) D.mat by
      rw [brack_apply,brack_apply,neg_sub],Matrix.neg_mul,k]
  rw [←e]
  apply (Barrier.size_left _ _ _).trans
  refine mul_le_mul_of_nonneg_right ?_ (Barrier.size_nn _ _)
  rw [m]
  exact brack_bound b l (majority_supported l) (majority_norm _ _)

end AxisOrder
end Magnets
