import Gibbs.Rotation.Sum

/-! # A corrected state with quadratically smaller off-diagonal entries -/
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
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

variable {past : Site d → Region d}

def adjusted (u : U ∈ unitary _) (ρ : State (D.V Λ)) :=
  ρ.conjBy (show Uᴴ ∈ unitary _ from Unitary.star_mem u)

lemma after (u : U ∈ unitary _) (ρ : State (D.V Λ)) (A : Op (D.V Λ)) :
    (adjusted u ρ).mean A = ρ.mean (act U A) := by
  rw [adjusted,state_mean,conjTranspose_conjTranspose,act]

def colCost (d M : ℕ) : ℝ :=
  (count d M:ℝ) * (4 * cost d M + 19)

lemma col_pos (d M : ℕ) : 0 < colCost d M := by unfold colCost cost count; positivity

theorem cancelled (t : Assigned v Λ z past)
    (a : Run D Λ z (field v ρ z past) (2*δ) (Λ.image (index z)) U)
    (x : 0 < z) (s : 0 ≤ δ) (j : Off v Λ I A) (k : Small I (M*z))
    (l : v.loss ρ (hood_sub : hood Λ I (6*z) ⊆ Λ) ≤ δ^2)
    (e : pairError v ρ z I (η^2)) (r : 0 ≤ η) :
    ‖(adjusted a.unit ρ).mean A‖ ≤ colCost d M * (δ^2+η) * ‖A‖ := by
  have p := a.linear j.loc x k (by positivity) l
  have q := cancel_sum j t l e x k
  rw [after]
  rw [sub_sub] at p
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add p q).trans ?_)
  rw [price,sqrt_sq s,sqrt_sq r,colCost]
  have w := mul_nonneg (Nat.cast_nonneg (α := ℝ) (count d M)) (sq_nonneg δ)
  have u := mul_nonneg (Nat.cast_nonneg (α := ℝ) (count d M)) r
  have b : 0 ≤ cost d M := by unfold cost; positivity
  nlinarith only [mul_nonneg w (norm_nonneg A),mul_nonneg u (norm_nonneg A),
    mul_nonneg (mul_nonneg u b) (norm_nonneg A)]

end Rotation
end Gibbs
