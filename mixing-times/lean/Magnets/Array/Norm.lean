import Magnets.Array.Pulse

/-! # A common estimate for every local dressing problem -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity
namespace ArrayModel
variable {e₁ e₂ e₃ : Edge d} {P D₁ : Site d → Op (Bits Λ)}
  {V₁ V₂ C₀ S₁ L₁ : Edge d → Op (Bits Λ)} {δ m : ℝ}

open Dress
variable {u₀ : Edge d → Gate (Bits Λ)}

namespace System
variable (sys : System c X D₁ P V₁ V₂ C₀ m)


def common (d : ℕ) (m : ℝ) :=
  max (max 1 m) (max (AxisOrder.degreeBound d * max 2 m)
    (max (localEdges d * m) (envelope (exp m) (localEdges d))))

lemma first_bound (d : ℕ) (m : ℝ) : 1 ≤ common d m :=
  le_max_of_le_left (le_max_left _ _)

lemma bound_share (q : ∀ e ∈ axial Q, ‖V₁ e‖ ≤ max 2 m) :
    ‖share Q V₁ x‖ ≤ common d m :=
  (share_bound (le_max_of_le_left zero_le_two) q).trans
    (le_max_of_le_right (le_max_left _ _))

include sys

lemma sizes (q : Window Q x E (patch Q (rangeCap d) x) P A)
    (g : Projection A) (o : 0 ≤ δ) (l : δ ≤ 1)
    (y : Tangent v (∑ e ∈ E, derivative P V₁ e) δ (envelope (exp m) E.card)) :
    Size v (D₁ x) (share Q V₁ x) (share Q V₂ x) A (halfSum E V₁)
      (share Q price x) (share Q C₀ x) δ (common d m) := by
  have k := edge_count q.span
  have t : envelope (exp m) E.card ≤ common d m :=
    (envelope_mono (exp_pos _).le k).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have u := y.up o t
  refine ⟨first_bound _ _,o,l,(sys.cost _ q.here).trans
    (le_max_of_le_left (le_max_right _ _)),
    bound_share (fun _ h => le_max_of_le_right (sys.first.bound _ h)),
    bound_share (fun _ h => le_max_of_le_right (sys.second.bound _ h)),
    (half_bound (fun _ h => sys.first.bound _ (q.valid h))).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) sys.nn).trans
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))),
    bound_share ?_,bound_share (fun _ h => le_max_of_le_right (sys.cap _ h)),
    u.near,sys.approximate q g u⟩
  intro e _
  apply le_max_of_le_left
  rw [price,norm_smul,norm_one];norm_num

end System
end ArrayModel
end Chiral
end Magnets
