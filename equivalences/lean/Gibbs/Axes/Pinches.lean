import Gibbs.Recovery.Expansion
import Gibbs.LogBound.Both
import Gibbs.Smear.Uniform

/-! # Approximating the commutant of any finite Pauli list -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Axes
open Recovery Double Remote Register
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B H P Q U V : Op μ} {a b c δ ε K : ℝ}
  {d p q m n r s : ℕ} {Λ I J : Region d} {x y : Site d}
  {f g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}


def size (H A : Op μ) : ℝ := ‖H*A-A*H‖

lemma movement (k : U*U=1) (u : ‖U‖ = 1) (H : Op μ) :
    ‖H - pinch U H‖ ≤ size H U := by
  have e : H-pinch U H = (2:ℂ)⁻¹ • ((H*U-U*H)*U) := by
    rw [pinch_apply,Matrix.sub_mul,Matrix.mul_assoc H,k,mul_one]
    module
  rw [e,norm_smul,norm_inv,Complex.norm_ofNat]
  have l := norm_mul_le (H*U-U*H) U
  rw [u,mul_one] at l
  unfold size
  linarith only [l,norm_nonneg (H*U-U*H)]

theorem reflect (V : ι → Op μ) (u : ∀ i, ‖V i‖ = 1)
    (k : ∀ i, V i * V i = 1)
    (s : ∀ i j, Commute (V i) (V j) ∨ V i * V j = -(V j * V i))
    (H : Op μ) (S : Finset ι) :
    ∃ B : Op μ, (∀ i ∈ S, Commute B (V i)) ∧ ‖H-B‖ ≤ ∑ i ∈ S, size H (V i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨H,by simp,by simp⟩
  | @insert i S j ih =>
    obtain ⟨B,z,l⟩ := ih
    refine ⟨pinch (V i) B,?_,?_⟩
    · intro x h
      rcases mem_insert.mp h with e|e
      · subst x;exact commute_pinched (k i) B
      exact (s i x).elim (commute_pinch (z x e)) (commute_pinch_anti (z x e))
    rw [sum_insert j]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (pinch (V i) H) _).trans
    rw [←map_sub]
    exact add_le_add (movement (k i) (u i) H) ((pinch_norm (u i) _).trans l)

end Gibbs.Axes
