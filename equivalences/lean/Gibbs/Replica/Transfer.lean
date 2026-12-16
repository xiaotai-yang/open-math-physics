import Gibbs.Replica.Decay
import Gibbs.Replica.Compare
import Gibbs.Replica.Common

/-! # Transfer of the two-replica layer test to the entire opposite side -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Expansion
variable {d R r : ℕ} {Λ I Q : Region d} {H : Interaction d}
  {u : I ⊆ Λ} {z : Q ⊆ Λ} {S : Finset (Region d)} {J C : ℝ}
  {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {g₁ g₂ : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}
  {a₁ : Frame u g₁ (f.comp j)} {a₂ : Frame u g₂ (f.comp j)}
  {b₁ : Frame z g₁ f} {b₂ : Frame z g₂ f}
  [Nonempty ι] [Nonempty κ] [Nonempty μ] {D : Energy μ}

open Double
variable {α : Type*} [Fintype α] [DecidableEq α] {e : Op α →⋆ₐ[ℂ] Op μ}
  {E : Energy μ} {X : Op μ} {δ : ℝ}

def penalty (d R : ℕ) (J : ℝ) (N r : ℕ) :=
  2 * (2*sqrt (tollBound d R J * (1+(N:ℝ)) * exp (-rate d R J*r)))

theorem transfer (a₁ : Frame u g₁ (f.comp j)) (a₂ : Frame u g₂ (f.comp j))
    (b₁ : Frame z g₁ f) (b₂ : Frame z g₂ f) (g : ∀ X Y, Commute (g₁ X) (g₂ Y))
    (h : I.Nonempty) (k : hood Λ I (R+r+R) ⊆ Q)
    (a : HermitianOn Λ H) (m : RangeOn Λ H R) (y : 0 ≤ J) (t : Incident Λ H J)
    (w : Common j f (g₁ (total Λ H) + g₂ (total Λ H)) D E)
    (l : Contraction.Layer j f e) (c : Within (D.gibbs.onAlgebra e) (E.gibbs.onAlgebra e) δ)
    (b : Contraction.Remote j f X) (x : X.IsHermitian) (n : ‖X‖ ≤ 1) :
    ‖D.gibbs.mean X - E.gibbs.mean X‖ ≤ δ + penalty d R J I.card r := by
  obtain ⟨W,U,dw,du,o,v⟩ := common_flag w
  rw [map_add] at v
  obtain ⟨P,u⟩ := recovery (D:=joint D E) (flagged_kept a₁) (flagged_kept a₂)
    (flagged_frame b₁) (flagged_frame b₂) (fun X Y => (g X Y).map (leftOp μ Bool))
    h k a m y t dw du o v
  exact compare P l u c b x n

lemma penalty_decay (d R : ℕ) (p : 0 ≤ J) (a : ℕ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ s n : ℕ, n ≤ (2*(a*s)+1)^d →
      penalty d R J n s ≤ K * exp (-c*s) := by
  obtain ⟨K,k,t⟩ := bound_from_card (d:=d) (toll_pos d R p) (rate_pos d R p) a
  refine ⟨2*(2*sqrt K),rate d R J/2/2,by positivity,half_pos (half_pos (rate_pos _ _ p)),?_⟩
  intro s n h
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (t s n h)) zero_le_two) zero_le_two)
  rw [Real.sqrt_mul k.le,Gibbs.Remote.root_exp,mul_assoc,mul_assoc]

end Gibbs.Replica
