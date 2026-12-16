import Gibbs.Transport.Criterion
import Gibbs.Remote.Theorem
import Gibbs.Interior.Vacuum
import Gibbs.Crossing.Sparse

/-! # Ordinary covariance estimates for operators supported on a joint region -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
def Decays (H : Sample d) (C c : ℝ) :=
  ∀ (I T : Region d) (i : I ⊆ H.sites) (t : T ⊆ H.sites),
    I.Nonempty → T.Nonempty → ∀ r : ℕ, Apart r I T →
    ∀ (A : Op (Bits I)) (B : Op (Bits T)),
      ‖covariance H.target (localOp i A) (localOp t B)‖ ≤
        C * I.card * T.card * exp (-c*r) * ‖A‖ * ‖B‖

def bound (I T : Region d) (r : ℕ) (C c : ℝ) :=
  C * I.card * T.card * exp (-c*r)

lemma Decays.estimate (k : Decays H C c) (p : 0 < C) (w : Λ ⊆ H.sites)
    (i : I ⊆ Λ) (t : T ⊆ Λ) (n : I.Nonempty) (v : Apart r I T)
    {A B : Op (Bits Λ)} (a : Letter I A) (g : Supported T B) :
    ‖covariance (reduce w H.target) A B‖ ≤ bound I T r C c * ‖B‖ := by
  by_cases e : T.Nonempty
  · obtain ⟨X,rfl⟩ := Central.support a.supp i
    obtain ⟨Y,rfl⟩ := Central.support g t
    have x := (norm_of _ a.herm).trans (CStarRing.norm_of_mem_unitary a.word.unitary).le
    have y := Interior.isometry (localOp t) Y
    rw [covariance,reduce_mean,reduce_mean,reduce_mean,map_mul,localOp_trans,localOp_trans]
    apply (k _ _ (i.trans w) (t.trans w) n e r v X Y).trans
    rw [bound]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) x) y (norm_nonneg _) (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp e] at g
    obtain ⟨z,rfl⟩ := g.scalar
    rw [covariance,Matrix.mul_smul,mul_one,State.mean_smul,State.mean_smul,
      State.mean_one,mul_one,mul_comm z,sub_self,norm_zero,bound]
    positivity

end Gibbs.Screen
