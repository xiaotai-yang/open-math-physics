import Gibbs.Vacuum.Null
import Gibbs.Vacuum.Pull
import Gibbs.Register.Mount

/-! # Extend an observable by the whole idle register -/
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
namespace Register
namespace Vacuum
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}
variable {D : Layout d} {v : Vacuum D} {i : I ⊆ Λ} {t : T ⊆ Λ} {ω : State (D.V Λ)} {δ ε : ℝ}

variable {G : Layout d}

lemma local_levels {A : Op (D.V Λ × G.V Λ)}
    (h : Local (D.pair G) i A) : ∃ X, levels (G.V Λ) (D.incl i) X = A := by
  obtain ⟨X,rfl⟩ := h
  change Op (D.V I × G.V I) at X
  refine ⟨mount (D.V I) (G.incl i) X,?_⟩
  change levels (G.V Λ) (D.incl i) (mount (D.V I) (G.incl i) X) =
    tensorOp (D.incl i) (G.incl i) X
  induction X using tensor_induction with
  | zero => simp
  | add A B p q => rw [map_add,map_add,map_add,p,q]
  | tensor Y Z => rw [mount_test,levels_tensor,tensor_test]

lemma observe_left (i : I ⊆ Λ) (ρ σ : State (D.V Λ × G.V Λ))
    (b : Within (ρ.onAlgebra ((D.pair G).incl i)) (σ.onAlgebra ((D.pair G).incl i)) δ) :
    Within ((ρ.onAlgebra (leftOp _ _)).onAlgebra (D.incl i))
      ((σ.onAlgebra (leftOp _ _)).onAlgebra (D.incl i)) δ := by
  rw [Within,← State.tests_iff]
  intro X
  change Within (ρ.onAlgebra (tensorOp (D.incl i) (G.incl i)))
    (σ.onAlgebra (tensorOp (D.incl i) (G.incl i))) δ at b
  have h := (b.tests (leftOp (D.V I) (G.V I) X)).trans
    (mul_le_mul_of_nonneg_left (embed_norm (leftOp (D.V I) (G.V I)) X) b.nonneg)
  rw [State.onAlgebra_mean,State.onAlgebra_mean,left_test,tensor_test,map_one] at h
  rw [State.onAlgebra_mean,State.onAlgebra_mean,State.onAlgebra_mean,State.onAlgebra_mean]
  exact h

lemma forget_right (i : I ⊆ Λ) (ρ : State (D.V Λ)) (η : State (G.V Λ))
    (ξ : State (D.V Λ × G.V Λ))
    (b : Within ((ρ.prod η).onAlgebra ((D.pair G).incl i))
      (ξ.onAlgebra ((D.pair G).incl i)) δ) :
    Within (ρ.onAlgebra (D.incl i))
      ((ξ.onAlgebra (leftOp _ _)).onAlgebra (D.incl i)) δ := by
  apply Within.relax (Within.trans ?_ (observe_left (D := D) (G := G) i _ _ b)) (by exact le_of_eq (zero_add _))
  apply within_of
  intro X
  rw [State.onAlgebra_mean,State.onAlgebra_mean,State.onAlgebra_mean,left_test,
    State.prod_mean,State.mean_one,mul_one]

end Vacuum
end Register
end Gibbs
