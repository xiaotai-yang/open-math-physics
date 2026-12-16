import Gibbs.Replica.Theorem
import Gibbs.Patch.Permutation

/-! # Conjugating the Hamiltonian and the test by the same unitary -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {U X Y : Op μ}

def act (u : U ∈ unitary (Op μ)) : Op μ →⋆ₐ[ℂ] Op μ :=
  { AlgHom.mk'
      { toFun := fun A => U*A*Uᴴ
        map_zero' := by rw [Matrix.mul_zero,Matrix.zero_mul]
        map_one' := by rw [mul_one]; exact u.2
        map_add' := fun _ _ => by rw [Matrix.mul_add,Matrix.add_mul]
        map_mul' := fun A B => by
          rw [Matrix.mul_assoc (U*A) Uᴴ,←Matrix.mul_assoc Uᴴ,←Matrix.mul_assoc Uᴴ,
            show Uᴴ*U=1 from u.1,one_mul]
          simp only [Matrix.mul_assoc] }
      (fun c A => by
        change U*(c • A)*Uᴴ = c • (U*A*Uᴴ)
        rw [Matrix.mul_smul,Matrix.smul_mul]) with
    map_star' := fun A => by
      change U*Aᴴ*Uᴴ = (U*A*Uᴴ)ᴴ
      rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] }

lemma fixed (u : U ∈ unitary (Op μ)) (e : Commute X U) : act u X = X :=
  Recovery.turn_trivial u e.symm

lemma preserves [Nonempty μ] (u : U ∈ unitary (Op μ)) {D E : Energy μ}
    (a : E.mat = act u D.mat) (X : Op μ) : E.gibbs.mean (act u X) = D.gibbs.mean X := by
  let F : Energy μ := ⟨U*D.U,(unitary _).mul_mem u D.unit,D.E⟩
  have t : E.mat = F.mat := by
    rw [a]
    change U * D.mat * Uᴴ = (U*D.U)*diagonal (fun i => (D.E i:ℂ))*(U*D.U)ᴴ
    simp only [Energy.mat,conjTranspose_mul,Matrix.mul_assoc]
  rw [F.mean_eq_of_mat_eq t]
  change (D.gibbs.conjBy u).mean (U*X*Uᴴ) = _
  rw [Patch.state_mean,← Matrix.mul_assoc,← Matrix.mul_assoc,show Uᴴ*U=1 from u.1,
    one_mul,Matrix.mul_assoc,show Uᴴ*U=1 from u.1,mul_one]

end Gibbs.Exchange
