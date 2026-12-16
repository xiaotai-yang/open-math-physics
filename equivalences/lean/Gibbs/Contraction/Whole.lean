import Gibbs.Contraction.Outside

/-! # If the buffer fills the sample, only the bath can change -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}

lemma whole_bath (E : Exterior Λ Λ) :
    ∃ M : Op (Bath E.m), M.IsHermitian ∧ E.V = (1 : Op (Bits Λ)) ⊗ₖ M := by
  have p (a b : Bath E.m) : ∃ z : ℂ, blockMap a b E.V = z • (1 : Op (Bits Λ)) := by
    apply Supported.scalar
    intro x _
    exact comm_central (Subset.refl Λ) (fun A =>
      through_block (E.off (Subset.refl Λ) A) a b) x x.property
  choose z q using p
  let M := Matrix.of z
  have t : E.V = (1 : Op (Bits Λ)) ⊗ₖ M := by
    apply block_ext
    intro a b
    rw [q,blockMap_tensor]
    rfl
  refine ⟨M,?_,t⟩
  have r := E.herm.eq
  rw [t,conjTranspose_kronecker,conjTranspose_one] at r
  let x : Bits Λ := fun _ => false
  ext a b : 1
  have u := congrArg (fun W : Op (Bits Λ × Bath E.m) => W (x,a) (x,b)) r
  simpa only [kronecker_apply,one_apply_eq,one_mul] using u

lemma whole_value (E : Exterior Λ Λ) (D : Energy (Bits Λ)) (X : Op (Bits Λ)) :
    E.value D X = D.gibbs.mean X := by
  obtain ⟨M,h,r⟩ := whole_bath E
  let K := Energy.ofHermitian M h
  have k : (E.energy D).mat = (D.mat ⊗ₖ (1 : Op (Bath E.m))) +
      ((1 : Op (Bits Λ)) ⊗ₖ K.mat) := by rw [Exterior.energy_mat,r,Energy.ofHermitian_mat]
  rw [Exterior.value,Energy.product_test D K k,State.mean_one,mul_one]

end Contraction
end Gibbs
