import Gibbs.Direct.Vector

/-! # A Hamiltonian commuting with the patch is an allowed exterior change -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
open Recovery Remote
variable {d r s m n R : ℕ} {J : ℝ} {Λ I S T : Region d} {H : Sample d}
  {F : Family d} {K : Energy H.Space} {Z : Op H.Space}
  {ω : State (Block H)} {i : I ⊆ H.sites} {l : S ⊆ H.sites}

def change (h : Central S (K.mat-H.energy.mat)) : Exterior H.sites S where
  m := 0
  V := leftOp H.Space (Bath 0) (K.mat-H.energy.mat)
  herm := embed_hermitian _ (K.hermitian.sub H.energy.hermitian)
  off j A := (h.commutes j A).map (leftOp H.Space (Bath 0))

lemma change_density (h : Central S (K.mat-H.energy.mat)) (i : I ⊆ H.sites) :
    Within (doubled ((change h).energy H.energy).gibbs (Contraction.view (change h).m i))
      (doubled K.gibbs (localOp i)) 0 := by
  let B := Energy.ofHermitian (0 : Op (Bath (change h).m)) isHermitian_zero
  have e : ((change h).energy H.energy).mat = (K.pair B).mat := by
    rw [Exterior.energy_mat,Energy.pair_mat,
      show B.mat = 0 from Energy.ofHermitian_mat _ _,kronecker_zero,add_zero]
    change leftOp H.Space (Bath 0) H.energy.mat +
      leftOp H.Space (Bath 0) (K.mat-H.energy.mat) = leftOp H.Space (Bath 0) K.mat
    rw [←map_add,add_sub_cancel]
  have k := Energy.gibbs_congr e
  rw [Energy.pair_gibbs] at k
  apply tensor_states
  intro A C
  rw [doubled_test,doubled_test,State.eval_congr _ _ k,prod_sqrt,Contraction.view,
    StarAlgHom.comp_apply,StarAlgHom.comp_apply,left_test,left_test,
    ←mul_kronecker_mul,←mul_kronecker_mul,←mul_kronecker_mul,one_mul,mul_one,
    B.gibbs.sqrt_square,trace_kronecker,B.gibbs.trace_mat,mul_one]

lemma insensitive_change (g : insensitive H i r δ)
    (h : Central (hood H.sites I r) (K.mat-H.energy.mat)) :
    Within (doubled K.gibbs (localOp i)) (doubled H.target (localOp i)) δ :=
  ((change_density h i).symm.trans (g (change h))).relax (by rw [zero_add])

end Direct
end Gibbs
