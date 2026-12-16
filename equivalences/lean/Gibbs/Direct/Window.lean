import Gibbs.Direct.Exterior

/-! # Local equilibrium and boundary insensitivity give a doubled local comparison -/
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

lemma central_on {K : Energy (Bits Λ)}
    (i : I ⊆ Λ) (h : I ⊆ S) (l : S ⊆ Λ)
    (p : trace ((K.gibbs.eval sqrt)ᴴ*K.gibbs.eval sqrt) = 1) :
    Within (doubled K.gibbs (localOp i))
      ((Copy.part (K.gibbs.eval sqrt) p (localOp l)).onAlgebra
        (tensorOp (localOp i) (localOp h))) 0 := by
  have f : (localOp l).comp (localOp h) = localOp i := by
    ext A : 1
    rw [StarAlgHom.comp_apply,localOp_trans]
  have v := local_vector (RealForm.localOp h) (RealForm.localOp i)
    (vector_doubled K.gibbs (Parent.idOp _)) p f
  have w : Within (doubled K.gibbs (localOp i))
      ((purification K.gibbs).onAlgebra (both (localOp i))) 0 :=
    within_of fun A => by rw [State.onAlgebra_mean];exact ((RealForm.localOp i).both_mean K.gibbs A).symm
  exact (w.trans v).relax (by simp)

lemma compare_inner (i : I ⊆ H.sites) (p : trace (Zᴴ*Z) = 1)
    (z : VectorState (Parent.idOp _) (Parent.idOp _) Z ω)
    (u : Copy.Comparison H.energy Z p (hood_sub : hood H.sites I r ⊆ H.sites) ε)
    (g : insensitive H i r δ) :
    Within (ω.onAlgebra (sites i)) ((reference H).onAlgebra (sites i)) (ε+δ) := by
  obtain ⟨K,h,k⟩ := u
  have w : trace ((K.gibbs.eval sqrt)ᴴ*K.gibbs.eval sqrt) = 1 := by
    rw [K.gibbs.sqrt_hermitian.eq,K.gibbs.sqrt_square,K.gibbs.trace_mat]
  have v : I ⊆ hood H.sites I r := sub_hood i
  have f : (localOp (hood_sub : hood H.sites I r ⊆ H.sites)).comp (localOp v) =
      localOp i := by
    ext A : 1
    rw [StarAlgHom.comp_apply,localOp_trans]
  have m := local_vector (RealForm.localOp v) (RealForm.localOp i) z p f
  have t := central_on (K := K) i v hood_sub w
  rw [Copy.part_canonical] at t
  have a := m.trans (k.restrict (tensorOp (localOp i) (localOp v)))
  have b := t.symm.trans (insensitive_change g h)
  have e : Within (doubled H.target (localOp i))
      ((reference H).onAlgebra (sites i)) 0 :=
    within_of fun A => by rw [State.onAlgebra_mean];exact ((RealForm.localOp i).both_mean H.target A).symm
  exact ((a.trans b).trans e).relax (by simp)

end Direct
end Gibbs
