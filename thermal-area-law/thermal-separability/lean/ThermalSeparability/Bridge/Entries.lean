import ThermalSeparability.Signals.Both

/-! Matrix elements of the pure state across a cut. Both orientations
use the same calculation, once for each of the two physical ends. -/
noncomputable section
namespace ThermalSeparability.Bridge
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Signals
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {Z Y X C F : Type} [Fintype Z] [Fintype Y] [Fintype X] [Fintype C] [Fintype F]
  [DecidableEq Z] [DecidableEq Y] [DecidableEq X] [DecidableEq C] [DecidableEq F]

omit [Fintype X] [DecidableEq X] in
theorem open_index (M : Matrix X (Z × Y) ℂ) (a b : X) (i j : Z) :
    (M * (Matrix.single i j (1:ℂ) ⊗ₖ (1:Op Y)) * Mᴴ) a b =
      ∑ k, M a (i,k)*star (M b (j,k)) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,kroneckerMap_apply,
    single_apply,one_apply,ite_and,mul_ite,ite_mul]

theorem close_index (M : Op (Z × Y)) (f : C × F ≃ Y) (a b : Z) (c d : C) :
    trace (M * (Matrix.single b a (1:ℂ) ⊗ₖ
      renameOp f.symm (fstOp C F (Matrix.single d c 1)))) =
      ∑ i, M (a,f (c,i)) (b,f (d,i)) := by
  let e := (Equiv.refl Z).prodCongr f
  rw [← trace_permute e,←submatrix_mul_equiv _ _ _ e]
  have h : (Matrix.single b a (1:ℂ) ⊗ₖ
      renameOp f.symm (fstOp C F (Matrix.single d c 1))).submatrix e e =
      Matrix.single b a 1 ⊗ₖ fstOp C F (Matrix.single d c 1) := by
    ext ⟨a,b⟩ ⟨c,d⟩ : 1
    simp [kroneckerMap_apply,e,renameOp]
  rw [h]
  simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,fst_eq,
    Matrix.single_apply,Matrix.one_apply,ite_and,mul_ite,e]

theorem ref_trace (ρ : State X) (j : Op Z →⋆ₐ[ℂ] Op X) (k : Op C →⋆ₐ[ℂ] Op X)
    (e : Z × Y ≃ X) (f : C × F ≃ Y)
    (hj : ∀ M, renameOp e (j M) = fstOp Z Y M)
    (hk : ∀ M, renameOp e (k M) = sndOp Z Y (renameOp f.symm (fstOp C F M)))
    (a b u v : Z) (c d : C) :
    trace (ρ.eval sqrt * j (Matrix.single u v 1) * ρ.eval sqrt *
      (j (Matrix.single b a 1) * k (Matrix.single d c 1))) =
    ∑ i, ∑ w, ρ.eval sqrt (e (a,f (c,i))) (e (u,w)) *
      star (ρ.eval sqrt (e (b,f (d,i))) (e (v,w))) := by
  have tr (M : Op X) : trace (renameOp e M) = trace M := trace_permute e M
  rw [←tr]
  rw [map_mul,map_mul,map_mul,map_mul,hj,hj,hk,fst_snd,close_index]
  refine sum_congr rfl fun i _ => ?_
  have he : (renameOp e (ρ.eval sqrt))ᴴ = renameOp e (ρ.eval sqrt) := by
    rw [←embed_star,root_star]
  exact (congrArg (fun X => (renameOp e (ρ.eval sqrt) * fstOp Z Y (Matrix.single u v 1) *
    X) (a,f (c,i)) (b,f (d,i))) he.symm).trans (open_index _ _ _ _ _)

end ThermalSeparability.Bridge
