import Gibbs.Parent.Propagation

/-! # Local doubled operators from open restrictions of the original interaction -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
open Alignment Register Purity
variable {d R n m : ℕ} {J : ℝ} {Λ I S T : Region d} {M : Sample d}
  {V : Interaction d} {G : Energy (Bits Λ)} {x₀ : Λ}

lemma agreement (h : RangeOn M.sites M.D R) (i : S ⊆ M.sites) (x : S)
    (k : hood M.sites {x.val} (n+R+R) ⊆ S) :
    Agrees (hood_sub : hood S {x.val} (n+R) ⊆ S)
      (total S M.D) (localOp i) M.energy.mat := by
  have l : hood S {x.val} (n+R) ⊆ hood M.sites {x.val} (n+R) := by
    intro y hy
    have b := mem_hood.mp hy
    exact mem_hood.mpr ⟨i b.1,b.2⟩
  have g := agrees_cut (s := n+R) h i k
  rw [M.energy_mat]
  intro A
  have t := g.restrict l A
  rw [id_embed,id_embed] at t
  rw [localOp_trans,←neg_sub]
  exact t.neg_left

lemma push_letter (i : S ⊆ Λ) (y : S) (a : Axis) :
    localOp i (onsite S (y,a)) = onsite Λ (⟨y.val,i y.property⟩,a) := by
  unfold onsite atSite
  rw [StarAlgHom.comp_apply,StarAlgHom.comp_apply,localOp_trans]

lemma Movement.restrict (m : Movement d R J K) (y : 0 < K) (j : 0 ≤ J)
    (h : RangeOn M.sites M.D R) (g : Incident M.sites M.D J)
    (i : S ⊆ M.sites) (x : S) (a : Axis) (k : hood M.sites {x.val} (n+R+R) ⊆ S) :
    Pair (localOp i) (M.piece i) (onsite S (x,a)) M.energy
      (onsite M.sites (⟨x.val,i x.property⟩,a)) (width d R J)
        (K*exp (-radiusRate d R J*n)) := by
  refine ⟨RealForm.localOp i,onsite_hermitian _ _,onsite_hermitian _ _,
    seed_decay (M.piece_mat i) (h.restrict i) (g.restrict i) j _,
    seed_decay M.energy_mat h g j _,width_pos d R j,by positivity,?_⟩
  have z := m x a n (M.herm.restrict i) (h.restrict i) (g.restrict i)
    (M.piece_mat i) (agreement h i x k)
  rwa [push_letter] at z

end Parent
end Gibbs
