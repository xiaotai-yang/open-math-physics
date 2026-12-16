import Gibbs.Readout.Cost
import Gibbs.Propagation.Agreement

/-! # One open ball works with the original and every changed Hamiltonian -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

def Uniform (F : Family d) (n r : ℕ) (ε : ℝ) :=
  ∀ H ∈ F, ∀ (I : Region d) (i : I ⊆ H.sites), I.Nonempty → I.card ≤ n →
  ∀ (X : Op (Bits I)), ‖X‖ ≤ 10 →
  ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (K : Energy μ), Agrees (hood_sub : hood H.sites I r ⊆ H.sites)
      (total H.sites H.D) f K.mat →
  ‖f (localOp hood_sub (smooth (H.piece hood_sub) (localOp (sub_hood (r := r) i) X))) -
    smooth K (f (localOp i X))‖ ≤ ε

theorem uniform (u : Bounds F R J) (n : ℕ) (a : 0 < ε) :
    ∃ r : ℕ, Uniform F n r ε := by
  obtain ⟨δ,h,q⟩ := compare (hamSpeed_pos d R J).le a
  obtain ⟨C,p,w⟩ := one_side d
  obtain ⟨s,v⟩ := cutoff C J p u.nonneg d R n h
  refine ⟨s+R,?_⟩
  intro H m I i o b X k μ _ _ f K g
  let U := hood H.sites I (s+R)
  have j : U ⊆ H.sites := hood_sub
  have z : I ⊆ U := sub_hood i
  have L := q (f.comp (localOp j)) (H.piece j) K (localOp z X) ((localOp_norm z X).trans k)
  simp only [StarAlgHom.comp_apply,localOp_trans] at L
  apply L
  intro t
  obtain ⟨b',b₁,b₂⟩ := sign_choice t
  have y := w (s:=s) (I:=I) (D:=H.D) (b:=b') (t:=|t|) (E:=K) (f:=f) u.nonneg H.herm (u.range H m) (u.incident H m) j g (Subset.refl U)
    o z X b₁ (abs_nonneg t)
  rw [← H.piece_mat j,Energy.flow_eq_rotate,b₂] at y
  apply y.trans
  have r' : 0 ≤ cutoffCost J C U I s := by
    have := u.nonneg
    unfold cutoffCost
    positivity
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left k r').trans
    (v H.sites I b)) (exp_nonneg _)

end Gibbs.Readout
