import JointAreaLaws.Step.Build

/-! The other part of a time slice, as a parallel layer of two-window Euler gates. The circuit estimates use the energy after any specified deletions. -/
noncomputable section
namespace JointAreaLaws.Step
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Channel
variable {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] {p : Perm I} {B : I → Op (Z × Y)} {z : ℂ} {x u v η : ℝ} {n : ℕ}

def liftWindows (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] : Op (I → Y) →⋆ₐ[ℂ] Op (I → X × Y) :=
  (renameOp (Equiv.arrowProdEquivProdArrow _ _ _)).comp (Cells.rightOp _ _)

def lay (X : Type) [Fintype X] [DecidableEq X] (p : Perm I) :
    Op (I → Z × Y) →⋆ₐ[ℂ] Op (I → X × Y × Z) :=
  (liftWindows I X _).comp (renameOp (crossing p Y Z))

def bonds (X : Type) [Fintype X] [DecidableEq X] (p : Perm I) (B : I → Op (Z × Y)) :=
  lay X p (∑ i,oneFactor i (B i))

def euler (B : I → Op (Z × Y)) (z : ℂ) (i : I) := 1 + (-z) • B i

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem buffer_eq (B : I → Op (Z × Y)) :
    buffer X (pairGates p B) = lay X p (tensor B) := by
  rw [buffer,joint,pairGates,lay,StarAlgHom.comp_apply,liftWindows,StarAlgHom.comp_apply,
    Cells.right_eq]
  rfl

omit [Nonempty X] in
theorem buffer_expansion (p : Perm I) (hu : ∀ i,‖z‖*‖B i‖ ≤ u) :
    Expansion (buffer X (pairGates p (euler B z))) ((-z) • bonds X p B) (Fintype.card I*u) := by
  have he := mask_expansion univ (A := euler B z) (B := fun i => (-z) • B i)
    (c := fun _ => u) (by
      intro i _
      apply Expansion.euler
      rw [norm_smul,norm_neg];apply hu)
  rw [buffer_eq,bonds]
  simpa only [mask,mem_univ,if_true,Replica.single_map,map_smul,← Finset.smul_sum,
    sum_const,card_univ,nsmul_eq_mul] using he.embed (lay X p)

variable {G : I → Energy (X × Y × Z)} {E : Finset I → Energy (I → X × Y × Z)}

theorem circuit (h : ∀ s,(E s).mat = totals (bonds X p B) G s)
    (hu : ∀ i,‖z‖*‖B i‖ ≤ u) (hv : ∀ i,‖z‖*‖(G i).mat‖ ≤ v)
    (hb : Fintype.card I*(u+v) ≤ x)
    (hn : 0 < n) (ht : 0 < z.re) (ht' : n*z.re < 1) (he : stepLoss x ≤ η) :
    Process.Circuit (buffer X (pairGates p (euler B z))) G E z n x η := by
  refine ⟨hn,ht,ht',he,fun s => ?_⟩
  rw [h]
  apply layer_expansion _ (c := fun _ => v) (buffer_expansion _ hu)
  · intro i;rw [norm_smul,norm_neg];apply hv
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_add];exact hb


end JointAreaLaws.Step
