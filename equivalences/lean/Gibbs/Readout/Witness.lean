import Gibbs.Readout.Truncate
import Gibbs.Remote.Cost

/-! # Testing one local change with a uniformly local physical observable -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

open Detector

def Measures (H : Sample d) (i : I ⊆ H.sites) (j : Q ⊆ H.sites)
    (X : Op (Bits I)) (A : Op (Bits Q)) (ε : ℝ) :=
  ‖A‖ ≤ 10 ∧ amp H.target (localOp j A)^2 ≤ 202*ε ∧
    ∀ E : Exterior H.sites Q, ‖E.value H.energy (localOp i X) - H.target.mean (localOp i X)‖ ≤
      amp (changed H E) (localOp j A) + 3*ε

lemma widen {i : I ⊆ H.sites} {j : Q ⊆ H.sites} {X : Op (Bits I)} {A : Op (Bits Q)}
    (h : Measures H i j X A ε) (u : Q ⊆ S) (v : S ⊆ H.sites) :
    Measures H i v X (localOp u A) ε := by
  refine ⟨(localOp_norm _ _).trans h.1,by rw [localOp_trans];exact h.2.1,?_⟩
  intro E
  have a := h.2.2 (E.shrink u v)
  rw [Exterior.shrink_value] at a
  rw [localOp_trans]
  apply a.trans
  gcongr
  apply le_of_sq_le_sq _ (nn _ _)
  rw [amp_sq,amp_sq,Rotation.wt,Rotation.wt,changed_mean,changed_mean,Exterior.shrink_value]

lemma observe (u : Ready F n r t ε) (l : Uniform F (n*(2*r+1)^d) s ε)
    (p : 0 < ε) (q : ε ≤ 1) (m : H ∈ F) (i : I ⊆ H.sites) (o : I.Nonempty) (b : I.card ≤ n)
    (X : Op (Bits I)) (k : ‖X‖ ≤ 1) :
    ∃ A : Op (Bits (hood H.sites I (r+s))), Measures H i hood_sub X A ε := by
  obtain ⟨P,h,y,z⟩ := u.truncate q p m i o b X k
  let U := hood H.sites I r
  have j : U ⊆ H.sites := hood_sub
  have c := (hood_card H.sites I r).trans (Nat.mul_le_mul_right _ b)
  obtain ⟨A,a,v,w⟩ := l.test m j (o.mono (sub_hood i)) c P h
  have g : hood H.sites U s ⊆ hood H.sites I (r+s) :=
    Remote.grow_hood (Subset.refl _) le_rfl
  refine ⟨localOp g A,widen (j:=hood_sub) ?_ g hood_sub⟩
  obtain ⟨γ,g₁,g₂⟩ := u.gap H m
  refine ⟨a,variance g₁ u.time g₂ q ((localOp_norm _ _).trans k) y
    ((localOp_norm _ _).trans h) v,?_⟩
  intro E
  have z' := z (E.shrink (sub_hood j) hood_sub)
  rw [Exterior.shrink_value,Exterior.shrink_value] at z'
  let L := E.value H.energy (localOp i X) - H.target.mean (localOp i X)
  let M := E.value H.energy (localOp j P)
  let V := E.value H.energy (localOp hood_sub A)
  have w₁ : ‖V‖ ≤ amp (changed H E) (localOp hood_sub A) := by rw [show V = _ from (changed_mean H E (localOp hood_sub A)).symm];exact Detector.value _ _
  have w₂ : ‖V-M‖ ≤ ε := w E
  have w₃ : ‖M-L‖ ≤ 2*ε := z'
  have z₁ := norm_le_norm_sub_add L M
  have z₂ := norm_le_norm_sub_add M V
  rw [norm_sub_rev L M] at z₁
  rw [norm_sub_rev M V] at z₂
  refine z₁.trans ((add_le_add w₃ (z₂.trans (add_le_add w₂ w₁))).trans_eq ?_)
  ring

end Gibbs.Readout
