import Gibbs.Patch.Channel

/-! # A gate is a unitary on the patch and one extra copy of that patch -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {d R r s a k : ℕ} {Λ I S Q T U A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
variable {V : Op (Two H)} {ρ τ σ : State (Block H)}

lemma unitary_of_map {μ ι : Type*} [Fintype μ] [DecidableEq μ] [Nonempty μ]
    [Fintype ι] [DecidableEq ι] (f : Op ι →⋆ₐ[ℂ] Op μ) {X : Op ι}
    (h : f X ∈ unitary (Op μ)) : X ∈ unitary (Op ι) := by
  constructor
  · apply Remote.injective f
    rw [map_mul,map_star,map_one]
    exact h.1
  · apply Remote.injective f
    rw [map_mul,map_star,map_one]
    exact h.2

lemma Fills.local_unit (m : Fills H A C T V) (a : A ⊆ H.sites) :
    let u : H.sites \ A ⊆ H.sites := sdiff_subset
    ∃ L ∈ unitary (Op (Rep (H.sites \ A) × Rep (H.sites \ A))), V = region u L := by
  intro u
  let p := (Gibbs.split a).trans (Equiv.prodComm _ _)
  obtain ⟨L,z⟩ := place (region_commute u a sdiff_disjoint)
    (paired_split (paired_split p)) (m.fixed a)
  refine ⟨L,?_,z.symm⟩
  exact unitary_of_map (region u) (by rw [z];exact m.unit)

lemma same_aux {t : T ⊆ H.sites} (k : Accurate τ σ t 0) (ρ : State (Block H))
    (L M : Op (Rep T × Rep T)) (X : Op (Block H)) :
    (ρ.prod τ).mean (region t L * leftOp _ _ X * region t M) =
    (ρ.prod σ).mean (region t L * leftOp _ _ X * region t M) := by
  induction L using tensor_induction with
  | zero => simp
  | add L L' i j => rw [map_add,Matrix.add_mul,Matrix.add_mul,State.mean_add,
      State.mean_add,i,j]
  | tensor A B =>
    induction M using tensor_induction with
    | zero => simp
    | add L L' i j => rw [map_add,Matrix.mul_add,State.mean_add,State.mean_add,i,j]
    | tensor C D =>
      have y := same_tests k (B*D)
      rw [State.onAlgebra_mean,State.onAlgebra_mean,map_mul] at y
      rw [region,tensor_test,tensor_test,left_test,← mul_kronecker_mul,
        ← mul_kronecker_mul,mul_one,State.prod_mean,State.prod_mean,y]

lemma Fills.auxiliary (m : Fills H A C T V) (a : A ⊆ H.sites)
    (k : Accurate τ σ (sdiff_subset : H.sites \ A ⊆ H.sites) 0) (ρ : State (Block H)) :
    Within (applyGate τ m.unit ρ) (applyGate σ m.unit ρ) 0 := by
  obtain ⟨L,_,z⟩ := m.local_unit a
  apply within_of
  intro X
  rw [applyGate,applyGate,State.onAlgebra_mean,State.onAlgebra_mean,state_mean,state_mean,
    z,← embed_star,same_aux k]

end Patch
end Gibbs
