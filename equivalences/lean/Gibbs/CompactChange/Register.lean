import Gibbs.CompactChange.Relabel

/-! # Putting an arbitrary finite register into the exterior model -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
open Contraction
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
variable {μ κ : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

def Register (f : Op μ →⋆ₐ[ℂ] Op κ) :=
  ∃ n : ℕ, ∃ x : (μ × Bath n) ≃ κ, ∀ A, leftOp μ (Bath n) A = renameOp x (f A)

lemma register_left [Nonempty κ] : Register (leftOp μ κ) := by
  let n := Fintype.card κ - 1
  let x : Bath n ≃ κ := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    exact Nat.sub_add_cancel Fintype.card_pos)
  refine ⟨n,Equiv.prodCongr (Equiv.refl μ) x,fun A => ?_⟩
  ext ⟨i,u⟩ ⟨j,v⟩ : 1
  change A i j * (1 : Op (Bath n)) u v = A i j * (1 : Op κ) (x u) (x v)
  simp [one_apply]

lemma Register.transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Op μ →⋆ₐ[ℂ] Op κ} (r : Register f) (x : ι ≃ κ) :
    Register ((renameOp x).comp f) := by
  obtain ⟨n,y,q⟩ := r
  refine ⟨n,y.trans x.symm,fun A => ?_⟩
  rw [q]
  ext i j : 1
  change f A (y i) (y j) = f A (x (x.symm (y i))) (x (x.symm (y j)))
  simp

lemma register_right [Nonempty μ] : Register (rightOp μ κ) :=
  register_left.transport (Equiv.prodComm μ κ)

variable {f : Op H.Space →⋆ₐ[ℂ] Op μ} [Nonempty μ] {D : Energy μ}

lemma change.apply (w : change H I s δ) (r : Register f)
    (p : Agrees (sdiff_subset : H.sites \ I ⊆ H.sites) (total H.sites H.D) f D.mat) :
    let t : H.sites \ hood H.sites I (3*s) ⊆ H.sites := sdiff_subset
    Within (doubled D.gibbs (f.comp (localOp t))) (doubled H.target (localOp t)) δ := by
  intro t
  obtain ⟨m,x,q⟩ := r
  have h : Agrees (sdiff_subset : H.sites \ I ⊆ H.sites)
      (total H.sites H.D) (leftOp H.Space (Bath m)) (D.relabel x).mat := by
    intro A
    rw [q,q,Energy.relabel_mat]
    have k := (p A).map (renameOp x)
    rw [map_sub] at k
    exact k
  have e := relabel_energy (f := f.comp (localOp t)) (e := view m t)
    x (Flag.place_mat (H := H) (D := D.relabel x) h) (fun A => q _)
  exact (e.symm.trans (w (Flag.place _ h))).relax (zero_add _).le

end CompactChange
end Gibbs
