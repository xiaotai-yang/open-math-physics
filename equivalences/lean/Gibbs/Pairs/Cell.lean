import Gibbs.Pairs.Embedded

/-! # All individual doubled spins have a common coordinate system -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pairs
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {ρ : State μ} {τ : State ι} {σ : State κ}
  {f g : Op ι →⋆ₐ[ℂ] Op μ} {u v : K.sites} {w : Site (d+1)}

abbrev cell (d : ℕ) : Region d := {0}

def order (u : K.sites) : Bits ({u.val} : Region (d+1)) ≃ Bits (cell d) :=
  (readBit u.val).trans (readBit (0 : Site d)).symm

def spin (u : K.sites) : Op (Patch.Rep (cell d)) →⋆ₐ[ℂ] Op (Block K) :=
  (sites (singleton_subset_iff.mpr u.property)).comp (Alignment.both (renameOp (order u)))

lemma support (u : K.sites) (A : Op (Patch.Rep (cell d))) :
    Here (singleton_subset_iff.mpr u.property) (spin u A) := ⟨_,rfl⟩

lemma full (u : K.sites) {X : Op (Block K)} (t : Here (singleton_subset_iff.mpr u.property) X) :
    ∃ A, spin u A = X := by
  obtain ⟨B,rfl⟩ := t
  let e := (order u).prodCongr (order u)
  refine ⟨renameOp e.symm B,?_⟩
  rw [spin,StarAlgHom.comp_apply,duplicate,Layer.return_op]
  rfl

lemma reads (l : Layers H K) (h : u.val ∈ rest H K (slice d 0)) :
    Sees (reference K) (spin u) (bell (cell d)) := by
  intro A
  rw [spin,StarAlgHom.comp_apply,Stack.reads l.copy (singleton_subset_iff.mpr h),
    translated]

end Gibbs.Pairs
