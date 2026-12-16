import Gibbs.Purity.Theorem

/-! # A commuting test can be placed on the complementary register -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace Purity
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op μ}
  [Nonempty μ]

lemma onto (f : Op ι →⋆ₐ[ℂ] Op μ) (p : μ ≃ ι) : Function.Surjective f := by
  let h := f.comp (renameOp p.symm)
  have i : Function.Injective h.toAlgHom.toLinearMap := Remote.injective h
  intro X
  obtain ⟨B,b⟩ := LinearMap.injective_iff_surjective.mp i X
  exact ⟨renameOp p.symm B,b⟩

lemma place (h : Together f g) (p : μ ≃ ι × κ) {A : Op μ} (q : Fixed g A) :
    ∃ X, f X = A := by
  obtain ⟨B,rfl⟩ := onto h.joint p A
  have n (C : Op κ) : Commute B ((1 : Op ι) ⊗ₖ C) := by
    apply Remote.injective h.joint
    rw [map_mul,map_mul,h.right]
    exact (q C).eq
  obtain ⟨X,rfl⟩ := Contraction.drop_register n
  exact ⟨X,(h.left X).symm⟩

lemma placed_bound (h : Together f g) (p : μ ≃ ι × κ)
    {A : Op μ} (q : Fixed g A) (a : Contraction.Effect A) :
    ∃ X, ‖X‖ ≤ 1 ∧ f X = A := by
  obtain ⟨X,rfl⟩ := place h p q
  exact ⟨X,(norm_of f a.1.isHermitian).trans a.2,rfl⟩

def paired_split (p : μ ≃ ι × κ) : μ × μ ≃ (ι × ι) × (κ × κ) :=
  (Equiv.prodCongr p p).trans (Equiv.prodProdProdComm ι κ ι κ)

end Purity
end Gibbs
