import Magnets.Twin.Root
import Gibbs.Patch.Permutation
import Gibbs.Patch.Naturality

/-! # Swap of the copies on a partial set -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

variable {d R : ℕ} {Λ I L W : Region d} {H : Energy (Bits Λ)} {M N : Op (Bits Λ)}

def sw (Λ W : Region d) := Patch.perm (Patch.exchange Λ W)

lemma sw_unit (Λ W : Region d) : sw Λ W ∈ unitary (Op (Patch.Rep Λ)) :=
  Patch.perm_unitary _

lemma sw_norm (Λ W : Region d) : ‖sw Λ W‖ = 1 :=
  CStarRing.norm_of_mem_unitary (sw_unit _ _)

lemma sw_empty (Λ : Region d) : sw Λ ∅ = 1 := by
  have e : Patch.exchange Λ ∅ = Equiv.refl _ := by
    ext p i <;> simp [Patch.exchange,Patch.takeBits]
  rw [sw,e,Patch.perm]
  rfl

lemma sw_insert {i : Site d} (e : i ∉ W) : sw Λ (insert i W) = sw Λ {i} * sw Λ W := by
  have k : (Patch.exchange Λ W) ∘ (Patch.exchange Λ {i}) = Patch.exchange Λ (insert i W) := by
    funext p
    apply Prod.ext <;> funext j <;>
      simp only [Function.comp_apply,Patch.exchange,Equiv.coe_fn_mk,Patch.takeBits,
        Finset.mem_singleton,Finset.mem_insert] <;> split_ifs <;> simp_all
  rw [sw,sw,Patch.perm,Patch.perm,one_submatrix_mul,sw,Patch.perm,submatrix_submatrix]
  change _ = (1 : Op (Patch.Rep Λ)).submatrix
    ((Patch.exchange Λ W) ∘ (Patch.exchange Λ {i})) (Equiv.refl _)
  rw [k]

lemma sw_move (W : Region d) (A : Op (Patch.Rep Λ)) :
    sw Λ W * A = Patch.flip Λ W A * sw Λ W := by
  have u : (sw Λ W)ᴴ * sw Λ W = 1 := (sw_unit _ _).1
  have h : sw Λ W * A * (sw Λ W)ᴴ = Patch.flip Λ W A := Patch.permute _ _
  rw [← h,Matrix.mul_assoc (_*_) _ _,u,mul_one]

lemma sw_full (A B : Op (Bits Λ)) :
    sw Λ Λ * (A ⊗ₖ B) = (B ⊗ₖ A) * sw Λ Λ := by
  rw [sw_move,Patch.exchange_on (Subset.refl _)]
  congr 1
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  exact mul_comm (A k l) (B i j)

lemma sw_fixed (D : Energy (Bits Λ)) (s : ℝ) :
    (D.pair D).slide s (sw Λ Λ) = sw Λ Λ := by
  rw [Energy.slide,mul_assoc _ (sw Λ Λ),pair_power D D (-s),sw_full,
    ←pair_power,←mul_assoc,Energy.power_mul,add_neg_cancel,Energy.power_zero,one_mul]
end Magnets.Twin
