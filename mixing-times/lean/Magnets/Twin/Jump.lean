import Magnets.Twin.Growth
import Gibbs.Exchange.Pair
import Magnets.Spin.Model

/-! # The generator of a partial swap along imaginary time -/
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

open Gibbs.Copy
variable {V : Interaction d} {J : ℝ}

open Gibbs.Exchange
variable {E : Finset (Edge d)} {e : Edge d} {w : Coupling d} {h : ℝ}

def jump (Λ W : Region d) : Op (Bits Λ) →ₗ[ℂ] Op (Patch.Rep Λ) where
  toFun A := tandem A - Patch.flip Λ W (tandem A)
  map_add' := by intros; simp only [tandem,map_add];abel
  map_smul' := by intros; simp only [tandem,map_smul,←smul_add,←smul_sub,RingHom.id_apply]

def strain (H : Energy (Bits Λ)) (W : Region d) (s : ℝ) :
    Op (Bits Λ) →ₗ[ℂ] Op (Patch.Rep Λ) where
  toFun A := (H.pair H).slide s (jump Λ W A)
  map_add' := by intros;rw [map_add,Energy.slide,Matrix.mul_add,Matrix.add_mul];rfl
  map_smul' := by intros;rw [map_smul,slide_lin];rfl

lemma sw_deriv (D : Energy (Bits Λ)) (W : Region d) :
    brack (D.pair D).mat (sw Λ W) = jump Λ W D.mat * sw Λ W := by
  have e : (D.pair D).mat = tandem D.mat := by
    rw [Energy.pair_mat,tandem,left_test,right_test]
  rw [brack_apply,e,sw_move]
  change _ = (tandem D.mat - Patch.flip Λ W (tandem D.mat)) * sw Λ W
  rw [sub_mul]

lemma both_local (i : I ⊆ Λ) (X : Op (Bits I)) :
    tandem (localOp i X) = Purity.sites i (tandem X) := by
  rw [tandem,tandem,map_add,left_test,left_test,right_test,right_test]
  change _ = tensorOp (localOp i) (localOp i) _ + tensorOp (localOp i) (localOp i) _
  rw [tensor_test,tensor_test,map_one]

lemma inactive (i : I ⊆ Λ) (a : I ⊆ W ∨ Disjoint I W) (X : Op (Bits I))
    (D : Energy (Bits Λ)) (s : ℝ) : strain D W s (localOp i X) = 0 := by
  have k : tandem (localOp i X) = Patch.flip Λ W (tandem (localOp i X)) := by
    rw [both_local,Patch.exchange_sites]
    rcases a with h|h
    · rw [unchanged h]
    rw [Patch.exchange_off h]
  change (D.pair D).slide s (tandem (localOp i X) - Patch.flip Λ W (tandem (localOp i X))) = 0
  rw [← k,sub_self,Energy.slide,mul_zero,zero_mul]

end Magnets.Twin
