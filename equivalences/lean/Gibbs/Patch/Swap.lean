import Gibbs.CompactChange.Assembly

/-! # Simultaneous exchange of all spins on a specified set -/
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

abbrev Rep (Λ : Region d) := Bits Λ × Bits Λ

def takeBits (W : Region d) (x y : Bits Λ) : Bits Λ :=
  fun i => if i.val ∈ W then y i else x i

def exchange (Λ W : Region d) : Rep Λ ≃ Rep Λ where
  toFun p := (takeBits W p.1 p.2,takeBits W p.2 p.1)
  invFun p := (takeBits W p.1 p.2,takeBits W p.2 p.1)
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp only [takeBits] <;> split <;> rfl
  right_inv p := by
    apply Prod.ext <;> funext i <;> simp only [takeBits] <;> split <;> rfl

def flip (Λ W : Region d) := renameOp (exchange Λ W)

lemma twice (X : Op (Rep Λ)) : flip Λ W (flip Λ W X) = X := by
  ext x y : 1
  change X ((exchange Λ W).symm (exchange Λ W x)) ((exchange Λ W).symm (exchange Λ W y)) =
    X x y
  simp

def sel (i : I ⊆ Λ) (x : Rep Λ) : Rep I :=
  (selectBits i x.1,selectBits i x.2)

def Match (I : Region d) (x y : Rep Λ) :=
  AgreeOff I x.1 y.1 ∧ AgreeOff I x.2 y.2

lemma match_exchange {x y : Rep Λ} :
    Match I (exchange Λ W x) (exchange Λ W y) ↔ Match I x y := by
  have s (x y : Rep Λ) (h : Match I x y) :
      Match I (exchange Λ W x) (exchange Λ W y) := by
    constructor <;> intro i a <;> simp only [exchange,Equiv.coe_fn_mk,takeBits] <;>
      split <;> first | exact h.1 i a | exact h.2 i a
  exact ⟨fun h => by
    have a := s _ _ h
    change Match I ((exchange Λ W).symm (exchange Λ W x))
      ((exchange Λ W).symm (exchange Λ W y)) at a
    simpa using a,s _ _⟩

lemma select_exchange (i : I ⊆ Λ) (p : Rep Λ) :
    sel i (exchange Λ W p) = exchange I W (sel i p) := rfl

end Patch
end Gibbs
