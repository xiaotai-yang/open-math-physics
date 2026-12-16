import Gibbs.Register.Bell

/-! # One fixed auxiliary layout for a prescribed depth -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}

structure Pack (d : ℕ) where
  layout : Layout d
  initial : Vacuum layout

/-- An idle doubled layer at depth zero keeps the output a two-factor system. -/
def memory (d : ℕ) : ℕ → Pack d
  | 0 => ⟨Layout.data d,zeroData d⟩
  | n+1 => ⟨(memory d n).layout.pair (bank d),(memory d n).initial.pair (zeroBank d)⟩

lemma size_data (Λ : Region d) :
    Fintype.card ((Layout.data d).V Λ) = 4^Λ.card := by
  change Fintype.card (Bits Λ × Bits Λ) = _
  rw [Fintype.card_prod,card_bits,← mul_pow]
  norm_num

lemma size_pair (D G : Layout d) (Λ : Region d) :
    Fintype.card ((D.pair G).V Λ) = Fintype.card (D.V Λ) * Fintype.card (G.V Λ) :=
  Fintype.card_prod _ _

lemma size_memory (n : ℕ) (Λ : Region d) :
    Fintype.card ((memory d n).layout.V Λ) = (4^(2*n+1))^Λ.card := by
  induction n with
  | zero => simpa [memory] using size_data Λ
  | succ n k =>
    rw [memory,size_pair,k,bank,size_pair,size_data,← mul_pow,← mul_pow,
      show 2*(n+1)+1 = 2*n+1+2 by omega,pow_add (4:ℕ) (2*n+1) 2]
    norm_num

end Register
end Gibbs
