import Gibbs.Register.Triple

/-! # Propagation radii add when consecutive layers use different auxiliary registers -/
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
variable {D G B K : Layout d} {U : Op ((D.pair G).V Λ)} {i : I ⊆ Λ}

lemma Range.keep_left (a : Range (D.pair G) U r) (B : Layout d) :
    Range (D.pair (G.pair B)) (mount (D.V Λ) (leftOp (G.V Λ) (B.V Λ)) U) r := by
  refine ⟨tensor_unit _ a.unit,a.pull.keep_left B,?_⟩
  erw [← embed_star]
  exact a.push.keep_left B

lemma Range.keep_right (a : Range (D.pair G) U r) (B : Layout d) :
    Range (D.pair (B.pair G)) (mount (D.V Λ) (rightOp (B.V Λ) (G.V Λ)) U) r := by
  refine ⟨tensor_unit _ a.unit,a.pull.keep_right B,?_⟩
  erw [← embed_star]
  exact a.push.keep_right B

theorem Range.stack {V : Op ((D.pair B).V Λ)}
    (a : Range (D.pair G) U r) (b : Range (D.pair B) V s) :
    Range (D.pair (G.pair B)) (Register.stack V U) (r+s) := by
  rw [add_comm]
  exact (b.keep_right G).compose (a.keep_left B)

end Register
end Gibbs
