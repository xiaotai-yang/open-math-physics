import Magnets.Chart.Mark

/-! # The two contacts from one tile to the next -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

open AxisOrder Tiny
variable {n k N : ℕ} {t u a x y : Site 2} {p q : Offset} {s s' : Slot} {b b' : Bool}
  {Λ : Region 2}

variable [Nonempty Λ] {i j : Λ}

variable {F : Λ → Finset Λ}

namespace Marked
variable (m : Marked Λ a n F) (f : Fits Λ a n)
include m f

lemma horizontal (h : t ∈ tiles n) (k : step t 0 ∈ tiles n) :
    netgraph Λ a n F (device Λ a t right) (device Λ a (step t 0) west) := by
  apply m.link f h k (Or.inl (step_ne _ _)) (p:=(7,4)) (q:=(0,4))
    (by decide) (by decide)
  rw [Adjacent,f.val h (by decide),f.val k (by decide)]
  left
  refine ⟨0,same ?_ ?_⟩ <;> simp [step,pixel]
  omega

lemma vertical (h : t ∈ tiles n) (k : step t 1 ∈ tiles n) :
    netgraph Λ a n F (device Λ a t upper) (device Λ a (step t 1) south) := by
  apply m.link f h k (Or.inl (step_ne _ _)) (p:=(4,7)) (q:=(4,0))
    (by decide) (by decide)
  rw [Adjacent,f.val h (by decide),f.val k (by decide)]
  left
  refine ⟨1,same ?_ ?_⟩ <;> simp [step,pixel]
  omega

end Marked
end Chart
end Tile
end Chiral
end Magnets
