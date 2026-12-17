import Magnets.Wire.Assemble

/-! # A uniform planar layout and the random-exchange mixing law -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

open AxisOrder Tiny
variable {n k N : ℕ} {t u a x y : Site 2} {s s' : Slot} {b b' : Bool}
  {Λ : Region 2}

variable [Nonempty Λ] {i j : Λ}

variable {F : Λ → Finset Λ}

variable {G : Λ → Λ → Prop} {J : Λ → Finset Λ} {c : Cells Λ (box 2 n)}

variable {v v' : Two} {l l' : ℕ}

theorem plan (f : Fits Λ a n) : Plan (Site 2) (cells f) 1 := by
  obtain ⟨F,m⟩ := f.mark
  obtain ⟨G,r,k,l⟩ := links f m f.weave
  exact ⟨tiles n,device Λ a,G,netgraph Λ a n F,f.weave,fills f l,r,k,f.mounted.drawn f m⟩

theorem blueprint : Blueprint (Site 2) 200 capacity 1 := by
  intro n k e N a t
  letI : Nonempty (box 2 N) := box_nonempty 2 N
  have f := fits e t
  exact ⟨cells f,buffer f e,fun _ _ => finite f _,plan f⟩

end Chart
end Tile
end Chiral

/-- Sharp subcritical mixing for iid uniform nearest-neighbour Heisenberg exchange
on the bond-diluted square at sufficiently low fixed positive temperature. -/
theorem subcritical_heisenberg : SubcriticalHeisenberg :=
  Chiral.Tile.conclusion Chiral.Tile.Chart.blueprint (by decide) le_rfl

end Magnets
