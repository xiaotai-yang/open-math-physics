import Gibbs.Register.Buffer
import Gibbs.Register.Use
import Gibbs.Register.Cone

/-! # Implement one gate by acting only on a free region of the reserve -/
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
variable {D : Layout d} {i : I ⊆ Λ} {p : Site d} {P : Region d} {z : ℕ}
open Grid

abbrev Aug (D : Layout d) (Λ : Region d) := D.V Λ × D.V Λ × D.V Λ

variable {U : Op (Aug D Λ)} {f : State (D.V Λ) → State (D.V Λ)}
  {Z : Op (D.V Λ × D.V Λ)}

lemma apply_local (v : Vacuum (Pool D)) (h : Implements (v.state Λ) U f)
    (u : U ∈ unitary _) (a : Unused (v.state Λ) U ((Pool D).incl i))
    (σ : State (D.V Λ)) (g : Local (Pool D) i Z) (k : Z ∈ unitary _) :
    ∃ L ∈ unitary (Op (Aug D Λ)), Local (Whole D) i L ∧
      Implements (v.state Λ) (L*U) (applyGate σ k ∘ f) := by
  obtain ⟨V,t,y,w⟩ := pool_init v i σ
  let m := leftOp (D.V Λ) (D.V Λ)
  let q := rightOp (D.V Λ) (D.V Λ × D.V Λ)
  refine ⟨mount (D.V Λ) m Z * q V,(unitary _).mul_mem (tensor_unit _ k) (tensor_unit _ t),
    ?_,h.gate m (D.incl i) V σ k (pool_input i g) a u (pool_inside i y) w⟩
  exact ((Preserves.left D D).extend (D := D) g).mul (y.right D)

lemma available (b : Parallel (Whole D) Λ z P U) (i : p ∉ P)
    (j : Separate Λ z (insert p P)) (v : Vacuum (Pool D)) :
    Unused (v.state Λ) U ((Pool D).incl (wide_sub : wide Λ z p ⊆ Λ)) := by
  refine ⟨⟨_,v.pure _,v.read _⟩,fun X => ?_⟩
  exact b.commutes (fresh_disjoint j i) ((Local.at (Pool D) wide_sub X).right D)

end Register
end Gibbs
