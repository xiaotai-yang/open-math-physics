import Gibbs.Tables.Model
import Gibbs.Geometry.Assembly

/-! # Move a register along an injection of lattice sites -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

def site (φ : Site d ↪ Site n) (Λ : Region d) : Λ ≃ Λ.map φ :=
  Equiv.ofBijective (fun x : Λ => (⟨φ x,mem_map_of_mem φ x.property⟩ : Λ.map φ))
    ⟨fun _ _ h => Subtype.ext (φ.injective (congrArg Subtype.val h)),by
      intro z
      obtain ⟨x,h,k⟩ := mem_map.mp z.property
      exact ⟨⟨x,h⟩,Subtype.ext k⟩⟩

def bits (φ : Site d ↪ Site n) (Λ : Region d) : Bits (Λ.map φ) ≃ Bits Λ :=
  (site φ Λ).symm.arrowCongr (Equiv.refl _)

lemma bits_apply (φ : Site d ↪ Site n) (t : Bits (Λ.map φ)) (x : Λ) :
    bits φ Λ t x = t ⟨φ x,mem_map_of_mem φ x.property⟩ := rfl

lemma member (φ : Site d ↪ Site n) (X : Region d) (x : Site d) :
    φ x ∈ X.map φ ↔ x ∈ X := by
  simp

lemma restrict (φ : Site d ↪ Site n) (h : X ⊆ Λ) (t : Bits (Λ.map φ)) :
    selectBits h (bits φ Λ t) = bits φ X (selectBits (map_subset_map.mpr h) t) := rfl

lemma agree (φ : Site d ↪ Site n) (X : Region d) (t u : Bits (Λ.map φ)) :
    AgreeOff X (bits φ Λ t) (bits φ Λ u) ↔ AgreeOff (X.map φ) t u := by
  constructor
  · intro e z
    obtain ⟨i,rfl⟩ := (site φ Λ).surjective z
    exact fun h => e i (fun g => h (mem_map_of_mem φ g))
  exact fun e i h => e (site φ Λ i) (mt (member φ X i).mp h)


end Gibbs.Layer
