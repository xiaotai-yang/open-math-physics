import Gibbs.Interchange.Geometry
import Gibbs.Rotation.Two

/-! # A spectator is untouched when the second layer propagates -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interchange
open Register Purity Alignment Double Remote Refinement
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]
  {A B : Op μ} {W V : Op (μ × κ)} {X : Op (μ × μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d}
  {U U₀ : Op (G.V Λ)} {v : Vacuum G} {W₀ : Op (D.V Λ × G.V Λ)}
  {L M : Op (D.V Λ × G.V Λ)}


lemma placed_right (k : Local (D.pair G) i L) :
    Placed G (rightOp (D.V Λ) (G.V Λ)) i L := by
  obtain ⟨A,h⟩ := k
  have l : tensorOp (D.incl i) (G.incl i) A = L := h
  rw [←l]
  clear h l
  change Op (D.V I × G.V I) at A
  induction A using tensor_induction with
  | zero =>
    rw [map_zero,←map_zero (rightOp (D.V Λ) (G.V Λ))]
    exact placed _ (Local.zero _ _)
  | add A B x y => rw [map_add]; exact x.add y
  | tensor A B =>
    rw [tensor_test,←left_right,(lr _ _ _ _).eq]
    exact .term (Local.at G i B) (lr _ _ _)

lemma travels_right (k : Travels G U r) (l : Local (D.pair G) i L) :
    Local (D.pair G) (hood_sub : hood Λ I r ⊆ Λ)
      (back (rightOp (D.V Λ) (G.V Λ) U) L) := by
  obtain ⟨A,h⟩ := l
  have b : tensorOp (D.incl i) (G.incl i) A = L := h
  rw [←b]
  clear h b
  change Op (D.V I × G.V I) at A
  induction A using tensor_induction with
  | zero =>
    erw [map_zero,back,Matrix.mul_zero,Matrix.zero_mul]
    exact Local.zero _ _
  | add A B x y =>
    erw [map_add,back,Matrix.mul_add,Matrix.add_mul]
    exact x.add y
  | tensor A B =>
    erw [tensor_test,back_tensor]
    exact ((Local.at D i A).up (sub_hood i) hood_sub).both (k i (Local.at G i B))

end Gibbs.Interchange
