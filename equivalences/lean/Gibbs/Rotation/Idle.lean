import Gibbs.Rotation.TestPair

/-! # The output auxiliary registers are exactly independent in disjoint cones -/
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
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}
variable {G : Layout d} {j : T ⊆ Λ} {a s : ℕ}
  {Ω : Op (D.V Λ × G.V Λ)} {w : Vacuum (D.pair G)}
  {H : Sample d} {F : Family d}

lemma vacuum_factor (v : Vacuum D) (x : Local D i A) (y : Local D j B) (q : Disjoint I T) :
    (v.state Λ).mean (A*B) = (v.state Λ).mean A * (v.state Λ).mean B := by
  obtain ⟨X,rfl⟩ := x
  obtain ⟨Y,rfl⟩ := y
  have b := same_tests (v.read j) Y
  rw [State.onAlgebra_mean] at b
  rw [pure_factor (v.pure _) (v.read j) (fun Z => D.apart _ _ q X Z) Y,b]

lemma cone_split (u : Range D U r) (v : Vacuum D) (i : I ⊆ Λ) (j : T ⊆ Λ)
    (q : Disjoint (hood Λ I r) (hood Λ T r)) (h : Disjoint I T) :
    Split (v.post u) (D.apart i j h) 0 := by
  apply tensor_states
  intro X Y
  have b : back U (D.incl i X * D.incl j Y) = back U (D.incl i X) * back U (D.incl j Y) := by
    simp only [back,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ U Uᴴ,show U*Uᴴ = 1 from u.unit.2,mul_one]
  rw [State.onAlgebra_mean,Together.test,State.prod_mean,State.onAlgebra_mean,State.onAlgebra_mean]
  rw [post,state_mean,state_mean,state_mean]
  exact (congrArg (v.state Λ).mean b).trans (vacuum_factor v (u.pull _ (Local.at _ _ _))
    (u.pull _ (Local.at _ _ _)) q)

def aux (ξ : State (D.V Λ × G.V Λ)) := ξ.onAlgebra (rightOp (D.V Λ) (G.V Λ))

lemma aux_split (u : Range (D.pair G) Ω r) (w : Vacuum (D.pair G))
    (i : I ⊆ Λ) (j : T ⊆ Λ)
    (q : Disjoint (hood Λ I r) (hood Λ T r)) (h : Disjoint I T) :
    Split (aux (D := D) (G := G) (w.post u)) (G.apart i j h) 0 := by
  apply tensor_states
  intro X Y
  have g := cone_split u w i j q h
  unfold Split at g
  have p := same_tests g (rightOp (D.V I) (G.V I) X ⊗ₖ rightOp (D.V T) (G.V T) Y)
  rw [State.onAlgebra_mean,Together.test,State.prod_mean,State.onAlgebra_mean,
    State.onAlgebra_mean,right_test,right_test,D.pair_test,D.pair_test,map_one,map_one] at p
  simp only [aux,State.onAlgebra_mean,Together.test,State.prod_mean,map_mul,right_test]
  exact p

end Rotation
end Gibbs
