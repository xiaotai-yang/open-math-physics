import Magnets.Pressure.Variation
import Gibbs.Response.All

/-! # A sum of swaps on separated patches -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}

open Gibbs.Response
variable {I : Region 2} {o z₀ : Site 2}

def area (ℓ : ℕ) := (2*ℓ+1)^2
def inside (Λ : Region 2) (ℓ : ℕ) (x : Site 2) : patch Λ ℓ x ⊆ Λ := hood_sub
def cover (Λ : Region 2) (ℓ : ℕ) (I : Region 2) := I.biUnion (patch Λ ℓ)

def Spread (I : Region 2) (ℓ n : ℕ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ Near (2*ℓ+n) x y

lemma Spread.sub (e : Spread I ℓ n) (k : T ⊆ I) : Spread T ℓ n :=
  fun _ x _ y => e _ (k x) _ (k y)

lemma Spread.far (u : o ∉ I) (e : Spread (Insert.insert o I) ℓ n) (Λ : Region 2) :
    Apart n (cover Λ ℓ I) (patch Λ ℓ o) := by
  intro x m
  obtain ⟨y,i,q⟩ := mem_biUnion.mp m
  have z := e y (mem_insert_of_mem i) o (mem_insert_self _ _)
    (fun h => u (h ▸ i))
  exact separated (x:=y) (y:=o) (lt_of_not_ge (mt nearby.mp z)) x q

def totalTilt (Λ : Region 2) (ℓ : ℕ) (t : ℝ) (I : Region 2) :=
  ∑ x ∈ I, scaled (inside Λ ℓ x) t

lemma total_herm (Λ : Region 2) (ℓ : ℕ) (t : ℝ) (I : Region 2) :
    (totalTilt Λ ℓ t I).IsHermitian := by
  rw [IsHermitian,totalTilt,conjTranspose_sum]
  exact sum_congr rfl (fun _ _ => (scaled_herm _ _).eq)

lemma total_exp (t : ℝ) (d : Apart n (cover Λ ℓ I) (patch Λ ℓ o)) (u : o ∉ I) :
    NormedSpace.exp (totalTilt Λ ℓ t (Insert.insert o I)) =
      NormedSpace.exp (totalTilt Λ ℓ t I) * NormedSpace.exp (scaled (inside Λ ℓ o) t) := by
  rw [totalTilt,sum_insert u,add_comm,totalTilt]
  apply Matrix.exp_add_of_commute
  refine Commute.sum_left _ _ _ fun x m => ?_
  have z := apart_sub d (show patch Λ ℓ x ⊆ cover Λ ℓ I from
    fun _ i => mem_biUnion.mpr ⟨x,m,i⟩) (Subset.refl _)
  exact ((swap_comm _ _ (Rotation.away_disjoint z)).smul_left _).smul_right _

end Magnets.Lee.Flow
