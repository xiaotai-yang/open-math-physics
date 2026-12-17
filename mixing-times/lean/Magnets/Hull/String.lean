import Magnets.Hull.Single

/-! # Matrix units on a finite set of spins -/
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

def stringOp (Λ S : Region 2) (u v : Site 2 → Bool) : Op (Bits Λ) :=
  weave fun i : Λ => if i.val ∈ S then Matrix.single (u i.val) (v i.val) 1 else 1

lemma string_empty (Λ : Region 2) (u v : Site 2 → Bool) : stringOp Λ ∅ u v = 1 := by
  simp only [stringOp,notMem_empty,if_false,weave_one]

lemma string_insert (i : Λ) (e : i.val ∉ S) (u v : Site 2 → Bool) :
    stringOp Λ (Insert.insert i.val S) u v =
      atSite i (Matrix.single (u i.val) (v i.val) 1) * stringOp Λ S u v := by
  rw [stringOp,stringOp,← weave_site,weave_mul]
  congr 1
  funext j
  by_cases h : j=i
  · subst j;simp [e]
  · have a : j.val ≠ i.val := fun z => h (Subtype.ext z)
    simp [h,a]

lemma string_allow (g : Signs s) (p : 0 < r) (e : r ≤ δ) (k : r ≤ 1)
    (l : S ⊆ Λ) (u v : Site 2 → Bool) : Allows (Local s δ S) (r^S.card) (stringOp Λ S u v) := by
  induction S using Finset.induction_on with
  | empty => rw [string_empty,card_empty,pow_zero];exact allows_one le_rfl
  | @insert x S h ih =>
    let i : Λ := ⟨x,l (mem_insert_self _ _)⟩
    have f : Disjoint {x} S := disjoint_singleton_left.mpr h
    have w := ih (fun _ m => l (mem_insert_of_mem m))
    have m := Allows.join (fun _ _ a b => Cone.mul (fun _ _ z y => Local.mul z y f) a b)
      (allow_unit g e k i (u x) (v x)) w p
    rw [singleton_union] at m
    rw [card_insert_of_notMem h,pow_succ']
    have y := string_insert i h u v
    change stringOp Λ (Insert.insert x S) u v = _ at y
    rw [y]
    exact m

end Magnets.Lee.Flow
