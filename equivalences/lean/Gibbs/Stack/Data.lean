import Gibbs.Stack.Slice
import Gibbs.Stack.Join

/-! # A single horizontal layer and the auxiliary register of any depth -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Stack
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {N : Op (Patch.Rep Λ)} {W : Op (D.V Λ)}

def data (l : slab Λ s 1 ⊆ Q) : Placement (Layout.data d) Λ Q s 1 where
  inside := l
  map := Alignment.both (put (lift_inside l))
  direct := by
    rintro I i _ ⟨A,rfl⟩
    have g : Here ((map_subset_map.mpr i).trans (lift_inside l))
        (Alignment.both (put (lift_inside l)) (sites i A)) := ⟨_,(ordered _ _ A).symm⟩
    exact g.up (one I s).symm.subset _
  cover := by
    intro z g Y t
    have e : slice d s (base z) = z := by
      obtain ⟨k,a,b,x,_,rfl⟩ := member.mp g
      rw [foot,show k = s by omega]
      rfl
    exact reverse (lift_inside l) (singleton_subset_iff.mpr (floor_mem g))
      (t.up (by rw [map_singleton,e]) _)

lemma divide (l : slab Λ s (m+k) ⊆ Q) :
    slab Λ s m ⊆ Q ∧ slab Λ (s+m) k ⊆ Q := by
  rw [add,union_subset_iff] at l
  exact l

def bank (l : slab Λ s 2 ⊆ Q) : Placement (Register.bank d) Λ Q s 2 :=
  join (data (divide (m:=1) (k:=1) l).1) (data (divide (m:=1) (k:=1) l).2)

def depth : ℕ → ℕ
  | 0 => 1
  | k+1 => depth k + 2

def auxiliary (k : ℕ) (l : slab Λ s (depth k) ⊆ Q) :
    Placement (memory d k).layout Λ Q s (depth k) := by
  induction k with
  | zero => exact data l
  | succ k ih =>
    have h := divide (m:=depth k) (k:=2) l
    exact join (ih h.1) (bank h.2)


end Gibbs.Stack
