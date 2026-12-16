import Gibbs.Pairs.Edge

/-! # Pairing the two idle slabs by a vertical translation -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pairs
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {ρ : State μ} {τ : State ι} {σ : State κ}
  {f g : Op ι →⋆ₐ[ℂ] Op μ} {u v : K.sites} {w : Site (d+1)}

def shift (z : Site (d+1)) : Site (d+1) :=
  fun i => z i + if i = 0 then (Stack.width d : ℤ) else 0

lemma shift_injective : Function.Injective (shift (d:=d)) := by
  intro a b h
  funext i
  exact add_right_cancel (congrFun h i : a i + _ = b i + _)

lemma nearby (z : Site (d+1)) : Near (Stack.width d) z (shift z) := by
  intro i
  simp only [shift]
  split_ifs <;> omega

lemma shift_lift (x : Site d) (s : ℕ) :
    shift (Stack.lift s x) = Stack.lift (s+Stack.width d) x := by
  funext i
  cases i using Fin.cases with
  | zero => simp [shift]
  | succ i => simp [shift,Stack.lift]

lemma lands (h : z ∈ Src H) : shift z ∈ Dst H := by
  obtain ⟨k,a,b,x,l,rfl⟩ := member.mp h
  rw [shift_lift]
  exact member.mpr ⟨k+Stack.width d,by omega,by omega,x,l,rfl⟩

lemma separate (h : z ∈ Src H) (j : w ∈ Src H) : z ≠ shift w :=
  fun e => disjoint_left.mp (Stack.disjoint (r:=Stack.width d) H.sites le_rfl) (e ▸ h) (lands j)

def dest (l : Layers H K) (h : u.val ∈ Src H) : K.sites := ⟨shift u.val,l.dst (lands h)⟩

lemma distinct (l : Layers H K) (h : u.val ∈ Src H) : u ≠ dest l h :=
  fun e => separate h h (congrArg Subtype.val e)

end Gibbs.Pairs
