import Gibbs.Stack.Height

/-! # A slab of consecutive copies of the original cube -/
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

def slab (Λ : Region d) (s m : ℕ) : Region (d+1) :=
  (Finset.Ico s (s+m)).biUnion (fun i => Λ.map (slice d i))

lemma member : z ∈ slab Λ s m ↔ ∃ i, s ≤ i ∧ i < s+m ∧ ∃ x ∈ Λ, lift i x = z := by
  simp only [slab,mem_biUnion,mem_Ico,mem_map,and_assoc]
  rfl

lemma one (Λ : Region d) (s : ℕ) : slab Λ s 1 = Λ.map (slice d s) := by
  ext z
  rw [member,mem_map]
  constructor
  · rintro ⟨i,a,b,x,t,e⟩
    have : i=s := by omega
    subst i
    exact ⟨x,t,e⟩
  rintro ⟨x,t,e⟩
  exact ⟨s,le_rfl,by omega,x,t,e⟩

lemma add (Λ : Region d) (s m k : ℕ) :
    slab Λ s (m+k) = slab Λ s m ∪ slab Λ (s+m) k := by
  ext z
  rw [mem_union,member,member,member]
  constructor
  · rintro ⟨i,a,b,w⟩
    rcases lt_or_ge i (s+m) with h|h
    · exact Or.inl ⟨i,a,h,w⟩
    exact Or.inr ⟨i,h,by omega,w⟩
  rintro (⟨i,a,b,w⟩|⟨i,a,b,w⟩) <;> exact ⟨i,by omega,by omega,w⟩

lemma height_mem (h : z ∈ slab Λ s m) : (s:ℤ) ≤ z 0 ∧ z 0 < (s:ℤ)+m := by
  obtain ⟨i,a,b,x,_,rfl⟩ := member.mp h
  rw [height];omega

lemma disjoint (Λ : Region d) (h : s+m ≤ k) :
    Disjoint (slab Λ s m) (slab Λ k r) := by
  apply disjoint_left.mpr
  intro z l g
  have := height_mem l
  have := height_mem g
  omega

lemma sub (h : s+m ≤ n) : slab Λ s m ⊆ slab Λ 0 n := by
  intro z t
  obtain ⟨i,a,b,w⟩ := member.mp t
  exact member.mpr ⟨i,Nat.zero_le _,by omega,w⟩


end Gibbs.Stack
