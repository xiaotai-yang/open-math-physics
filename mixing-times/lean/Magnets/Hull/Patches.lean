import Magnets.Hull.Tensor

/-! # Pulse products and positive mixtures supported in a patch -/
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
abbrev Doubled (Λ : Region 2) := Op (Bits Λ × Bits Λ)
variable {X Y Z : Doubled Λ}

def Local (s : Site 2 → ℝ) (δ : ℝ) (S : Region 2) (G : Op (Bits Λ)) :=
  ∃ U ⊆ S, Word s δ U G

def Two (s : Site 2 → ℝ) (δ : ℝ) (S : Region 2) (X : Doubled Λ) :=
  ∃ G H : Op (Bits Λ), Local s δ S G ∧ Local s δ S H ∧ X = G ⊗ₖ H

lemma Local.one : Local (Λ:=Λ) s δ S 1 := ⟨∅,empty_subset _,.nil⟩

lemma Local.real (g : Local s δ S G) : Plain G := by
  obtain ⟨_,_,w⟩ := g
  exact w.real

lemma Local.mul (g : Local s δ S G) (h : Local s δ T H) (d : Disjoint S T) :
    Local s δ (S ∪ T) (G*H) := by
  obtain ⟨U,l,v⟩ := g
  obtain ⟨V,m,w⟩ := h
  exact ⟨U ∪ V,union_subset_union l m,.pair v w ((d.mono_left l).mono_right m)⟩

lemma Two.one : Two (Λ:=Λ) s δ S 1 :=
  ⟨1,1,Local.one,Local.one,one_kronecker_one.symm⟩

lemma Two.tensor (p : Local s δ S G) (q : Local s δ S H) : Two s δ S (G ⊗ₖ H) :=
  ⟨_,_,p,q,rfl⟩

lemma Two.mul (p : Two s δ S X) (q : Two s δ T Y) (d : Disjoint S T) :
    Two s δ (S ∪ T) (X*Y) := by
  obtain ⟨G,H,g,h,rfl⟩ := p
  obtain ⟨P,Q,u,v,rfl⟩ := q
  rw [← mul_kronecker_mul]
  exact Two.tensor (g.mul u d) (h.mul v d)

lemma twin_mul (p : Cone (Two s δ S) X) (q : Cone (Two s δ T) Y) (d : Disjoint S T) :
    Cone (Two s δ (S ∪ T)) (X*Y) :=
  Cone.mul (fun _ _ v w => v.mul w d) p q

lemma allows_one (p : r ≤ 1) : Allows (Local (Λ:=Λ) s δ S) r 1 := by
  intro t e
  have k : 0 ≤ 1+t := by linarith only [(abs_le.mp (e.trans p)).1]
  simpa only [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul] using
    (Cone.gen (Local.one (Λ:=Λ) (S:=S) (s:=s) (δ:=δ))).scale k

lemma Point.allows (p : Point s i P) (e : r ≤ δ) : Allows (Local s δ {i.val}) r P :=
  fun _ a => .gen ⟨_,Subset.refl _,.atom p (a.trans e)⟩

end Magnets.Lee.Flow
