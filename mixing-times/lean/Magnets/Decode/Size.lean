import Magnets.Decode.Circuit

/-! # The support cost of a circuit is independent of the square size -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

def expansion (d r m : ℕ) := 1+(2*r+1)^d*m

lemma Cells.touched (c : Cells Λ Q) (I : Region d) :
    ∃ J : Region d, J.card ≤ I.card ∧ ∀ x ∈ Q, ¬Disjoint I (c.part x) → x ∈ J := by
  let J := Q.filter (fun x => ¬Disjoint I (c.part x))
  have e (x : Site d) (i : x ∈ J) : ∃ y, y ∈ I ∧ y ∈ c.part x :=
    not_disjoint_iff.mp (mem_filter.mp i).2
  choose! f h k using e
  refine ⟨J,card_le_card_of_injOn f (fun _ m => h _ m) ?_,fun _ t m => mem_filter.mpr ⟨t,m⟩⟩
  intro x i y j g
  by_contra p
  exact disjoint_left.mp (c.disjoint x (mem_filter.mp i).1 y (mem_filter.mp j).1 p)
    (k x i) (g.symm ▸ k y j)

lemma Circuit.expands (p : Circuit c X r u) (h : ∀ x ∈ Q, (c.part x).card ≤ M) :
    Expands u (expansion d r M) := by
  intro I t A k
  obtain ⟨J,i,j⟩ := c.touched I
  refine ⟨_,union_subset t (c.inside hood_sub),?_,p.growth k j⟩
  exact (card_union_le _ _).trans ((Nat.add_le_add_left
    ((c.size h hood_sub).trans (Nat.mul_le_mul_right _
      ((hood_card Q J r).trans (Nat.mul_le_mul_right _ i)))) _).trans_eq
        (by unfold expansion; ring))

end Chiral
end Magnets
