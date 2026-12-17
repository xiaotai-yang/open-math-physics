import Magnets.Contour.Marks

/-! # Exponential count for rooted minimal cuts in every fixed dimension -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

variable {S₀ Γ Δ : Finset (Finset (Edge d))}

def marks (Λ : Region d) (C : Finset (Edge d)) :=
  ((axial Λ \ around C).powerset).image fun M => C ∪ M

lemma marking (h : M ∈ marks Λ C) : Marked C M := by
  obtain ⟨A,m,rfl⟩ := mem_image.mp h
  refine ⟨subset_union_left,?_⟩
  intro i p
  obtain ⟨k,j⟩ := mem_inter.mp p
  exact (mem_union.mp k).resolve_right fun t => (mem_sdiff.mp (mem_powerset.mp m t)).2 j

lemma marked_inside (p : Minimal Λ C) : marks Λ C ⊆ (axial Λ).powerset := by
  intro M h
  obtain ⟨A,m,rfl⟩ := mem_image.mp h
  exact mem_powerset.mpr (union_subset p.sub ((mem_powerset.mp m).trans sdiff_subset))

lemma marked_size (p : Minimal Λ C) :
    2^(axial Λ).card ≤ (marks Λ C).card * 2^(C.card*stencil d) := by
  have v (A : Finset (Edge d)) (m : A ∈ (axial Λ \ around C).powerset) :
      (C ∪ A) \ around C = A := by
    ext e
    rw [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left fun k => h.2 (around_root C p.sub k),
      fun k => ⟨.inr k,(mem_sdiff.mp (mem_powerset.mp m k)).2⟩⟩
  have j : Set.InjOn (fun A => C ∪ A) (axial Λ \ around C).powerset := by
    intro A m B n h
    exact (v A m).symm.trans ((congrArg (fun U => U \ around C) h).trans (v B n))
  rw [marks,card_image_of_injOn j,card_powerset,←pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  exact (card_sdiff_add_card_inter _ _).symm.le.trans
    (Nat.add_le_add_left ((card_le_card inter_subset_right).trans (around_size C)) _)

theorem rooted (p : ∀ C ∈ Γ, Minimal (cube a n) C) (h : ∀ C ∈ Γ, C.card = k)
    (r : ∀ C ∈ Γ, e ∈ C) : Γ.card ≤ 2^(k*stencil d) := by
  let Λ := cube a n
  have j : (Γ : Set (Finset (Edge d))).PairwiseDisjoint (marks Λ) := by
    intro C c D f u
    exact disjoint_left.mpr fun _ i y => u ((p C c).unique (p D f) (marking i) (marking y)
      ⟨e,mem_inter.mpr ⟨r C c,r D f⟩⟩)
  have t : (∑ C ∈ Γ, (marks Λ C).card) ≤ 2^(axial Λ).card := by
    rw [←card_biUnion j,←card_powerset]
    exact card_le_card (biUnion_subset.mpr fun C m => marked_inside (p C m))
  apply Nat.le_of_mul_le_mul_right (c:=2^(axial Λ).card) _ (by positivity)
  calc
    _ = ∑ _C ∈ Γ, 2^(axial Λ).card := (sum_const_nat (by intros;rfl)).symm
    _ ≤ ∑ C ∈ Γ, (marks Λ C).card * 2^(k*stencil d) := by
      refine sum_le_sum fun C v => ?_
      rw [← h C v]
      exact marked_size (p C v)
    _ ≤ _ := by rw [←sum_mul,mul_comm (2^(k*stencil d))];exact Nat.mul_le_mul_right _ t

lemma contours (p : ∀ C ∈ Γ, Minimal (cube a n) C)
    (h : ∀ C ∈ Γ, C.card = k) :
    Γ.card ≤ (axial (cube a n)).card * (2^stencil d)^k := by
  let H := fun e => Γ.filter fun C => e ∈ C
  have q : Γ ⊆ (axial (cube a n)).biUnion H := by
    intro C g
    obtain ⟨e,r⟩ := (p _ g).1
    exact mem_biUnion.mpr ⟨e,(p _ g).sub r,mem_filter.mpr ⟨g,r⟩⟩
  rw [← pow_mul,Nat.mul_comm (stencil d)]
  refine (card_le_card q).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro e _
  exact rooted (e:=e) (fun C m => p C (mem_filter.mp m).1)
    (fun C m => h C (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)

end Contour
end Magnets
