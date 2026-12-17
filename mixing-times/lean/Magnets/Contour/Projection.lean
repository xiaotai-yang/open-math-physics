import Magnets.Contour.Routes

/-!
# A polynomial bound in the number of walls
In dimension at least two, if fewer than one side length of edges are
cut, there is a clean coordinate in every direction. Taking coordinate
paths in both orders puts the exceptional spins in a small product set.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

def coords (C : Finset (Edge d)) (i : Fin d) := C.image (fun e => e.1 i)

lemma clean (a : Site d) (h : C.card < n+1) :
    ∃ y ∈ cube a n, ∀ i, y i ∉ coords C i := by
  have l (i : Fin d) : ∃ z ∈ Icc (a i) (a i + ↑n), z ∉ coords C i := by
    apply exists_mem_notMem_of_card_lt_card
    rw [Int.card_Icc]
    apply lt_of_le_of_lt card_image_le
    omega
  choose y m k using l
  exact ⟨y,mem_cube.mpr fun i => mem_Icc.mp (m i),k⟩

lemma projected (u : 2 ≤ d) (l : x ∈ cube a n) (h : y ∈ cube a n)
    (c : ∀ i, y i ∉ coords (walls (cube a n) σ) i) (p : σ x ≠ σ y) (k : Fin d) :
    x k ∈ coords (walls (cube a n) σ) k := by
  obtain ⟨i,e,b,r⟩ := route l h p
  obtain ⟨j,f,t,s⟩ := route h l (Ne.symm p)
  have lo (z : Fin d) : ¬z.val < i.val := by
    intro m
    have q := r z (by omega)
    rw [mix,if_pos m] at q
    exact c z (mem_image.mpr ⟨e,b,q.symm⟩)
  have hi (z : Fin d) : ¬j.val < z.val := by
    intro m
    have q := s z (by omega)
    rw [mix,if_neg (by omega : ¬z.val < j.val)] at q
    exact c z (mem_image.mpr ⟨f,t,q.symm⟩)
  by_cases m : i = k
  · have h₀ : ¬0 < i.val := lo ⟨0,by omega⟩
    have h₁ : ¬j.val < 1 := hi ⟨1,by omega⟩
    have q := s k (by omega)
    rw [mix,if_pos (by omega : k.val < j.val)] at q
    exact mem_image.mpr ⟨f,t,q.symm⟩
  have q := r k (Ne.symm m)
  rw [mix,if_neg (lo k)] at q
  exact mem_image.mpr ⟨e,b,q.symm⟩

theorem polynomial (u : 2 ≤ d) (a : Site d) (n : ℕ) (σ : Site d → Bool) :
    minority (cube a n) σ ≤ (walls (cube a n) σ).card^d := by
  let C := walls (cube a n) σ
  rcases lt_or_ge C.card (n+1) with h|h
  · obtain ⟨y,l,w⟩ := clean a h
    have k : side (cube a n) σ (σ y) ⊆ Fintype.piFinset (coords C) := by
      intro x m
      exact Fintype.mem_piFinset.mpr (projected u (mem_filter.mp m).1 l w (mem_filter.mp m).2)
    refine ((minority_le _ _ _).trans (card_le_card k)).trans ?_
    rw [Fintype.card_piFinset]
    exact (prod_le_prod (g:=fun _ => C.card) (fun _ _ => Nat.zero_le _)
      (fun _ _ => card_image_le)).trans_eq (by rw [prod_const,card_fin])
  refine ((minority_le _ _ true).trans (card_le_card (filter_subset _ _))).trans ?_
  rw [cube_card]
  exact Nat.pow_le_pow_left h d

end Contour
end Magnets
