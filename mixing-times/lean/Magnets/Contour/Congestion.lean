import Magnets.Contour.Projection

/-! # A linear bound by counting the possible origins of a crossing -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

def decode (e : Edge d) (i : Fin d) (p : Site d × ℤ) : Edge d :=
  (fun j => if j.val < i.val then p.1 j else if j = i then p.2 else e.1 j,
   fun j => if j.val < i.val then e.1 j else p.1 j)

lemma recover (h : Inline i (mix x y i.val) e.1) :
    decode e i (mix y x i.val, x i) = (x,y) := by
  apply Prod.ext <;> funext j
  · by_cases t : j.val < i.val
    · simp only [decode,mix,if_pos t]
    by_cases u : j = i
    · simp only [decode,if_neg t,if_pos u];rw [u]
    have k := h j u
    simp only [mix,if_neg t] at k
    simp only [decode,if_neg t,if_neg u,k]
  by_cases t : j.val < i.val
  · have k := h j (by omega)
    simp only [mix,if_pos t] at k
    simp only [decode,if_pos t,k]
  simp only [decode,mix,if_neg t]

def users (a : Site d) (n : ℕ) (e : Edge d) :=
  univ.biUnion fun i : Fin d =>
    ((cube a n ×ˢ Icc (a i) (a i+n)).image (decode e i))

lemma users_bound (a : Site d) (n : ℕ) (e : Edge d) :
    (users a n e).card ≤ d * ((cube a n).card * (n+1)) := by
  conv_rhs => lhs; rw [←card_fin d]
  apply card_biUnion_le_card_mul
  intro i _
  apply card_image_le.trans
  rw [card_product,Int.card_Icc,show (a i + (n:ℤ) + 1 - a i).toNat = n+1 by omega]

lemma route_cover (a : Site d) (n : ℕ) (σ : Site d → Bool) (b : Bool) :
    side (cube a n) σ b ×ˢ side (cube a n) σ (!b) ⊆
      (walls (cube a n) σ).biUnion (users a n) := by
  rintro ⟨x,y⟩ m
  obtain ⟨i,j⟩ := mem_product.mp m
  obtain ⟨u,v⟩ := mem_filter.mp i
  obtain ⟨w,z⟩ := mem_filter.mp j
  have p : σ x ≠ σ y := by
    change σ x ≠ b at v
    change σ y ≠ (!b) at z
    revert v z
    cases σ x <;> cases σ y <;> cases b <;> decide
  obtain ⟨k,e,h,o⟩ := route u w p
  exact mem_biUnion.mpr ⟨e,h,mem_biUnion.mpr ⟨k,mem_univ _,mem_image.mpr
    ⟨_,mem_product.mpr ⟨mix_in w u _,mem_Icc.mpr (mem_cube.mp u k)⟩,recover o⟩⟩⟩

theorem linear (a : Site d) (n : ℕ) (σ : Site d → Bool) :
    minority (cube a n) σ ≤ 2*d*(n+1)*(walls (cube a n) σ).card := by
  obtain ⟨b,h⟩ := minor_color (cube a n) σ
  have c := (card_le_card (route_cover a n σ b)).trans
    (card_biUnion_le_card_mul _ _ _ fun e _ => users_bound a n e)
  rw [card_product,h] at c
  have w := total_sides (cube a n) σ b
  have l := minority_le (cube a n) σ (!b)
  have p : 0 < (cube a n).card := by rw [cube_card];positivity
  apply Nat.le_of_mul_le_mul_right _ p
  have m : (cube a n).card ≤ 2 * (side (cube a n) σ (!b)).card := by omega
  exact (Nat.mul_le_mul_left _ m).trans (by linarith only [c])

end Contour
end Magnets
