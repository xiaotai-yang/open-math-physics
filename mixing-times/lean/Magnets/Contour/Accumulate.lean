import Magnets.Contour.Cost

/-! # Summing the costs over shapes and sizes -/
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

variable {p α B₀ : ℝ}
variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {s : Ω → Site d → Bool}

lemma axial_count (Λ : Region d) : (axial Λ).card ≤ Λ.card*d := by
  let s := Λ ×ˢ (univ : Finset (Fin d))
  have h : axial Λ ⊆ s.image (fun x => (x.1,step x.1 x.2)) := by
    intro e m
    obtain ⟨⟨l,_⟩,i,j⟩ := mem_axial.mp m
    exact mem_image.mpr ⟨(e.1,i),mem_product.mpr ⟨l,mem_univ _⟩,Prod.ext rfl j.symm⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp [s]))

def bill (n : ℕ) (p : ℝ) (C : Finset (Edge d)) := extra d n C.card * p^C.card

lemma same_size (r : 0 ≤ p) (n k : ℕ) (a : Site d) :
    (∑ C ∈ pool (cube a n) with C.card = k, bill n p C) ≤
    (axial (cube a n)).card * (growth d * p)^k / (n+1:ℝ) := by
  let Γ := (pool (cube a n)).filter (fun C => C.card = k)
  have h (C) (m : C ∈ Γ) := (mem_filter.mp m).2
  have v := contours (a:=a) (n:=n) (fun _ m => in_pool.mp (mem_filter.mp m).1) h
  have t : (Γ.card:ℝ) ≤ (axial (cube a n)).card * ((2:ℝ)^stencil d)^k := by exact_mod_cast v
  have w := sum_le_card_nsmul Γ (bill n p) (extra d n k * p^k) (fun C m => by rw [bill,h C m])
  rw [nsmul_eq_mul] at w
  have l := extra_pos d n k
  apply w.trans
  refine le_trans (mul_le_mul t
    (mul_le_mul_of_nonneg_right (extra_bound d n k) (pow_nonneg r k))
    (mul_nonneg l (pow_nonneg r k)) (by positivity)) ?_
  rw [growth,mul_pow,mul_pow]
  exact le_of_eq (by ring)

lemma total_cost (a : Site d) (n : ℕ) :
    ∑ C ∈ pool (cube a n), bill n (tolerance d) C ≤
      (cube a n).card / (8*((n:ℝ)+1)) := by
  have r := (tolerance_pos d).le
  let Λ := cube a n
  let R := growth d * tolerance d
  have l : ∀ C ∈ pool Λ, C.card ∈ Ico 1 ((axial Λ).card+1) := by
    intro C m
    have h := in_pool.mp m
    exact mem_Ico.mpr ⟨card_pos.mpr h.1,Nat.lt_succ_of_le (card_le_card h.sub)⟩
  rw [←sum_fiberwise_of_maps_to l]
  refine le_trans (sum_le_sum fun k _ => same_size r n k a) ?_
  rw [←Finset.sum_div,←mul_sum]
  have v : ∑ i ∈ Ico 1 ((axial Λ).card+1), R^i ≤ 2*R :=
    series (mul_nonneg (growth_pos d).le r) (tolerance_cost d).2.1 _
  have e : ((axial Λ).card:ℝ) ≤ Λ.card * (d:ℝ) := by exact_mod_cast axial_count Λ
  have u := mul_le_mul e v (sum_nonneg fun _ _ => pow_nonneg
    (show 0 ≤ R from mul_nonneg (growth_pos d).le r) _) (by positivity)
  apply (div_le_div_of_nonneg_right u (by positivity : 0 ≤ (n:ℝ)+1)).trans
  rw [mul_assoc]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tolerance_cost d).2.2 (Nat.cast_nonneg Λ.card))
    (by positivity)).trans_eq (by change _ = (Λ.card:ℝ) / _; rw [div_mul_eq_div_div];ring)

end Contour
end Magnets
