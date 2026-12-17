import Magnets.AxisOrder.Lattice
import Magnets.Contour.Barrier

/-! # Low-temperature magnetization barrier for a fully retained subcube -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open scoped ComplexOrder
namespace AxisOrder
variable {E' I L : Finset (Edge d)} {K g h u₀ q : ℝ}
  {i j : Λ} {A B U V : Op (Bits Λ)}

variable [Nonempty Λ]

variable {D : Energy (Bits Λ)} {r : Anisotropy} {a : Site d} {n : ℕ} {Q : Region d}

def cutoff (d : ℕ) := Contour.tolerance d / 2
def cold (d : ℕ) := 4*log (cutoff d)⁻¹
def ratio (d : ℕ) := min (1/2:ℝ) (cutoff d ^ budget d / (16 * budget d))

lemma cutoff_pos (d : ℕ) : 0 < cutoff d := half_pos (Contour.tolerance_pos d)

lemma cutoff_lt (d : ℕ) : cutoff d < 1 := by
  unfold cutoff;linarith [(Contour.tolerance_cost d).1]

lemma cold_pos (d : ℕ) : 0 < cold d :=
  mul_pos (by norm_num) (log_pos ((one_lt_inv₀ (cutoff_pos d)).mpr (cutoff_lt d)))

lemma ratio_pos (d : ℕ) : 0 < ratio d := by
  have := cutoff_pos d
  have := budget_pos d
  unfold ratio;positivity

def law (D : Energy (Bits Λ)) (s : Bits Λ) : ℝ := (D.gibbs.mat s s).re

omit [Nonempty Λ] in
lemma law_pos (D : Energy (Bits Λ)) (s : Bits Λ) : 0 ≤ law D s :=
  (Complex.nonneg_iff.mp D.gibbs.psd.diag_nonneg).1

omit [Nonempty Λ] in
lemma law_one (D : Energy (Bits Λ)) : ∑ s, law D s = 1 := by
  rw [show (∑ s, law D s) = (trace D.gibbs.mat).re from (Complex.re_sum ..).symm,
    State.trace_mat,Complex.one_re]

lemma law_event (D : Energy (Bits Λ)) (i : I ⊆ axial Q) :
    (∑ s, if I ⊆ Contour.walls Q (spin s) then law D s else 0) =
    (D.gibbs.mean (mask Λ I)).re := by
  rw [State.mean,mask,trace,Complex.re_sum]
  apply sum_congr rfl
  intro s _
  have k : I ⊆ Contour.walls Q (spin s) ↔ Walls I s :=
    ⟨fun h e m => (Contour.mem_walls.mp (h m)).2,
      fun h _ m => Contour.mem_walls.mpr ⟨i m,h _ m⟩⟩
  simp only [diag_apply,mul_diagonal,k,law]
  split <;> simp

lemma wall_law (p : E ⊆ axial Λ) (k : cold d ≤ K) (z : 0 ≤ g) (v : g ≤ ratio d * K)
    (m : D.mat = total Λ (interaction Λ E r K g)) (w : axial Q ⊆ E) :
    Contour.Small (law D) spin Q (Contour.tolerance d) := by
  have y := (cold_pos d).le.trans k
  have b : g ≤ K/2 := by
    have l := mul_le_mul_of_nonneg_right (min_le_left _ _ :
      ratio d ≤ (1:ℝ)/2) y
    exact (v.trans l).trans_eq (by ring)
  have h := (v.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) y))
  have t := budget_pos d
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  intro C i
  rw [law_event D i]
  refine (spin_walls p (i.trans w) m (cutoff_pos d) (cutoff_lt d).le k z b
    (by linarith only [h])).trans_eq ?_
  rw [cutoff,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem barrier (u : 2 ≤ d) (p : E ⊆ axial Λ) (k : cold d ≤ K)
    (z : 0 ≤ g) (v : g ≤ ratio d * K) (m : D.mat = total Λ (interaction Λ E r K g))
    (w : axial (cube a n) ⊆ E) :
    (∑ s, if Contour.balanced (cube a n) (spin s) then law D s else 0) ≤
    exp (-(Contour.area d n)/8) :=
  (wall_law p k z v m w).barrier u (law_pos D)

end AxisOrder
end Magnets
