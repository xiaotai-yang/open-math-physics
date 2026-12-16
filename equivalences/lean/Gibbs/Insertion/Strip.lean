import Gibbs.Insertion.Barrier

/-! # Interior disks fit on the two sides of the midpoint -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
variable {f : ℂ → ℂ} {ρ β l₀ τ : ℝ}

def rim (t : ℝ) := min t (1/2-t)
def band := Set.Icc (0:ℝ) (1/2)

lemma rim_range (h : u ∈ band) : 0 ≤ rim u ∧ rim u ≤ 1/4 := by
  constructor
  · exact le_min h.1 (sub_nonneg.mpr h.2)
  · unfold rim
    rcases le_total u (1/4) with v|v
    · exact (min_le_left _ _).trans v
    · exact (min_le_right _ _).trans (by linarith)

lemma rim_neg (u : ℝ) : rim (1/2-u) = rim u := by
  rw [rim,sub_sub_cancel,min_comm]
  rfl

lemma rim_sign (u : ℝ) :
    ∃ t : ℝ, |t| = 1 ∧ ∀ x, rim (u+t*x) ≤ rim u+x := by
  rcases le_total u (1/2-u) with h|h
  · exact ⟨1,abs_one,fun x => by
      rw [one_mul,rim,rim,min_eq_left h]
      exact min_le_left _ _⟩
  · refine ⟨-1,by norm_num,fun x => ?_⟩
    rw [rim,rim,min_eq_right h]
    apply (min_le_right _ _).trans
    exact le_of_eq (by ring)

lemma inside (_j : x ∈ band) (h : |y| ≤ rim x) : x+y ∈ band := by
  have l := le_trans h (min_le_left x (1/2-x))
  have r := le_trans h (min_le_right x (1/2-x))
  exact ⟨by linarith [neg_le_abs y],by linarith [le_abs_self y]⟩

lemma fit (p : 0 < M) (h : x ∈ band) (j : M⁻¹ ≤ rim x)
    (i : ρ ≤ 1/4) (t : 0 ≤ ρ) :
    0 ≤ step M (rim x) ∧ step M (rim x) ≤ 1 ∧ step M (rim x)*ρ ≤ rim x := by
  obtain ⟨y,z⟩ := rim_range h
  unfold step
  exact ⟨by positivity,by linarith,by nlinarith⟩

end Gibbs.Insertion

