import Magnets.Four.Unit

/-! # A uniform response bound in terms of imaginary-time correlations -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {p q : Direction} {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward
variable {a : Aligned D R J E j s} {i l : Λ} {b δ : ℝ}

def Window (D : Energy (Bits Λ)) (s : Site 2 → ℝ) (x y : Λ) (b : ℝ) :=
  ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → |corr D s x y t| ≤ b

lemma Window.g_bound (h : Window D s x y b) (p : 0 ≤ u) (q : 0 ≤ v) (e : u+v = 1) :
    |g D.Z s (D.power (-u)) (D.power (-v)) x y| ≤ b := by
  rw [corr_eq _ _ e]
  exact h _ ⟨q,by linarith⟩

lemma Window.extend (h : Window D s x y b) (k : b ≤ δ) : Window D s x y δ :=
  fun t ht => (h t ht).trans k

theorem Aligned.response (a : Aligned D R J E j s)
    (h : 0 < δ) (k : δ ≤ 1) (p : 0 < b)
    (xy : Window D s x y b)
    (xi : Window D s x i (δ^2)) (xl : Window D s x l (δ^2))
    (yi : Window D s y i b) (yl : Window D s y l b)
    (a₁ : 0 ≤ u) (a₂ : 0 ≤ v) (a₃ : 0 ≤ t) (e : u+v+t = 1) :
    |Lee.response D.Z (D.power (-u)) (D.power (-v)) (D.power (-t))
      (plus s x) (minus s y) (dot i l)| ≤ 22*δ*b := by
  have eq : -u + -v + -t = -1 := by linarith
  have d : Circle s D.Z (D.power (-u)) (D.power (-v)) (D.power (-t)) :=
    ⟨a.layer a₁,a.layer a₂,a.layer a₃,by rw [Energy.power_mul,Energy.power_mul,eq,av_unit]⟩
  apply d.bound h k p
  · rw [Energy.power_mul,← neg_add]
    exact xy.g_bound (add_nonneg a₃ a₁) a₂ (by linarith)
  · rw [Energy.power_mul,Energy.power_mul,eq]
    simpa only [corr,sub_zero,neg_zero,Energy.power_zero] using
      a.corr_unit i l (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)
  · rw [Energy.power_mul,← neg_add]
    exact xi.g_bound a₁ (add_nonneg a₂ a₃) (by linarith)
  · rw [Energy.power_mul,← neg_add]
    exact xl.g_bound a₁ (add_nonneg a₂ a₃) (by linarith)
  · rw [Energy.power_mul,← neg_add]
    exact yi.g_bound (add_nonneg a₁ a₂) a₃ e
  · rw [Energy.power_mul,← neg_add]
    exact yl.g_bound (add_nonneg a₁ a₂) a₃ e

end Magnets.Lee
