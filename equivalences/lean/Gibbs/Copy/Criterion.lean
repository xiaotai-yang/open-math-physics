import Gibbs.Copy.Accuracy

/-! # Local equilibrium reduced to filtered words, with explicit uniform parameters -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open Ordered Regularization
namespace Copy

variable {d R n : ℕ} {Λ S : Region d} {a b c p x z J M δ α₀ : ℝ}
open CkgGap Double
variable {H : Energy (Bits Λ)} {D : Interaction d} {Z : Op (Bits Λ)}

def slopeRate (a : ℝ) := 4*a+8
def wordRate (a : ℝ) := 2*slopeRate a+4
def threshold (d R : ℕ) (J a c : ℝ) :=
  max (max 1 (wordRate a)) (max (coefficient+6) (120*allowance (scale d R J) c))

theorem criterion {E : ℝ}
    (a₀ : 0 ≤ a) (c₀ : 0 ≤ c) (b : threshold d R J a c ≤ n)
    (i : S ⊆ Λ) (k : S.card ≤ n)
    (h : H.mat = total Λ D) (r : RangeOn Λ D R) (inc : Incident Λ D J) (j : 0 ≤ J)
    (v : trace (Zᴴ*Z) = 1) (o : E ≤ noise c n)
    (f : Filters H Z S (budget c n) (sqrt E * budget c n) (rate (wordRate a) n)) :
    Comparison H Z v i (exp (-a*n)) := by
  simp only [threshold,max_le_iff] at b
  obtain ⟨⟨b₁,b₂⟩,b₃,b₄⟩ := b
  have q : sqrt E * budget c n ≤ sqrt (noise c n)*budget c n :=
    mul_le_mul_of_nonneg_right (sqrt_le_sqrt o) (exp_nonneg _)
  have z : 0 ≤ budget c n := exp_nonneg _
  have n₀ := Nat.cast_nonneg (α := ℝ) n
  have w : 0 ≤ slopeRate a+1 := by unfold slopeRate; positivity
  have e := defect_bound b₁ b₄ (show 2*(slopeRate a+1) ≤ wordRate a by
    unfold wordRate; linarith) b₂ le_rfl q le_rfl
  have l := local_comparison v f z (mul_nonneg (sqrt_nonneg _) z) (rate_pos _ _).le i k
    h r inc j (noise_pos c n) (small_noise c₀ n) (width_large c₀ k b₁)
    (rate_pos _ _) (rate_one w n₀) (rate_pos _ _) e
  have f₁ : 4*(a+1)+1 ≤ slopeRate a := by unfold slopeRate; linarith
  have f₂ : a+5 ≤ wordRate a := by unfold wordRate slopeRate; linarith
  obtain ⟨K,t,u⟩ := l
  exact ⟨K,t,u.relax (amount_bound f₁ f₂ b₃ b₂ c₀ le_rfl q le_rfl)⟩

end Copy
end Gibbs
