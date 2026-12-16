import Gibbs.Watch.Prepare

/-! # Two squares and a buffer with a fixed aspect ratio -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Watch
open CkgGap Double Rotation Threshold LocalAverage Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B Y Z P : Op μ} {ρ σ τ : State μ}
  {R r s n ℓ : ℕ} {H : Sample 2} {F : Family 2} {Λ I S Q T : Region 2}
  {J c C b θ ε δ γ v t u a M L η : ℝ} {x y z : Site 2} {U V : Op H.Space}
variable {f : Site 2 → Op H.Space} {w m K L' : ℕ}
open LevelExclusion

def ratio (R : ℕ) := 2 + Sweep.stop R
def pad (R : ℕ) := 2 + Sweep.buffer R

lemma ratio_pos (R : ℕ) : 0 < ratio R := by unfold ratio;omega

lemma scale (l : 0 < r) (K : ℕ) : vol 2 (K*r) ≤ vol 2 K*(r:ℝ)^2 := by
  rw [vol,vol,←mul_pow]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  linarith [show 1 ≤ (r:ℝ) by exact_mod_cast l]

lemma enclosure (x : Site 2) (Λ : Region 2) (r k : ℕ) :
    hood Λ (patch Λ (2*r) x) (k*r) ⊆ patch Λ ((2+k)*r) x := by
  rw [add_mul]
  exact double_hood le_rfl

lemma region (x : Site 2) (Λ : Region 2) (R r : ℕ) :
    Sweep.level Λ (patch Λ (2*r) x) R r r ⊆ ball x (ratio R*r) := by
  rw [Sweep.final_level]
  intro z i
  exact mem_ball.mpr (near_patch.mp (enclosure _ _ _ _ i)).2

lemma captured {σ : State H.Space} (q : 0 < C) (p : 0 < δ) (m : Q ⊆ ball x r)
    (v : Probe H s η f) (u : wt σ (block r f x) ≤ 2*a) :
    Q.card*δ+C*SpatialGradient.signal f Q σ ≤ (δ+C*(2*a))*vol 2 r := by
  have c : (Q.card:ℝ) ≤ vol 2 r :=
    (Nat.cast_le.mpr (card_le_card m)).trans_eq (volume _ _)
  rw [wt_block,av,div_le_iff₀ (vol_pos _ _)] at u
  have e : SpatialGradient.signal f Q σ ≤ 2*a*vol 2 r :=
    (sum_le_sum_of_subset_of_nonneg m fun y _ _ => v.positive σ y).trans u
  exact (add_le_add (mul_le_mul_of_nonneg_right c p.le)
    (mul_le_mul_of_nonneg_left e q.le)).trans_eq (by ring)

end Gibbs.Watch
