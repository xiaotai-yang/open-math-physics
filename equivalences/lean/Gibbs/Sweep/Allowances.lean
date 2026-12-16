import Gibbs.Sweep.Errors

/-! # Choosing the tolerances before the layer is swept -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {f : Site 2 → ℝ} {τ : ℝ}
structure Allow (R : ℕ) (B τ η δ p θ : ℝ) : Prop where
  frac : 0 < p
  small : 0 < θ
  missed : p*(4*B) ≤ τ
  high : 4*θ ≤ τ*δ
  new : 4*θ*(2*R+1:ℝ)^2 ≤ τ*cost 2 R η

lemma allow (R : ℕ) (b : 0 < B) (z : 0 < τ) (e : 0 < η) (g : 0 < δ) :
    ∃ p θ, Allow R B τ η δ p θ := by
  have q := cost_pos 2 R e
  let m : ℝ := (2*R+1:ℝ)^2
  have t : 0 < m := by unfold m;positivity
  let θ := min (τ*δ/4) (τ*cost 2 R η/m/4)
  refine ⟨τ/(4*B),θ,by positivity,by unfold θ;positivity,?_,?_,?_⟩
  · exact (div_mul_cancel₀ _ (by positivity : (4:ℝ)*B ≠ 0)).le
  · exact (le_div_iff₀' (by norm_num : (0:ℝ)<4)).mp (min_le_left _ _)
  · exact (le_div_iff₀ t).mp
      ((le_div_iff₀' (by norm_num : (0:ℝ)<4)).mp (min_le_right _ _))

end Gibbs.Sweep
