import Magnets.Flow.Spend

/-! # The change of a distant one-site partition ratio -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)

lemma log_ratio (u : 0 < z) (v : 1/2 ≤ w) (d : z-w ≤ r/2) (p : 0 ≤ r) :
    log z - log w ≤ r := by
  have k : 0 < w := by linarith
  rw [← log_div u.ne' k.ne']
  apply (log_le_sub_one_of_pos (div_pos u k)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ k]
  linarith only [d,mul_le_mul_of_nonneg_left v p]

namespace Guard

lemma log_step (g : Guard s a C L A B) (h : Tiny δ C) (u : i ∈ L)
    (p : Point s i P) (e : |t| ≤ δ) :
    log (value (A*tilt P t)) = log (value A) + log (ratio A P t) := by
  rw [Flow.mass g.mass,log_mul g.mass.ne' (g.regular h u p e).ne']

lemma log_remote (g : Guard s a C L A B) (h : Tiny δ C) (w : Word s δ S G) (l : Free L S)
    (u : i ∈ unused L S) (p : Point s i P) (e : |t| ≤ δ) (d : ∀ y ∈ S, ¬ Near n i.val y) :
    log (value (A*G*tilt P t)) - log (value (A*G)) -
      (log (value (A*tilt P t)) - log (value A)) ≤ exp (-a*n) := by
  obtain ⟨_,b⟩ := g.play h w l
  have j := (mem_unused.mp u).1
  rw [b.log_step h u p e,g.log_step h j p e,add_sub_cancel_left,add_sub_cancel_left]
  refine log_ratio (b.regular h u p e) (g.half h j p e) ?_ (exp_pos _).le
  rw [ratio,ratio,add_sub_add_left_eq_sub,← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul e (g.remote h w l u p d) (abs_nonneg _) h.pos.le).trans
  linarith only [mul_le_mul_of_nonneg_right h.bound (exp_pos (-a*n)).le,exp_pos (-a*n)]

end Guard
end Magnets.Lee.Flow
