import Magnets.Flow.Update

/-! # A weighted change in the mean is bounded by the spent row -/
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

namespace Guard

lemma cost (g : Guard s a C L A B) (h : Tiny δ C) (u : k ∈ L)
    (v : Point s k K) (e : |t| ≤ δ) (l : i ∈ L.erase k) (p : Point s i P)
    (d : ¬ Near n i.val k.val) :
    exp (a*n) * |obs (A*tilt K t) P - obs A P| ≤ B i k / 2 := by
  have z := g.regular h u v e
  have q := gap_pos g.net v p
  have y := g.dom u (mem_erase.mp l).2 v p (fun x => ((mem_erase.mp l).1 x.symm).elim)
  rw [weight_sym,g.fund.sym k i] at y
  have b := g.fund.entry (mem_erase.mp l).2 u
  have w : exp (a*n) ≤ weight a i k :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (le_of_not_ge (mt nearby.mp d))) g.rate.le)
  have r : √(gap A K P) ≤ C :=
    (le_mul_of_one_le_left (sqrt_nonneg _) (weight_min g.rate.le i k)).trans (y.trans b)
  have f := h.pos
  have o := g.fund.pos i k
  rw [obs_change g.mass z,abs_mul,abs_neg,abs_div,abs_of_pos z,abs_of_nonneg q,
    ← sq_sqrt q]
  calc
    _ ≤ weight a i k * (|t| / ratio A K t * √(gap A K P)^2) :=
      mul_le_mul_of_nonneg_right w (by positivity)
    _ = |t| / ratio A K t * (weight a i k * √(gap A K P)) * √(gap A K P) := by ring
    _ ≤ 2*δ*B i k*C := mul_le_mul (mul_le_mul (g.dim h u v e) y
        (mul_nonneg (exp_pos _).le (sqrt_nonneg _)) (by positivity)) r
        (sqrt_nonneg _) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h.bound o]

lemma charge (g : Guard s a C L A B) (h : Tiny δ C) (u : k ∈ L)
    (v : Point s k K) (e : |t| ≤ δ) (l : i ∈ L.erase k) (p : Point s i P)
    (d : ¬ Near n i.val k.val) :
    exp (a*n) * |obs (A*tilt K t) P - obs A P| + row (L.erase k) (update δ B k) i ≤
      row L B i := by
  rw [add_comm]
  exact (add_le_add le_rfl (g.cost h u v e l p d)).trans (g.fund.spend h u i)

end Guard
end Magnets.Lee.Flow
