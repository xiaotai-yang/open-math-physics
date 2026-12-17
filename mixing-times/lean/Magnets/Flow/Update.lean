import Magnets.Flow.Guard

/-! # A small pulse preserves the weighted estimate -/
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

lemma regular (g : Guard s a C L A B) (h : Tiny δ C) (u : k ∈ L)
    (v : Point s k K) (e : |t| ≤ δ) : 0 < ratio A K t :=
  lt_of_lt_of_le (by norm_num) (g.half h u v e)

lemma increment (g : Guard s a C L A B) (h : Tiny δ C) (u : k ∈ L)
    (v : Point s k K) (e : |t| ≤ δ) (l : i ∈ L.erase k) (m : j ∈ L.erase k)
    (p : Point s i P) (q : Point s j Q) :
    weight a i j * (|t| / ratio A K t * √(gap A K P) * √(gap A K Q)) ≤
      2*δ*B i k*B k j := by
  have x := g.dom u (mem_erase.mp l).2 v p (fun z => ((mem_erase.mp l).1 z.symm).elim)
  have y := g.dom u (mem_erase.mp m).2 v q (fun z => ((mem_erase.mp m).1 z.symm).elim)
  rw [weight_sym,g.fund.sym k i] at x
  have r := g.regular h u v e
  have t₀ := h.pos
  have s₀ := g.fund.pos i k
  have z : 0 ≤ weight a k j := (exp_pos _).le
  calc
    _ ≤ weight a i k * weight a k j *
        (|t| / ratio A K t * √(gap A K P) * √(gap A K Q)) :=
      mul_le_mul_of_nonneg_right (triangle g.rate.le i j k) (by positivity)
    _ = |t| / ratio A K t * (weight a i k * √(gap A K P)) *
        (weight a k j * √(gap A K Q)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (g.dim h u v e) x
      (mul_nonneg (exp_pos _).le (sqrt_nonneg _)) (by positivity)) y
        (by positivity) (by positivity)

theorem next (g : Guard s a C L A B) (h : Tiny δ C) (u : k ∈ L)
    (v : Point s k K) (e : |t| ≤ δ) :
    Guard s a C (L.erase k) (A*tilt K t) (update δ B k) := by
  have z := g.regular h u v e
  refine ⟨g.net.mul (v.pulse g.net.signs t),?_,g.rate,g.fund.remove h u,?_⟩
  · rw [Flow.mass g.mass];exact mul_pos g.mass z
  intro i l j m P Q p q d
  apply (mul_le_mul_of_nonneg_left (change g.net g.mass z p q v)
    (show 0 ≤ weight a i j from (exp_pos _).le)).trans
  rw [mul_add]
  exact add_le_add (g.dom (mem_erase.mp l).2 (mem_erase.mp m).2 p q d)
    (g.increment h u v e l m p q)

end Guard
end Magnets.Lee.Flow
