import Gibbs.Potential.Width
import Gibbs.Tiling.Theorem

/-! # Finding a small increment of a finite sequence -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
lemma small_step (z : 0 < r) (f : ℕ → ℝ) (a : 0 ≤ f 0)
    (b : f r ≤ 3*(r:ℝ)^2) : ∃ n < r, f (n+1) - f n ≤ 4*r := by
  by_contra! e
  have h (i : ℕ) (u : i ≤ r) : i * (4*(r:ℝ)) ≤ f i := by
    induction i with
    | zero => simpa using a
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [e i u,ih (Nat.le_of_succ_le u)]
  linarith only [h r le_rfl,b,show 0 < (r:ℝ)^2 by positivity]

def metric (P : Region 2 → ℝ) (f : Site 2 → ℝ) (B θ : ℝ) (S : Region 2) :=
  S.card/B + (P S + ∑ x ∈ S, f x)/θ

lemma upper {P : Region 2 → ℝ} {f : Site 2 → ℝ} (b : 0 < B) (t : 0 < θ)
    (k : (W.card:ℝ) ≤ B*r^2) (v : P W ≤ θ*r^2) (g : ∑ x ∈ W, f x ≤ θ*r^2) :
    metric P f B θ W ≤ 3*(r:ℝ)^2 := by
  have a : (W.card:ℝ)/B ≤ r^2 := (div_le_iff₀' b).mpr k
  have d : (P W + ∑ x ∈ W, f x)/θ ≤ 2*(r:ℝ)^2 :=
    (div_le_iff₀' t).mpr (by linarith only [v,g])
  rw [metric]
  linarith only [a,d]

end Gibbs.Sweep
