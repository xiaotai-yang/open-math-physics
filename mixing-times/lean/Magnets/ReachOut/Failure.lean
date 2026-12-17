import Magnets.ReachOut.Amplify

/-! # A union estimate for the trials that die between two radii -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

namespace ReachOut
variable {z : Site d} {M : ℕ} {ε δ : ℝ}

variable {s : Finset ℕ} {c : ℕ → Site d}

lemma failure (k : r ≤ n) (a : ∀ i ∈ s, ball (c i) (n+1) ⊆ Λ)
    (b : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (ball (c i) (r+1)) (ball (c j) (r+1))) :
    chance half (axial Λ) (fun F => ∀ i ∈ s, ¬Long (c i) n F) ≤
      exp (-(s.card:ℝ)*prob d r) + s.card*(prob d r-prob d n) := by
  have i (u) (m : u ∈ s) : ball (c u) (r+1) ⊆ Λ :=
    fun _ y => a u m (mem_ball.mpr ((mem_ball.mp y).mono (Nat.add_le_add_right k 1)))
  let B := fun F => ∀ j ∈ s, ¬Long (c j) r F
  let C := fun j F => Long (c j) r F ∧ ¬ Long (c j) n F
  have y : chance half (axial Λ) (fun F => ∃ j ∈ s, C j F) ≤
      s.card*(prob d r-prob d n) := by
    apply (finite_union (C:=C) fair (fun _ _ e => e)).trans_eq
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_congr rfl fun j m => ?_
    exact (chance_diff half (A:=Long (c j) r) (B:=Long (c j) n)
      (fun _ _ => long_mono k)).trans (by rw [point (i j m),point (a j m)])
  apply le_trans (union_bound fair ?_) (add_le_add (independent i b) y)
  intro F _ w
  by_cases v : B F
  · exact .inl v
  unfold B at v
  push Not at v
  obtain ⟨l,t,g⟩ := v
  exact .inr ⟨l,t,g,w l t⟩

end ReachOut
end Percolation
end Magnets
