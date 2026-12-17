import Magnets.Barrier.Geometry

/-! # Two counting lemmas for local excitation energies -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}


lemma patch_sum (m : Metrics d r M) (f : Site d → ℝ)
    (h : ∀ y ∈ Q, 0 ≤ f y) :
    ∑ x ∈ I, ∑ y ∈ patch Q r x, f y ≤ M * ∑ y ∈ hood Q I r, f y := by
  have a (x y : Site d) : x ∈ I ∧ y ∈ patch Q r x ↔
      x ∈ patch I r y ∧ y ∈ hood Q I r := by
    rw [mem_patch,mem_patch,mem_hood]
    exact ⟨fun ⟨k,t,u⟩ => ⟨⟨k,u.symm⟩,t,x,k,u⟩,fun ⟨⟨k,u⟩,t,_⟩ => ⟨k,t,u.symm⟩⟩
  rw [sum_comm' a,Finset.mul_sum]
  refine sum_le_sum fun y t => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (m.at_site _ _)) (h _ (hood_sub t))

/-- Subtract a fixed price per site before taking the maximum. There is
no accumulation of a volume-sized error. -/
lemma absorb {f : Region d → ℝ} {C u v A : ℝ} (c : 0 ≤ C) (b : 0 ≤ u)
    (l : u ≤ 1/2) (h : u*v ≤ 1/2)
    (e : ∀ I ⊆ Q, ∃ J ⊆ Q, (J.card:ℝ) ≤ v*I.card ∧
      f I ≤ A + C*I.card + u*f J) (pos : 0 ≤ A) (i : I ⊆ Q) :
    f I ≤ 2*A+2*C*I.card := by
  obtain ⟨X,m,g⟩ := exists_max_image Q.powerset (fun T => f T - 2*C*T.card)
    (powerset_nonempty Q)
  have t := mem_powerset.mp m
  obtain ⟨J,j,r,y⟩ := e X t
  have k := g J (mem_powerset.mpr j)
  have d := g I (mem_powerset.mpr i)
  by_cases v' : f X - 2*C*X.card ≤ 0
  · linarith
  push Not at v'
  have a₁ := mul_le_mul_of_nonneg_left k b
  have a₂ := mul_le_mul_of_nonneg_left r (show 0 ≤ 2*C*u by positivity)
  have a₃ := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*C*(X.card:ℝ) by positivity)
  have a₄ := mul_le_mul_of_nonneg_right l v'.le
  linarith only [y,d,a₁,a₂,a₃,a₄]

end Chiral
end Magnets
