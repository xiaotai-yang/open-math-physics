import Magnets.Second.Estimate

/-! # Choosing the accuracy simultaneously for a bounded number of crossings -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}

namespace Second
open Dress

open Filter Topology

def totalCost (M : ℕ) (m b δ a : ℝ) := M * cost m δ a + (12*(limit m*δ))*b

structure Tuned (M : ℕ) (m b ε δ a : ℝ) : Prop where
  nn : 0 ≤ δ
  small : δ ≤ 1
  pos : 0 < a
  exact_scale : a*δ=1
  total : totalCost M m b δ a ≤ ε

theorem tune (M : ℕ) (m b : ℝ) (p : 0 < ε) :
    ∃ δ a : ℝ, Tuned M m b ε δ a := by
  have t : Tendsto (fun s : ℝ => totalCost M m b (s^2) (1/s^2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => 12*(limit m*s^2)*b) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous (fun s : ℝ => 12*(limit m*s^2)*b) := by fun_prop
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    simpa only [mul_zero,add_zero] using
      (((quadrant (limit m) (limit m)).const_mul (M:ℝ)).add h)
  have h := t.eventually (ge_mem_nhds p)
  have w : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)
  obtain ⟨s,u,l,y⟩ := (eventually_mem_nhdsWithin.and (w.and h)).exists
  have z : 0 < s := u
  exact ⟨s^2,1/s^2,by positivity,pow_le_one₀ z.le l,by positivity,
    div_mul_cancel₀ _ (by positivity),y⟩

end Second
end Chiral
end Magnets
