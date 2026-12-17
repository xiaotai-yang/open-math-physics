import Magnets.Array.Identity

/-! # A volume-independent cubic simulation on the entire square -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity
namespace ArrayModel
variable {e₁ e₂ e₃ : Edge d} {P D₁ : Site d → Op (Bits Λ)}
  {V₁ V₂ C₀ S₁ L₁ : Edge d → Op (Bits Λ)} {δ m : ℝ}

open Dress
variable {u₀ : Edge d → Gate (Bits Λ)}

namespace System
variable (sys : System c X D₁ P V₁ V₂ C₀ m)

include sys

theorem step (o : 0 ≤ δ) (l : δ ≤ 1) (w : 0 < a) :
    Step c c.pins X (result Q C₀ δ a) (source Q D₁ V₁ V₂ δ a) (rangeCap d)
      (budget (common d m) δ a) := by
  obtain ⟨u,g⟩ := sys.sweep o l
  exact ⟨sys.pins,budget_nn w.le o (zero_le_one.trans (first_bound _ _)),
    u,magnify a D₁,magnify a (difference Q D₁ V₁ V₂ C₀ δ u),shift Q δ a,
    g.cir.up (Subset.refl _) sys.sub (Nat.le_add_left _ _),
    magnify_positive sys.penalty _,sys.errors o l w g,exact_sum ..⟩

end System

open Filter Topology
theorem choose_cubic (d : ℕ) (m : ℝ) (p : 0 < K) (t : 0 < ε) :
    ∃ δ a : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ 0 < a ∧ a^2*δ^3 = 4*K/3 ∧
      budget (System.common d m) δ a ≤ ε := by
  have h := (Dress.cubic (System.common d m) (√(4*K/3))).eventually
    (ge_mem_nhds t)
  have w : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one))
  obtain ⟨s,u,l,y⟩ := (eventually_mem_nhdsWithin.and (w.and h)).exists
  have z : 0 < s := u
  refine ⟨s^2,√(4*K/3)/s^3,by positivity,pow_le_one₀ z.le l,by positivity,?_,y⟩
  rw [div_pow,sq_sqrt (by positivity)]
  field_simp

end ArrayModel
end Chiral
end Magnets
