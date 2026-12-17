import Magnets.Load.Group

/-! # Combining penalty terms without losing the gap -/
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
variable {ι : Type} {S T₀ : Finset ι} {D₀ : ι → Region d}
  {P A₀ B₀ H₀ : ι → Op (Bits Λ)} {v₀ : ι → Gate (Bits Λ)} {i : ι}

variable {loc : ι → Site d} {W₀ : ι → Op (Bits Λ)}

structure Penalties (c : Cells Λ Q) (S : Finset ι) (loc : ι → Site d) (X : Region d)
    (Z : ι → Region d) (H P : ι → Op (Bits Λ)) : Prop where
  maps : ∀ i ∈ S, loc i ∈ Q
  apart : Apart S Z
  inside : ∀ i ∈ S, Z i ⊆ Λ
  support : ∀ i ∈ S, Supported (Z i) (H i)
  project : ∀ i ∈ S, Supported (Z i) (P i)
  fresh : ∀ i ∈ S, Supported (c.part (loc i) ∩ X) (H i)
  gap : ∀ i ∈ S, Gap (H i) (P i) 1
  ground : ∀ i ∈ S, ∃ ρ : State (Bits Λ), avg ρ (H i) = 0

namespace Penalties
variable (q : Penalties c S loc X D₀ H₀ P)
include q

lemma supply (b : 0 ≤ a) : Supply c X (groupAt S loc (fun i => (a:ℂ) • H₀ i)) := by
  obtain ⟨ρ,e⟩ := join_grounds q.inside q.apart q.support q.ground
  constructor
  · intro x _
    exact posSemidef_sum _ fun _ j => (q.gap _ (fiber_mem.mp j).1).nn.smul
      (by exact_mod_cast b)
  · intro x _
    apply local_sum
    intro i t
    obtain ⟨m,rfl⟩ := fiber_mem.mp t
    exact (q.fresh _ m).scale _
  refine ⟨ρ,fun x _ => ?_⟩
  rw [groupAt,avg_sum]
  exact sum_eq_zero fun _ t => by rw [avg_scale,e _ (fiber_mem.mp t).1,mul_zero]

lemma window (t : 0 < a) (I : Region d) :
    ∃ Y, Gap (onsiteSum (groupAt S loc (fun i => (↑(a^2):ℂ) • H₀ i)) I) Y a ∧
      ∀ i ∈ S, loc i ∈ I → P i * Y = Y := by
  rw [regroup]
  obtain ⟨Y,h,_,v⟩ := product_gap t (q.apart.sub (show assigned S loc I ⊆ S from filter_subset _ _))
    (fun _ i => q.project _ (assigned_mem.mp i).1)
    (fun _ i => (q.gap _ (assigned_mem.mp i).1).raise t)
  exact ⟨Y,h,fun _ i j => v _ (assigned_mem.mpr ⟨i,j⟩)⟩

end Penalties
end Chiral
end Magnets
