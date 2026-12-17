import Magnets.Load.Spaces
import Magnets.Stock.Group

/-! # Per-cell estimates from per-device estimates -/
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

variable {G : Λ → Λ → Prop}

lemma Capacity.stock (q : Capacity S loc Q M) (u : ∀ i ∈ S, loc i ∈ Q) (o : 0 ≤ b)
    (v : ∀ i ∈ S, Bonds G (c.blocks (patch Q r (loc i))) b (W₀ i)) :
    Stock c G r (M*b) (∑ i ∈ S, W₀ i) := by
  refine ⟨groupAt S loc W₀,(regroup_all u _).symm,fun x h =>
    (Bonds.sum_le (fiber S loc x) ?_).loosen (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (q x h)) o)⟩
  intro i t
  obtain ⟨j,rfl⟩ := fiber_mem.mp t
  exact v i j

lemma Capacity.bound (q : Capacity S loc Q M) (o : 0 ≤ b)
    (v : ∀ i ∈ S, ‖W₀ i‖ ≤ b) (h : x ∈ Q) : ‖groupAt S loc W₀ x‖ ≤ M*b := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun _ j => v _ (fiber_mem.mp j).1).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (q x h)) o

lemma group_support (v : ∀ i ∈ S, Supported (c.blocks (patch Q r (loc i))) (W₀ i))
    (x : Site d) : Supported (c.blocks (patch Q r x)) (groupAt S loc W₀ x) := by
  apply local_sum
  intro i t
  obtain ⟨j,rfl⟩ := fiber_mem.mp t
  exact v i j

lemma steps_with_zero (s : Step c X Y A B 0 ε) (q : Step c Y Z B F r η) :
    Step c X Z A F r (ε+η) := by simpa using s.trans q

end Chiral
end Magnets
