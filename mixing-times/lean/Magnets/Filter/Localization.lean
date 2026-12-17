import Magnets.Filter.Diagonal

/-! # Exact localization of the filtered energy -/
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

variable [Nonempty Λ] {c : Cells Λ Q} {K ε : ℝ} {h R : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {s₀ t₀ : Bits Λ}

namespace Cells
open AxisOrder


lemma unchanged (p : Supported X A) (q : A s₀ t₀ ≠ 0)
    (k : x ∈ Q) (i : c.key x ∉ X) : c.readout s₀ x = c.readout t₀ x := by
  have u : (pt Λ (c.key x)).val ∉ X := by rw [pt_val (c.key_in k)];exact i
  exact by_contra fun h => q ((p.off _ u).zero _ _ h)

lemma unvisited (p : Supported X A) (q : A s₀ t₀ ≠ 0) (k : e ∈ axial Q)
    (i : ∀ x ∈ ends e, c.key x ∉ X) : c.agrees e s₀ = c.agrees e t₀ := by
  obtain ⟨j,m⟩ := (mem_axial.mp k).1
  rw [agrees,agrees,unchanged p q j (i _ (left_in _)),unchanged p q m (i _ (right_in _))]

lemma commutes (p : Supported X A) (v : W ⊆ axial Q)
    (k : ∀ e ∈ W, ∀ x ∈ ends e, c.key x ∉ X) (b : ℝ) :
    Commute A (c.gate W b) := by
  show A * _ = _ * A
  ext s t : 1
  rw [gate,diagonal_mul,mul_diagonal]
  by_cases y : A s t = 0
  · simp [y]
  have : c.tally W s = c.tally W t := sum_congr rfl fun _ m => unvisited p y (v m) (k _ m)
  rw [this,mul_comm]

omit [Nonempty Λ] in
lemma key_out (i : I ⊆ Q) (k : x ∈ Q) (n : x ∉ I) : c.key x ∉ c.blocks I :=
  (mem_sdiff.mp (c.away i k n (c.loc _ k))).2

lemma gate_away (p : Supported (c.blocks I) A) (i : I ⊆ Q) (v : W ⊆ axial Q)
    (k : ∀ e ∈ W, Disjoint I (ends e)) (b : ℝ) : Commute A (c.gate W b) :=
  commutes p v (fun e u _ s => key_out i (axial_internal _ _ (v u) s)
    (disjoint_right.mp (k e u) s)) b

lemma factor (c : Cells Λ Q) (W : Finset (Edge d)) (I : Region d) (b : ℝ) :
    c.gate W b = c.gate (crossEdges W I) b * c.gate (W \ crossEdges W I) b := by
  have i : crossEdges W I ⊆ W := filter_subset _ _
  rw [gate,gate,gate,diagonal_mul_diagonal]
  congr 1
  funext s
  rw [←Complex.ofReal_mul,←exp_add,←mul_add,tally,tally,tally,add_comm,Finset.sum_sdiff i]

theorem localize (p : Supported (c.blocks I) A) (i : I ⊆ Q) (v : W ⊆ axial Q) (b : ℝ) :
    c.gate W b * A * c.gate W (-b) =
      c.gate (crossEdges W I) b * A * c.gate (crossEdges W I) (-b) := by
  let E := W \ crossEdges W I
  have y : Commute A (c.gate E b) := gate_away p i (sdiff_subset.trans v) (by
    intro e t
    obtain ⟨k,j⟩ := mem_sdiff.mp t
    exact by_contra fun h => j (mem_filter.mpr ⟨k,h⟩)) _
  have m : c.gate W (-b) = c.gate E (-b) * c.gate (crossEdges W I) (-b) := by
    rw [factor c W I]
    unfold E gate
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal];simp [mul_comm]
  rw [factor c W I b,m,Matrix.mul_assoc _ _ A,←y.eq,←Matrix.mul_assoc,
    ←Matrix.mul_assoc,Matrix.mul_assoc _ (c.gate E b),c.gate_inv,Matrix.mul_one]

end Cells
end Chiral
end Magnets
