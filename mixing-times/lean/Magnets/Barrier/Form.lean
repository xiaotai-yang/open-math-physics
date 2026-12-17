import Magnets.Barrier.LocalSum
import Magnets.AxisOrder.Center
import Magnets.Relative.Commute
import Magnets.Tilt.Split
import Magnets.Tilt.Free

/-! # An effective Ising order parameter with arbitrary positive auxiliary energies -/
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

def readout (c : Cells Λ Q) (s : Bits Λ) (x : Site d) := AxisOrder.spin s (c.key x)
def marker (c : Cells Λ Q) (x : Site d) := AxisOrder.Z (AxisOrder.pt Λ (c.key x))
def pair (c : Cells Λ Q) (e : Edge d) := c.marker e.1 * c.marker e.2

lemma marker_support (c : Cells Λ Q) (i : x ∈ Q) :
    Supported (c.part x) (c.marker x) :=
  Supported.onsite _ (by rw [AxisOrder.pt_val (c.key_in i)]; exact c.loc _ i) _

lemma pair_support (c : Cells Λ Q) (m : e ∈ axial Q) :
    Supported (c.blocks (ends e)) (c.pair e) := by
  obtain ⟨a,b⟩ := (mem_axial.mp m).1
  exact ((c.marker_support a).weaken (c.of_mem (left_in _))).mul
    ((c.marker_support b).weaken (c.of_mem (right_in _)))

lemma pair_norm (c : Cells Λ Q) (e : Edge d) : ‖c.pair e‖ ≤ 1 := by
  unfold pair marker AxisOrder.Z
  simpa only [onsite_norm,mul_one] using norm_mul_le
    (onsite Λ (AxisOrder.pt Λ (c.key e.1),2)) (onsite Λ (AxisOrder.pt Λ (c.key e.2),2))

omit [Nonempty Λ] in
lemma unaltered (c : Cells Λ Q) (i : I ⊆ Q) (t : Disjoint X I) (p : X ⊆ Q)
    (j : Joined (c.blocks I) ρ ω σ) (b : Supported (c.blocks X) B) :
    avg σ B = avg ω B := by
  rw [avg,avg,j.outside (b.weaken (c.outside p i t))]

end Cells

def reference (c : Cells Λ Q) (K : ℝ) := (-K:ℂ) • (∑ e ∈ axial Q, c.pair e)

def onsiteSum (h : Site d → Op (Bits Λ)) (I : Region d) := ∑ x ∈ I, h x

structure Normal (D : Energy (Bits Λ)) (c : Cells Λ Q)
    (h R : Site d → Op (Bits Λ)) (V₀ : Op (Bits Λ)) (K ε : ℝ) (r M : ℕ) : Prop where
  cube : IsCube Q
  space : Metrics d r M
  size : ∀ x ∈ Q, (c.part x).card ≤ M
  hot : 0 ≤ K
  small : 0 ≤ ε
  pos : ∀ x ∈ Q, (h x).PosSemidef
  ground : ∃ γ : State (Bits Λ), ∀ x ∈ Q, avg γ (h x) = 0
  aux : ∀ x ∈ Q, Supported (c.part x \ c.pins) (h x)
  residual : ∀ x ∈ Q, Supported (c.blocks (patch Q r x)) (R x)
  relative : ∀ x ∈ Q, Relative (onsiteSum h (patch Q r x)) (R x) ε
  out : Supported (Λ \ c.blocks Q) V₀
  eq : D.mat = V₀ + onsiteSum h Q + reference c K + onsiteSum R Q

namespace Normal

variable (g : Normal D c h R V₀ K ε r M)
include g

lemma local_pos (i : I ⊆ Q) : (onsiteSum h I).PosSemidef :=
  posSemidef_sum _ fun x t => g.pos x (i t)

lemma local_support (i : x ∈ Q) : Supported (c.part x) (h x) :=
  (g.aux x i).weaken sdiff_subset

lemma fixed (i : I ⊆ Q) (j : Joined (c.blocks I) ρ ω σ) :
    avg σ V₀ = avg ω V₀ := by
  rw [avg,avg,j.outside (g.out.weaken (sdiff_subset_sdiff (Subset.refl _) (c.mono i)))]

lemma bill (ω : State (Bits Λ)) (i : x ∈ Q) :
    |avg ω (R x)| ≤ 2*ε*(1+avg ω (onsiteSum h (patch Q r x))) :=
  (g.relative x i).direct _

end Normal
end Chiral
end Magnets
