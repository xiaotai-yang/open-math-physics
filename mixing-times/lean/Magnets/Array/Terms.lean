import Magnets.Array.Bipartite
import Magnets.Device.Derivative

/-! # Single-cell data for the cubic construction -/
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


def region (c : Cells Λ Q) (X : Region d) (e : Edge d) := c.blocks (ends e) ∩ X

def touch (Q : Region d) (x : Site d) := (axial Q).filter fun e => x ∈ ends e

lemma touch_iff : e ∈ touch Q x ↔ e ∈ axial Q ∧ x ∈ ends e := mem_filter

lemma degree (Q : Region d) (x : Site d) : (touch Q x).card ≤ AxisOrder.degreeBound d :=
  (AxisOrder.edge_light (axial_short _)).2 x

lemma inside (h : e ∈ touch Q x) : ends e ⊆ patch Q 1 x := by
  obtain ⟨u,v⟩ := touch_iff.mp h
  exact fun y t => mem_patch.mpr ⟨axial_internal _ _ u t,
    (axial_short _).small ⟨e,u⟩ x v y t⟩

def pair (P : Site d → Op (Bits Λ)) (e : Edge d) := P e.1 * P e.2

structure Insertion (c : Cells Λ Q) (X : Region d) (P : Site d → Op (Bits Λ))
    (V : Edge d → Op (Bits Λ)) (m : ℝ) : Prop where
  real : ∀ e ∈ axial Q, Lee.Plain (V e)
  herm : ∀ e ∈ axial Q, (V e).IsHermitian
  bound : ∀ e ∈ axial Q, ‖V e‖ ≤ m
  supp : ∀ e ∈ axial Q, Supported (region c X e) (V e)
  kills : ∀ e ∈ axial Q, ∀ x ∈ ends e, P x * V e * P x = 0

structure System (c : Cells Λ Q) (X : Region d) (D P : Site d → Op (Bits Λ))
    (V W C : Edge d → Op (Bits Λ)) (m : ℝ) : Prop where
  one : 1 ≤ m
  pins : c.pins ⊆ X
  sub : X ⊆ c.blocks Q
  supp : ∀ x ∈ Q, Supported (c.part x ∩ X) (P x)
  plain : ∀ x ∈ Q, Lee.Plain (P x)
  penalty : Supply c (X \ c.pins) D
  cost : ∀ x ∈ Q, ‖D x‖ ≤ m
  gap : ∀ x ∈ Q, Gap (D x) (P x) 1
  vacuum : ∀ x ∈ Q, D x * P x = 0
  first : Insertion c X P V m
  second : Insertion c X P W m
  excite : ∀ e ∈ axial Q, ∀ x ∈ ends e,
    D x * V e * pair P e = V e * pair P e
  square : ∀ e ∈ axial Q,
    pair P e * (V e * V e) * pair P e = pair P e * ((3:ℂ) • (1:Op (Bits Λ))) * pair P e
  cubic : ∀ e ∈ axial Q,
    pair P e * ((1/4:ℂ) • (V e * V e * V e) -
      (1/2:ℂ) • (W e * V e + V e * W e)) * pair P e = pair P e * C e * pair P e
  self : ∀ e ∈ axial Q, (C e).IsHermitian
  cap : ∀ e ∈ axial Q, ‖C e‖ ≤ m
  loc : ∀ e ∈ axial Q, Supported (c.blocks (ends e)) (C e)

namespace System
variable (sys : System c X D₁ P V₁ V₂ C₀ m)
include sys

lemma nn : 0 ≤ m := zero_le_one.trans sys.one

lemma proj (h : x ∈ Q) : Projection (P x) := (sys.gap _ h).proj

lemma localP (h : x ∈ Q) : Supported (c.part x) (P x) :=
  (sys.supp _ h).weaken inter_subset_left

lemma localD (h : x ∈ Q) : Supported (c.part x) (D₁ x) :=
  (sys.penalty.supp _ h).weaken inter_subset_left

lemma pair_proj (p : e ∈ axial Q) : Projection (pair P e) := by
  obtain ⟨a,b⟩ := (mem_axial.mp p).1
  exact proj_product (sys.proj a) (sys.proj b)
    (local_commute (sys.localP a) (sys.localP b) (c.disjoint _ a _ b (axial_ne p)))

lemma pair_local (p : e ∈ axial Q) : Supported (region c X e) (pair P e) := by
  obtain ⟨a,b⟩ := (mem_axial.mp p).1
  exact ((sys.supp _ a).weaken (inter_subset_inter (c.of_mem (left_in _)) (Subset.refl _))).mul
    ((sys.supp _ b).weaken (inter_subset_inter (c.of_mem (right_in _)) (Subset.refl _)))

end System
end ArrayModel
end Chiral
end Magnets
