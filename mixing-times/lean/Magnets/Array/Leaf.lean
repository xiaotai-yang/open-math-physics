import Magnets.Array.Terms

/-! # Vanishing of mixed edge products in the joint vacuum -/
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

variable {T₁ T₂ T₃ : Edge d → Op (Bits Λ)}


lemma zero_right (k : Commute A F) (p : A*B*A = 0) : A*(B*F)*A=0 := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,k.symm.eq,←Matrix.mul_assoc B,←Matrix.mul_assoc,←Matrix.mul_assoc,p,Matrix.zero_mul]

lemma zero_left (k : Commute A F) (p : A*B*A = 0) : A*(F*B)*A=0 := by
  rw [←Matrix.mul_assoc A F,k.eq,Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc A,p,Matrix.mul_zero]

lemma other_cell (h : Supported (c.part x) A) (k : Supported (region c X e) B)
    (p : e ∈ axial Q) (l : x ∈ Q) (f : x ∉ ends e) : Commute A B :=
  local_commute h (k.weaken inter_subset_left)
    (subset_sdiff.mp (c.away (axial_internal Q _ p) l f)).2

namespace System
variable (sys : System c X D₁ P V₁ V₂ C₀ m)
include sys

lemma comm (p : Insertion c X P T₁ m) (e : Edge d) (a : e ∈ axial Q)
    (b : x ∈ Q) (t : x ∉ ends e) : Commute (P x) (T₁ e) :=
  other_cell (sys.localP b) (p.supp _ a) a b t

lemma single (p : Insertion c X P T₁ m) (l : ∀ x ∈ I, P x * A = A)
    (u : A.IsHermitian) (k : e ∈ axial Q) (b : ends e ⊆ I) : A * T₁ e * A = 0 :=
  double_zero (l _ (b (left_in _))) u (sys.proj (mem_axial.mp k).1.1).herm
    (p.kills _ k _ (left_in _))

lemma two (p : Insertion c X P T₁ m) (q : Insertion c X P T₂ m)
    (l : ∀ x ∈ I, P x * A = A) (u : A.IsHermitian) (k : e ∈ axial Q)
    (r : e₁ ∈ axial Q) (b : ends e ⊆ I) (n : e ≠ e₁) :
    A * (T₁ e*T₂ e₁) * A = 0 := by
  obtain ⟨x,i,t⟩ := pair_leaf k r n
  have y := axial_internal _ _ k i
  exact double_zero (l _ (b i)) u (sys.proj y).herm
    (zero_right (sys.comm q _ r y t) (p.kills _ k _ i))

lemma three (l : ∀ x ∈ I, P x * A = A) (u : A.IsHermitian)
    (k : e ∈ axial Q) (r : e₁ ∈ axial Q) (s : e₂ ∈ axial Q)
    (a : ends e ⊆ I) (b : ends e₁ ⊆ I) (w : ends e₂ ⊆ I)
    (n : ¬(e=e₁ ∧ e₁=e₂)) : A * (V₁ e*V₁ e₁*V₁ e₂) * A = 0 := by
  rcases leaf k r s n with ⟨x,i,t,j⟩|⟨x,i,t,j⟩|⟨x,i,t,j⟩
  · have y := axial_internal _ _ k i
    exact double_zero (l _ (a i)) u (sys.proj y).herm
      (zero_right (sys.comm sys.first _ s y j)
        (zero_right (sys.comm sys.first _ r y t) (sys.first.kills _ k _ i)))
  · have y := axial_internal _ _ r i
    exact double_zero (l _ (b i)) u (sys.proj y).herm
      (zero_right (sys.comm sys.first _ s y j)
        (zero_left (sys.comm sys.first _ k y t) (sys.first.kills _ r _ i)))
  have y := axial_internal _ _ s i
  exact double_zero (l _ (w i)) u (sys.proj y).herm
      (zero_left ((sys.comm sys.first _ k y t).mul_right (sys.comm sys.first _ r y j))
        (sys.first.kills _ s _ i))

end System
end ArrayModel
end Chiral
end Magnets
