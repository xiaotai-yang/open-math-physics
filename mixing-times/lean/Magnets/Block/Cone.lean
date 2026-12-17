import Magnets.Block.Rotate
import Gibbs.Locality.Supported

/-! # How many physical sites does a local observable reach? -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}


/-- A uniform bound on the cardinality of the new support. -/
def Expands (u : Gate (Bits Λ)) (M : ℕ) :=
  ∀ ⦃X : Region d⦄, X ⊆ Λ → ∀ ⦃A : Op (Bits Λ)⦄, Supported X A →
    ∃ Y ⊆ Λ, Y.card ≤ M*X.card ∧ Supported Y (turn u A)

lemma Expands.one (Λ : Region d) : Expands (1:Gate (Bits Λ)) 1 :=
  fun _ i _ h => ⟨_,i,by rw [one_mul],by rw [turn_one];exact h⟩

lemma Expands.mul (a : Expands u M) (b : Expands v N) : Expands (u*v) (M*N) := by
  intro X i A h
  obtain ⟨Y,y,s,t⟩ := b i h
  obtain ⟨Z,z,p,q⟩ := a y t
  exact ⟨Z,z,p.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ s),by rw [turn_mul];exact q⟩

lemma Expands.up (a : Expands u M) (b : M ≤ N) : Expands u N := by
  intro X i A h
  obtain ⟨Y,y,s,t⟩ := a i h
  exact ⟨Y,y,s.trans (Nat.mul_le_mul_right _ b),t⟩

/-- The inverse transformation stays on the same island. -/
def Preserves (u : Gate (Bits Λ)) (I : Region d) :=
  ∀ ⦃A : Op (Bits Λ)⦄, Supported I A → Supported I (turn u⁻¹ A)

lemma Preserves.mul (a : Preserves u I) (b : Preserves v I) : Preserves (u*v) I := by
  intro A h
  rw [_root_.mul_inv_rev,turn_mul]
  exact b (a h)

lemma supported_star (h : Supported I A) : Supported I Aᴴ := by
  intro x t
  have aux (j : Axis) (h : Commute A (onsite Λ (x,j))) : Commute Aᴴ (onsite Λ (x,j)) := by
    have m := congrArg Matrix.conjTranspose h.eq
    rw [conjTranspose_mul,conjTranspose_mul,(onsite_hermitian _ _).eq] at m
    exact m.symm
  exact ⟨aux _ (h _ t).1,aux _ (h _ t).2⟩

lemma preserves_of_support (h : Supported I u.val) : Preserves u I := by
  intro A a
  rw [turn_inv]
  exact ((supported_star h).mul a).mul h

lemma turn_support (h : Supported I u.val) (a : Supported I A) : Supported I (turn u A) := by
  rw [turn_eq]
  exact (h.mul a).mul (supported_star h)

end Chiral
end Magnets
