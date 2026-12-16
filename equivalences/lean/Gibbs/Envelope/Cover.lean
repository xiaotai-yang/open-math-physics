import Gibbs.Envelope.Noise

/-! # A finite list may include arbitrary extra letters alongside the Pauli cutoffs -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}
  [Fintype ι] {C : ι → Op μ} {D : ι → Op κ} {w : ι → ℝ} {i : ι}
variable {d q n : ℕ} {H : Sample d} {F : Family d} {x : Site d} {Λ : Region d}

def Covers (A : ι → Op (Bits Λ)) (w : ι → ℝ) (P : Λ → Axis → Op (Bits Λ))
    (x : Site d) (q : ℕ) (b : ℝ) :=
  ∀ z j, ∃ i, A i = P z j ∧ w i = ((b*Weight.width x z.val^q)^2)⁻¹

variable {A₀ B₀ : ι → Op (Bits Λ)} {P : Λ → Axis → Op (Bits Λ)}
  {f : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} {g : Op (Bits Λ) →⋆ₐ[ℂ] Op κ}

lemma Adjust.safe_at (h : Adjust (f ∘ A₀) (g ∘ B₀) w Y X G) (k : ∀ i, 0 ≤ w i)
    (u : load A₀ w ≤ 1/2) (v : Covers A₀ w P x q b) (p : 0 < b)
    (t : ∀ z j, (P z j).IsHermitian) (z : Λ) (j : Axis) :
    Trim.Safe (Y*Yᴴ+G) (f (P z j)) (b*Weight.width x z.val^q) := by
  obtain ⟨i,e,l⟩ := v z j
  rw [←e]
  exact h.safe k ((embed_le f k _).trans u) l (mul_pos p (pow_pos (Weight.pos _ _) _))
    (embed_hermitian f (e.symm ▸ t z j))

end Gibbs.Envelope
