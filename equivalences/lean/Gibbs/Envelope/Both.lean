import Gibbs.Envelope.Cover

/-! # Construct both logarithmic levels on a rectangular amplitude -/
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

variable [Nonempty κ] {A₀ B₀ : ι → Op (Bits Λ)} {P : Λ → Axis → Op (Bits Λ)}
  {f : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} {g : Op (Bits Λ) →⋆ₐ[ℂ] Op κ}

theorem prepare (f : Op (Bits Λ) →⋆ₐ[ℂ] Op μ) (g : Op (Bits Λ) →⋆ₐ[ℂ] Op κ)
    (k : ∀ i, 0 ≤ w i) (u : load A₀ w ≤ 1/2) (v : load B₀ w ≤ 1/2)
    (h : Covers A₀ w P x q b) (p : 0 < b) (t : ∀ z j, (P z j).IsHermitian)
    (e : 0 < ε) (r : (Y*Yᴴ).PosDef) :
    ∃ (G : Op μ) (T : Op κ),
      Adjust (f ∘ A₀) (g ∘ B₀) w Y 0 G ∧
      Adjust (g ∘ A₀) (f ∘ B₀) w Yᴴ (noise κ ε) T ∧
      (Y*Yᴴ+G).PosDef ∧ (Yᴴ*Y+T).PosDef ∧
      Trim.Shield (Y*Yᴴ+G) (Yᴴ*Y+T) f g P x q b := by
  obtain ⟨G,m⟩ := embed_adjust f g k u v Y (le_refl 0)
  have y : (noise κ ε).PosDef := noise_pd e
  obtain ⟨T,l⟩ := embed_adjust g f k u v Yᴴ y.posSemidef.nonneg
  refine ⟨G,T,m,l,m.pd (by rwa [add_zero]),?_,?_⟩
  · have a := l.pd (by
      rw [add_comm]
      exact y.add_posSemidef (posSemidef_self_mul_conjTranspose _))
    rwa [conjTranspose_conjTranspose] at a
  intro z j
  have a := l.safe_at k u h p t z j
  rw [conjTranspose_conjTranspose] at a
  exact ⟨m.safe_at k u h p t z j,a⟩

end Gibbs.Envelope
