import Gibbs.FilteredList.Pair

/-! # The full logarithmic commutator estimate for exact CKG directions -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FilteredList
open Rows Parent Binning Envelope
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P A : Op μ} {Y : Matrix μ κ ℂ} {r δ T a b c K ε : ℝ}
  {d p q n : ℕ} {H : Sample d} {F : Family d} {x : Site d} {Λ : Region d}
  {B : Bins r δ}

theorem uniform (h : Regular F) (v : Weight.step d ≤ q+q) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 ≤ C ∧
      ∀ {r δ : ℝ} (B : Bins r δ) {H : Sample d}, H ∈ F → ∀ (x : Site d)
        {μ κ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ]
        [Fintype κ] [DecidableEq κ] [Nonempty κ]
        (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ) {Y : Matrix μ κ ℂ}
        {ε : ℝ}, Alignment.RealForm g → 0 < ε → (Y*Yᴴ).PosDef →
      ∃ G Z, Result B n H x q f g Y 0 G ∧ Result B n H x q g f Yᴴ (noise κ ε) Z ∧
        (Y*Yᴴ+G).PosDef ∧ (Yᴴ*Y+Z).PosDef ∧
        Trim.Four (Y*Yᴴ+G) (Yᴴ*Y+Z) H f g x q (2*amplitude B d n) C := by
  obtain ⟨n,C,m,l,s⟩ := Trim.uniform_four h q
  refine ⟨n,C,m,l,?_⟩
  intro r δ B H i x μ κ _ _ _ _ _ _ f g Y ε a b e
  obtain ⟨G,Z,y,z,p,u,t⟩ := pair B (Nat.cast_nonneg n) H x v f g b e
  exact ⟨G,Z,y,z,p,u,s i p u (amplitude_pos B d n) a t⟩

end Gibbs.FilteredList
