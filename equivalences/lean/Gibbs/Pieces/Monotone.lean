import Gibbs.Pieces.Reduction

/-! # Discarding systems increases the KMS quadratic form of a retained test -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pieces
open Feedback Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {β : State ι} {X Y Z : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ} {n k d : ℕ}
  {e : Op ι →⋆ₐ[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
theorem monotone (f : Op κ →⋆ₐ[ℂ] Op μ) (p : ρ.Faithful)
    {X : Op κ} (x : X.IsHermitian) (v : ‖X‖ ≤ 1) :
    m ρ.mat (f X) (f X) ≤ m (ρ.onAlgebra f).mat X X := by
  let A := (ρ.onAlgebra f).mat
  by_contra! bad
  let t := m ρ.mat (f X) (f X) - m A X X
  have u : 0 < t := sub_pos.mpr bad
  have step (n : ℕ) : ∃ Y : Op κ, ‖Y‖ ≤ 1 ∧ Y.IsHermitian ∧ (n:ℝ)*t ≤ m A Y Y ∧
      t ≤ m ρ.mat (f Y) (f Y) - m A Y Y := by
    induction n with
    | zero => exact ⟨X,v,x,by simpa using m_pos A X,le_rfl⟩
    | succ n ih =>
      obtain ⟨Y,y,g,s,h⟩ := ih
      obtain ⟨Z,z,k,e⟩ := pullback f p (embed_hermitian f g) ((embed_norm _ _).trans y)
      have j := polarization ρ.mat (f Y) (f Z)
      rw [← e] at j
      have r := polarization A Z Y
      rw [show m A Z Y = _ from e Y] at r
      change 2*m A Z Z ≤ _ at j
      refine ⟨Z,z,k,?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul]; linarith
      · linarith
  obtain ⟨n,z⟩ := exists_nat_gt (1/t)
  obtain ⟨Y,y,-,w,-⟩ := step n
  exact (not_le_of_gt ((div_lt_iff₀ u).mp z)) (w.trans
    ((le_abs_self _).trans (m_unit (ρ.onAlgebra f) y y)))

def shortfall (ρ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (X : Op κ) :=
  m (ρ.onAlgebra f).mat X X - m ρ.mat (f X) (f X)

lemma shortfall_nonneg (f : Op κ →⋆ₐ[ℂ] Op μ) (p : ρ.Faithful)
    {X : Op κ} (x : X.IsHermitian) (v : ‖X‖ ≤ 1) :
    0 ≤ shortfall ρ f X := sub_nonneg.mpr (monotone f p x v)

end Gibbs.Pieces
