import Gibbs.Sandwich.Residual

/-! # A single finite vacuum projection suffices -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Sandwich
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}


lemma whole (z : Projection L)
    (h : ∃ Y : Op (D.V Λ × G.V Λ), Local (D.pair G) i Y ∧ ‖Y-L‖ ≤ ε)
    (k : Patch.Slice (v.state Λ) L O)
    {F : Op (D.V Λ)} (p : F.PosSemidef) (g : ‖F‖ ≤ 1) (u : ‖F*O*F‖ ≤ a) :
    ‖L*(F ⊗ₖ v.successOn i)‖^2 ≤ 2*ε+a := by
  obtain ⟨Y,y,w,b⟩ := Shell.symm_local (D₀:=D.pair G) z.herm h
  obtain ⟨A,j,m⟩ := corner_exists v w
  exact residual p.isHermitian g (v.passes i) z u
    ((compare (v.passes i) k j m z.herm y).trans (mul_le_mul_of_nonneg_left b zero_le_two))

omit [DecidableEq μ] in
lemma conjugate (p : K.PosSemidef) (l : A.PosSemidef) :
    (K*A*K).PosSemidef := by
  simpa only [p.isHermitian.eq] using l.conjTranspose_mul_mul_same K

end Gibbs.Sandwich
