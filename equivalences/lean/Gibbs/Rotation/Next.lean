import Gibbs.Rotation.Fresh

/-! # Every small region at the next scale has small vacuum loss -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
open Contraction
variable {d z M n k r s t a : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}

lemma wide_enough (h : Small I n) (b : k+(6*s+(k+n+k)+6*s)+k ≤ M*z) :
    Small (hood Λ (hood Λ (hood Λ I k) (6*s)) k) (M*z) := by
  intro x i y j
  exact (small_hood (small_hood (small_hood h Λ k) Λ (6*s)) Λ k x i y j).mono b

theorem next_sparse (u : Range ((Layout.data d).pair G) Ω r)
    (v : Range ((Layout.data d).pair G) Z t)
    (v' : Range ((Layout.data d).pair G) (Ω*Z) k)
    (b : Adequate _ w (adjusted v.unit (w.residual u (reference H))) M z ε)
    (a' : k+n+k ≤ a*s) (l : k+(6*s+(k+n+k)+6*s)+k ≤ M*z)
    (p : DoubleAt F a 6 s (η^2)) (g : H ∈ F)
    (m : 2*(4*η^2+ε) ≤ δ^2) :
    Sparse w (w.residual v' (reference H)) n δ := by
  intro I i h
  rw [wt_loss w _ i]
  rcases I.eq_empty_or_nonempty with e|e
  · subst I
    rw [loss_empty]
    exact sq_nonneg _
  have y : Small (hood H.sites I k) (a*s) := fun _ x _ j =>
    (small_hood h _ _ _ x _ j).mono a'
  have j := (p H g _ hood_sub (e.mono (sub_hood i)) y _ le_rfl le_rfl).2
  obtain ⟨X,_,f,q,o⟩ := forward _ j
  exact (new_cell u v v' b i f (Local.at (Layout.data d) hood_sub X)
    (wide_enough h l) q o).trans m

end Rotation
end Gibbs
