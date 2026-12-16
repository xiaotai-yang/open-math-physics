import Gibbs.Grow.Initial

/-! # Failure growth with arbitrary memory including singular initial data -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Grow
open Alignment Double Register Direct Purity CompactChange Rotation Sandwich Weight
open Smear Nearest
variable {d p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {C K b c a r u v : ℝ} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {U : Op (Block H × G.V H.sites)}
  {τ : State (G.V H.sites)} {M : H.sites → Op (Block H)} {ρ : State (Block H)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

variable {S : State (H.Space × κ)} {R : ℝ → State (Block H × κ)} {t : ℝ}

theorem growth (e : Estimate F C c K) (i : H ∈ F)
    (f : Direct.Frame w U (reference H) τ C c)
    (s : ∀ i : H.sites, Readout w U τ i.val (M i))
    (v : Decay.Run (amplify (Synthesis.sampler H) κ) (Lift.initial S) R) (l : 0 ≤ t) :
    energy M (R t) ≤ exp (K*t) * Expense.failures H M (S.eval sqrt) := by
  rw [←initial]
  exact memory (e i f s) v l

theorem rate (e : Estimate F C c K) (i : H ∈ F)
    (h : Expense.Controls H M b C c) (j : 0 ≤ b)
    (v : Decay.Run (amplify (Synthesis.sampler H) κ) (Lift.initial S) R) (l : 0 ≤ t)
    {T : State κ} (p : T.Faithful) (q : S.Faithful) :
    π * energy M (R t) ≤ exp (K*t) * b *
      Production.rate (amplify H.sampler κ) (H.target.prod T) S := by
  obtain ⟨U,τ,f,s⟩ := h.prepared
  refine (mul_le_mul_of_nonneg_left (growth e i f s v l) pi_pos.le).trans ?_
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.complete j p q) (exp_pos _).le


end Gibbs.Grow
