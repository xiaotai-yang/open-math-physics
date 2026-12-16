import Gibbs.Grow.Growth

/-! # The growth estimate for the exact CKG path with arbitrary memory -/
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

theorem uniform (h : Qualitative F) (l : Regular F) :
    ∃ b C c K : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧ 0 < K ∧
      ∀ H ∈ F, ∃ M : H.sites → Op (Block H), Expense.Controls H M b C c ∧
        ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
          {S : State (H.Space × κ)} {R : ℝ → State (Block H × κ)},
          Decay.Run (amplify (Synthesis.sampler H) κ) (Lift.initial S) R →
          ∀ t : ℝ, 0 ≤ t →
            energy M (R t) ≤ exp (K*t)*energy M (R 0) ∧
            ∀ {T : State κ}, T.Faithful → S.Faithful →
              π * energy M (R t) ≤ exp (K*t)*b*
                Production.rate (amplify H.sampler κ) (H.target.prod T) S := by
  obtain ⟨b,C,c,z,j,k,y⟩ := Expense.uniform h l
  obtain ⟨K,x,e⟩ := estimate l j k
  refine ⟨b,C,c,K,z,j,k,x,?_⟩
  intro H i
  obtain ⟨M,v⟩ := y H i
  obtain ⟨U,τ,f,s⟩ := v.prepared
  refine ⟨M,v,?_⟩
  intro κ _ _ S R g t p
  refine ⟨?_,fun u a => rate e i v z.le g p u a⟩
  rw [g.start,initial]
  exact growth e i f s g p


end Gibbs.Grow
