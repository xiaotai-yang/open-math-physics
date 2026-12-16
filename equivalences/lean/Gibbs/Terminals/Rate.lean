import Gibbs.Terminals.Symmetry

/-! # Choose one finite coupling for transmission and for the common zero-free neighborhood -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
open Gibbs.Words Gibbs.Votes
namespace Gibbs.Terminals
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}
variable {x t : ℤ} {v₀ : Tape} {s₀ t₀ : Bits (square k)}
open Matrix
open scoped Matrix.Norms.L2Operator

def Strong (K : ℝ) := Cold K ∧ SmallRate (Real.exp (-K))

theorem large_penalty : ∃ K : ℝ, Strong K := by
  let τ := Merge.activity 2 budget (budget+1)
  let σ := (Votes.limit : ℝ)
  let x := min 1 (min (τ/2) (tolerance/(σ+1)))
  have a : 0 < τ := Merge.activity_pos _ _ _
  have l : 0 ≤ σ := Nat.cast_nonneg _
  have p : 0 < x := by unfold x;have := tolerance_pos;positivity
  have m : x ≤ 1 := min_le_left _ _
  have e : x ≤ τ/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have j : x ≤ tolerance/(σ+1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have k : σ*x ≤ tolerance := by
    have r := (le_div_iff₀ (by positivity : 0 < σ+1)).mp j
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) p.le).trans
      ((mul_comm _ _).le.trans r)
  refine ⟨-Real.log x,⟨neg_nonneg.mpr (Real.log_nonpos p.le m),?_⟩,?_⟩
  · rw [neg_neg,Real.exp_log p]
    exact (le_div_iff₀ zero_lt_two).mp e
  rw [neg_neg,Real.exp_log p]
  exact ⟨p,m,k⟩

theorem error (t : Strong K) (k : ℕ) :
    losses k faults (model k) (Real.exp (-K)) ≤
      (1/64)*Decode.total (model k) (Real.exp (-K)) :=
  reliable t.2 (separates _) (few _) _

end Gibbs.Terminals
