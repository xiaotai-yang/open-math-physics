import Gibbs.Terminals.Signs

/-! # Opposite rows at arbitrarily large distance have order-one covariance -/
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
open Gibbs.Signals

lemma diagonal (k : ℕ) (K : ℝ) :
    (device k K).energy.mat = Signals.cost (model k) K (zeros _) := by
  rw [Sample.energy_mat]
  change total (square k) (table k (board k plain wire) K) = _
  rw [Physical.energy (inner k),Signals.cost,op]
  simp only [Parity.add_zero]
  rfl

theorem correlated (t : Strong K) (k : ℕ) :
    ∃ (A : Op (Bits (band k false))) (B : Op (Bits (band k true))),
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ 1/2 ≤ ‖covariance (device k K).target
      (localOp (band_sub k false) A) (localOp (band_sub k true) B)‖ := by
  refine ⟨op (report k false),op (report k true),(report_norm _ _).op_bound,
    (report_norm _ _).op_bound,?_⟩
  apply le_trans _ (cov_eq (f := report k false) (g := report k true)
      (band_sub k false) (band_sub k true) (diagonal k K)).ge
  rw [report_local,report_local,centered,
    zero_mul,sub_zero]
  exact (positive t k).trans (le_abs_self _)

end Gibbs.Terminals
