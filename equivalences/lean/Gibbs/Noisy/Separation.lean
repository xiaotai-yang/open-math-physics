import Gibbs.Noisy.Invisible

/-! # Two reports with a large likelihood ratio -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
open Gibbs.Words Gibbs.Votes
open Gibbs.Terminals
namespace Gibbs.Noisy
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}
variable {x t : ℤ} {v₀ : Tape} {s₀ t₀ : Bits (square k)}
variable {r₁ r₂ : Bits (ends k)} {I J : Finset ↥(ends k)}
open Gibbs.Decode hiding total
lemma compare_mass (h : 0 < β) (k : ℕ) (a : ∀ r, law β r ≤ 2 * law β (r ⊻ mask k)) :
    mass k β ≤ 3 * lost k β := by
  have e (r : Bits (ends k)) : law β r ≤ bad β r + 2 * bad β (r ⊻ mask k) := by
    by_cases b : Equal k r
    · rw [bad,bad,if_pos b,if_neg (flips b),zero_add]
      exact a r
    rw [bad,if_neg b]
    apply le_add_of_nonneg_right
    apply mul_nonneg (by norm_num)
    unfold bad
    split
    · exact le_rfl
    exact (law_pos h _).le
  have y := sum_le_sum (s := univ) (fun r _ => e r)
  have r : (∑ i, bad β (i ⊻ mask k)) = ∑ i : Bits (ends k), bad β i :=
    Equiv.sum_comp (Signals.shift (mask k)) (bad β)
  rw [law_sum,sum_add_distrib,← mul_sum,r,bad_sum] at y
  exact y.trans_eq (by ring)

theorem separation (t : Strong K) (k : ℕ) :
    ∃ r, 2 * law (Real.exp (-K)) (r ⊻ mask k) < law (Real.exp (-K)) r := by
  by_contra! a
  have h := compare_mass t.2.pos k a
  have l := loss t k
  have j := weight_pos t.2.pos k
  linarith only [h,l,j]

end Gibbs.Noisy
