import Gibbs.Noisy.Mismatch

/-! # There are at most exponentially many terminal fields in the depth -/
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
variable {C q₀ : ℝ}
lemma total_sites (k : ℕ) : (ends k).card ≤ (2*stride)*N.toNat^k := by
  have e : width k = stride*N.toNat^k := by
    apply (Nat.cast_injective (R := ℤ))
    rw [width_eq,Int.natCast_mul,Int.natCast_pow,Int.toNat_of_nonneg large.le]
    rfl
  apply (card_union_le ..).trans
  rw [mul_assoc,← e,two_mul]
  exact Nat.add_le_add (cardinal k false) (cardinal k true)

lemma threshold (l : 0 ≤ q₀) (t : q₀ < 1) (i : 0 < C) (K : ℝ) :
    ∃ k : ℕ, 2*((univ : Finset ↥(ends k)).card:ℝ)*
      (C*q₀^(2^k:ℕ)/Real.exp (-K)) ≤ 1 := by
  have a : 0 < stride := by have h := at_least;unfold scale at h;omega
  simpa only [card_univ,Fintype.card_coe] using
    Fields.scales l t i (Real.exp_pos (-K)) N.toNat (2*stride) (by positivity)
      (fun k => (ends k).card) total_sites

end Gibbs.Noisy
