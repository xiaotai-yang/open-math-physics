import Gibbs.Noisy.Misread

/-! # Marginal law of the noisy reports -/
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
def law (β : ℝ) (r : Bits (ends k)) :=
  ∑ s : Bits (square k), joint β s (output s ⊻ r)

def bad (β : ℝ) (r : Bits (ends k)) :=
  if Equal k r then 0 else law β r

lemma weight_pos (t : 0 < β) (k : ℕ) : 0 < mass k β :=
  mul_pos (total_pos _ t) (total_pos _ t)

lemma law_pos (p : 0 < β) (r : Bits (ends k)) : 0 < law β r :=
  sum_pos (fun _ _ => mul_pos (price_pos _ p _) (price_pos _ p _))
    ⟨zeros _,mem_univ _⟩

lemma regroup (s : Bits (square k)) (f : Bits (ends k) → ℝ) :
    ∑ r, f (output s ⊻ r) = ∑ r, f r := by
  simpa only [Signals.shift,Equiv.coe_fn_mk,swap (output s)] using
    Equiv.sum_comp (Signals.shift (output s)) f

lemma law_sum (β : ℝ) (k : ℕ) : ∑ r : Bits (ends k), law β r = mass k β := by
    unfold law
    rw [sum_comm,mass,Decode.total,sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [regroup s (joint β s),Decode.total,mul_sum]
    rfl

lemma bad_sum (β : ℝ) (k : ℕ) : ∑ r : Bits (ends k), bad β r = lost k β := by
  unfold lost
  have t (s : Bits (square k)) : (∑ v, wrong β s v) = ∑ r,
      (if Equal k r then 0 else joint β s (output s ⊻ r)) := by
    rw [← regroup s (wrong β s)]
    apply sum_congr rfl
    intro r _
    have j : report s (output s ⊻ r) = r := by
      rw [report,swap (output s) r,swap (output s),invol]
    rw [wrong,j]
  simp only [t]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero,bad,law]

end Gibbs.Noisy

