import Gibbs.Terminals.Rate
import Gibbs.Signals.Witness

/-! # The end observables have zero expectation and are positively correlated -/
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
def report (k : ℕ) (b : Bool) (s : Bits Λ) : ℝ := sign (reading k b s = 0)

lemma report_norm (k : ℕ) (b : Bool) : test (Λ := Λ) (report k b) :=
  fun _ => (sign_abs _).le

lemma report_local (h : band k b ⊆ Λ) :
    observe h (report k b) = report k b := by
  funext s
  rw [observe,report,reading_sel h (Subset.refl _),report]

lemma switched (x : 𝔹) : sign (x+1 = 0) = -sign (x = 0) := by
  rcases binary x with rfl|rfl <;> simp [sign]

lemma centered (k : ℕ) (b : Bool) (β : ℝ) :
    avg (model k) β (report k b) = 0 := by
  obtain ⟨u,h,e⟩ := symmetry k
  exact balanced h β fun s => by rw [report,translated (e b),switched,report]

lemma positive (t : Strong K) (k : ℕ) : 1/2 ≤ avg (model k) (Real.exp (-K))
    (fun s => report k false s * report k true s) := by
  let β := Real.exp (-K)
  let Z := model k
  let f (s : Bits (square k)) := report k false s * report k true s
  have v := (report_norm k false).mul (Λ := square k) (report_norm k true)
  have e : Decode.total Z β - (∑ s, Decode.price Z β s * f s) ≤
      2 * losses k faults Z β := by
    rw [Decode.total,← sum_sub_distrib,losses,sum_filter,mul_sum]
    refine sum_le_sum fun s _ => ?_
    split
    · have u := (abs_le.mp (show |f s| ≤ 1 from v s)).1
      have y := mul_le_mul_of_nonneg_left u (Decode.price_pos Z t.2.pos s).le
      change _ ≤ 2 * Decode.price Z β s
      linarith
    · rename_i h
      have j := faithful s h
      unfold Equal at j
      simp only [f,report,j,sign_square,mul_one,sub_self,mul_zero,le_refl]
  have p := Decode.total_pos Z t.2.pos
  apply (le_div_iff₀ p).mpr
  change 1/2 * Decode.total Z β ≤ ∑ s, Decode.price Z β s * f s
  have b : losses k faults Z β ≤ _ := error t k
  linarith

end Gibbs.Terminals
