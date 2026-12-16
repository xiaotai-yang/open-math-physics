import Gibbs.Votes.Count

/-! # A size-independent bound for the weighted number of failure witnesses -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Votes
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}

def limit : ℕ := (Circuit.listed Rule).val.card + 4
def tolerance : ℝ := 1 / (64 + (positions.card:ℝ)^2)

lemma tolerance_pos : 0 < tolerance := by unfold tolerance;positivity
lemma tolerance_le : tolerance ≤ 1/64 :=
  one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_right (sq_nonneg _))

lemma enough : (positions.card:ℝ)^2 * tolerance ≤ 1 := by
  unfold tolerance
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_left (by norm_num)

structure SmallRate (β : ℝ) : Prop where
  pos : 0 < β
  le : β ≤ 1
  cap : limit * β ≤ tolerance

lemma SmallRate.uniform (t : SmallRate β) (n : ℕ) :
    (cost n limit:ℝ)*β^(2^n : ℕ) ≤ tolerance := by
  induction n with
  | zero => rw [cost,pow_zero,pow_one];exact t.cap
  | succ n ih =>
    rw [cost,pow_succ,mul_two,pow_add]
    push_cast
    have v := t.pos
    calc
      _ = ((positions.card:ℝ)^2*((cost n limit:ℝ)*β^(2^n : ℕ)))*
        ((cost n limit:ℝ)*β^(2^n : ℕ)) := by ring
      _ ≤ (1:ℝ) * tolerance := mul_le_mul
        ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans enough) ih
          (by positivity) zero_le_one
      _ = _ := one_mul _

theorem weight (t : SmallRate β) (a : Separate n M) (e : capacity n M limit) :
    ∑ A ∈ tree n M, β^A.card ≤ 1/64 := by
  have y := sum_congr (s₁ := tree n M) rfl
    (fun A i => congrArg (fun r : ℕ => β^r) (tree_size a i))
  have v := t.pos
  dsimp only at y
  rw [y,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tree_count e)) (by positivity)).trans
    ((t.uniform n).trans tolerance_le)

end Gibbs.Votes
