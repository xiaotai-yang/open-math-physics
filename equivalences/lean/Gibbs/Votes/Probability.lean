import Gibbs.Votes.Bound

/-! # A uniform error estimate without any independence assumption on the defects -/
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

open Gibbs.Decode hiding total
variable {Z : Code Λ}

def losses (n : ℕ) (M : Pt → Region 2) (Z : Code Λ) (β : ℝ) :=
  ∑ s with Hit n M (Z.read s), price Z β s

theorem reliable (t : SmallRate β) (a : Separate n M) (e : capacity n M limit) (Z : Code Λ) :
    losses n M Z β ≤ (1/64)*Decode.total Z β := by
  let f (C : Region 2) (s : Bits Λ) := if C ⊆ Z.read s then price Z β s else 0
  have h (C : Region 2) (s : Bits Λ) : 0 ≤ f C s := by
    unfold f
    split
    · exact (price_pos _ t.pos _).le
    · exact le_rfl
  have v : losses n M Z β ≤ ∑ s, ∑ C ∈ tree n M, f C s := by
    rw [losses,sum_filter]
    apply sum_le_sum
    intro s _
    split
    · rename_i i
      obtain ⟨A,u,y⟩ := i
      have k := single_le_sum (f := fun C => f C s) (fun _ _ => h _ _) u
      exact le_trans (le_of_eq (if_pos y).symm) k
    exact sum_nonneg fun _ _ => h _ _
  apply v.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (weight t a e) (total_pos _ t.pos).le)
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun C _ => ?_
  simpa only [sum_filter,f] using occupation Z t.pos.le t.le C

def faults (c : Pt) := (Circuit.listed Rule).val.image (socket c)

lemma separates (n : ℕ) : Separate n faults := by
  intro c _ d _ x h k
  obtain ⟨R,_,rfl⟩ := mem_image.mp h
  obtain ⟨S,_,m⟩ := mem_image.mp k
  exact (socket_inj m).1.symm

lemma few (n : ℕ) : capacity n faults limit := by
  intro c _
  exact (card_image_le (s := (Circuit.listed Rule).val) (f := socket c)).trans
    (Nat.le_add_right _ 4)

end Gibbs.Votes

