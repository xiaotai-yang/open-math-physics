import Magnets.Twin.Letter
import Magnets.Twin.Test

/-! # An order with a uniform bound on all proper prefixes -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Magnets
variable {α : Type} [DecidableEq α] {Q P : Finset α → Prop} {A B : Finset α}

inductive Scan (ok : Finset α → Prop) : Finset α → Prop where
  | start : Scan ok ∅
  | step {U : Finset α} {i : α} : Scan ok U → i ∉ U → ok U → Scan ok (insert i U)

lemma Scan.mono (h : Scan P A) (u : ∀ U ⊆ A, P U → Q U) : Scan Q A := by
  induction h with
  | start => exact .start
  | @step U i h m k ih =>
    have b : U ⊆ insert i U := subset_insert _ _
    exact .step (ih fun V j => u V (j.trans b)) m (u U b k)

lemma Scan.append (a : Scan P A) (e : Disjoint A B)
    (b : Scan (fun V => P (A ∪ V)) B) : Scan P (A ∪ B) := by
  induction b with
  | start => simpa
  | @step U i h m k ih =>
    rw [union_insert]
    rw [disjoint_insert_right] at e
    exact .step (ih e.2) (by simp [e.1,m]) k

lemma Scan.trivial (A : Finset α) (e : ∀ U ⊆ A, P U) : Scan P A := by
  induction A using Finset.induction_on with
  | empty => exact .start
  | @insert i U m ih =>
    have b : U ⊆ insert i U := subset_insert _ _
    exact .step (ih fun V j => e V (j.trans b)) m (e U b)

namespace Twin
open Wave CkgGap
variable {d R n : ℕ} {Λ W : Region d} {H : Energy (Bits Λ)} {V : Interaction d}
  {s x J : ℝ}

def Safe (H : Energy (Bits Λ)) (s x : ℝ) (W : Region d) :=
  ‖(H.pair H).slide s (sw Λ W)‖ ≤ exp x ∧ ‖(H.pair H).slide (-s) (sw Λ W)‖ ≤ exp x

lemma along (h : H.mat = total Λ V) (k : RangeOn Λ V R)
    (inc : Incident Λ V J) (j : 0 ≤ J)
    (l : 1 ≤ n) (o : (n:ℝ)*s = 1/2) (r : 4*|s| ≤ 1/2)
    (p : Scale n Λ.card x) (b : W ⊆ Λ) (u : Scan (Safe H s x) W) (M : Op (Bits Λ)) :
    Progress (H.pair H) s (M ⊗ₖ psi H) (sw Λ W) n W.card x
      (fee (Rows.width d R J)) (Rows.patch H Λ M) := by
  induction u with
  | start =>
    rw [sw_empty,card_empty]
    exact progress_start _ _ _ _ _ _ _
  | @step U i _ m a ih =>
    have v := (subset_insert i U).trans b
    rw [sw_insert m,card_insert_of_notMem m]
    exact (ih v).next p (card_le_card v) l o (sw_norm _ _).le a.1 a.2
      (site_letter h k inc j r p.large ⟨i,b (mem_insert_self _ _)⟩ M)

theorem gap_of_safe (h : H.mat = total Λ V) (k : RangeOn Λ V R)
    (inc : Incident Λ V J) (j : 0 ≤ J)
    (l : 1 ≤ n) (o : (n:ℝ)*s = 1/2) (r : 4*|s| ≤ 1/2)
    (p : Scale n Λ.card x) (u : Scan (Safe H s x) Λ) :
    GapAt (CKG.generator H (onsite Λ)) H.gibbs
      (exp (-2*exponent n (fee (Rows.width d R J))*x)) :=
  endpoint l o p (along h k inc j l o r p (Subset.refl _) u)

end Twin
end Magnets
