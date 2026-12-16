import Gibbs.Polymer.Cuts

/-! # Converting site separations to polymer factorizations -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Polymer
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d} {x y : α}
  {S T A B C : Finset α} {P Q U : Finset (Finset α)} {X Y : Region d}

variable {β : Type*} [Semiring β] {f g h : Finset α → β}

lemma join_iff (l : R ≤ L) (u : Remote (link loc L) P Q) :
    Packed (grid loc R) (P ∪ Q) ↔ Packed (grid loc R) P ∧ Packed (grid loc R) Q :=
  ⟨fun a => ⟨a.shrink subset_union_left,a.shrink subset_union_right⟩,
    fun ⟨a,b⟩ => a.join b (fun _ i _ j => remote l (u _ i _ j))⟩

lemma cut_gas (l : R ≤ L) (i : P ⊆ chunks (grid loc R) S) (j : Q ⊆ chunks (grid loc R) S)
    (u : Remote (link loc L) P Q)
    (k : Packed (grid loc R) P → Packed (grid loc R) Q →
      Separated loc R L (flat P) (flat Q) → f (flat P ∪ flat Q) = g (flat P) * h (flat Q)) :
    gas (grid loc R) f (P ∪ Q) = gas (grid loc R) g P * gas (grid loc R) h Q := by
  by_cases e : Packed (grid loc R) (P ∪ Q)
  · obtain ⟨a,b⟩ := (join_iff l u).mp e
    rw [gas_of _ e,flat_join,gas_of _ a,gas_of _ b]
    exact k a b (by rwa [Separated,a.parts_flat i,b.parts_flat j])
  · rw [gas_off _ e]
    by_cases t : Packed (grid loc R) P
    · rw [gas_off _ (show ¬Packed (grid loc R) Q from
        fun r => e ((join_iff l u).mpr ⟨t,r⟩)),mul_zero]
    · rw [gas_off _ t,zero_mul]

lemma Splits.gas (k : Splits loc R L S f) (l : R ≤ L) :
    Factors (link loc L) (chunks (grid loc R) S) (Dilute.gas (grid loc R) f) :=
  fun _ i _ j r => cut_gas l i j r (fun _ _ => k _ (flat_sub i) _ (flat_sub j))

lemma gas_dom {a : Finset α → ℂ} {w : Finset α → ℝ}
    (h : Dom S a w) (G : Graph α) : Dom (chunks G S) (gas G a) (gas G w) := by
  intro P i
  by_cases q : Packed G P
  · rw [gas_of _ q,gas_of _ q]
    exact h _ (flat_sub i)
  · rw [gas_off _ q,gas_off _ q,norm_zero]

lemma gas_positive {w : Finset α → ℝ} (h : Dilute.Positive S w) (G : Graph α) :
    Dilute.Positive (chunks G S) (gas G w) := by
  intro P i
  by_cases q : Packed G P
  · rw [gas_of _ q]
    exact h _ (flat_sub i)
  · rw [gas_off _ q]

lemma gas_cx (w : Finset α → ℝ) (G : Graph α) : gas G (cx w) = cx (gas G w) := by
  funext P
  dsimp [gas,cx]
  split <;> simp

theorem Scale.nonzero (c : Scale d R L) (l : R ≤ L) (u : Sparse loc S)
    {w : Finset α → ℂ} (b : Bound S c.q w) (e : w ∅ ≠ 0) (k : Splits loc R L S w) :
    Z w S ≠ 0 := by
  rw [← Z_gas (grid loc R)]
  exact (c.reserve u).nonzero (k.gas l) (b.gas c.pos.le _) (by rwa [gas_empty])


end Gibbs.Polymer
