import Gibbs.Polymer.Constants

/-! # Separation and weights stated on the underlying sites -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Polymer
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d} {x y : α}
  {S T A B C : Finset α} {P Q U : Finset (Finset α)} {X Y : Region d}

def Separated (loc : α → Site d) (R L : ℕ) (A B : Finset α) :=
  Remote (link loc L) (parts (grid loc R) A) (parts (grid loc R) B)
def Avoids (loc : α → Site d) (R L : ℕ) (A : Finset α) (X : Region d) :=
  ¬Reaches (hits loc L X) (parts (grid loc R) A)

omit [DecidableEq α] in
lemma Separated.symm (h : Separated loc R L A B) : Separated loc R L B A :=
  Remote.symm h

lemma Separated.remote (h : Separated loc R L A B) (k : R ≤ L) :
    Remote (grid loc R) A B := by
  simpa only [flat_parts] using
    (flat_remote (P := parts (grid loc R) A) (Q := parts (grid loc R) B)
      fun _ i _ j => Polymer.remote k (h _ i _ j))

lemma Separated.pair (h : Separated loc R L A B) (a : Linked (grid loc R) S)
    (u : S ⊆ A) (b : Linked (grid loc R) T) (v : T ⊆ B) (i : x ∈ S) (j : y ∈ T) :
    ¬Near (L * min S.card T.card) (loc x) (loc y) := by
  obtain ⟨C,k,p⟩ := piece (grid loc R) (u i)
  obtain ⟨D,l,q⟩ := piece (grid loc R) (v j)
  have r := a.sub (k.2.1.shrink u) ⟨x,mem_inter.mpr ⟨i,p⟩⟩
  have t := b.sub (l.2.1.shrink v) ⟨y,mem_inter.mpr ⟨j,q⟩⟩
  exact fun n => h C (mem_parts.mpr k) D (mem_parts.mpr l)
    (Or.inr ⟨x,p,y,q,n.mono (Nat.mul_le_mul_left _ (min_le_min (card_le_card r) (card_le_card t)))⟩)

lemma Avoids.near (h : Avoids loc R L A X) (a : Linked (grid loc R) S)
    (u : S ⊆ A) (i : x ∈ S) {y : Site d} (j : y ∈ X) :
    ¬Near (L * S.card) y (loc x) := by
  obtain ⟨C,k,p⟩ := piece (grid loc R) (u i)
  have r := a.sub (k.2.1.shrink u) ⟨x,mem_inter.mpr ⟨i,p⟩⟩
  exact fun n => h ⟨C,mem_parts.mpr k,y,j,x,p,n.mono (Nat.mul_le_mul_left _ (card_le_card r))⟩

def Bound {β : Type*} [Norm β] (S : Finset α) (q : ℝ) (f : Finset α → β) :=
  ∀ U ⊆ S, ‖f U‖ ≤ q ^ U.card

def Splits {β : Type*} [Semiring β] (loc : α → Site d) (R L : ℕ)
    (S : Finset α) (f : Finset α → β) :=
  ∀ A ⊆ S, ∀ B ⊆ S, Separated loc R L A B → f (A ∪ B) = f A * f B

variable {β : Type*}

lemma Bound.gas [NormedAddCommGroup β] {q : ℝ} {f : Finset α → β}
    (h : Bound S q f) (a : 0 ≤ q) (G : Graph α) :
    Major (chunks G S) (Dilute.gas G f) (weight q) := by
  intro P t
  by_cases u : Packed G P
  · rw [gas_of _ u]
    apply le_trans (h _ (flat_sub t))
    rw [u.count,← prod_pow_eq_pow_sum]
    exact le_rfl
  · rw [gas_off _ u,norm_zero]
    exact prod_nonneg fun _ _ => pow_nonneg a _


end Gibbs.Polymer
