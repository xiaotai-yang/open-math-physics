import Gibbs.Merge.Circuit

/-! # Pay for each long step from the smaller piece -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}
variable {K : Site d → Site d → ℝ} {z : Site d} {l t : List α} {u : ℝ}

variable {q : ℝ} {h : ℕ}

def credit (q : ℝ) (h n : ℕ) := q^(n-1)*(n:ℝ)^h
def toll (q : ℝ) (h n : ℕ) := q*2^h/(n:ℝ)^h

lemma credit_step (e : 0 < q) (o : 0 < n) (i : n ≤ m) (h : ℕ) :
    credit q h (n+m) ≤ credit q h n * credit q h m * toll q h n := by
  have l : ((n+m:ℕ):ℝ)^h ≤ (m:ℝ)^h * 2^h := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith [Nat.cast_le (α := ℝ) |>.mpr i]
  unfold credit toll
  apply le_trans (mul_le_mul_of_nonneg_left l (by positivity))
  have g : n+m-1 = (n-1)+(m-1)+1 := by omega
  rw [g,pow_succ,pow_add]
  exact le_of_eq (by field_simp)

lemma upfront (e : 0 < q) (f : q ≤ 1) (o : 0 < n) (h : ℕ) :
    (q^2)^n ≤ toll q h n * credit q h n ^ 2 := by
  have z : 1 ≤ (n:ℝ)^h := one_le_pow₀ (Nat.one_le_cast.mpr o)
  have g : q ≤ 2^h * (n:ℝ)^h := f.trans
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) z)
  unfold credit toll
  rw [← pow_mul, Nat.mul_comm, pow_mul,show q^n = q^(n-1)*q by
    rw [← pow_succ,Nat.sub_add_cancel o]]
  field_simp
  exact g

def Pays (loc : α → Site d) (S : Finset α) (K : Site d → Site d → ℝ)
    (b k h : ℕ) (q : ℝ) :=
  ∀ z, ∀ x ∈ S, ∀ n, 0 < n → n ≤ S.card →
    Near (reach b k n) z (loc x) → toll q h n ≤ K z (loc x)

lemma Pays.circuit (a : Pays loc S K b k h q) (e : 0 < q)
    (r : Animal loc b k A) (t : A ⊆ S) :
    ∀ x ∈ A, Circuit loc K A x (credit q h A.card ^ 2) := by
  induction r with
  | seed x =>
    intro y i
    rw [mem_singleton.mp i]
    exact ⟨[],rfl,by simp,by simp [credit,cost]⟩
  | @pair A B v w d' u j l r =>
    obtain ⟨x,i,y,o,f⟩ := j
    rw [min_eq_left u] at f
    have l' := subset_union_left.trans t
    have r' := subset_union_right.trans t
    have n := card_pos.mpr v.some
    have m := card_le_card l'
    intro z z'
    apply (Circuit.both (l l') (r r') i o (by unfold toll; positivity)
      (a _ _ (r' o) _ n m f) (a _ _ (l' i) _ n m f.symm) _ z').shrink
    rw [card_union_of_disjoint d']
    exact pow_le_pow_left₀ (by unfold credit; positivity) (credit_step e n u h) _


end Gibbs.Merge
