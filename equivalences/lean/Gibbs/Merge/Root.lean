import Gibbs.Merge.Credit
import Gibbs.Merge.ListSum

/-! # Sum over all groups near a prescribed site -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}
variable {K : Site d → Site d → ℝ} {z : Site d} {l t : List α} {u : ℝ}

variable {q : ℝ} {h : ℕ}

def touches (loc : α → Site d) (b k : ℕ) (z : Site d) (A : Finset α) :=
  ∃ x ∈ A, Near (reach b k A.card) z (loc x)

lemma Pays.list (a : Pays loc S K b k h q) (e : 0 < q) (f : q ≤ 1)
    (r : Animal loc b k A) (t : A ⊆ S) (w : touches loc b k z A) :
    ∃ l : List α, l ≠ [] ∧ l.toFinset = A ∧ Polymer.weight (q^2) A ≤ cost loc K z l := by
  obtain ⟨x,i,j⟩ := w
  obtain ⟨l,_,p,c⟩ := a.circuit e r t _ i
  have g := card_pos.mpr r.some
  refine ⟨x::l,List.cons_ne_nil _ _,by rw [List.toFinset_cons,p],
    (upfront e f g h).trans ?_⟩
  rw [cost]
  exact mul_le_mul (a _ _ (t i) _ g (card_le_card t) j) c (sq_nonneg _)
    ((show 0 ≤ toll q h A.card by unfold toll;positivity).trans (a _ _ (t i) _ g (card_le_card t) j))

lemma Cheap.collect (r : Cheap loc S K) (p : ∀ z y, 0 ≤ K z y)
    (t : ∀ A ∈ P, A ⊆ S)
    (g : ∀ A ∈ P, ∃ l : List α, l ≠ [] ∧ l.toFinset = A ∧ Polymer.weight u A ≤ cost loc K z l) :
    ∑ A ∈ P, Polymer.weight u A ≤ 1 := by
  choose! L i j a using g
  let n := P.sup fun A => (L A).length
  have v : P.image L ⊆ starts S n := by
    intro l m
    obtain ⟨A,e,rfl⟩ := mem_image.mp m
    exact listed' ((j A e).le.trans (t _ e)) (le_sup (f := fun B => (L B).length) e) (i _ e)
  have inj : Set.InjOn L (↑P) :=
    fun A h B k y => (j A h).symm.trans ((congrArg List.toFinset y).trans (j B k))
  apply le_trans _ (r.all p n z)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => cost_nonneg p _ _))
  rw [sum_image inj]
  exact sum_le_sum a

theorem rooted (a : Pays loc S K b k h q) (e : 0 < q) (f : q ≤ 1)
    (r : Cheap loc S K) (p : ∀ z y, 0 ≤ K z y) (z : Site d) :
    ∑ A ∈ animals loc b k S with touches loc b k z A, Polymer.weight (q^2) A ≤ 1 := by
  apply r.collect p (fun _ i => (belonging.mp (mem_filter.mp i).1).1)
  intro A i
  obtain ⟨j,w⟩ := mem_filter.mp i
  obtain ⟨t,v⟩ := belonging.mp j
  exact a.list e f v t w


end Gibbs.Merge
