import Gibbs.Forms.Sweep

/-! # Reduce closed fields to a single parity pattern -/
noncomputable section
open Finset Function Gibbs.Interval
open scoped Classical
namespace Gibbs.Forms
local notation "𝔹" => LineValue
variable {d : ℕ}
variable {W V : Box d} {I J : Finset (Fin d)} {i j : Fin d}
  {f g h : Field d} {x y z : Site d} {m : Rule} {r k a : ℕ} {t : ℤ}

/-- The estimates are indexed by the number of axes already processed. -/
structure Plan (W : Box d) (I : Finset (Fin d)) (r k : ℕ) (U : ℕ → Field d → Prop) : Prop where
  initial : U 0 0
  step : ∀ n < I.card, ∀ i ∈ I, ∀ f, Typed W I (r+1) f → diff W I f = 0 → U n f →
    ∃ m, U (n+1) (sweep W I i m f) ∧
      (∀ g, U n g → U (n+1) (g + lift W i m f)) ∧
      ∀ x, sweep W I i m f x ≠ 0 → x i % 2 = k

variable {U : ℕ → Field d → Prop}

lemma Plan.induct (b : Plan W I r k U) (p : Typed W I (r+1) f) (e : diff W I f = 0)
    (o : U 0 f) (j : J ⊆ I) :
    ∃ g, Typed W I r g ∧ U J.card g ∧ U J.card (f + diff W I g) ∧
      ∀ x, (f + diff W I g) x ≠ 0 → ∀ i ∈ J, x i % 2 = k := by
  induction J using Finset.induction_on with
  | empty =>
    have z : diff W I 0 = 0 := by
      rw [diff]
      exact sum_eq_zero fun i _ => by funext;simp [dir,Line.diff,row]
    exact ⟨0,Typed.zero _ _ _,b.initial,by simpa only [z,add_zero] using o,by simp⟩
  | @insert i J a ih =>
    have t := insert_subset_iff.mp j
    obtain ⟨g,u,v,q,l⟩ := ih t.2
    have w := p.add u.diff
    have h : diff W I (f + diff W I g) = 0 := by rw [diff_add,e,square,add_zero]
    have n := card_le_card j
    rw [card_insert_of_notMem a] at n ⊢
    obtain ⟨m,z,y,d⟩ := b.step _ n i t.1 _ w h q
    refine ⟨_,u.add (w.lift t.1 m),y _ v,?_⟩
    rw [diff_add W I g,← add_assoc]
    refine ⟨z,?_⟩
    intro x o' j' s
    rcases mem_insert.mp s with rfl|s
    · exact d _ o'
    obtain ⟨t',v'⟩ := used (m := m) t.1 h o'
    have g' := l _ v' _ s
    rwa [update_of_ne (show j' ≠ i from fun e => a (e ▸ s))] at g'

theorem Plan.solve (b : Plan W I r k U) (p : Typed W I (r+1) f) (e : diff W I f = 0)
    (o : U 0 f) (v : ∀ x : Site d, degree I x = r+1 → (∀ i ∈ I, x i % 2 = k) → False) :
    ∃ g, Typed W I r g ∧ U I.card g ∧ diff W I g = f := by
  obtain ⟨g,u,h,_,l⟩ := b.induct p e o (Subset.refl _)
  refine ⟨g,u,h,?_⟩
  have z : f + diff W I g = 0 := funext fun x =>
    Classical.byContradiction fun n => v x ((p.add u.diff) _ n).2 (l _ n)
  exact add_left_cancel (z.trans (add_self _).symm)


end Gibbs.Forms
