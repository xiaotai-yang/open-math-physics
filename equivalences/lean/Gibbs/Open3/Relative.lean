import Gibbs.Forms.Projection

/-! # Exactness with one distinguished pinned face

The interval homotopy in the first coordinate contracts the entire
relative complex, irrespective of the number of bans in the other axes.
-/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms
open scoped Classical
namespace Gibbs.Open3
variable {d r a : ℕ} {W V : Box d} {I : Finset (Fin d)} {i : Fin d}
  {f : Forms.Field d} {x z : Site d} {t : ℤ}

def Retracts (W : Box d) (I : Finset (Fin d)) :=
  ∃ i ∈ I, ∃ t, Based (W i) t ∧ (W i).ban t ∧
    (∀ x, (W i).active x → (W i).vertex t)

lemma Retracts.exactness (h : Retracts W I) (q : Typed W I (r+1) f)
    (e : Forms.diff W I f = 0) :
    ∃ g, Typed W I r g ∧ Forms.diff W I g = f := by
  obtain ⟨i,l,t,b,k,v⟩ := h
  let m := Rule.full t
  have z : sweep W I i m f = 0 := by
    funext x
    by_contra! u
    have w := (q.add (q.lift l m).diff) x u
    have o := odd_removed l q e b u
    have y : row i f x t = 0 := by
      by_contra p
      have j := (q _ (show f (update x i t) ≠ 0 from p)).1 i
      rw [update_self] at j
      exact (j.even (v _ (w.1 i)).1).2 k
    have j : row i f x (x i) = f x := by rw [row,update_eq_self]
    have s : row i f x (x i) ≠ 0 → (W i).active (x i) ∧ m.keep (x i) := by
      rw [j]
      exact fun a => ⟨(q x a).1 i,trivial⟩
    apply u
    rw [at_point l e,diff_even o,zero_add,local_diff m (v _ (w.1 i)) y o s,j,cancel]
    rfl
  exact ⟨_,q.lift l m,add_left_cancel (z.trans (Forms.add_self _).symm)⟩

/-- Extending the box past banned end faces introduces no additional
derivative of a field supported in the original box. -/
structure Sealed (V W : Box d) (I : Finset (Fin d)) : Prop where
  sub : Forms.Sub V W
  edge : ∀ i ∈ I, ∀ t, (W i).edge t → ∀ u, (V i).free u →
    (u = t-1 ∨ u = t+1) → (V i).edge t

lemma Sealed.dir (s : Sealed V W I) (q : Typed V I r f) (h : i ∈ I) :
    Forms.dir V i f = Forms.dir W i f := by
  funext x
  by_cases m : (V i).edge (x i)
  · have w : (W i).edge (x i) :=
      ⟨m.1,(s.sub.low i).trans_lt m.2.1,m.2.2.trans_le (s.sub.high i)⟩
    rw [dir_val m,dir_val w]
  rw [Forms.dir,diff_off m]
  by_cases p : (W i).edge (x i)
  · have l (u : ℤ) (a : u = x i-1 ∨ u = x i+1) : f (update x i u) = 0 := by
      by_contra e
      have w := (q _ e).1 i
      rw [update_self] at w
      exact m (s.edge _ h _ p _ (w.even (by have := p.1; omega)) a)
    rw [dir_val p,l _ (Or.inl rfl),l _ (Or.inr rfl),add_zero]
  exact (diff_off p).symm

lemma Sealed.diff (s : Sealed V W I) (q : Typed V I r f) :
    Forms.diff V I f = Forms.diff W I f :=
  sum_congr rfl fun _ h => s.dir q h

lemma Sealed.compact (s : Sealed V W I) (q : Typed V I 2 f) (e : Forms.diff V I f = 0)
    (h : I.card = 3) (l : Long W I z (a + I.card)) (u : InBall z a f) :
    ∃ g, Typed V I 1 g ∧ InBall z (a+I.card) g ∧ Forms.diff V I g = f := by
  have j : Forms.diff W I f = 0 := (s.diff q).symm.trans e
  obtain ⟨g,b,t,k⟩ := Forms.compact l (by omega) (q.enlarge s.sub) j u
  refine ⟨_,b.restrict V,fun _ i => t _ (lim_use i).2,?_⟩
  rw [restriction b s.sub,k]
  funext x
  by_cases w : Active V x
  · exact lim_at w _
  rw [lim_off w]
  exact (Classical.byContradiction fun i => w (q _ i).1 : f x = 0).symm

end Gibbs.Open3
