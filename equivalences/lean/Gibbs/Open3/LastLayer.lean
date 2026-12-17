import Gibbs.Open3.Relative

/-! # Contracting a box between two pinned caps

An interval sweep of a closed one-form can leave only the last vertical
layer. Its value there is constant across the horizontal section.
-/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms
open scoped Classical
namespace Gibbs.Open3
variable {d : ℕ} {V : Box d} {I : Finset (Fin d)} {i j k : Fin d}
  {f g : Forms.Field d} {x y : Site d} {b a t : ℤ}

structure Ends (J : Line) (a b : ℤ) : Prop where
  low : J.vertex a
  high : J.vertex b
  left : J.ban a
  right : J.ban b
  both : ∀ x, J.vertex x → J.ban x → x = a ∨ x = b

lemma Ends.lift {J : Line} (q : Ends J a b) (h : J.vertex t) (l : t ≠ b)
    (u : ℤ → LineValue) :
    (Rule.full a).lift J u t = primitive J u t + primitive J u a := by
  by_cases e : J.ban t
  · have v := (q.both t h e).resolve_right l
    subst t
    rw [cancel,Rule.lift,if_neg (fun p => p.1.2 e)]
  exact if_pos ⟨⟨h,e⟩,trivial⟩

lemma Ends.last (q : Ends (V k) a b) (h : k ∈ I) (p : Typed V I 1 f)
    (e : Forms.diff V I f = 0) (w : ∀ t, (V k).vertex t → t ≤ b)
    (j : sweep V I k (Rule.full a) f x ≠ 0) : x k = b-1 := by
  have u := (p.add (p.lift h (Rule.full a)).diff) x j
  by_cases l : x k % 2 = 0
  · have z : row k f x a = 0 := by
      by_contra i
      have m := (p _ (show f (update x k a) ≠ 0 from i)).1 k
      rw [update_self] at m
      exact (m.even q.low.1).2 q.left
    have r : row k f x (x k) = f x := by rw [row,update_eq_self]
    have v : row k f x (x k) ≠ 0 → (V k).active (x k) ∧ (Rule.full a).keep (x k) := by
      rw [r]
      exact fun i => ⟨(p _ i).1 k,trivial⟩
    exact (j (by rw [at_point h e,diff_even l,zero_add,local_diff _ q.low z l v,r,cancel])).elim
  have m := (u.1 k).odd (by omega)
  have t := w _ m.high
  by_contra i
  have r : (V k).diff ((Rule.full a).lift (V k) (row k f x)) (x k) = f x := by
    rw [diff_at m,q.lift m.low (by omega),q.lift m.high (by omega),add_add_add_comm,
      cancel,add_zero,step m,row,update_eq_self]
  have v : ¬((V k).free (x k) ∧ (Rule.full a).keep (x k)) := fun w => l w.1.1.1
  exact j (by rw [at_point h e,r,Rule.lift,if_neg v,add_zero,cancel])

lemma unique_dir (v : degree I x = 1) (h : k ∈ I) (m : x k % 2 = 1)
    (i' : i ∈ I) (e : i ≠ k) : x i % 2 = 0 := by
  by_contra q
  exact e (card_le_one.mp (show (I.filter fun l => x l % 2 = 1).card ≤ 1 from v.le)
    i (mem_filter.mpr ⟨i',by omega⟩) k (mem_filter.mpr ⟨h,m⟩))

lemma vertical_diff (a : k ∈ I) (w : x k % 2 = 1) (u : degree I x = 1)
    (f : Forms.Field d) (V : Box d) :
    Forms.diff V I f x = dir V k f x := by
  rw [Forms.diff,sum_apply,sum_eq_single_of_mem k a]
  exact fun l i e => diff_even (unique_dir u a w i e)

/-- The derivative vanishes in every other direction when all
components except vertical edges have been removed. -/
lemma horizontal_dir (q : Typed V I 1 g) (e : Forms.diff V I g = 0)
    (l : ∀ x, g x ≠ 0 → x k % 2 = 1) (a : k ∈ I) (u : i ∈ I) :
    dir V i g = 0 := by
  funext x
  by_contra n
  obtain ⟨r,t,b,_,j⟩ := dir_use (show dir V i g x ≠ 0 from n)
  have o : Forms.diff V I g x = dir V i g x := by
    rw [Forms.diff,sum_apply,sum_eq_single_of_mem i u]
    intro y h w
    by_cases d : y = k
    · subst y
      by_contra m
      obtain ⟨_,p,f,_,s⟩ := dir_use m
      have t := l _ s
      rw [update_self] at t
      have := f.1
      omega
    have p := unique_dir (q _ j).2 a (l _ j) h d
    rw [update_of_ne w] at p
    exact diff_even p
  exact n (o.symm.trans (congrFun e x))

lemma dir_constant (z : dir V i g = 0) (p : (V i).vertex (x i)) (q : (V i).vertex t) :
    g (update x i t) = g x := by
  have u (s) (h : (V i).edge s) : row i g x (s+1) = row i g x (s-1) := by
    have m := congrFun z (update x i s)
    have l : (V i).edge (update x i s i) := by rwa [update_self]
    rw [dir_val l] at m
    simp only [update_self,update_idem,Pi.zero_apply] at m
    exact add_left_cancel (m.trans (cancel _).symm)
  have k : row i g x t = row i g x (x i) := by
    rcases le_total (x i) t with h|h
    · exact constant p q h (row i g x) u
    exact (constant q p h (row i g x) u).symm
  simpa [row] using k

end Gibbs.Open3
