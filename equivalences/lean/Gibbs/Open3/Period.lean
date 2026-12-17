import Gibbs.Open3.LastLayer
import Gibbs.Open3.Restriction

/-! # The relative class is measured by one vertical path -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge
open scoped Classical symmDiff
namespace Gibbs.Open3
local notation "𝔹" => LineValue
variable {d n a r k : ℕ} {W V U : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y P : Region d} {s t : Bits Λ}
variable {a' b : ℤ} {j' : Fin d}

def line (V : Box d) (i : Fin d) (x : Site d) (b : ℤ) :=
  (segment (V i) b).image (update x i)

def period (V : Box d) (i : Fin d) (x : Site d) (b : ℤ) (f : Forms.Field d) :=
  primitive (V i) (row i f x) b

lemma period_sum (V : Box d) (i : Fin d) (x : Site d) (b : ℤ) (f : Forms.Field d) :
    period V i x b f = ∑ y ∈ line V i x b, f y := by
  rw [line,sum_image]
  · rfl
  intro s _ t _ e
  simpa using congrFun e i

lemma period_add (V : Box d) (i : Fin d) (x : Site d) (b : ℤ) (f g : Forms.Field d) :
    period V i x b (f+g) = period V i x b f + period V i x b g := by
  simp only [period_sum,Pi.add_apply,sum_add_distrib]

lemma period_eq (h : ∀ y ∈ line V i x b, f y = g y) :
    period V i x b f = period V i x b g := by
  rw [period_sum,period_sum]
  exact sum_congr rfl h

structure FullLine (V : Box d) (I : Finset (Fin d)) (i : Fin d)
    (x : Site d) (a b : ℤ) : Prop extends Ends (V i) a b where
  dir : i ∈ I
  min : ∀ t, (V i).vertex t → a ≤ t
  max : ∀ t, (V i).vertex t → t ≤ b
  ends : a < b
  active : ∀ t, (V i).edge t → isEdge V I (update x i t)

namespace FullLine
variable (p : FullLine V I i x a' b)
include p

lemma top : (V i).edge (b-1) := by
  have a := p.low.1
  have h := p.high.1
  have l := p.low.2.1
  have u := p.high.2.2
  have := p.ends
  exact ⟨by omega,by omega,by omega⟩

lemma valid (u : y ∈ line V i x b) : isEdge V I y := by
  obtain ⟨t,h,rfl⟩ := mem_image.mp u
  exact p.active t (mem_segment.mp h).1

lemma at_top (q : ∀ y, f y ≠ 0 → y i = b-1) :
    period V i x b f = f (update x i (b-1)) := by
  unfold period primitive
  rw [sum_eq_single_of_mem (b-1) (mem_segment.mpr ⟨p.top,by omega⟩)]
  · rfl
  intro t _ h
  exact Classical.byContradiction fun w => h (by simpa using q _ (show f (update x i t) ≠ 0 from w))

lemma exact_period (q : Typed V I 0 g) : period V i x b (Forms.diff V I g) = 0 := by
  have w (t) (e : (V i).edge t) :
      row i (Forms.diff V I g) x t = (V i).diff (row i g x) t := by
    unfold row
    rw [vertical_diff p.dir (by rw [update_self]; exact e.1) (p.active _ e).2,Forms.dir,
      update_self]
    congr 1
    funext u
    simp [row]
  have z : period V i x b (Forms.diff V I g) =
      primitive (V i) ((V i).diff (row i g x)) b :=
    sum_congr rfl fun _ h => w _ (mem_segment.mp h).1
  have h (t : ℤ) (u : (V i).vertex t) (v : (V i).ban t) : row i g x t = 0 := by
    by_contra l
    have y := (q _ (show g (update x i t) ≠ 0 from l)).1 i
    rw [update_self] at y
    exact (y.even u.1).2 v
  have y := telescope p.high p.low (row i g x)
  have u : segment (V i) a' = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t j
    obtain ⟨r,s⟩ := mem_segment.mp j
    have := p.min _ r.low
    omega
  have v : primitive (V i) ((V i).diff (row i g x)) a' = 0 := by
    rw [primitive,u,sum_empty]
  rw [h _ p.low p.left,h _ p.high p.right,v,add_zero,add_zero] at y
  exact z.trans y

lemma zero_sweep (q : Typed V I 1 f) (e : Forms.diff V I f = 0)
    (w : period V i x b f = 0) :
    sweep V I i (Rule.full a') f (update x i (b-1)) = 0 := by
  rw [← p.at_top (fun y l => p.toEnds.last p.dir q e p.max l),sweep,period_add,w,
    p.exact_period (q.lift p.dir _),add_zero]

lemma zero_form (q : Typed V I 1 g) (e : Forms.diff V I g = 0)
    (l : ∀ y, g y ≠ 0 → y i = b-1) (w : g (update x i (b-1)) = 0)
    (same : ∀ y, Active V y → ∀ j, j ∉ I → y j = x j) : g = 0 := by
  have o (y) (h : g y ≠ 0) : y i % 2 = 1 := by rw [l y h];exact p.top.1
  have col := (p.active _ p.top).1
  have move (y) (u : g y ≠ 0) (j) (s : j ∈ I) (t : j ≠ i) : g (update y j (x j)) = g y := by
    have j' := col j
    rw [update_of_ne t] at j'
    have b' : update x i (b-1) i % 2 = 1 := by rw [update_self];exact p.top.1
    have k := unique_dir (p.active _ p.top).2 p.dir b' s t
    rw [update_of_ne t] at k
    exact dir_constant (horizontal_dir q e o p.dir s)
      (((q _ u).1 j).even (unique_dir (q _ u).2 p.dir (o _ u) s t)).1 (j'.even k).1
  funext y
  by_contra v
  have z : ∀ J : Finset (Fin d), J ⊆ I.erase i →
      ∃ u, g u ≠ 0 ∧ ∀ j, u j = (if j ∈ J then x j else y j) := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact fun _ => ⟨y,v,by simp⟩
    | @insert j J h ih =>
      intro s
      obtain ⟨n,r⟩ := mem_erase.mp (s (mem_insert_self _ _))
      obtain ⟨u,b,t⟩ := ih ((subset_insert _ _).trans s)
      refine ⟨update u j (x j),by rw [move u b j r n];exact b,fun k => ?_⟩
      by_cases a : k = j
      · subst k;simp
      simp [a,t]
  obtain ⟨u,r,t⟩ := z _ (Subset.refl _)
  have h : u = update x i (b-1) := by
    funext j
    by_cases a : j = i
    · subst j;rw [update_self,l _ r]
    rw [update_of_ne a]
    by_cases j' : j ∈ I
    · rw [t,if_pos (mem_erase.mpr ⟨a,j'⟩)]
    exact same _ (q _ r).1 _ j'
  exact r (h.symm ▸ w)

lemma solve (q : Typed V I 1 f) (e : Forms.diff V I f = 0)
    (w : period V i x b f = 0)
    (same : ∀ y, Active V y → ∀ j, j ∉ I → y j = x j) :
    ∃ g, Typed V I 0 g ∧ Forms.diff V I g = f := by
  let u := q.lift p.dir (Rule.full a')
  have z : sweep V I i (Rule.full a') f = 0 :=
    p.zero_form (q.add u.diff) (by rw [sweep,Forms.diff_add,e,square,add_zero])
      (fun _ h => p.toEnds.last p.dir q e p.max h) (p.zero_sweep q e w) same
  exact ⟨_,u,add_left_cancel (z.trans (Forms.add_self _).symm)⟩

end FullLine
end Gibbs.Open3
