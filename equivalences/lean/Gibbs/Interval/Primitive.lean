import Gibbs.Interval.Sum

/-! # Two choices of boundary condition for the interval primitive -/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Interval

local notation "𝔹" => LineValue
variable {I : Line} {x y b : ℤ} {f g : ℤ → 𝔹}

structure Rule where
  base : ℤ
  keep : ℤ → Prop

def Rule.lift (m : Rule) (I : Line) (f : ℤ → 𝔹) (x : ℤ) :=
  if I.free x ∧ m.keep x then primitive I f x + primitive I f m.base else 0

def Rule.full (b : ℤ) : Rule := ⟨b,fun _ => True⟩
def Based (I : Line) (b : ℤ) := ∀ x, I.vertex x → I.ban x → x = b

lemma Rule.lift_add (m : Rule) (I : Line) (f g : ℤ → 𝔹) :
    m.lift I (f+g) = m.lift I f + m.lift I g := by
  funext x
  simp only [Rule.lift,Pi.add_apply,primitive,sum_add_distrib]
  split <;> simp [add_add_add_comm]

lemma Rule.lift_zero (m : Rule) (I : Line) : m.lift I 0 = 0 := by
  ext x
  simp [Rule.lift,primitive]

lemma Rule.lift_congr (m : Rule) (h : ∀ y, I.edge y → f y = g y) :
    m.lift I f = m.lift I g := by
  have e (x) : primitive I f x = primitive I g x :=
    sum_congr rfl fun i j => h i (mem_segment.mp j).1
  funext x
  rw [Rule.lift,Rule.lift,e x,e m.base]

lemma full_at (p : Based I b) (a : I.vertex x) (f : ℤ → 𝔹) :
    (Rule.full b).lift I f x = primitive I f x + primitive I f b := by
  by_cases h : I.ban x
  · rw [p x a h,cancel,Rule.lift]
    exact if_neg fun t => t.1.2 (p x a h ▸ h)
  exact if_pos ⟨⟨a,h⟩,trivial⟩

lemma full_diff (p : Based I b) (a : I.edge x) (f : ℤ → 𝔹) :
    I.diff ((Rule.full b).lift I f) x = f x := by
  rw [diff_at a,full_at p a.low,full_at p a.high,add_add_add_comm,cancel,add_zero,step a]

lemma local_diff (m : Rule) (u : I.vertex m.base) (z : f m.base = 0)
    (e : x%2 = 0) (h : f x ≠ 0 → I.active x ∧ m.keep x) :
    m.lift I (I.diff f) x = f x := by
  rw [Rule.lift]
  split
  next i => rw [telescope i.1.1 u,z,add_zero]
  next j =>
    exact (Classical.byContradiction fun n => j ⟨(h n).1.even e,(h n).2⟩ : f x = 0).symm


end Gibbs.Interval
