import Gibbs.Forms.Support

/-! # Operators acting in different coordinates commute -/
noncomputable section
open Finset Function Gibbs.Interval
open scoped Classical
namespace Gibbs.Forms
local notation "𝔹" => LineValue
variable {d : ℕ}
variable {W V : Box d} {I J : Finset (Fin d)} {i j : Fin d}
  {f g h : Field d} {x y z : Site d} {m : Rule} {r k a : ℕ} {t : ℤ}

abbrev Lin := (ℤ → 𝔹) → (ℤ → 𝔹)
def act (i : Fin d) (A : Lin) (f : Field d) : Field d := fun x => A (row i f x) (x i)

lemma across (h : i ≠ j) (W : Box d) (A : Lin) (p : ∀ u v, A (u+v) = A u + A v)
    (f : Field d) : dir W j (act i A f) = act i A (dir W j f) := by
  have z : A 0 = 0 := by
    have w := p 0 0
    simpa only [add_zero] using w.trans (show A 0 + A 0 = 0 by funext;simp)
  funext x
  by_cases g : (W j).edge (x j)
  · have l : row i (dir W j f) x =
        row i f (update x j (x j-1)) + row i f (update x j (x j+1)) := by
      funext b
      have u : (W j).edge ((update x i b) j) := by rw [update_of_ne h.symm];exact g
      simp only [row,dir_val u,update_of_ne h.symm,update_comm h,Pi.add_apply]
    rw [dir_val g,act,act,act,l,p,Pi.add_apply,update_of_ne h,update_of_ne h]
  · have l : row i (dir W j f) x = 0 := by
      funext b
      rw [row,dir,update_of_ne h.symm,diff_off g]
      rfl
    rw [dir,diff_off g,act,l,z]
    rfl

lemma commute_dir (h : i ≠ j) (W : Box d) (f : Field d) :
    dir W j (dir W i f) = dir W i (dir W j f) :=
  across h W (W i).diff (Interval.diff_add _) _

lemma commute_lift (h : i ≠ j) (W : Box d) (m : Rule) (f : Field d) :
    dir W j (lift W i m f) = lift W i m (dir W j f) :=
  across h W (m.lift (W i)) (m.lift_add _) _

lemma dir_dir (W : Box d) (i : Fin d) (f : Field d) : dir W i (dir W i f) = 0 := by
  funext x
  by_contra h
  obtain ⟨_,t,v,_,l⟩ := dir_use (show dir W i (dir W i f) x ≠ 0 from h)
  exact l (by rw [dir,update_self,diff_even v.1])


end Gibbs.Forms
