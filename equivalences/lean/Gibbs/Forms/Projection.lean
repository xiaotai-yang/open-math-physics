import Gibbs.Forms.Restrict

/-! # Restriction and cutoff of a scalar potential -/
noncomputable section
open Finset Function Gibbs.Interval
open scoped Classical
namespace Gibbs.Forms
local notation "𝔹" => LineValue
variable {d : ℕ}
variable {W V : Box d} {I J : Finset (Fin d)} {i j : Fin d}
  {f g h : Field d} {x y z : Site d} {m : Rule} {r k a : ℕ} {t : ℤ}

def limit (P : Site d → Prop) (f : Field d) : Field d := fun x => if P x then f x else 0
lemma lim_at {P : Site d → Prop} (a : P x) (f : Field d) :
    limit P f x = f x := if_pos a
lemma lim_off {P : Site d → Prop} (a : ¬P x) (f : Field d) :
    limit P f x = 0 := if_neg a
lemma lim_use {P : Site d → Prop} (a : limit P f x ≠ 0) : P x ∧ f x ≠ 0 := by
  have h : P x := Classical.byContradiction fun n => a (lim_off n _)
  exact ⟨h,by rwa [lim_at h] at a⟩

lemma Typed.limit (p : Typed W I r f) (P : Site d → Prop) :
    Typed W I r (Forms.limit P f) :=
  fun _ j => p _ (lim_use j).2

lemma Typed.restrict (p : Typed W I r f) (V : Box d) :
    Typed V I r (Forms.limit (Active V) f) :=
  fun _ j => ⟨(lim_use j).1,(p _ (lim_use j).2).2⟩

lemma restriction (p : Typed W I r f) (b : Sub V W) :
    diff V I (limit (Active V) f) = limit (Active V) (diff W I f) := by
  funext x
  by_cases a : Active V x
  · rw [lim_at a]
    exact b.compare a (fun _ h => (p _ h).1) (fun _ h => (lim_use h).1)
      (fun _ h => lim_at h _)
  · rw [lim_off a]
    exact Classical.byContradiction fun n => a ((p.restrict V).diff _ n).1

lemma local_potential (p : Typed W I (r+1) f) (b : Sub V W) (q : Single V I)
    (h : ∀ x, Active V x → diff W I f x = 0) :
    ∃ g, Typed W I r g ∧ ∀ x, Active V x → diff W I g x = f x := by
  have e : diff V I (limit (Active V) f) = 0 := by
    rw [restriction p b]
    funext x
    by_cases a : Active V x
    · exact (lim_at a _).trans (h _ a)
    · exact lim_off a _
  obtain ⟨g,u,k⟩ := exactness q (p.restrict V) e
  refine ⟨g,u.enlarge b,fun x a => ?_⟩
  rw [← u.consistent b a,k,lim_at a]


end Gibbs.Forms
