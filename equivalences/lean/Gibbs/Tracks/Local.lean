import Gibbs.Tracks.Clamp

/-! # Read or supply the three kinds of local equations -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}
variable {j t : Test} {s u : Source} {w v : Style}

variable {m : Ports}
lemma feed_eq (h : (device w g c).ok m) (a : used g s)
    (l : Feed w s (tap c p)) (r : Feed w s (tap c q)) : m p = m q := by
  by_cases i : p = q
  · exact congrArg _ i
  exact eq_of_double (h _ (Or.inr (Or.inl ⟨s,a,p,q,i,l,r,rfl⟩)))

lemma update (h : (device w g c).ok m) (i : p ≠ q)
    (l : Rail t (tap c p)) (r : Rail t (tap c q)) :
    m p + m q = changeAt w g t c (m west) :=
  eq_of_double (h (fun m => m p + m q + changeAt w g t c (m west)) (Or.inr (Or.inr ⟨t,p,q,i,l,r,rfl⟩)))

lemma local_ok
    (z : ∀ s, Pin w c s → m (opposite (fromSide s)) = 0)
    (h : ∀ s, used g s → ∀ p q, Feed w s (tap c p) → Feed w s (tap c q) → m p = m q)
    (r : ∀ t p q, p ≠ q → Rail t (tap c p) → Rail t (tap c q) →
      m p + m q = changeAt w g t c (m west)) : (device w g c).ok m := by
  rintro _ (⟨s,i,rfl⟩|⟨s,u,p,q,_,m,n,rfl⟩|⟨t,p,q,i,m,n,rfl⟩)
  · exact z _ i
  · dsimp only
    rw [h _ u _ _ m n,double]
  · dsimp only
    rw [r _ _ _ i m n,double]

lemma outer_live (h : Outside c p) (l : (device w g c).live q) :
    ∃ s, used g s ∧ onRay w s c p q := by
  rcases l with ⟨s,v,z⟩|⟨t,j⟩
  · exact ⟨s,v,h.ray.mp z⟩
  · exact (h.no_loop t _ j).elim


end Gibbs.Tracks
