import Gibbs.Open3.Footprints
import Gibbs.Open3.Condition
import Gibbs.Open3.Sensitivity

/-! # Changing the list of background defects -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Bicolor
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

namespace Bath
variable {H : Bath Λ} {I J : Sensor Λ} {q : ℝ}

theorem change (g : Regular H) (m : Simple M) (h : RealLaw H M)
    (p : Probe M N X) (f : Ω ⊆ Λ) (v : X ⊆ Ω)
    (a : Misses Λ Ω V) (j : V ⊆ H.objects) (U : ListOf d) :
    Change loc 50 480 (flags Λ) X (Λ \ Ω) (H.mass M (U ∪ V)) (H.mass M U)
      (H.kernel N (U ∪ V)) (H.kernel N U) := by
  refine ⟨positive _ _ _,positive _ _ _,g.mass m _,g.mass m _,h.dom p.dom _,h.dom p.dom _,?_⟩
  intro A i B k t u w
  have b := exterior i w
  refine ⟨p.side g m h i k t u _,?_,?_⟩
  · rw [p.side g m h i k t u,kernel_join a f j p.reader v b]
  rw [mass,kernel_join a f j m.reader (empty_subset _) b];rfl

def errorAt (X : Region d) (r : ℕ) :=
  2 * (X.card : ℝ) * Real.exp (-spanRate 50 480 * r)

lemma errorAt_nonneg (X : Region d) (r : ℕ) : 0 ≤ errorAt X r := by
  unfold errorAt
  positivity

theorem sensitivity (g : Regular H) (m : Simple M) (h : RealLaw H M)
    (p : Probe M N X) (s : Scale d 50 480) (l : Fits H M s.q)
    (a : Misses Λ (hood Λ X r) V) (j : V ⊆ H.objects) (U : ListOf d) :
    ‖H.mean M N (U ∪ V) - H.mean M N U‖ ≤ errorAt X r := by
  have e : Apart r X (Λ \ hood Λ X r) := by
    intro x i y k t
    exact (mem_sdiff.mp k).2 (mem_hood.mpr ⟨(mem_sdiff.mp k).1,x,i,t⟩)
  exact (change g m h p hood_sub (sub_hood p.sub) a j U).normalized
    (by decide) s (sparse _) e (mass_bound (l.bound _)) (mass_bound (l.bound _))
    (h.pos _) (h.pos _) (h.eval _ _) (h.eval _ _)

theorem trimmed {f : Region d → Region d}
    (g : Regular H) (m : Simple M) (h : RealLaw H M)
    (p : Probe M N X) (s : Scale d 50 480) (l : Fits H M s.q)
    (v : ∀ C ∈ H.objects, shadow Λ C ⊆ f C) (i : U ⊆ H.objects) (r : ℕ) :
    ‖H.mean M N U - Signed.trim (Touches f (hood Λ X r)) (H.mean M N) U‖ ≤
      errorAt X r := by
  let W := U.filter (Touches f (hood Λ X r))
  have b : W ⊆ U := filter_subset ..
  have a : Misses Λ (hood Λ X r) (U \ W) := by
    intro C j
    obtain ⟨u,t⟩ := mem_sdiff.mp j
    exact disjoint_left.mpr fun x k l => t (mem_filter.mpr ⟨u,x,k,v _ (i u) l⟩)
  have e := sensitivity g m h p s l a (sdiff_subset.trans i) W
  rwa [union_sdiff_of_subset b] at e

end Bath
end Gibbs.Open3
