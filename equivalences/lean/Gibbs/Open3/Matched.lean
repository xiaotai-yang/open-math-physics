import Gibbs.Open3.Characters

/-! # Charging reciprocal-field insertions to the selected mask -/
noncomputable section
open Finset Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d r : ℕ} {Λ E F G U P Y X : Region d} {s t v b : Bits Λ} {Z : Code Λ}
  {x y z : Site d} {w : Bits Λ → ℂ} {μ : ℂ}
namespace Slab
variable {S : Slab d} {a : ℤ}

def reachAt (S : Slab d) (x y : Site d) : Region d :=
  (S.path x).filter fun z => z S.F.k ∈ Icc (y S.F.k - 2) (y S.F.k + 2)

lemma reachAt_card (S : Slab d) (x y : Site d) : (S.reachAt x y).card ≤ 5 := by
  have u : (S.reachAt x y).card ≤ (Icc (y S.F.k - 2) (y S.F.k + 2)).card :=
    card_le_card_of_injOn (fun z => z S.F.k) (fun _ i => (mem_filter.mp i).2)
      (fun _ i _ j h => S.path_unique (mem_filter.mp i).1 (mem_filter.mp j).1 h)
  rw [Int.card_Icc] at u
  omega

lemma path_edge (h : S.vertical x) (j : y ∈ S.path x) : isEdge S.grid S.dirs y := by
  unfold vertical at h
  exact ⟨S.active (h.valid j).1,(h.valid j).2⟩

lemma path_sites (h : S.vertical x) : S.path x ⊆ S.sites :=
  fun _ i => S.holds _ (path_edge h i).1

lemma avoids_height (h : y ∈ S.path x) (l : y ∉ Open3.Tube.shadow U (S.reachAt x)) :
    Match (hood S.sites U 2) (S.sheet (y S.F.k)) (Parity.zeros S.sites) := by
  intro j i
  obtain ⟨_,v,u,t⟩ := mem_hood.mp i
  have w := t S.F.k
  change S.sheet (y S.F.k) j = false
  by_contra! o
  have b := ((S.sheet_toggle (S.path_height h).1.1 j).mp (by simpa using o)).2
  exact l (mem_biUnion.mpr ⟨v,u,mem_filter.mpr ⟨h,mem_Icc.mpr (by omega)⟩⟩)

namespace Tube
variable {s v : Bits S.sites} {w : Bits S.sites → ℂ} {p : Site d}
variable (u : Tube S E x z r Y)
include u

lemma flip (e : (S.rel S.F.k).edge a)
    (j : p ∈ (S.checks E).read (S.sheet a))
    (i : S.path x ⊆ Y) (m : hood S.sites U 2 ⊆ Y)
    (q : Reads (hood S.sites U 2) w)
    (h : y ∈ S.path x) (l : y ∉ Open3.Tube.shadow U (S.reachAt x)) :
    ∃ g, Open3.Tube.Flip (fiber (relax (S.checks E) p (S.sheet a)) F)
      (S.path x) w phase y g := by
  obtain ⟨t,d,b⟩ := u.all_sheets e j _ (S.path_height h).1
  refine ⟨fun s => t ⊻ s,?_,fun s _ => ?_,?_,?_,?_⟩
  · intro s k
    rw [in_fiber,add_live d,in_fiber.mp k]
  · rw [← Parity.assoc,Parity.add_self,Parity.zero_add]
  · intro s _
    apply q
    have v := (b.shrink m).trans (avoids_height h l)
    exact fun z l => by simp [v z l]
  · intro s _
    rw [phase_add,phase_reads (i h) b,phase,S.sheet_value (S.path_height h).1.1,
      if_pos ⟨path_edge u.path h,rfl⟩,sign_one,neg_one_mul]
  intro s _ v k n
  rw [phase_add,phase_reads (i k) b,phase,S.sheet_value (S.path_height h).1.1,
    if_neg (fun l => n (S.path_unique k h l.2)),sign_zero,one_mul]

/-- A nonvanishing moment uses at most five reciprocal fugacities
per marked site, independently of the height and the tube diameter. -/
theorem paid_edges (e : (S.rel S.F.k).edge a)
    (j : p ∈ (S.checks E).read (S.sheet a))
    (i : S.path x ⊆ Y) (m : hood S.sites U 2 ⊆ Y)
    (q : Reads (hood S.sites U 2) w) (h : X ⊆ S.path x)
    (l : Open3.Tube.moment (fiber (relax (S.checks E) p (S.sheet a)) F) w phase X ≠ 0) :
    X.card ≤ 5 * U.card :=
  Open3.Tube.matched_card (touch := S.reachAt x) (fun _ => u.flip e j i m q) (fun _ _ => S.reachAt_card _ _) h l

end Tube
end Slab
end Gibbs.Open3
