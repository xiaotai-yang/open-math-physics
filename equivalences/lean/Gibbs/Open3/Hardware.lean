import Gibbs.Open3.Retention
import Gibbs.Open3.CutTracks

/-!
# The physical plaquette, edge, and subtraction terms

The subtraction on an edge has the support of the cell immediately to
its left. This fixes the pinned face on every restriction. The same
support survives exactly when the corresponding plaquette does.
-/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

variable {U : Slab d}

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {K J : ℝ}

def tiles (S : Slab d) := S.sites.filter (Active S.grid)
def rear (S : Slab d) (x : Site d) := cell (back S.F.i x)
def credits (S : Slab d) := kept (S.across S.edges) S.rear S.sites
def fault (S : Slab d) : Alarm d := fun _ s x => flux S.grid S.dirs s x ≠ 0
def live : Alarm d := fun _ s x => spins s x ≠ 0
def point (x : Site d) : Region d := {x}

def hardware (S : Slab d) (K : ℝ) : Interaction d :=
  charges S.tiles cell S.fault K +
    charges (S.across S.edges) point live K +
    charges (S.caps S.edges) point live K +
    charges S.credits S.rear live (-K)

def checkBound (d : ℕ) (K : ℝ) :=
  ((↑(3^d:ℕ):ℝ)*K + K + K) + (↑(3^d:ℕ):ℝ)*K

lemma checkBound_pos (d : ℕ) (i : 0 ≤ K) : 0 ≤ checkBound d K := by
  unfold checkBound
  positivity

lemma hardware_form : Diagonal (S.hardware K) :=
  ((charges_diagonal.add charges_diagonal).add charges_diagonal).add charges_diagonal

lemma hardware_herm : HermitianOn Λ (S.hardware K) :=
  ((charges_herm.add charges_herm).add charges_herm).add charges_herm

lemma small_point (x : Site d) : Small (point x) 2 := by
  intro y i z j
  rw [mem_singleton.mp i,mem_singleton.mp j]
  exact near_self _ _

lemma hardware_range : RangeOn Λ (S.hardware K) 2 :=
  ((charges_range (fun _ _ => cell_small _)).add
    (charges_range (fun _ _ => small_point _)) |>.add
    (charges_range (fun _ _ => small_point _))).add
    (charges_range (fun _ _ => cell_small _))

lemma point_count (E : Region d) (x : Site d) :
    (univ.filter fun i : E => x ∈ point i).card ≤ 1 :=
  card_le_one.mpr fun _ i _ j => Subtype.ext
    ((mem_singleton.mp (mem_filter.mp i).2).symm.trans (mem_singleton.mp (mem_filter.mp j).2))

lemma rear_count (S : Slab d) (E : Region d) (x : Site d) :
    (univ.filter fun i : E => x ∈ S.rear i).card ≤ 3^d := by
  have h : (univ.filter fun i : E => x ∈ S.rear i).card ≤ (ball x 1).card :=
    card_le_card_of_injOn (fun i : E => back S.F.i i)
      (fun _ i => mem_ball.mpr (neighbor (mem_filter.mp i).2).symm)
      (fun _ _ _ _ j => Subtype.ext (back_inj _ j))
  simpa [ball_card] using h

lemma hardware_bound (h : 0 ≤ K) : Incident Λ (S.hardware K) (checkBound d K) := by
  have p : |K| ≤ K := (abs_of_nonneg h).le
  have j (E : Region d) : Incident Λ (charges E point live K) K := by
    simpa using (charges_bound (Λ := Λ) (a := live) p (point_count E))
  exact (((charges_bound p (Gauge.count _)).add (j _)).add (j _)).add
    (charges_bound (by rwa [abs_neg]) (rear_count S _))

end Slab
end Gibbs.Open3
