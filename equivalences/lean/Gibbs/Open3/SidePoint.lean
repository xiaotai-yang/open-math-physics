import Gibbs.Open3.Unpack
import Gibbs.Open3.SideEdit

/-! # Editing, or reversing, all checks on one boundary line -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

open Bath
variable {H J : Bath S.sites} {M N : Sensor S.sites} {U : ListOf d}
  {τ : Site d → ℝ} {g g' : Gas.Parameters d 50 480} {K W : ℝ}

open Real
variable {e : Economy d} {b : ℝ}

def penalty (e : Economy d) (q : ℕ) := (9*e.K+2*e.W+3)*q+4

lemma penalty_pos (e : Economy d) (q : ℕ) : 0 < penalty e q := by
  unfold penalty
  have := e.Kpos
  have := e.Wpos
  positivity

structure Point (S : Slab d) (E C : Region d) (e : Economy d)
    (H : Bath S.sites) (M : Sensor S.sites) : Prop where
  code : H.code = S.checks E
  ready : e.Admits H M
  tracks : S.Tracks E e.T H.n H.paths C
  inside : S.Inside E e.T H.n C

lemma edit_response (p : Edit H J M N F)
    (v : clear T H.n F x) :
    H.response M (S.sheet 1) (S.tube T H.n x) = J.response N (S.sheet 1) (S.tube T H.n x) := by
  have l : Apart 50 F (S.tube T H.n x) :=
    fun _ j _ i u => clear_room v i _ j u.symm
  have g : ∀ y ∈ S.tube T H.n x, y ∉ F := fun _ i h => l _ h _ i (near_self _ _)
  have m (s t) (e : s = t) :
      H.regionSum M s (S.tube T H.n x) = J.regionSum N t (S.tube T H.n x) := by
    apply sum_congr rfl
    intro A i
    exact region_change (Ω := S.tube T H.n x) s t p.code p.level p.paths
      p.discount p.field (fun _ u => p.outside _ (hood_sub u) (g _ u))
      (fun _ u => p.price _ (hood_sub u) (g _ u))
      (fun _ j => p.mask _ (j.trans hood_sub) (fun _ i _ a => l _ i _ (j a)))
      e _ (mem_powerset.mp i)
  rw [Bath.response,Bath.response,m _ (S.sheet 1 ⊻ J.offset) (by rw [p.offset]),m _ _ p.offset]

namespace Point

lemma changed (a : Point S E C e H M) (s : Bits S.sites) :
    Point S E C e (H.adjust s) M :=
  ⟨a.code,a.ready.adjust s,a.tracks,a.inside⟩

lemma edited (a : Point S E C e H M) (p : Edit H J M N F) (j : e.Admits J N) :
    Point S E C e J N := by
  refine ⟨p.code.symm.trans a.code,j,?_,?_⟩
  · rw [← p.level,← p.paths]
    exact a.tracks
  rw [← p.level]
  exact a.inside

lemma equal (a : Point S E C e H M) (p : Edit H J M N (S.side E)) (i : x ∈ C) :
    H.response M (S.sheet 1) (S.tube e.T H.n x) =
      J.response N (S.sheet 1) (S.tube e.T J.n x) := by
  rw [← p.level]
  exact edit_response p (a.inside x i).1

lemma positive (a : Point S E C e H M) : 0 < ‖H.small M ∅‖ :=
  norm_pos_iff.mpr (small_ne a.ready.regular a.ready.simple a.ready.gas _)

lemma reverse_eq (o : H.offset = zeros S.sites) (x : Site d) (T : ℕ) :
    (H.adjust (S.sheet 1)).response M (S.sheet 1) (S.tube T H.n x) =
      -H.response M (S.sheet 1) (S.tube T H.n x) := by
  simp only [Bath.response,regionSum,atOffset,Bath.adjust,o,Parity.add_zero,Parity.add_self,neg_sub]

end Point
end Slab
end Gibbs.Open3
