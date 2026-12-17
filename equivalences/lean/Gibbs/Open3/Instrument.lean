import Gibbs.Open3.Clearing
import Gibbs.Open3.RealBias
import Gibbs.Open3.Resolution

/-! # Control of a single path inside a cut slab -/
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

open Bicolor
variable {gₜ : Gas.Parameters d 50 (2*size T)} {B₀ α : ℝ} {μ : ℂ} {ε : Bool}

def exitSite (S : Slab d) (x : Site d) :=
  update (update x S.F.k 1) S.F.i S.first

def signal (S : Slab d) (x : Site d) (H : Bath S.sites) (M : Sensor S.sites)
    (ε : Bool) (μ : ℂ) :=
  (bias ε H.code (S.exitSite x) (S.sheet 1) 50 120 H.n H.allowedSites (S.path x)
    H.price μ).weight M

def channel (S : Slab d) (T : ℕ) (x : Site d) (H : Bath S.sites) (M : Sensor S.sites)
    (ε : Bool) (μ : ℂ) :=
  Gas.pressure loc 50 (flags (S.tube T H.n x)) (S.signal x H M ε μ)

def variation (S : Slab d) (T : ℕ) (x : Site d) (H : Bath S.sites) (M : Sensor S.sites)
    (μ : ℂ) :=
  S.channel T x H M true μ⁻¹ - S.channel T x H M false μ

structure Affordable (H : Bath S.sites) (M : Sensor S.sites)
    (gₜ : Gas.Parameters d 50 (2*size T)) (B₀ : ℝ) : Prop where
  simple : Simple M
  small : gₜ.η ≤ 1/200
  field : 1 ≤ B₀
  price : ∀ x ∈ H.allowedSites, ‖H.price x‖ ≤ gₜ.activity
  mask : ∀ W ⊆ S.sites, ∀ s, ‖M W s‖ ≤ Open3.Tube.budget gₜ.activity B₀ 5 ^ W.card

lemma sizes (T : ℕ) : Sizes 2 6 50 120 (2*size T) :=
  ⟨by decide,by decide,by decide,by unfold size;omega⟩

namespace Tracks
variable (a : Tracks S E T H.n H.paths C)
include a

lemma exit_read (i : x ∈ C) :
    S.exitSite x ∈ (S.checks E).read (S.sheet 1) :=
  (a.both _ i).wall a.sub a.pins (a.path _ i) (first_layer (a.both _ i))

lemma instrument (z : H.code = S.checks E) (i : x ∈ C) (v : S.interior T H.n x)
    (h : Affordable H M gₜ B₀) (l : ‖μ‖ ≤ B₀) :
    Gas.Valid loc gₜ (flags (S.tube T H.n x)) (S.signal x H M ε μ) := by
  let Ω := S.tube T H.n x
  have j : Ω ⊆ S.sites := hood_sub
  have m : Profile.Local M Ω ∅ 2 := fun _ k => h.simple.reader _ (k.trans j)
  have p : Profile.Pair M M M Ω 50 :=
    fun _ k _ r => h.simple.pair _ (k.trans j) _ (r.trans j)
  have w : hood S.sites Ω 2 ⊆ hood S.sites {x} (buffer T H.n) := by
    intro y k
    obtain ⟨u,y',k',e⟩ := mem_hood.mp k
    exact tube_in k' u e (by omega)
  have t : S.path x ⊆ hood S.sites {x} (buffer T H.n) :=
    fun y k => w (mem_hood.mpr ⟨j (a.path_tube i k),y,a.path_tube i k,near_self _ _⟩)
  have u := a.geometry i v
  unfold signal
  rw [z]
  refine ⟨u.split (a.exit_read i) j (tube_small S T H.n x) (sizes T) a.room
    (tube_far v a.pins a.sub) m p,?_,Profile.weight_empty priced_zero h.simple.unit⟩
  exact u.bound (first_layer (a.both _ i)) (a.exit_read i) t w gₜ.activity_pos
    (gₜ.activity_le.trans gₜ.c.small) h.field l h.price m
    (fun _ k => h.mask _ (k.trans j))

lemma variation_bound (z : H.code = S.checks E) (i : x ∈ C) (v : S.interior T H.n x)
    (h : Affordable H M gₜ B₀) (l : ‖μ‖ ≤ B₀) (r : ‖μ⁻¹‖ ≤ B₀) :
    ‖S.variation T x H M μ‖ ≤ S.m/100 := by
  have e : Gas.AgreesAway loc 50 (2*size T) (flags (S.tube T H.n x))
      (S.signal x H M true μ⁻¹) (S.signal x H M false μ) (S.path x) :=
    fun _ _ j => bias_away (by unfold size;omega) j gₜ.order
  apply (Gas.compare (a.instrument z i v h r) (a.instrument z i v h l) (sparse _) e).trans
  rw [(a.both _ i).path_card]
  nlinarith [h.small,Nat.cast_nonneg (α := ℝ) S.m]

end Tracks
end Slab
end Gibbs.Open3
