import Gibbs.Open3.Score
import Gibbs.Open3.Disk

/-! # The sum of the orientation gains on the rescaled disk -/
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

open Open3.Tube
variable {D : ℂ → Sensor S.sites} {α : ℝ} {w : ℂ}
  {gₜ : Gas.Parameters d 50 (2*size e.T)}

def drive (H : Bath S.sites) (α : ℝ) (w : ℂ) : Bath S.sites :=
  { H with field := fugacity α w }

def arrival (T : ℕ) (H : Bath S.sites) (D : ℂ → Sensor S.sites) (α : ℝ)
    (w : ℂ) (x : Site d) :=
  (drive H α (w/S.m)).response (D (w/S.m)) (S.sheet 1) (S.tube T H.n x)

def weight0 (T : ℕ) (H : Bath S.sites) (D : ℂ → Sensor S.sites) (α : ℝ) (x : Site d) :=
  initial α S.m (S.change T x H D α 0)

def award (C : Region d) (T : ℕ) (H : Bath S.sites) (D : ℂ → Sensor S.sites) (α : ℝ) :=
  (∑ x ∈ C, weight0 T H D α x) / 4

def bonus (C : Region d) (T : ℕ) (H : Bath S.sites) (D : ℂ → Sensor S.sites) (α : ℝ) :=
  ∑ x ∈ C, arrival T H D α turn x

def growth := 12*exp 6 + 1

lemma growth_ge : 1 ≤ growth := by unfold growth; linarith [exp_pos 6]

structure Beam (S : Slab d) (E C : Region d) (e : Economy d)
    (gₜ : Gas.Parameters d 50 (2*size e.T)) (α : ℝ) (H : Bath S.sites)
    (D : ℂ → Sensor S.sites) : Prop where
  code : H.code = S.checks E
  zero : H.offset = zeros S.sites
  tracks : S.Tracks E e.T H.n H.paths C
  inside : S.Inside E e.T H.n C
  ready : ∀ u, ‖u‖ < 1 → e.Admits (drive H α u) (D u)
  unit : Disk H D gₜ α

namespace Beam
variable (a : Beam S E C e gₜ α H D)
include a

lemma high : 6 ≤ S.m := a.tracks.high

lemma point (r : ‖w‖ ≤ 5) : Point S E C e (drive H α (w/S.m)) (D (w/S.m)) :=
  ⟨a.code,a.ready _ (scaled a.high r),a.tracks,a.inside⟩

lemma curve (i : x ∈ C) : Slender S.m (S.change e.T x H D α) :=
  a.tracks.slender a.code i (a.inside _ i).2 a.unit

lemma value (i : x ∈ C) (r : ‖w‖ ≤ 5) :
    arrival e.T H D α w x = contrast (rotated α S.m (S.change e.T x H D α) w) := by
  let J := drive H α (w/S.m)
  have h : Disk J D gₜ α :=
    ⟨a.unit.large,a.unit.checks,a.unit.origin,fun u j => by
      have v := a.unit.fits u j
      exact ⟨v.simple,v.small,v.field,v.price,v.mask⟩,a.unit.diff⟩
  exact a.tracks.response_eq_contrast (H := J) a.code i (a.inside _ i).2 h r rfl
    (a.point r).ready.gas.lt a.zero

lemma gain (i : x ∈ C) : weight0 e.T H D α x / 2 ≤ arrival e.T H D α turn x := by
  rw [a.value i turn_le]
  exact (a.curve i).gain a.high a.unit.large

lemma turns (i : x ∈ C) : 0 ≤ arrival e.T H D α turn x :=
  le_trans (half_pos (initial_pos ..)).le (a.gain i)

lemma small (i : x ∈ C) (j : ‖w‖ ≤ 1/2) : arrival e.T H D α w x ≤ 0 := by
  rw [a.value i (j.trans (by norm_num))]
  exact (a.curve i).small a.high a.unit.large j

lemma big (i : x ∈ C) (j : ‖w‖ ≤ 5) :
    arrival e.T H D α w x ≤ 3*exp 6 * weight0 e.T H D α x := by
  rw [a.value i j]
  exact (le_abs_self _).trans ((a.curve i).upper a.high a.unit.large j)

lemma double : 2*award C e.T H D α ≤ bonus C e.T H D α := by
  have h := sum_le_sum fun x (i : x ∈ C) => a.gain i
  rw [← sum_div] at h
  unfold award bonus
  linarith

lemma volume : C.card * exp (-(α+1)*S.m) / 4 ≤ award C e.T H D α := by
  have h := sum_le_sum fun x (i : x ∈ C) =>
    (initial_bound α (a.curve i).at_zero).1
  rw [sum_const,nsmul_eq_mul] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

end Beam
end Slab
end Gibbs.Open3
