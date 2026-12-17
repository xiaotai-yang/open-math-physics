import Gibbs.Open3.Contrast

/-! # A holomorphic family of orientation comparisons -/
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

open Real
open Open3.Tube
variable {D : ℂ → Sensor S.sites} {w : ℂ}

structure Disk (H : Bath S.sites) (D : ℂ → Sensor S.sites)
    (gₜ : Gas.Parameters d 50 (2*size T)) (α : ℝ) : Prop where
  large : 10 ≤ α
  checks : ∀ y, Bright (H.price y)
  origin : ∀ W ⊆ S.sites, ∀ s, Bright (D 0 W s)
  fits : ∀ w, ‖w‖ < 1 → Affordable H (D w) gₜ (exp (α+1))
  diff : ∀ w, ‖w‖ < 1 → ∀ W ⊆ S.sites, ∀ s, DifferentiableAt ℂ (fun u => D u W s) w

def change (S : Slab d) (T : ℕ) (x : Site d) (H : Bath S.sites)
    (D : ℂ → Sensor S.sites) (α : ℝ) (w : ℂ) :=
  S.variation T x H (D w) (fugacity α w)

lemma cash (p : 10 ≤ α) (i : ‖w‖ < 1) : ‖fugacity α w‖ ≤ exp (α+1) :=
  (fugacity_lt p i.le).le.trans (one_le_exp (by linarith))

namespace Tracks
variable (a : Tracks S E T H.n H.paths C)
include a

lemma channel_diff (z : H.code = S.checks E) (i : x ∈ C) (v : S.interior T H.n x)
    (h : Disk H D gₜ α) (e : ‖w‖ < 1) {f : ℂ → ℂ}
    (l : ‖f w‖ ≤ exp (α+1)) (df : DifferentiableAt ℂ f w) :
    DifferentiableAt ℂ (fun u => S.channel T x H (D u) ε (f u)) w := by
  apply (a.instrument (ε := ε) z i v (h.fits _ e) l).diff
    (W := fun u => S.signal x H (D u) ε (f u)) (sparse _)
  exact fun _ j => bias_diff df (fun _ k => h.diff w e _ (k.trans hood_sub)) j

theorem slender (z : H.code = S.checks E) (i : x ∈ C) (v : S.interior T H.n x)
    (h : Disk H D gₜ α) : Slender S.m (S.change T x H D α) := by
  constructor
  · intro u j
    have d := fugacity_diff α u
    exact (a.channel_diff (f := fun r => (fugacity α r)⁻¹) z i v h j
      (fugacity_inv α j.le) (d.inv (fugacity_ne _ _))).sub
        (a.channel_diff z i v h j (cash h.large j) d)
  · intro u j
    exact a.variation_bound z i v (h.fits _ j) (cash h.large j) (fugacity_inv α j.le)
  have j : ‖(0:ℂ)‖ < 1 := by simp
  exact a.reality z i v (h.fits _ j) (cash h.large j) (fugacity_inv α j.le)
    (by rw [fugacity_zero,Complex.conj_ofReal]) h.checks h.origin

lemma response_eq_contrast (z : H.code = S.checks E) (i : x ∈ C)
    (v : S.interior T H.n x) (h : Disk H D gₜ α)
    (j : ‖w‖ ≤ 5) (f : H.field = fugacity α (w/S.m))
    (p : H.discount < 1) (o : H.offset = zeros S.sites) :
    H.response (D (w/S.m)) (S.sheet 1) (S.tube T H.n x) =
      Open3.Tube.contrast (rotated α S.m (S.change T x H D α) w) := by
  have t := scaled a.high j
  have l := cash h.large t
  have r := fugacity_inv α t.le
  rw [← f] at l r
  have b := (a.slender z i v h).half a.high h.large j
  unfold rotated change at b ⊢
  rw [← f] at b ⊢
  exact a.contrast z i v (h.fits _ t) l r (f.trans_ne (fugacity_ne _ _)) p o b

end Tracks
end Slab
end Gibbs.Open3
