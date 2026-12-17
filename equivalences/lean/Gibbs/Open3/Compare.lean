import Gibbs.Open3.Reading
import Gibbs.Open3.Criteria

/-! # Connecting the estimates to the zero criterion on actual samples -/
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

open Metric

theorem Beam.comparison (a : Beam S E C e gₜ α H D) {S₀ : Sample d} {P₀ : Paths d}
    {Φ : ℂ → ℂ} (t : Transverse S₀ P₀.edges) (h : DifferentiableOn ℂ Φ (Metric.ball 0 5))
    (p : ∀ w ∈ Metric.ball (0:ℂ) 5, Φ w ≠ 0)
    (j : Reading S E e α H D (P₀.normalized S₀ (exp (-α)) S.m Φ))
    (l : penalty e (S.side E).card ≤ award C e.T H D α) :
    Comparison S₀ P₀ (exp (-α)) S.m e.K (penalty e (S.side E).card)
      (award C e.T H D α) growth (bonus C e.T H D α) Φ :=
  ⟨t,h,p,penalty_pos ..,a.double,fun _ k => a.cap j k,a.flip j,fun _ k => a.base j k,
    fun _ k _ i => a.tiny j k (mem_ball_zero_iff.mp i).le,
    fun _ k _ i => a.broad j l k (mem_ball_zero_iff.mp i).le⟩

end Slab
end Gibbs.Open3
