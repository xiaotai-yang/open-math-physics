import Gibbs.Open3.Beam

/-! # The two evaluations of the physical partition sum -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x z : Site d} {Q : Bath.Index d}
namespace Slab

open Bath
variable {H J : Bath S.sites} {M N : Sensor S.sites} {U : ListOf d}
  {τ : Site d → ℝ} {g g' : Gas.Parameters d 50 480} {K W : ℝ}

open Real
variable {e : Economy d} {b : ℝ}

open Open3.Tube
variable {D : ℂ → Sensor S.sites} {α : ℝ} {w : ℂ}
  {gₜ : Gas.Parameters d 50 (2*size e.T)}

variable {R : ℂ → ℂ → ℂ} {β : ℂ}

structure Reading (S : Slab d) (E : Region d) (e : Economy d)
    (α : ℝ) (H : Bath S.sites) (D : ℂ → Sensor S.sites)
    (R : ℂ → ℂ → ℂ) : Prop where
  ordinary : ∀ w : ℂ, ‖w‖ ≤ 5 → ∀ β : ℂ, ‖β‖ ≤ 3*e.K →
    ∃ J N, e.Admits J N ∧
      Edit (drive H α (w/S.m)) J (D (w/S.m)) N (S.side E) ∧
      J.code.cells ⊆ J.allowedSites ∪ S.side E ∧
      J.Priced (S.side E) e.K (6*e.K) ∧
      ‖R w β‖ = score (drive H α (w/S.m)) (D (w/S.m)) J N (-β.re * (S.side E).card) ∧
      (w = 0 → β.im = 0 → RealLaw J N)
  special : ∃ J N, e.Admits J N ∧
      Edit ((drive H α (turn/S.m)).adjust (S.sheet 1)) J (D (turn/S.m)) N (S.side E) ∧
      J.code.cells ⊆ J.allowedSites ∧
      (∀ x ∈ J.code.cells, ‖J.price x‖ ≤ exp (-e.K)) ∧
      ‖R turn e.K‖ = score (drive H α (turn/S.m)) (D (turn/S.m)) J N 0

namespace Beam
variable (a : Beam S E C e gₜ α H D) (y : Reading S E e α H D R)
include a y

lemma upper (j : ‖w‖ ≤ 5) (k : ‖β‖ ≤ 3*e.K)
    (p : ∀ x ∈ C, 0 ≤ τ x) (q : ∀ x ∈ C, arrival e.T H D α w x ≤ τ x) :
    ‖R w β‖ ≤ exp ((∑ x ∈ C, τ x) + penalty e (S.side E).card) := by
  obtain ⟨J,N,r,t,u,f,m,_⟩ := y.ordinary _ j _ k
  rw [m]
  exact (a.point j).upper r t u f (mul_le_mul_of_nonneg_right
    ((neg_le_abs β.re).trans ((Complex.abs_re_le_norm β).trans k)) (Nat.cast_nonneg _)) p q

lemma flip :
    exp (bonus C e.T H D α - penalty e (S.side E).card) ≤ ‖R turn e.K‖ := by
  obtain ⟨J,N,r,t,u,f,m⟩ := y.special
  rw [m]
  exact (a.point turn_le).flip r t u f a.zero (fun _ j => a.turns j)

lemma cap (k : ‖β‖ ≤ 3*e.K) :
    ‖R turn β‖ ≤ exp (bonus C e.T H D α + penalty e (S.side E).card) :=
  a.upper y turn_le k (fun _ j => a.turns j) (fun _ _ => le_rfl)

omit a y in
lemma real_cap (i : |b| ≤ 1) : ‖(b:ℂ)‖ ≤ 3*e.K := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith [e.Kpos]

lemma base (i : |b| ≤ 1) : exp (-penalty e (S.side E).card) ≤ ‖R 0 b‖ := by
  have j : ‖(0 : ℂ)‖ ≤ 5 := by simp
  obtain ⟨J,N,r,t,_,_,m,p⟩ := y.ordinary _ j _ (real_cap i)
  rw [m,neg_mul]
  apply (a.point j).base r t (p rfl rfl)
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    ((Complex.re_le_norm _).trans (real_cap i)) (Nat.cast_nonneg _))

lemma tiny (i : |b| ≤ 1) (j : ‖w‖ ≤ 1/2) :
    ‖R w b‖ ≤ exp (penalty e (S.side E).card) := by
  simpa using a.upper y (j.trans (by norm_num)) (real_cap i) (τ := fun _ => 0)
    (fun _ _ => le_rfl) (fun _ u => a.small u j)

lemma broad (h : penalty e (S.side E).card ≤ award C e.T H D α)
    (i : |b| ≤ 1) (j : ‖w‖ ≤ 5) :
    ‖R w b‖ ≤ exp (growth * award C e.T H D α) := by
  refine (a.upper y j (real_cap i) (τ := fun x => 3*exp 6 * weight0 e.T H D α x)
    (fun _ _ => mul_nonneg (by positivity) (initial_pos ..).le) (fun _ u => a.big u j)).trans ?_
  rw [exp_le_exp,← mul_sum,growth,award]
  unfold award at h
  linarith

end Beam
end Slab
end Gibbs.Open3
