import Gibbs.Open3.Retune
import Gibbs.Open3.Counterexamples

/-! # The concrete sequence of cubes and the logarithmic scale -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Gibbs.Open3
open Slab
variable {d n : ℕ} {ε b r M L A Q Γ : ℝ} {z w : ℂ} {Φ : ℂ → ℂ}

lemma height_grows : Tendsto (fun n => (height n:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (height_ge n))
    tendsto_natCast_atTop_atTop

lemma eventually_small (M : ℝ) (p : 0 < ε) :
    ∀ᶠ n in atTop, M / (height n:ℝ) ≤ ε := by
  filter_upwards [height_grows.eventually (eventually_ge_atTop (M/ε))] with n h
  exact (div_le_iff₀ (zero_lt_one.trans_le (height_one n))).mpr
    (by linarith [(div_le_iff₀ p).mp h])

structure Construction (d : ℕ) where
  g : Scales d
  ξ : Loop.Frame d
  ε : ℝ
  ready : Steady d (limitCost g) (density g) ε

lemma construct (h : 3 ≤ d) : Nonempty (Construction d) := by
  obtain ⟨g⟩ := scales d
  obtain ⟨ε,a⟩ := steady d (limitCost g) (density_pos g)
  exact ⟨g,Loop.frame h,ε,a⟩

namespace Construction
variable (s : Construction d)

def box (n : ℕ) := physical s.ξ n (lengthAt s.g.α n)
def mesh (n : ℕ) := posts s.ξ s.g.e.T n (extent s.g.e.T s.g.α n)
def halfWidth (n : ℕ) := ((s.box n).w:ℝ)/2

lemma arrangement (n : ℕ) : Layout (s.box n) s.g.e.T n (s.mesh n) :=
  layout _ _ (tall s.g.large _)

def wires (n : ℕ) := (s.arrangement n).paths
def original (n : ℕ) := (s.box n).sample (s.mesh n) s.g s.ε
def center (n : ℕ) (b r : ℝ) := (s.box n).tuned (s.mesh n) s.g s.ε b r
def partitionAt (n : ℕ) := (s.wires n).Z (s.original n) s.g.t (height n)

lemma witness_sites (n : ℕ) : (s.wires n).paths ⊆ (s.box n).sites :=
  (s.arrangement n).path_sites

lemma width_pos (n : ℕ) : exp (height n) ≤ s.halfWidth n := by
  have u : s.halfWidth n = (lengthAt s.g.α n:ℝ) := by
    simp only [halfWidth,box,physical,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [u]
  exact length_exp s.g.large n

lemma width_lower (n : ℕ) : (height n:ℝ) ≤ log (s.halfWidth n) :=
  (le_log_iff_exp_le ((exp_pos _).trans_le (s.width_pos n))).mpr (s.width_pos n)

lemma width_upper (v : (pitch s.g.e.T:ℝ) ≤ height n) :
    log (s.halfWidth n) ≤ (s.g.α+5)*height n := by
  rw [log_le_iff_le_exp ((exp_pos _).trans_le (s.width_pos n))]
  have t : s.halfWidth n ≤ ((s.box n).w:ℝ)+1 := by
    rw [halfWidth]
    linarith [Nat.cast_nonneg (α := ℝ) (s.box n).w]
  have k : (pitch s.g.e.T:ℝ)+1 ≤ exp (height n) :=
    (add_le_add_left v _).trans (add_one_le_exp _)
  have l : (height n:ℝ) ≤ exp (height n) := by linarith [add_one_le_exp (height n)]
  refine (t.trans (width_linear _ (extent_pos s.g.large v))).trans ?_
  refine (mul_le_mul (mul_le_mul k l (by positivity) (exp_pos _).le)
    (extent_upper s.g.large _ n) (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

lemma pitch_eventually : ∀ᶠ n in atTop, (pitch s.g.e.T:ℝ) ≤ height n :=
  height_grows.eventually (eventually_ge_atTop _)

lemma valid (v : (pitch s.g.e.T:ℝ) ≤ height n) :
    Slab.Instance s.g.e s.g.α (s.box n) n (s.mesh n) :=
  ⟨s.arrangement n,s.g.window.fits _ v⟩

lemma wins (Q : ℝ) :
    ∀ᶠ n in atTop, Beats s.g.e s.g.α (s.box n) (s.mesh n) (max 1 Q) := by
  filter_upwards [s.pitch_eventually,
    height_grows.eventually (eventually_gt_atTop (108*max 1 Q*Slab.multiplier s.g.e))] with n u h
  exact extensive s.ξ s.g.large u (le_max_left _ _) h

lemma compare (v : (pitch s.g.e.T:ℝ) ≤ height n)
    (y : Beats s.g.e s.g.α (s.box n) (s.mesh n) (max 1 Q)) :
    ∃ (L A Γ : ℝ) (Φ : ℂ → ℂ), Q*height n*L < A ∧
      Comparison (s.original n) (s.wires n) s.g.t (height n) s.g.e.K L A growth Γ Φ := by
  obtain ⟨box,g⟩ := cover (s.box n).cube_sites 2
  exact ((s.arrangement n).implement s.ready g).compare (s.valid v) y

lemma physical (v : (pitch s.g.e.T:ℝ) ≤ height n)
    (i : |b| ≤ s.ε/2) (j : |r| ≤ s.ε/2) : s.center n b r ∈ centers s.g s.ε :=
  tuned_mem (s.valid v) s.ready.pos i j

lemma away (v : (pitch s.g.e.T:ℝ) ≤ height n) (i : |b| ≤ s.ε)
    (j : ‖z‖ ≤ 5) (y : s.partitionAt n z b = 0) : 1 < |z.im| :=
  (s.valid v).outside s.ready i j y

end Construction
end Gibbs.Open3
