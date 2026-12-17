import Gibbs.Open3.Gain
import Gibbs.Open3.Univalent

/-! # Recording the orders for the physical, unnormalized partition function -/
noncomputable section
open Real Filter
open scoped Classical Topology
namespace Gibbs.Open3
variable {d n : ℕ} {b Q : ℝ} {z : ℂ} {M : Multiset ℂ}
open Slab Zeros
namespace Construction
variable (s : Construction d)

def fieldPartition (n : ℕ) (b : ℝ) (w : ℂ) :=
  partition ((s.center n b 0).energy.mat + total (s.center n b 0).sites
    (field (s.wires n).paths 2 (fun _ => w)))

def coordinate (n : ℕ) := pathChange s.g.t (height n)

def image (n : ℕ) := s.coordinate n '' Metric.ball 0 (9/2)

lemma chart : ∀ᶠ n in atTop, Chart (s.coordinate n) := by
  have h : DifferentiableOn ℂ (strength s.g.t) (Metric.ball 0 1) :=
    fun _ i => (s.g.diff (mem_ball_zero_iff.mp i).le).differentiableWithinAt
  exact height_grows.eventually (univalent
    (h.analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self one_pos)) s.g.t_pos s.g.t_lt)

lemma partition_eq (n : ℕ) (b : ℝ) :
    (fun z => s.partitionAt n z b) = s.fieldPartition n b ∘ s.coordinate n := by
  have u := (s.arrangement n).trans (c := s.g) s.ready.pos
  funext z
  exact Paths.adjusted (P₀ := s.wires n) (S₀ := s.original n) (r := 0)
    (t := s.g.t) (m := height n) (z := z) (w := s.coordinate n z)
    u.1 (by rw [Complex.ofReal_zero,zero_add];rfl) b

lemma physical_records (t : s.Compared n) (i : |b| ≤ 1)
    (r : Records (fun z => s.normalized n z b) M) :
    Records (fun z => s.partitionAt n z b) M := by
  obtain ⟨Γ,a⟩ := t
  refine ⟨r.inside,fun z j => ?_⟩
  have h : z ∈ Metric.ball (0:ℂ) 5 := mem_ball_zero_iff.mpr (by linarith)
  have q : AnalyticAt ℂ (fun x => s.normalized n x b) z :=
    ((a.pressure (s.linear n)).path_diff b i).analyticOnNhd Metric.isOpen_ball z h
  have e : (fun x => s.partitionAt n x b) =ᶠ[𝓝 z]
      (fun x => s.normalized n x b) * s.factor n := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h] with x l
    exact (div_mul_cancel₀ _ (a.nonzero x l)).symm
  rw [analyticOrderAt_congr e,analyticOrderAt_mul q (a.holo.analyticOnNhd Metric.isOpen_ball z h),
    analyticOrderAt_eq_zero.mpr (.inr (a.nonzero z h)),add_zero,r.order z j]

lemma transfer_orders (k : Chart (s.coordinate n))
    (r : Records (fun z => s.partitionAt n z b) M) :
    CountsOn (s.fieldPartition n b) (s.image n) (M.map (s.coordinate n)) := by
  rw [s.partition_eq n b] at r
  exact k.counts r

end Construction
end Gibbs.Open3
