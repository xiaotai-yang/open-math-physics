import Magnets.Time.Volume
import Magnets.Time.Decay
import Magnets.Width.Gap
import Magnets.Spin.Model
import Gibbs.Geometry.Distance

/-!
# The trace-distance mixing time is an attained, positive finite minimum

The infimum defining `time` is over a nonempty closed ray for every finite
exchange magnet. This holds on every bond realization. No subcriticality
condition, temperature restriction or uniform lower gap bound is needed.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d : ℕ} {Λ : Region d} {E : Finset (Edge d)} {S : Sample d} {u : ℝ}

theorem closed_at (S : Sample d) : IsClosed {t | At S t} := by
  have cont : Continuous (flow S.sampler) := by
    letI := NormedAlgebra.restrictScalars ℚ ℂ (Generator S.Space)
    unfold flow evolution
    have h : Continuous (fun t : ℝ => (t:ℂ) • S.sampler) :=
      Complex.continuous_ofReal.smul continuous_const
    exact (NormedSpace.exp_continuous (𝔸 := Generator S.Space)).comp h
  unfold At
  rw [Set.setOf_and]
  apply (isClosed_le continuous_const continuous_id).inter
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro ρ
  apply isClosed_iInter
  intro O
  have h : Continuous fun t => ρ.mean (flow S.sampler t O) :=
    ρ.meanMap.continuous.comp (cont.clm_apply continuous_const)
  exact isClosed_le ((h.sub continuous_const).norm) continuous_const

theorem Upper.attained (k : Upper S u) : At S (time S) :=
  (closed_at S).csInf_mem ⟨u,k.at_time⟩ ⟨0,fun _ e => e.1⟩

theorem Upper.trace_iff (k : Upper S u) (t : ℝ) :
    time S ≤ t ↔ 0 ≤ t ∧ ∀ ρ : State S.Space,
      ∃ σ, Evolves S.sampler t ρ σ ∧
        (1/2:ℝ) * CkgGap.trNorm (σ.mat - S.target.mat) ≤ 1/4 := by
  rw [← at_iff]
  exact ⟨k.attained.later,fun v => v.upper.time_le⟩

/-- A fixed finite magnet mixes on every sample. We use the total edge
count as a crude cutwidth bound only to establish finiteness. -/
theorem magnet_clock (q : IsCube Λ) (a : Internal Λ E) (w : Coupling d) (h : ℝ) :
    0 < time (magnet q E w h) ∧ At (magnet q E w h) (time (magnet q E w h)) := by
  choose r hr using fun e : Edge d => exists_near e.1 e.2
  let R := E.sup r
  have b : Short R E := fun e z => (hr e).mono (le_sup (f := r) z)
  let J := |h| + ∑ e ∈ E, ∑ i, |w e i|
  have p : 0 ≤ J := by unfold J; positivity
  have k : LocalWeights E w h J := by
    constructor
    · intro e he i
      have m := single_le_sum (f := fun j => |w e j|) (fun j _ => abs_nonneg _) (mem_univ i)
      have n := single_le_sum (f := fun x => ∑ j, |w x j|) (fun x _ => by positivity) he
      exact (m.trans n).trans (le_add_of_nonneg_left (abs_nonneg _))
    · exact le_add_of_nonneg_right (by positivity)
  let S := magnet q E w h
  obtain ⟨C,_,g⟩ := width_gap d R p
  have gap : GapAt S.sampler S.target (widthRate C Λ.card E.card) :=
    g (D := S.energy) a b k S.energy_mat (by positivity) (Width.crude Λ E)
  have atT : At S (time S) :=
    (upper_of_gap (S := S) gap (by unfold widthRate; positivity)).attained
  obtain ⟨c⟩ := cone_exists d R (load_nonneg d R p)
  obtain ⟨locality,budget⟩ := load_ok Λ b p k
  have speed := c.speed_limit (S := S) locality budget atT
  have good : 0 < c.rate * time S :=
    (log_pos (show (1:ℝ) < 2 by norm_num)).trans_le speed
  exact ⟨pos_of_mul_pos_right good c.rate_pos.le,atT⟩

/-- A statement directly in trace distance for every finite exchange
model used in the four laws, including the exceptional samples. -/
theorem magnet_trace_minimum (q : IsCube Λ) (a : Internal Λ E) (w : Coupling d) (h : ℝ) :
    let S := magnet q E w h
    0 < time S ∧ ∀ t : ℝ, time S ≤ t ↔ 0 ≤ t ∧ ∀ ρ : State S.Space,
      ∃ σ, Evolves S.sampler t ρ σ ∧
        (1/2:ℝ) * CkgGap.trNorm (σ.mat - S.target.mat) ≤ 1/4 := by
  obtain ⟨p,v⟩ := magnet_clock q a w h
  exact ⟨p, v.upper.trace_iff⟩

end Magnets
