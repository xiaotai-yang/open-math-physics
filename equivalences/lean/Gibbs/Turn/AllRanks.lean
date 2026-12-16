import Gibbs.Turn.Vacuum

/-! # Remove the auxiliary mixtures without a dimension-dependent constant -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Turn
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError TraceDual MovingMetric
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
variable {P : Matrix (H.Space × κ) (H.Space × ν) ℂ} {ρ : State (H.Space × κ)}
  {σ : State κ} {R : State (Block H × κ)} {L : H.sites → Op (Block H)}
  {D : H.sites → Op (H.Space × κ)} {T : H.sites → Op (H.Space × ν)}
  {B : Binning.Bins r δ} {M₀ : Op (Block H × κ)}
  {χ : Site d → ℝ}
  {B₁ B₂ : Op (Block H)}
variable {J₀ : Op (Block H × κ)} {j : Axis}
variable {K₀ : Generator (Block H)} {curve : ℝ → Op (Block H × κ)} {V₀ : H.sites → Op (Block H)}
open Rotation
variable {W : Op (Block H)} {e : W ∈ unitary _} {ξ : State (Block H)}
  {η : State (Block H × κ)} {Q : Op μ} {V : Op μ} {P₀ : State (μ × κ)}
variable {Z₀ : ℝ → Op μ} {U₀ : ℝ → Op (Block H)} {time : ℝ}
open Filter Set
open scoped Topology
variable {T₀ : State κ}

lemma Route.preserves (l : Route H p q a r time W) (e : W ∈ unitary _) :
    Triple.turn e (reference H).mat = (reference H).mat := by
  have h := (l.localize time (Set.right_mem_Icc.mpr l.duration)).fixed
  rwa [Triple.turn_apply,l.finish,←Triple.turn_apply e] at h

def value (H : Sample d) (σ : State κ) (R : State (Block H × κ)) :=
  (Lift.physical R).entropy (H.target.prod σ)

theorem all_ranks (l : Route H p q a r time W)
    (e : W ∈ unitary _) (b : Skew.Rates S) (k : H ∈ F) (w : step d ≤ q)
    (c : Expense.Controls H L S.L S.A S.c) (o : (Lift.physical R).Marginal σ)
    (m : Contract.Good d (level d) S.A S.c u) (a₀ : 0 ≤ s) (p₀ : 0 ≤ u)
    (j : ∀ i, Tiny (Layout.data d) (i:H.sites).val (level d) s (L i)) :
    |value H σ (rotate e R) - value H σ R| ≤
      amount b a time (price d (s*r) u) * Grow.energy L R := by
  letI := σ.has_index
  obtain ⟨T,f⟩ := Decay.standard σ
  have h := ((Decay.limit_mix H.energy T (margin e o)).sub (Decay.limit_mix H.energy T o)).abs
  let A := amount b a time (price d (s*r) u)
  have y : Tendsto (fun δ : ℝ ↦ A * ((1-δ) * Grow.energy L R)) (𝓝[>] 0) (𝓝 (A * Grow.energy L R)) := by
    have i : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub i).mul_const (Grow.energy L R)).const_mul A
  apply le_of_tendsto_of_tendsto h y
  filter_upwards [Decay.small_pos] with δ g
  have p : δ ∈ Icc (0:ℝ) 1 := ⟨g.1.le,g.2⟩
  have z := Decay.mix_faithful f σ g
  have v := faithful l e b k w c z m a₀ p₀ j (regular l f g R)
  rw [entropy_mix f z g (rotated_mix (l.preserves e) p),entropy_mix f z g (initial_mix p),
    energy_mix c p] at v
  exact v


end Gibbs.Turn
