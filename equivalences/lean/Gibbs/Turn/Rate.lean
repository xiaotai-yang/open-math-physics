import Gibbs.Turn.Tangent

/-! # Remove the memory and normalization from the entropy gradient -/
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

def watch (K : Generator (μ × μ)) (κ : Type) [Fintype κ] [DecidableEq κ] :=
  (amplify K κ).comp (embedding (channel μ κ))

lemma watch_at (K : Generator (μ × μ)) (X : Op (μ × κ)) :
    watch K κ X = amplify K κ (channel μ κ X) := rfl

lemma watch_simple (K : Generator (μ × μ)) (X : Op μ) (N : Op κ) :
    watch K κ (X ⊗ₖ N) = K (leftOp μ μ X) ⊗ₖ N := by
  rw [watch_at,channel,extend_tensor,amplify_tensor]

lemma clean (k : K₀ 1 = 0) (o : σ.Faithful) :
    watch K₀ κ ((H.target.prod σ).eval log) =
      -watch K₀ κ (leftOp H.Space κ H.energy.mat) := by
  rw [Flux.product H.faithful o,Sample.target,H.energy.log_matrix,left_test,right_test,
    map_add,watch_simple,watch_simple,map_one,k,zero_kronecker,add_zero,
    map_sub,map_smul,map_one,map_neg,map_sub,map_smul,k,smul_zero,sub_zero,map_neg,
    left_test (κ:=κ),watch_simple]
  ext i j : 1
  simp

omit [DecidableEq ν] in
lemma scale (k : K₀ 1 = 0) (o : σ.Faithful) (v : ρ.mat = P*Pᴴ) (p : ρ.Faithful) :
    watch K₀ κ (ρ.eval log - (H.target.prod σ).eval log) =
      (2:ℂ) • watch K₀ κ (Flux.testRow (Flux.spinField H κ) P) := by
  rw [map_sub,clean k o,Flux.testRow,LogBound.half,←v,Ensemble.log_eq (Flux.faithful p),
    Flux.spinField_eq,map_sub,map_smul,map_smul,smul_sub,smul_smul,smul_smul]
  norm_num

lemma rate (k : K₀ 1 = 0) (o : σ.Faithful) (j : (Lift.physical R).Faithful)
    (z : Lift.Amplitude R P) :
    speed H K₀ σ R =
      2 * Flux.sample (vec P) (vec P)
        (Lift.view H.Space κ ν (watch K₀ κ (Flux.testRow (Flux.spinField H κ) P))) := by
  rw [speed]
  simp only [←watch_at,scale k o z.physical j,z.read,Flux.test,Skew.pair]
  simp [Complex.mul_re]


end Gibbs.Turn
