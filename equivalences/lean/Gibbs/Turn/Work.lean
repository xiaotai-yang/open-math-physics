import Gibbs.Turn.Commutator

/-! # The commutator derivative is exactly four times the skew pairing -/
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

omit [DecidableEq μ] [DecidableEq κ] in
lemma skew_identity (m : M.IsHermitian) (a : Xᴴ = -X) (Y : Matrix μ κ ℂ) :
    Flux.sample Y Y (M*X - X*M) = 2 * Skew.pair (X*Y) (M*Y) := by
  rw [map_sub,Flux.test,Matrix.mul_assoc,Skew.symm,Skew.switch,m.eq,
    Flux.test,Matrix.mul_assoc,←show Xᴴᴴ = X from conjTranspose_conjTranspose _,
    ← Skew.switch,a]
  simp [Skew.pair,a]
  ring

theorem work (o : σ.Faithful) (j : (Lift.physical R).Faithful)
    (z : Lift.Amplitude R P) (a : Aᴴ = -A) :
    speed H (action A) σ R =
      4 * Skew.work H (leftOp H.Space κ) (leftOp H.Space ν) P A := by
  have l : (P * Pᴴ).PosDef := z.physical ▸ Flux.faithful j
  have q : (Flux.place H.Space κ ν A)ᴴ = -Flux.place H.Space κ ν A := by
    rw [←embed_star,a,map_neg]
  have w := skew_identity (Flux.herm (Flux.spinField_hermitian _ _) l) q (vec P)
  rw [Flux.applied] at w
  unfold Flux.testOp at w
  rw [rate (action_one A) o j z,read_action,w,←mul_assoc]
  norm_num
  rfl


end Gibbs.Turn
