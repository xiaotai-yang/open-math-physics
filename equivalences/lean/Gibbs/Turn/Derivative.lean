import Gibbs.Turn.Preserves

/-! # Differentiate unitary conjugation as a curve of ordinary matrices -/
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

lemma dual_action (A : Op μ) (S : Op (μ × κ)) :
    dual (amplify (action A) κ) S =
      leftOp μ κ A * S - S * leftOp μ κ A := by
  apply Recovery.trace_identifies
  intro F
  rw [TraceDual.read,amplify_action,mul_sub,sub_mul,trace_sub,trace_sub,
    trace_mul_cycle',Matrix.mul_assoc S (leftOp μ κ A),Matrix.mul_assoc (leftOp μ κ A)]

lemma adjoint (h : HasDerivAt Z₀ M t) :
    HasDerivAt (fun s ↦ (Z₀ s)ᴴ) Mᴴ t := by
  exact (starL ℝ (A:=Op μ)).hasFDerivAt.comp_hasDerivAt t h

lemma conjugate (P : Op μ) (h : HasDerivAt Z₀ (V * Z₀ t) t) (u : Vᴴ = -V) :
    HasDerivAt (fun s ↦ act (Z₀ s) P) (V * act (Z₀ t) P - act (Z₀ t) P * V) t := by
  have y := (h.mul_const P).mul (adjoint h)
  rw [conjTranspose_mul,u,Matrix.mul_neg,Matrix.mul_neg,←sub_eq_add_neg,
    Matrix.mul_assoc V,Matrix.mul_assoc V,← Matrix.mul_assoc (Z₀ t * P)] at y
  exact y

lemma rotate_deriv (P : State (μ × κ)) (l : ∀ s, Z₀ s ∈ unitary _)
    (h : HasDerivAt Z₀ (V * Z₀ t) t) (u : Vᴴ = -V) :
    HasDerivAt (fun s ↦ (rotate (l s) P).mat)
      (dual (amplify (action V) κ) (rotate (l t) P).mat) t := by
  have g := linear h (embedding (leftOp μ κ))
  have f : (leftOp μ κ V)ᴴ = -(leftOp μ κ V) := by rw [←embed_star,u,map_neg]
  simp only [embedding_apply,map_mul] at g
  simp only [dual_action,rotate_mat,Triple.turn_apply]
  exact conjugate P.mat g f


end Gibbs.Turn
