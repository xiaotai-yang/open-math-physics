import Gibbs.Transit.Bounds
import Gibbs.Contraction.Positive

/-! # Faithfulness is preserved for every finite time -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transit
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

lemma inverse (K : Generator μ) (A : Op μ) (t : ℝ) :
    flow K (-t) (flow K t A) = A := by
  rw [←ContinuousLinearMap.mul_apply,←flow_add,neg_add_cancel,flow_zero]
  rfl

theorem faithful {K : Generator μ} {A B : State μ} (h : Positive (flow K t))
    (v : Evolves K t A B) (k : A.Faithful) : B.Faithful := by
  intro i
  by_contra! u
  have e := le_antisymm u (B.pos i)
  let P : Op μ := Matrix.single i i 1
  let X := P * B.Uᴴ
  have p : Pᴴ*P = P := by
    simp [P,Matrix.conjTranspose_single,Matrix.single_mul_single_same]
  have n : Xᴴ*X ≠ 0 := by
    intro j
    have y := congrArg (fun W => B.Uᴴ * W * B.U) j
    simp only [X,conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc,
      B.star_mul_U,Matrix.one_mul,p,Matrix.mul_zero,Matrix.zero_mul] at y
    rw [Matrix.mul_assoc,B.star_mul_U,Matrix.mul_one] at y
    simpa [P] using congrArg (fun A => A i i) y
  have m : flow K t (Xᴴ*X) ≠ 0 := fun j =>
    n (by rw [←inverse K (Xᴴ*X) t,j,map_zero])
  apply Contraction.mass_ne k (h _ (posSemidef_conjTranspose_mul_self X)) m
  unfold X
  rw [←v,conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc,
    Matrix.mul_assoc B.U _ P,p,State.mean_diag]
  simp only [←Matrix.mul_assoc,State.star_mul_U,Matrix.one_mul]
  simp only [Matrix.mul_assoc,State.star_mul_U,Matrix.mul_one]
  simp [P,Matrix.single_apply,e]


end Gibbs.Transit
