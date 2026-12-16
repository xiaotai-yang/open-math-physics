import Gibbs.DriftMetric.Operator

/-! # Use the same denominator as the moving metric -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.DriftMetric
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Weighted TraceDual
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
open MovingMetric
variable {X₀ I₀ : H.sites → Op μ} {N₀ : H.sites → Op κ} {V : H.sites → Op (Block H)}

def atIndex (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ))
    (i : H.sites) (A : Op (Block H)) :=
  let D := TraceDual.block κ 1 1 M
  Information.metric (D + pad B H M i) D (TraceDual.block κ A 1 M)

lemma from_amplitude (B : Binning.Bins r δ) (z : Lift.Amplitude R P)
    (V : H.sites → Op (Block H)) :
    ∑ i, atIndex B H R.mat i (V i) =
      total H P (leftOp H.Space κ) (leftOp H.Space ν) (pad B H R.mat) V := by
  simp only [atIndex,TraceDual.state,z.physical]
  simp only [TraceDual.cross z]
  rfl

lemma within (B : Binning.Bins r δ) (z : Lift.Amplitude R P)
    (m : block κ A A R.mat ≤ pad B H R.mat i) :
    Start.contains P (pad B H R.mat i) (Flux.place H.Space κ ν A) := by
  rw [TraceDual.square z] at m
  exact m.trans (le_add_of_nonneg_left (posSemidef_self_mul_conjTranspose P).nonneg)

lemma fixed [Nonempty κ] [Nonempty ν] (k : H ∈ F) (t₀ : Reduction.Ready w₀ U τ S.A S.c)
    (m : ∀ i : H.sites, Direct.Readout w₀ U τ i.val (L i))
    (s : step d ≤ q) (z : Lift.Amplitude R P) (j : (Lift.physical R).Faithful)
    (t : ∀ i, Tiny (Layout.data d) i.val (FirstOrder.order d p q) a (V i))
    (u : ∀ i, V i*(reference H).mat = 0)
    (r : ∀ i, block κ (V i) (V i) R.mat ≤ pad S.bins H R.mat i) (e : 0 < ε) :
    (∑ i, atIndex S.bins H R.mat i (V i)) ≤
      cost S H a (value S.bins H R.mat) (volume S.bins H R.mat) (Grow.energy L R) ε := by
  have p := Flux.faithful j
  rw [z.physical] at p
  obtain ⟨X,N,l⟩ := choose_levels k (RealForm.left (μ:=ν)) e p z.unit t₀ (leftOp H.Space κ)
  rw [from_amplitude S.bins z,MovingMetric.read S.bins z,Grow.amplitude t₀ m z]
  exact test l k RealForm.left e.le s (covers _ z) p t u fun i => within _ z (r i)

end Gibbs.DriftMetric
