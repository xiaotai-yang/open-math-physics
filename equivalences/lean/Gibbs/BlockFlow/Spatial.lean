import Gibbs.BlockFlow.Motion

/-! # Local action of a commutator on the purified state -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.BlockFlow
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

def depth (d q : ℕ) := DecaySpace.order q (q + step d)

lemma deep (d q : ℕ) : ask d q ≤ depth d q := by
  unfold depth ask DecaySpace.order
  omega

lemma broad (d q : ℕ) : q ≤ depth d q := (MovingMetric.enough d q).trans (deep d q)

abbrev Reading (H : Sample d) (P : Matrix (H.Space × κ) (H.Space × ν) ℂ)
    (q : ℕ) (χ : Site d → ℝ) := Reads H (leftOp H.Space κ) (leftOp H.Space ν) P q χ

lemma comm (h : Reading H P q χ)
    (t : Tiny (Layout.data d) x (depth d q) b B₁)
    (u : Tiny (Layout.data d) y (depth d q) a B₂)
    (k : B₁ * (reference H).mat = 0) (l : B₂ * (reference H).mat = 0) :
    length P (Lift.bracket B₁ B₂) ≤
      DecaySpace.fee (depth d q) b a * w (q + step d) x y * χ x := by
  refine h (DecaySpace.bracket t u) ?_
  rw [Lift.bracket,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,l,k,Matrix.mul_zero,
    Matrix.mul_zero,sub_self]

lemma prod (h : Reading H P q χ)
    (t : Tiny (Layout.data d) x (depth d q) b B₁)
    (u : Tiny (Layout.data d) y (depth d q) a B₂)
    (l : B₂ * (reference H).mat = 0) :
    length P (B₁*B₂) ≤ b * (a*χ y) := by
  exact (length_mul _ _ _).trans (mul_le_mul t.1
    (h (Moment.lower u (broad _ _)) l) (matHsNorm_nonneg _) (Moment.nonneg t))

lemma nearby (s : Shape q χ) (x y : Site d) :
    χ x ≤ width x y ^ q * χ x :=
  le_mul_of_one_le_left (s.nn _) (one_le_pow₀ (le_trans (by norm_num) (three x y)))


end Gibbs.BlockFlow
