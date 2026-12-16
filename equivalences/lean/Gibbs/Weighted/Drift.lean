import Gibbs.Weighted.Jump

/-! # A uniform skew bound for the complementary drift -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Weighted
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}

def turning (S : Setup F p q) (w : Skew.Rates S) (a : ℝ) :=
  Skew.constant S w.pull w.push * (a+a)

lemma turning_nn (S : Setup F p q) (w : Skew.Rates S) (r : 0 ≤ a) :
    0 ≤ turning S w a :=
  mul_nonneg (Skew.constant_nn _ w.positive.le _) (add_nonneg r r)

lemma skew_bound [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g i.val ε X N)
    (k : H ∈ F) (v : RealForm g) (e : Reach.Estimates F (Skew.demand d p q) r a)
    (w : Skew.Rates S) (η : 0 ≤ ε) (j : Axis) :
    |Skew.work H f g Y (Flux.skew H.energy (onsite H.sites (i,j)))| ≤
      turning S w a * (S.profile t₀ h f g i.val ^ 2+ε) := by
  have d₀ := e.loss k i j
  have y := DecaySpace.sub (Moment.star d₀) d₀
  have z := Synthesis.kills H.energy (onsite_hermitian H.sites (i,j))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right η) (turning_nn S w e.coef.le))
  refine Skew.physical (i:=i) k v h l.positive t₀ w.fromProduct w.toProduct ?_ ?_ y
  · rw [Flux.skew,conjTranspose_sub,conjTranspose_conjTranspose,neg_sub]
  change (_ - _) * (purification H.energy.gibbs).mat = _
  rw [Matrix.sub_mul,z.2,z.1,sub_zero]

end Gibbs.Weighted
