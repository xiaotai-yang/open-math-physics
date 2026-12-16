import Gibbs.ApplyWeight.Transfer

/-! # Sum the coefficients at a fixed testing site -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ApplyWeight
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Information ReverseCell
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ} {R : H.sites → Op μ} {j : H.sites × Axis}
  {D W : Op (μ × κ)}

omit [DecidableEq μ] [DecidableEq κ] in
lemma triangle (L : Op μ) (P : Matrix μ κ ℂ) {I : Type} (A : I → Op μ) (s : Finset I) :
    matHsNorm (L * ((∑ i ∈ s, A i) * P)) ≤
      ∑ i ∈ s, matHsNorm (L * (A i * P)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matHsNorm,matHsNormSq_eq_sum]
  | @insert i s y k =>
    rw [sum_insert y,sum_insert y,Matrix.add_mul,Matrix.mul_add]
    exact (Ordered.hs_add _ _).trans (add_le_add le_rfl k)

def count (B : Binning.Bins r δ) := (Fintype.card Axis:ℝ) * B.points.card

def avg (H : Sample d) (x : Site d) (b : H.sites → ℝ) (c : ℝ) :=
  ∑ y : H.sites, w (step d) x y.val * √(b y+c)

omit [DecidableEq ι] [DecidableEq ν] in
lemma assemble {V E : Table H ι} (D : Op ι) (P : Matrix ι ν ℂ)
    (b : H.sites → ℝ) (x : Site d) (c : ℝ)
    (h : ∀ y j r, r ∈ B.points →
     matHsNorm (D*((V y j r*E y j r)*P)) ≤ a*(w (step d) x y.val*√(b y+c))) :
    matHsNorm (D*(FirstOrder.assemble B V E*P)) ≤ count B * a * avg H x b c := by
  have e := (triangle D P _ univ).trans (sum_le_sum fun y _ =>
    (triangle D P _ univ).trans (sum_le_sum fun j _ =>
      (triangle D P _ B.points).trans (sum_le_sum fun u g => h y j u g)))
  simpa only [sum_const,nsmul_eq_mul,card_univ,←Finset.mul_sum,count,avg,mul_assoc]
    using e

end Gibbs.ApplyWeight
