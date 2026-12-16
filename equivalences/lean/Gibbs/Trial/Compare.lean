import Gibbs.Trial.Trace

/-! # A single test comparison transfers the two integrals -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trial
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

lemma divergence_area (p : L.mat.PosDef) (q : P.mat.PosDef) :
    (∫ t in (0:ℝ)..1, decay t * peak L P (P.mat-L.mat) t) =
    Information.divergence P.mat L.mat := by
  rw [area p q cont,divergence_pair p q,←read_pair L P]
  exact (Information.weighted (factors p q)).symm

def Better (D : Op μ) (T : Op κ) (Z : Matrix μ κ ℂ)
    (A : Op ι) (B : Op ξ) (W : Matrix ι ξ ℂ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ X, ∃ Y, value D T Z t X ≤ value A B W t Y

variable {J : Energy ξ} {V : Matrix ι ξ ℂ} {w : ℝ → ℝ}

theorem compare (p : L.mat.PosDef) (q : R.mat.PosDef) (k : Q.mat.PosDef) (j : J.mat.PosDef)
    (h : Better L.mat R.mat Z Q.mat J.mat V) (u : Continuous w)
    (e : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ w t) :
    (∫ t in (0:ℝ)..1, w t * peak L R Z t) ≤ ∫ t in (0:ℝ)..1, w t * peak Q J V t := by
  apply intervalIntegral.integral_mono_on zero_le_one (finite p q u Z) (finite k j u V)
  intro t b
  refine mul_le_mul_of_nonneg_left ?_ (e t b)
  obtain ⟨X,m⟩ := h t b (test L R Z t)
  rw [←reaches p q Z b]
  exact m.trans (le_peak k j V X b)

end Gibbs.Trial
