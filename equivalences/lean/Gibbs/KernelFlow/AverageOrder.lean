import Gibbs.KernelFlow.Metric

/-! # Move comparison, adjoint and pairing through the same unit-interval average -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.KernelFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}

variable {P Q : C(Segment,Op μ)}

lemma pass {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    (T : E →L[ℝ] E') (P : C(Segment,E)) :
    T (average P) = ∫ u in (0:ℝ)..1, T (P (clamp u)) :=
  (T.intervalIntegral_comp_comm (integrable P)).symm

lemma compare (l : ∀ u, P u ≤ Q u) : average P ≤ average Q :=
  Loewner.interval_order (integrable P) (integrable Q) (fun u _ => l (clamp u))

lemma swap (l : ∀ u, pair A (P u) = pair F (Q u)) :
    pair A (average P) = pair F (average Q) := by
  rw [←test_eq,←test_eq,pass,pass]
  exact intervalIntegral.integral_congr fun t _ => l (clamp t)

lemma pair_neg (X A : Op μ) : pair X (-A) = -pair X A := map_neg (test X) _

lemma average_adj (P : C(Segment,Op μ)) (Q : C(Segment,Op μ)) (h : ∀ t, (P t)ᴴ = Q t) :
    (average P)ᴴ = average Q := by
  change starMap (average P) = ∫ u in (0:ℝ)..1, Q (clamp u)
  rw [pass]
  exact intervalIntegral.integral_congr fun t _ => h (clamp t)

end Gibbs.KernelFlow
