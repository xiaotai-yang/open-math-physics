import Gibbs.Rows.Filters

/-! # Local equilibrium for the exact CKG energy of a patch -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable {d R n : ℕ} {Λ S : Region d} {V : Interaction d} {J r T : ℝ}
  {H : Energy (Bits Λ)} {Z : Op (Bits Λ)}

variable {a : ℝ}

def localRate (d R : ℕ) (J a : ℝ) := exponent d R J (Copy.wordRate a)
def energyRate (d R : ℕ) (J a : ℝ) := Copy.cutoff (localRate d R J a)
def minimum (d R : ℕ) (J a : ℝ) := Copy.threshold d R J a (localRate d R J a)

lemma wordRate_nonneg (p : 0 ≤ a) : 0 ≤ Copy.wordRate a := by
  unfold Copy.wordRate Copy.slopeRate
  positivity

lemma localRate_pos (d R : ℕ) (j : 0 ≤ J) (p : 0 ≤ a) : 0 < localRate d R J a :=
  exponent_pos d R j (wordRate_nonneg p)

lemma energyRate_pos (d R : ℕ) (j : 0 ≤ J) (p : 0 ≤ a) : 0 < energyRate d R J a := by
  have b := localRate_pos d R j p
  unfold energyRate Copy.cutoff
  positivity

lemma minimum_ge (d R : ℕ) (J a : ℝ) : 1 ≤ minimum d R J a :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- Equation (32). The rate and the threshold depend only on the range, incident bound,
dimension, and requested accuracy. No spectral or mixing assumption is used. -/
theorem local_equilibrium (p : 0 ≤ a) (j : 0 ≤ J) (b : minimum d R J a ≤ n)
    (i : S ⊆ Λ) (l : S.card ≤ n)
    (h : H.mat = total Λ V) (k : RangeOn Λ V R) (inc : Incident Λ V J)
    (v : trace (Zᴴ*Z) = 1)
    (e : patch H S Z ≤ exp (-energyRate d R J a * (n:ℝ)^2)) :
    Copy.Comparison H Z v i (exp (-a*n)) :=
  Copy.criterion p (localRate_pos d R j p).le b i l h k inc j v e
    (filters h k inc j (wordRate_nonneg p) ((minimum_ge d R J a).trans b) l Z)

end Rows
end Gibbs
