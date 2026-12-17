import Magnets.Spin.Model
import Magnets.Chance.Exchange
import Magnets.Time.Logarithmic
import Magnets.Time.Decay

/-!
# Five physical mixing-time statements
A width n refers to side length n+1. Powers and logarithms use the site
count N, including isolated spins. Both constants are independent of n.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter

def between (S : Sample d) (a b : ℝ) := a ≤ time S ∧ time S ≤ b

lemma between_of_bounds {a b : ℝ} (h : Lower S a) (k : Upper S b) :
    between S a b := ⟨h.le_time k,k.time_le⟩

/-- Row 1. Fixed inverse temperature and finite-range exchange bound. -/
def PlanarHeisenberg : Prop :=
  ∀ (R : ℕ) (β J : ℝ), 0 < β → 0 < J → LogTime (unfrustrated 2 R β J)

theorem planar_lower (R : ℕ) {β J : ℝ} (p : 0 < β) (j : 0 < J) :
    ∃ c : ℝ, 0 < c ∧ ∀ S ∈ unfrustrated 2 R β J, Lower S (c*log (2+S.size)) :=
  logarithmic_lower (unfrustrated_regular _ _ p.le j.le)

def volume (d n : ℕ) : ℝ := ((n:ℝ)+1)^d

lemma box_volume (d n : ℕ) : ((box d n).card:ℝ) = volume d n := by
  rw [box_size,volume]; push_cast; rfl

lemma volume_pos (d n : ℕ) : 0 < volume d n := by unfold volume; positivity

/-- Threshold T = N^a in the columnar case. -/
def threshold (l : Law) (d n : ℕ) (a : ℝ) :=
  match l with
  | .iid => exp (a * (log (volume d n)) ^ (((d-1:ℕ):ℝ)/d))
  | .column => (volume d n)^a

def sample (d n : ℕ) (l : Law) (m : Anisotropy) (K g : ℝ) (F : Finset (Edge d)) :=
  easyAxis (box_cube d n) (retained (box d n) l F) m K g

def axisBad (d n : ℕ) (l : Law) (p : ℝ) (m : Anisotropy) (K g c C : ℝ) :=
  chance p (keys (box d n) l) fun F =>
    ¬between (sample d n l m K g F) (threshold l d n c) (threshold l d n C)

/-- K and g are dimensionless. The quantifiers cover all β>0, physical
K>0 and perturbations with the indicated dimensionless size and ratio. -/
def EasyRegime (l : Law) (d : ℕ) (p : ℝ) (m : Anisotropy) (K g : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    Tendsto (fun n => axisBad d n l p m K g c C) atTop (nhds 0)

def Diluted (l : Law) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧
    ∀ p : ℝ, 0 < p → p < pc (directions l d) →
    ∀ (m : Anisotropy) (K g : ℝ), B ≤ K → 0 < g → g ≤ ε*K → EasyRegime l d p m K g

/-- Row 2, independent bonds. -/
def SubcriticalEasyAxis := Diluted .iid

/-- Row 3, independent column orbits. -/
def ColumnarEasyAxis := Diluted .column

def squareSample (n : ℕ) (β : ℝ) (F : Finset (Edge 2)) (j : Edge 2 → ℝ) :=
  heisenberg (box_cube 2 n) F β j

def stretch (n : ℕ) (a : ℝ) := exp (a * √(log (volume 2 n)))

def squareBad (n : ℕ) (p β c C : ℝ) :=
  joint p (axial (box 2 n)) fun F j =>
    ¬between (squareSample n β F j) (stretch n c) (stretch n C)

def SquareRegime (p β : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, squareBad n p β c C ≤ (volume 2 n)^(-A)

/-- Row 4, independent subcritical dilution, retained exchange uniform on [-1,1]. -/
def SubcriticalHeisenberg : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ p : ℝ, 0 < p → p < 1/2 → ∀ β : ℝ, B ≤ β → SquareRegime p β

/-- Row 5, the same exchange law, at critical dilution. -/
def CriticalHeisenberg : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β → SquareRegime (1/2) β

end Magnets
