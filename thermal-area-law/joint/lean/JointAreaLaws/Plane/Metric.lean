import JointAreaLaws.Mutual

/-!
The relative-entropy integrand as a quadratic optimization. Work with
the real Hilbert–Schmidt pairing so that the optimizer need not be
self-adjoint.
-/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs CkgGap Real Finset
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I]

def dotR (X Y : Op I) := (Xᴴ * Y).trace.re

theorem dotR_comm (X Y : Op I) : dotR X Y = dotR Y X := by
  rw [dotR,dotR,← Complex.conj_re,← Complex.star_def,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose]

@[simp] theorem dotR_zero (X : Op I) : dotR 0 X = 0 := by simp [dotR]
@[simp] theorem dotR_add (X Y Z : Op I) : dotR (X+Y) Z = dotR X Z + dotR Y Z := by
  simp [dotR,Matrix.add_mul]

@[simp] theorem dotR_add' (X Y Z : Op I) : dotR X (Y+Z) = dotR X Y + dotR X Z := by
  simp [dotR,Matrix.mul_add]

@[simp] theorem dotR_sub (X Y Z : Op I) : dotR (X-Y) Z = dotR X Z - dotR Y Z := by
  simp [dotR,Matrix.sub_mul]

@[simp] theorem dotR_sub' (X Y Z : Op I) : dotR X (Y-Z) = dotR X Y - dotR X Z := by
  simp [dotR,Matrix.mul_sub]

@[simp] theorem dotR_scale' (a : ℝ) (X Y : Op I) : dotR X ((a:ℂ) • Y) = a*dotR X Y := by
  rw [dotR,dotR,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re]
  simp

@[simp] theorem dotR_scale (a : ℝ) (X Y : Op I) : dotR ((a:ℂ) • X) Y = a*dotR X Y := by
  rw [dotR_comm,dotR_scale',dotR_comm Y]

def weightR (P X : Op I) := dotR X (X*P)
def weightL (P X : Op I) := dotR X (P*X)

theorem right_nonneg {P : Op I} (h : P.PosSemidef) (X : Op I) : 0 ≤ weightR P X := by
  rw [weightR,dotR,trace_mul_comm Xᴴ]
  exact (Complex.nonneg_iff.mp (h.mul_mul_conjTranspose_same X).trace_nonneg).1

theorem left_nonneg {P : Op I} (h : P.PosSemidef) (X : Op I) : 0 ≤ weightL P X := by
  rw [weightL,dotR,← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same X).trace_nonneg).1

theorem right_flip {P : Op I} (h : P.IsHermitian) (X Y : Op I) :
    dotR X (Y*P) = dotR Y (X*P) := by
  rw [dotR_comm X,dotR,conjTranspose_mul,h.eq,Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc]
  rfl

theorem left_flip {P : Op I} (h : P.IsHermitian) (X Y : Op I) :
    dotR X (P*Y) = dotR Y (P*X) := by
  rw [dotR_comm X,dotR,conjTranspose_mul,h.eq,Matrix.mul_assoc]
  rfl

def normAt (P Q : Op I) (s : ℝ) (X : Op I) :=
  (1-s)*weightR Q X + s*weightL P X

def gain (P Q : Op I) (s : ℝ) (X : Op I) :=
  2*dotR X (P-Q) - normAt P Q s X

def mixOp (P Q : Op I) (s : ℝ) (X : Op I) :=
  ((1-s:ℝ):ℂ) • (X*Q) + (s:ℂ) • (P*X)

theorem normAt_eq (P Q : Op I) (s : ℝ) (X : Op I) :
    normAt P Q s X = dotR X (mixOp P Q s X) := by
  simp only [normAt,mixOp,weightR,weightL,dotR_add',dotR_scale']

variable {P Q : Op I} {s : ℝ}

theorem gain_optimum (hp : P.PosSemidef) (hq : Q.PosSemidef) (hs : s ∈ Set.Icc (0:ℝ) 1)
    {A : Op I} (ha : mixOp P Q s A = P-Q) (X : Op I) :
    gain P Q s X ≤ dotR A (P-Q) := by
  have h : 0 ≤ normAt P Q s (X-A) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (right_nonneg hq _))
      (mul_nonneg hs.1 (left_nonneg hp _))
  have he : dotR A (mixOp P Q s X) = dotR X (mixOp P Q s A) := by
    simp only [mixOp,dotR_add',dotR_scale',right_flip hq.1 A X,left_flip hp.1 A X]
  have he' : mixOp P Q s (X-A) = mixOp P Q s X - mixOp P Q s A := by
    simp only [mixOp,Matrix.sub_mul,Matrix.mul_sub,smul_sub];abel
  rw [normAt_eq,he',dotR_sub,dotR_sub',dotR_sub',he,ha] at h
  rw [gain,normAt_eq]
  linarith

theorem gain_eq {A : Op I} (ha : mixOp P Q s A = P-Q) : gain P Q s A = dotR A (P-Q) := by
  rw [gain,normAt_eq,ha];ring

end JointAreaLaws.Plane
