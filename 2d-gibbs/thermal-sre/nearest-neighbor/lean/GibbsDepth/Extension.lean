import GibbsDepth.OneAngle

/-!
# Lemma 33: an explicit unitary extension

Let `A`, `B` be isometries with the same input and output. If `K = 1 - B†A` is invertible, for
instance when `‖B†A‖ < 1`, then `U = 1 - D K⁻¹ D†` with `D = A - B` is unitary and `U A = B`.
When the ranges are almost orthogonal, `U` is close to the reflection `1 - ½ D D†`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Eq. (484). -/
def extension (A B : Matrix n m ℂ) (Kinv : Matrix m m ℂ) : Matrix n n ℂ :=
  1 - (A - B) * Kinv * (A - B)ᴴ

variable {A B : Matrix n m ℂ} {Kinv : Matrix m m ℂ}

theorem extension_mul (hA : Aᴴ * A = 1) (h2 : Kinv * (1 - Bᴴ * A) = 1) :
    extension A B Kinv * A = B := by
  have e : (A - B)ᴴ * A = 1 - Bᴴ * A := by rw [conjTranspose_sub, Matrix.sub_mul, hA]
  rw [extension, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, e, Matrix.mul_assoc, h2,
    Matrix.mul_one, sub_sub_cancel]

/-- Eq. (485). -/
theorem extension_mem_unitary (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    (h1 : (1 - Bᴴ * A) * Kinv = 1) : extension A B Kinv ∈ unitary (Matrix n n ℂ) := by
  have h2 : Kinv * (1 - Bᴴ * A) = 1 := mul_eq_one_comm.mp h1
  set D := A - B with hD
  set K := 1 - Bᴴ * A with hK
  have h1' : Kinvᴴ * Kᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have hDD : Dᴴ * D = K + Kᴴ := by
    rw [hD, hK, conjTranspose_sub, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA, hB]
    abel
  have hUh : (extension A B Kinv)ᴴ = 1 - D * Kinvᴴ * Dᴴ := by
    rw [extension, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  have key : (extension A B Kinv)ᴴ * extension A B Kinv = 1 := by
    have e : D * Kinvᴴ * Dᴴ * (D * Kinv * Dᴴ) = D * Kinvᴴ * Dᴴ + D * Kinv * Dᴴ := by
      calc D * Kinvᴴ * Dᴴ * (D * Kinv * Dᴴ) = D * (Kinvᴴ * (Dᴴ * D) * Kinv) * Dᴴ := by
            simp only [Matrix.mul_assoc]
        _ = D * (Kinvᴴ + Kinv) * Dᴴ := by
            rw [hDD, Matrix.mul_add, Matrix.add_mul, h1', Matrix.one_mul, Matrix.mul_assoc Kinvᴴ, h1,
              Matrix.mul_one]
        _ = _ := by rw [Matrix.mul_add, Matrix.add_mul]
    rw [hUh, extension, ← hD, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, e]
    abel
  exact Unitary.mem_iff.mpr ⟨key, mul_eq_one_comm.mp key⟩

/-- **Lemma 33, existence.** If the overlap `B†A` has norm below one, then `K` is invertible and the
formula gives a unitary carrying the columns of `A` to those of `B`. -/
theorem exists_extension (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (h : ‖Bᴴ * A‖ < 1) :
    ∃ Kinv : Matrix m m ℂ, (1 - Bᴴ * A) * Kinv = 1 ∧
      extension A B Kinv ∈ unitary (Matrix n n ℂ) ∧ extension A B Kinv * A = B := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one h
  have h1 : (1 - Bᴴ * A) * (↑u⁻¹ : Matrix m m ℂ) = 1 := by rw [← hu]; exact u.mul_inv
  exact ⟨_, h1, extension_mem_unitary hA hB h1, extension_mul hA (mul_eq_one_comm.mp h1)⟩

/-- **Lemma 33 with an intermediate isometry.** If the overlaps of `A` and `B` with a third isometry
`C` are below one, two such unitaries carry `A` to `B`. -/
theorem exists_extension_two {C : Matrix n m ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    (hC : Cᴴ * C = 1) (h1 : ‖Cᴴ * A‖ < 1) (h2 : ‖Bᴴ * C‖ < 1) :
    ∃ U₁ U₂ : Matrix n n ℂ, U₁ ∈ unitary (Matrix n n ℂ) ∧ U₂ ∈ unitary (Matrix n n ℂ) ∧
      U₁ * A = C ∧ U₂ * C = B ∧ (U₂ * U₁) * A = B := by
  obtain ⟨K₁, -, hU₁, e₁⟩ := exists_extension hA hC h1
  obtain ⟨K₂, -, hU₂, e₂⟩ := exists_extension hC hB h2
  exact ⟨_, _, hU₁, hU₂, e₁, e₂, by rw [Matrix.mul_assoc, e₁, e₂]⟩

end GibbsDepth
