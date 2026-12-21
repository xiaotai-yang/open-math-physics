import JointAreaLaws.Plane.Metric

/-! The real singular frame of an invertible coupling matrix and
a lower bound from a left inverse. -/
noncomputable section
namespace JointAreaLaws.Wire
open Finset Matrix Real

abbrev Mat (I : Type) := Matrix I I ℝ
variable {I : Type} [Fintype I] [DecidableEq I]

def squareSum (A : Mat I) := ∑ i, ∑ j, A i j ^ 2

omit [DecidableEq I] in
theorem column_bound (A B : Mat I) (k : I) :
    ∑ i, (A * B) i k ^ 2 ≤ squareSum A * ∑ j, B j k ^ 2 := by
  rw [squareSum,sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (A i) (fun j => B j k)

omit [DecidableEq I] in
theorem real_gram (M : Mat I) (k : I) : (Mᴴ * M) k k = ∑ i,M i k ^ 2 := by
  simp [Matrix.mul_apply,sq]

theorem real_ortho {M : Mat I} (h : Mᴴ * M = 1) (i j : I) :
    ∑ k,M k i * M k j = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply] using
    congrArg (fun A : Mat I => A i j) h

structure Singular (A : Mat I) (L : ℝ) where
  U : Mat I
  V : Mat I
  σ : I → ℝ
  u : Uᴴ * U = 1
  v : Vᴴ * V = 1
  lower : ∀ i, 1 ≤ L * σ i
  factor : A = U * diagonal σ * Vᴴ

theorem singular {A B : Mat I} (hi : B*A = 1) {L : ℝ} (hl : 0 < L)
    (hs : squareSum B ≤ L^2) : Nonempty (Singular A L) := by
  let G := Aᴴ*A
  have hp : G.PosSemidef := posSemidef_conjTranspose_mul_self _
  let V : Mat I := hp.1.eigenvectorUnitary
  let v := hp.1.eigenvalues
  have he : G = V * diagonal v * Vᴴ := hp.1.spectral_theorem
  have hv : Vᴴ * V = 1 := hp.1.eigenvectorUnitary.property.1
  have hv' : V * Vᴴ = 1 := hp.1.eigenvectorUnitary.property.2
  let M := A*V
  have hg : Mᴴ*M = diagonal v := by
    rw [show M = A * V from rfl,conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc Vᴴ Aᴴ A,show Aᴴ*A = G from rfl,he]
    simp only [Matrix.mul_assoc,hv,mul_one]
    rw [← Matrix.mul_assoc,hv,one_mul]
  have hk (k : I) : 1 ≤ L*√(v k) := by
    have ht := column_bound B M k
    rw [show B*M = V by unfold M;rw [← Matrix.mul_assoc,hi,one_mul],
      ← real_gram,hv,one_apply_eq,← real_gram,hg,diagonal_apply_eq] at ht
    have hx : 0 ≤ v k := hp.eigenvalues_nonneg k
    rw [← sq_le_sq₀ zero_le_one (by positivity),one_pow,mul_pow,sq_sqrt hx]
    exact ht.trans (mul_le_mul_of_nonneg_right hs hx)
  let d (k) := √(v k)
  have hd (k : I) : d k ≠ 0 := fun h => by
    have ht := hk k
    rw [show √(v k) = 0 from h,mul_zero] at ht
    linarith
  let R := diagonal (fun i => (d i)⁻¹)
  refine ⟨M*R,V,d,?_,hv,hk,?_⟩
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Rᴴ,hg,
      show Rᴴ = R from by simp [R]]
    unfold R
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    have h : d i ^2 = v i := sq_sqrt (hp.eigenvalues_nonneg i)
    rw [← h]
    field_simp [hd i]
  · have h : R * diagonal d = 1 := by
      rw [show R = diagonal _ from rfl,diagonal_mul_diagonal]
      simp only [inv_mul_cancel₀ (hd _),diagonal_one]
    rw [Matrix.mul_assoc M,h,mul_one]
    unfold M
    rw [Matrix.mul_assoc,hv',mul_one]

theorem factor_entry {A : Mat I} {L : ℝ} (S : Singular A L) (i j : I) :
    A i j = ∑ k, S.σ k * (S.U i k * S.V j k) := by
  have h := congrArg (fun M : Mat I => M i j) S.factor
  dsimp only at h
  rw [h,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [mul_diagonal,conjTranspose_apply,star_trivial];ring

end JointAreaLaws.Wire
