import Gibbs.CKG.Basis
import Gibbs.Quantum.Embedding
import Gibbs.Analysis.Duhamel
import Mathlib.Tactic.NoncommRing

/-!
# Real-time evolution of arbitrary Hermitian matrices

The auxiliary real speed allows both signs of time with a single
nonnegative-time comparison principle.
-/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def ham (b : ℝ) (H : Op ι) : Generator ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => ((b:ℂ) * Complex.I) • (H * A - A * H)
    map_add' := by intro A B; rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, smul_add]
    map_smul' := by
      intro c A
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, RingHom.id_apply, smul_comm] }

lemma ham_apply (b : ℝ) (H A : Op ι) :
    ham b H A = ((b:ℂ) * Complex.I) • (H * A - A * H) := rfl

lemma ham_sum {α : Type*} (b : ℝ) (s : Finset α) (H : α → Op ι) :
    ham b (∑ i ∈ s, H i) = ∑ i ∈ s, ham b (H i) := by
  apply ContinuousLinearMap.ext
  intro A
  rw [ham_apply, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum,
    ContinuousLinearMap.sum_apply]
  rfl

lemma ham_bound {b : ℝ} (hb : |b| ≤ 1) (H : Op ι) : ‖ham b H‖ ≤ 2 * ‖H‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  rw [ham_apply, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  apply (mul_le_of_le_one_left (norm_nonneg _) hb).trans
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  exact le_of_eq (by ring)

lemma ham_embed (b : ℝ) (H A : Op ι) (f : Op ι →⋆ₐ[ℂ] Op κ) :
    f (ham b H A) = ham b (f H) (f A) := by
  simp only [ham_apply, map_smul, map_sub, map_mul]

lemma ham_commute (b : ℝ) {H A : Op ι} (p : Commute A H) : ham b H A = 0 := by
  rw [ham_apply, p.eq, sub_self, smul_zero]

def embedding (f : Op ι →⋆ₐ[ℂ] Op κ) : Op ι →L[ℂ] Op κ :=
  LinearMap.toContinuousLinearMap f.toLinearMap

@[simp] lemma embedding_apply (f : Op ι →⋆ₐ[ℂ] Op κ) (A : Op ι) : embedding f A = f A := rfl

def phase (ν t : ℝ) := Complex.exp ((ν:ℂ) * t * Complex.I)

@[simp] lemma phase_norm (ν t : ℝ) : ‖phase ν t‖ = 1 := by simp [phase, Complex.norm_exp]

lemma phase_add (ν t u : ℝ) : phase ν (t+u) = phase ν t * phase ν u := by
  rw [phase, phase, phase, ← Complex.exp_add, Complex.ofReal_add, mul_add, add_mul]

lemma phase_star (ν t : ℝ) : star (phase ν t) = phase (-ν) t := by
  simp [phase, ← Complex.exp_conj, Complex.conj_I]

lemma phase_sub (ν μ t : ℝ) : phase (ν-μ) t = phase ν t * star (phase μ t) := by
  rw [phase_star, phase, phase, phase, ← Complex.exp_add, Complex.ofReal_sub,
    Complex.ofReal_neg, sub_mul, sub_mul, neg_mul, neg_mul, sub_eq_add_neg]

namespace Energy
variable (D : Energy ι)

@[simp] lemma toBasis_mat : D.toBasis D.mat = diagonal (fun i => (D.E i : ℂ)) :=
  D.to_from _

@[simp] lemma toBasis_norm (A : Op ι) : ‖D.toBasis A‖ = ‖A‖ := by
  rw [toBasis, CStarRing.norm_mul_mem_unitary _ D.unit, CStarRing.norm_mem_unitary_mul _
    (show D.Uᴴ ∈ unitary (Op ι) from Unitary.star_mem D.unit)]

def coord (i j : ι) : Op ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => D.toBasis A i j
    map_add' := by intro A B; rw [toBasis_add]; rfl
    map_smul' := by intro c A; rw [toBasis_smul]; rfl }

@[simp] lemma coord_apply (i j : ι) (A : Op ι) : D.coord i j A = D.toBasis A i j := rfl

lemma ham_coord (b : ℝ) (i j : ι) (A : Op ι) :
    D.coord i j (ham b D.mat A) =
      ((D.E i - D.E j : ℝ) : ℂ) * b * Complex.I * D.coord i j A := by
  simp only [coord_apply, ham_apply, toBasis_smul, toBasis_sub, toBasis_mul,
    toBasis_mat, Matrix.smul_apply, sub_apply, diagonal_mul, mul_diagonal,
    smul_eq_mul, Complex.ofReal_sub]
  ring

lemma flow_coord (b t : ℝ) (i j : ι) (A : Op ι) :
    D.toBasis (flow (ham b D.mat) t A) i j =
      phase (D.E i - D.E j) (t*b) * D.toBasis A i j := by
  let z : ℂ := ((D.E i - D.E j : ℝ) : ℂ) * (t*b:ℝ) * Complex.I
  let S := z • (1 : ℂ →L[ℂ] ℂ)
  have h : ∀ X, D.coord i j (((t:ℂ) • ham b D.mat) X) = S (D.coord i j X) := by
    intro X
    rw [ContinuousLinearMap.smul_apply, map_smul, ham_coord, smul_eq_mul]
    simp only [S, z, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      smul_eq_mul, Complex.ofReal_mul]
    ring
  exact (exp_intertwine _ h A).trans (exp_eigen (z := z) (by
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]))

lemma flow_norm (b t : ℝ) (A : Op ι) : ‖flow (ham b D.mat) t A‖ ≤ ‖A‖ := by
  let U : Op ι := diagonal (fun i => phase (D.E i) (t*b))
  have u : ‖U‖ ≤ 1 := by
    unfold U
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (phase_norm _ _).le
  have e : D.toBasis (flow (ham b D.mat) t A) = U * D.toBasis A * Uᴴ := by
    ext i j : 1
    rw [flow_coord, phase_sub]
    unfold U
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    simp only [Pi.star_apply]
    ring
  rw [← D.toBasis_norm, e]
  have u' : ‖Uᴴ‖ ≤ 1 := (norm_star U).le.trans u
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) u').trans
  apply (norm_mul_le _ _).trans
  rw [toBasis_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) u

def rotate (t : ℝ) (A : Op ι) := flow (ham 1 D.mat) t A

lemma flow_eq_rotate (b t : ℝ) (A : Op ι) :
    flow (ham b D.mat) t A = D.rotate (t*b) A := by
  apply D.toBasis_injective
  ext i j : 1
  rw [rotate, flow_coord, flow_coord, mul_one]

lemma rotate_coord (t : ℝ) (A : Op ι) (i j : ι) :
    D.toBasis (D.rotate t A) i j = phase (D.E i - D.E j) t * D.toBasis A i j := by
  rw [rotate, flow_coord, mul_one]

lemma rotate_norm (t : ℝ) (A : Op ι) : ‖D.rotate t A‖ ≤ ‖A‖ := D.flow_norm 1 t A

end Energy
end Gibbs
