import Gibbs.Rows.Parent
import Gibbs.Tables.Model

/-! # Local energies and their sum for the exact sampler -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

def energy (D : Energy μ) (P Y : Op μ) := cost D.freq (modes D P Y)

omit [DecidableEq μ] in
lemma inner_nonneg (a : ι → ℝ) (R : ι → Op μ) (t : ℝ) :
    0 ≤ innerCost a R t := integral_nonneg (fun _ => sq_nonneg _)

lemma energy_nonneg (D : Energy μ) (P Y : Op μ) : 0 ≤ energy D P Y :=
  integral_nonneg fun t => mul_nonneg (density_pos t).le (inner_nonneg _ _ _)

theorem total_energy (D : Energy μ) (V : ι → Op μ) (p : ∀ i, (V i).IsHermitian)
    (A : Op μ) :
    (∑ i, energy D (V i) (D.quarter A)) = -(kms D.root A (generator D V A)).re := by
  simp only [energy,fun i => exact_form D (V i) A (p i),generator_apply,kms,
    Finset.mul_sum,Finset.sum_mul,trace_sum,Complex.re_sum,Finset.sum_neg_distrib]

omit [DecidableEq μ] in
lemma trace_real (A : Op μ) : (trace (Aᴴ*A)).im = 0 := by
  have h := trace_conjTranspose (Aᴴ*A)
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at h
  have t := congrArg Complex.im h
  rw [Complex.star_def,Complex.conj_im] at t
  linarith

theorem eigen_energy (D : Energy μ) (V : ι → Op μ) (p : ∀ i, (V i).IsHermitian)
    (A : Op μ) {z : ℂ} (h : generator D V A = -z • A) :
    (∑ i, energy D (V i) (D.quarter A)) = z.re * matHsNorm (D.quarter A)^2 := by
  rw [total_energy D V p,h,←Energy.quarter_inner]
  have e : D.quarter (-z • A) = -z • D.quarter A := by
    rw [Energy.quarter,Matrix.mul_smul,Matrix.smul_mul];rfl
  rw [e,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.neg_re,
    trace_real,mul_zero,sub_zero,neg_mul,neg_neg,matHsNorm_sq]
  rfl

variable {d : ℕ} {Λ S : Region d}

def patch (D : Energy (Bits Λ)) (S : Region d) (Y : Op (Bits Λ)) :=
  ∑ k : Λ × Axis, if k.1.val ∈ S then energy D (onsite Λ k) Y else 0

lemma patch_nonneg (D : Energy (Bits Λ)) (S : Region d) (Y : Op (Bits Λ)) :
    0 ≤ patch D S Y := by
  apply sum_nonneg
  intro k _
  split
  · exact energy_nonneg _ _ _
  exact le_rfl

lemma seed_le {x : Λ} (i : x.val ∈ S) (b : Axis)
    (D : Energy (Bits Λ)) (Y : Op (Bits Λ)) :
    energy D (onsite Λ (x,b)) Y ≤ patch D S Y := by
  let c := fun k : Λ × Axis => if k.1.val ∈ S then energy D (onsite Λ k) Y else 0
  have h (k : Λ × Axis) (_ : k ∈ Finset.univ) : 0 ≤ c k := by
    unfold c
    split
    · exact energy_nonneg _ _ _
    exact le_rfl
  refine le_trans ?_ (single_le_sum h (mem_univ (x,b)))
  simp [c,i]

lemma patch_full (D : Energy (Bits Λ)) (Y : Op (Bits Λ)) :
    patch D Λ Y = ∑ k, energy D (onsite Λ k) Y := by simp [patch]

end Rows
end Gibbs
