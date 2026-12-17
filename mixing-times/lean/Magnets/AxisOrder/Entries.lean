import Gibbs.Locality.BitFlip
import Gibbs.CKG.Speed

/-! # Matrices with nonnegative entries and their real traces -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Magnets.AxisOrder
variable {μ ι : Type} [Fintype μ] [DecidableEq μ]
  {A B H P X Y : Op μ} {r t a b K g q : ℝ}

/-- Entrywise positivity in the working basis. -/
def Pos (A : Op μ) := ∀ i j, 0 ≤ A i j

def tr (A : Op μ) : ℝ := (trace A).re

section
omit [DecidableEq μ]
lemma tr_zero : tr (0 : Op μ) = 0 := by simp [tr]
lemma tr_add (A B : Op μ) : tr (A+B) = tr A + tr B := by simp [tr]
lemma tr_sub (A B : Op μ) : tr (A-B) = tr A - tr B := by simp [tr]
lemma tr_mul (A B : Op μ) : tr (A*B) = tr (B*A) := congrArg Complex.re (trace_mul_comm _ _)
lemma tr_scale (a : ℝ) (A : Op μ) : tr (a • A) = a * tr A := by
  unfold tr
  erw [trace_smul]
  exact Complex.smul_re a _
lemma tr_sum (S : Finset ι) (T : ι → Op μ) : tr (∑ i ∈ S, T i) = ∑ i ∈ S, tr (T i) := by
  simp [tr,trace_sum,Complex.re_sum]

lemma Pos.trace (p : Pos A) : 0 ≤ tr A :=
  (Complex.nonneg_iff.mp (sum_nonneg (s:=univ) (fun i _ => p i i))).1

omit [Fintype μ] in
lemma Pos.zero : Pos (0 : Op μ) := fun _ _ => le_rfl

omit [Fintype μ] in
lemma Pos.one [DecidableEq μ] : Pos (1 : Op μ) := by
  intro i j
  rw [one_apply]
  split <;> simp

omit [Fintype μ] in
lemma Pos.add (p : Pos A) (u : Pos B) : Pos (A+B) := fun i j => add_nonneg (p i j) (u i j)

lemma Pos.mul (p : Pos A) (u : Pos B) : Pos (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_nonneg fun k _ => mul_nonneg (p i k) (u k j)

omit [Fintype μ] in
lemma Pos.sum (S : Finset ι) {T : ι → Op μ} (p : ∀ i ∈ S, Pos (T i)) :
    Pos (∑ i ∈ S, T i) := by
  intro i j
  rw [Matrix.sum_apply]
  exact sum_nonneg fun k m => p k m i j

end

omit [Fintype μ] [DecidableEq μ] in
lemma Pos.scale (h : 0 ≤ a) (p : Pos A) : Pos (a • A) := by
  intro i j
  erw [Matrix.smul_apply,←Complex.coe_smul,smul_eq_mul]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨h,rfl⟩) (p i j)

lemma Pos.pow (p : Pos A) (n : ℕ) : Pos (A^n) := by
  induction n with
  | zero => rw [pow_zero];exact one
  | succ n ih => rw [pow_succ]; exact ih.mul p

lemma Pos.exponential (p : Pos A) : Pos (NormedSpace.exp A) := by
  intro i j
  let ev := (entryLinearMap ℝ ℂ i j : Op μ →ₗ[ℝ] ℂ).toContinuousLinearMap
  have h := NormedSpace.expSeries_hasSum_exp (𝕂:=ℝ) A
  rw [NormedSpace.expSeries_apply_eq'] at h
  change 0 ≤ ev (NormedSpace.exp A)
  rw [← (ev.hasSum h).tsum_eq]
  exact tsum_nonneg fun k => (p.pow k).scale (by positivity : (0:ℝ) ≤ (k.factorial:ℝ)⁻¹) i j

end Magnets.AxisOrder
