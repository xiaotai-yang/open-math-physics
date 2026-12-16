import Gibbs.CKG.Multiplier
import Gibbs.Locality.Action

/-!
# Exact support of a seed built from a restricted Hamiltonian

The support test applies to every term of the telescope, including
differences of two generators computed with different Hamiltonians.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG.Modes

variable {ι : Type*} [Fintype ι] {X : Modes ι} {C : Op ι}

lemma form_rows (k : ℝ → ℝ → ℂ) (X : Modes ι) (A : Op ι) :
    form k X X A = ∑ i, (X.part i)ᴴ * A * X.filterSum (k (X.ν i)) := by
  simp only [form, filterSum, Matrix.mul_sum, Matrix.mul_smul]

lemma form_cols (k : ℝ → ℝ → ℂ) (X : Modes ι) (A : Op ι) :
    form k X X A =
      ∑ j, (∑ i, k (X.ν i) (X.ν j) • (X.part i)ᴴ) * A * X.part j := by
  simp only [form, Matrix.sum_mul, Matrix.smul_mul]
  exact sum_comm

lemma form_right (p : X.Respects C) (k : ℝ → ℝ → ℂ) (A : Op ι) :
    form k X X (A * C) = form k X X A * C := by
  rw [form_rows, form_rows, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, (p _).right_comm]

lemma form_left (q : X.Respects Cᴴ) (k : ℝ → ℝ → ℂ) (A : Op ι) :
    form k X X (C * A) = C * form k X X A := by
  rw [form_cols, form_cols, Matrix.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc C, (q.starred (fun v => k v (X.ν j))).left_comm]

variable [DecidableEq ι]

lemma loss_commutes (p : X.Respects C) (q : X.Respects Cᴴ) : Commute C X.loss := by
  have a := form_left q lossCoeff 1
  have b := form_right p lossCoeff 1
  rw [mul_one] at a
  rw [one_mul] at b
  exact a.symm.trans b

lemma action_right (p : X.Respects C) (q : X.Respects Cᴴ) (A : Op ι) :
    X.action (A * C) = X.action A * C := by
  rw [action, action, pair_form, pair_form, form_right p, Matrix.sub_mul,
    Matrix.sub_mul, ← mul_assoc, (loss_commutes p q).right_comm]

lemma action_left (p : X.Respects C) (q : X.Respects Cᴴ) (A : Op ι) :
    X.action (C * A) = C * X.action A := by
  have e : Commute C X.lossᴴ := Commute.star_right
    (loss_commutes q (by rwa [star_eq_conjTranspose, conjTranspose_conjTranspose]))
  rw [action, action, pair_form, pair_form, form_left q, Matrix.mul_sub,
    Matrix.mul_sub, e.left_comm, mul_assoc]

end Gibbs.CKG.Modes

namespace Gibbs.CKG
variable {α : Type} [DecidableEq α] {Λ Z : Finset α}

theorem single_local (i : Z ⊆ Λ) (D : Energy (Bits Λ))
    {H : Op (Bits Z)} (e : D.mat = localOp i H)
    {P : Op (Bits Λ)} (hp : P.IsHermitian) (k : ∀ C, Central Z C → Commute C P) :
    ActsOn Z (single D P) := by
  have h (C : Op (Bits Λ)) (p : Central Z C) : Commute C D.mat := by
    rw [e]
    exact p.commutes i H
  apply actsOn_of_module (single_unital _ _)
  · intro C p A
    rw [single_modes, single_modes]
    exact Modes.action_left (D.respects (h C p) (k C p)) (D.respects_star (h C p) (k C p) hp) A
  · intro C p A
    rw [single_modes, single_modes]
    exact Modes.action_right (D.respects (h C p) (k C p)) (D.respects_star (h C p) (k C p) hp) A

theorem onsite_local (i : Z ⊆ Λ) (D : Energy (Bits Λ))
    {H : Op (Bits Z)} (e : D.mat = localOp i H)
    (x : Λ) (a : Axis) (hx : x.val ∈ Z) : ActsOn Z (single D (onsite Λ (x,a))) := by
  apply single_local i D e (onsite_hermitian _ _)
  intro C h
  have p := h.commutes i (localOp (singleton_subset_iff.mpr hx)
    (renameOp (readBit x.val) (pauli a)))
  rw [localOp_trans] at p
  exact p

end Gibbs.CKG
