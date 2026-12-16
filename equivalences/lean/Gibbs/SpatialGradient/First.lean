import Gibbs.SpatialGradient.Orbit

/-! # A summable spatial envelope at a fixed time growth rate -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SpatialGradient
open CkgGap Response Weight
variable {μ : Type} [Fintype μ] [DecidableEq μ] {D : Energy μ} {X Y P A B : Op μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L : ℝ} {x y z : Site d} {U V : Op H.Space}

lemma simple {A : Op μ} (h : ‖A‖ ≤ 1) (B : Op μ) :
    ‖brack A B‖ ≤ 2*‖B‖ :=
  (commutator_cost A B).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right zero_le_two h) (norm_nonneg _))

lemma cut_time (p : 0 ≤ v) (q : 0 < C) (x : ℝ) (b : x ≤ 2)
    (h : x ≤ 2*C * exp (-(1/2)*r) * exp (v*|t|)) :
    x ≤ (2*C+2) * exp (-(CKG.Modes.reduced v)*r) * exp |t| := by
  have k := CKG.Modes.reduced_pos p
  have e : (1+v)*CKG.Modes.reduced v = 1/4 := mul_div_cancel₀ _ (by positivity)
  rw [mul_assoc,←exp_add]
  rcases le_total (CKG.Modes.reduced v * r) |t| with l|l
  · apply b.trans
    apply (le_add_of_nonneg_left (by positivity : 0 ≤ 2*C)).trans
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (by linarith))
  apply h.trans
  rw [mul_assoc,←exp_add]
  apply mul_le_mul (by linarith) _ (exp_nonneg _) (by positivity)
  apply exp_le_exp.mpr
  linarith [congrArg (fun z : ℝ => z*r) e, mul_le_mul_of_nonneg_left l p, abs_nonneg t,
    Nat.cast_nonneg (α:=ℝ) r]

def First (F : Family d) (s : ℕ) (C a : ℝ) :=
  ∀ H ∈ F, ∀ (i : H.sites) (j : Axis) (t : ℝ) (y : Site d) (U : Op H.Space),
  Supported (patch H.sites s y) U → ‖U‖ ≤ 1 →
  ‖brack U (spin H i j t)‖ ≤ C * exp (-a*sep i.val y) * exp |t|

theorem first (w : Bounds F R J) (s : ℕ) : ∃ C a, 0 < C ∧ 0 < a ∧ First F s C a := by
  obtain ⟨C,p,u⟩ := truncation w
  let v := 4*hamCost d R J
  have k : 0 ≤ v := mul_nonneg (by norm_num) (hamCost_nonneg d R w.nonneg)
  let a := CKG.Modes.reduced v
  have a₁ : 0 < a := CKG.Modes.reduced_pos k
  refine ⟨(2*C+2)*exp (a*(s+1:ℕ)),a,by positivity,a₁,?_⟩
  intro H m i j t y U h e
  have b := (simple e (spin H i j t)).trans
    (mul_le_of_le_one_right zero_le_two (spin_bound _ _ _))
  rw [mul_assoc (2*C+2),←exp_add]
  by_cases g : s+1 ≤ sep i.val y
  · obtain ⟨r,l⟩ := Nat.exists_eq_add_of_le g
    have z : a*(s+1:ℕ) + -a*sep i.val y = -a*r := by rw [l];push_cast;ring
    rw [z]
    apply cut_time k p _ b
    obtain ⟨B,d,o⟩ := u H m i j t r
    have q := commute hood_sub hood_sub d h (far (by omega))
    have j₁ : brack U B = 0 := sub_eq_zero.mpr q.symm.eq
    have h₁ := simple e (spin H i j t-B)
    rw [map_sub,j₁,sub_zero] at h₁
    exact (h₁.trans (mul_le_mul_of_nonneg_left o zero_le_two)).trans_eq (by unfold v;ring)
  apply b.trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_exp (abs_nonneg _)))
  apply (le_add_of_nonneg_left (by positivity : 0 ≤ 2*C)).trans
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_exp
  rw [neg_mul,←sub_eq_add_neg,←mul_sub]
  exact mul_nonneg a₁.le (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))

end Gibbs.SpatialGradient
