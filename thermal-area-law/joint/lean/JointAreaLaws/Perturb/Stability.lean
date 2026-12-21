import JointAreaLaws.Perturb.Generator

/-! Lipschitz estimates in the two dimensionless input energies. The bound has no inverse-temperature singularity. -/
noncomputable section
namespace JointAreaLaws.Perturb
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Rates
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {u t s r δ : ℝ} {E F : Energy X} {V W : Op X}

def atTime (u s : ℝ) : ℂ := u-s*Complex.I
@[simp] theorem atTime_re (u s : ℝ) : (atTime u s).re = u := by simp [atTime]

omit [Nonempty X] in
theorem expand_gen (E : Energy X) (u s : ℝ) :
    gen E (atTime u s) =
      (-(u:ℂ)) • E.mat + Complex.I • ((s:ℂ) • E.mat) +
      (-(u:ℂ)) • ((log E.Z:ℂ) • (1:Op X)) := by
  rw [gen,atTime_re,atTime,smul_smul,smul_smul,← add_smul]
  push_cast
  rw [show -((u:ℂ)-s*Complex.I) = -u+Complex.I*s by ring,
    show -((log E.Z:ℂ)*u) = -(u:ℂ)*log E.Z by ring]

theorem difference (E F : Energy X) {u : ℝ} (hu : 0 ≤ u) (s r : ℝ) :
    ‖gen F (atTime u r)-gen E (atTime u s)‖ ≤
      2*u*‖F.mat-E.mat‖ + ‖(r:ℂ) • F.mat - (s:ℂ) • E.mat‖ := by
  have he : gen F (atTime u r)-gen E (atTime u s) =
      (-(u:ℂ)) • (F.mat-E.mat) + Complex.I • ((r:ℂ) • F.mat - (s:ℂ) • E.mat) +
      (-(u:ℂ)) • ((↑(log F.Z-log E.Z):ℂ) • (1:Op X)) := by
    rw [expand_gen,expand_gen,Complex.ofReal_sub,sub_smul,smul_sub,smul_sub,smul_sub];abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu,
    Complex.norm_I,one_mul,norm_one,mul_one]
  linarith [mul_le_mul_of_nonneg_left (E.pressure_lipschitz F) hu]

theorem perturb (E F : Energy X) {u : ℝ} (hu : 0 < u) (ht : u < 1) (s r : ℝ) :
    sx u (flow F (atTime u r)-flow E (atTime u s)) ≤
      2*u*‖F.mat-E.mat‖ + ‖(r:ℂ) • F.mat - (s:ℂ) • E.mat‖ := by
  apply le_trans _ (difference E F hu.le s r)
  apply lipschitz hu ht
  · intro t he
    simpa only [atTime_re] using flow_bound E (z := atTime u s) (by simpa using hu.le) t he
  intro t he
  simpa only [atTime_re] using flow_bound F (z := atTime u r) (by simpa using hu.le) t he

theorem root (E F : Energy X) :
    matHsNorm (cp F.gibbs (1/2) - cp E.gibbs (1/2)) ≤ ‖F.mat - E.mat‖ := by
  have he := perturb E F (by norm_num : (0:ℝ)<1/2) (by norm_num) 0 0
  have h : atTime (1/2) 0 = 1/2 := by norm_num [atTime]
  rw [h,flow_half,flow_half,sx_half] at he
  norm_num at he;exact he

structure Small (E F : Energy X) (s r δ : ℝ) : Prop where
  heat : ‖F.mat - E.mat‖ ≤ δ
  time : ‖(r:ℂ) • F.mat - (s:ℂ) • E.mat‖ ≤ δ
  tiny : 2*δ ≤ 1

namespace Small
variable (h : Small E F s r δ)
include h

omit [Nonempty X] in
theorem nn : 0 ≤ δ := (norm_nonneg _).trans h.heat
theorem log : |Real.log F.Z - Real.log E.Z| ≤ δ := (E.pressure_lipschitz F).trans h.heat

omit [Nonempty X] in
theorem static : Small E F 0 0 δ := ⟨h.heat,by simpa using h.nn,h.tiny⟩

theorem quarter :
    sx (1/4) (flow F (atTime (1/4) r) - flow E (atTime (1/4) s)) ≤ 2*δ :=
  (perturb E F (by norm_num) (by norm_num) s r).trans (by linarith [h.time,h.heat,h.nn])

theorem word (hv : ‖V‖ ≤ 1) (hd : ‖W-V‖ ≤ δ) :
    matHsNorm (exactWord F (atTime (1/4) r) W - exactWord E (atTime (1/4) s) V) ≤ 7*δ := by
  let P := flow F (atTime (1/4) r)
  let Q := flow E (atTime (1/4) s)
  have hp : sx (1/4) P ≤ 1 := Perturb.quarter F (atTime_re _ _)
  have hq : sx (1/4) Q ≤ 1 := Perturb.quarter E (atTime_re _ _)
  have hx := quarter_error h.tiny hp (R := Pᴴ) (by rw [Port.sx_adj];exact hp)
    hv h.quarter (V := Qᴴ) (by rw [← conjTranspose_sub,Port.sx_adj];exact h.quarter)
  have hy : matHsNorm (P*(W-V)*Pᴴ) ≤ δ := by
    have ht := sx_mul (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (0:ℝ) ≤ 0) (by norm_num) P (W-V)
    rw [add_zero,sx_zero] at ht
    have hu := (mul_le_of_le_one_left (norm_nonneg _) hp).trans hd
    rw [← sx_half,show (1:ℝ)/2 = 1/4+1/4 by norm_num]
    apply (sx_mul (by norm_num) (by norm_num) (by norm_num) _ _).trans
    rw [Port.sx_adj];exact (mul_le_of_le_one_right (sx_nonneg _ _) hp).trans (ht.trans hu)
  rw [← flow_word F (atTime_re _ _),← flow_word E (atTime_re _ _)]
  change matHsNorm (P*W*Pᴴ-Q*V*Qᴴ) ≤ _
  rw [show P*W*Pᴴ-Q*V*Qᴴ = P*(W-V)*Pᴴ+(P*V*Pᴴ-Q*V*Qᴴ) by
    rw [Matrix.mul_sub,Matrix.sub_mul];abel]
  exact (hs_triangle _ _).trans ((add_le_add hy hx).trans_eq (by ring))
end Small


end JointAreaLaws.Perturb
