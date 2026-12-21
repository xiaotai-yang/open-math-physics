import JointAreaLaws.Shadow.Stable

/-! Stable rational simulation of real arithmetic with a lower bound for the magnitude of a divisor. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I : Type} {G : Gauge I} {x y z : I → ℝ} {a b : I → ℚ} {w p : I → ℕ}

theorem abs_lift (x y : ℝ) : |x| ≤ |x-y| + |y| := by
  simpa using abs_add_le (x-y) y

theorem Loss.bound (h : Loss w p (fun i => |x i-y i|)) (hy : Moderate w fun i => |y i|) :
    Moderate w fun i => |x i| :=
  ((h.moderate (fun _ => abs_nonneg _)).add hy).mono fun _ => abs_lift _ _

namespace Acc

theorem part (h : Acc G x) :
    ∃ v : I → ℚ, Calc G.C v ∧ Moderate G.w (fun i => |(v i:ℝ)|) ∧
      Loss G.w G.p (fun i => |(v i:ℝ)-x i|) :=
  let ⟨v,hv,ha⟩ := h.compute;⟨v,hv,ha.bound h.bound,ha⟩

theorem neg (h : Acc G x) : Acc G fun i => -x i := by
  obtain ⟨a,ha,he⟩ := h.compute
  refine ⟨h.bound.mono (fun _ => by simp),_,ha.qneg,he.mono ?_⟩
  intro i
  simp only [Rat.cast_neg,neg_sub_neg,abs_sub_comm,le_refl]

theorem add (h : Acc G x) (g : Acc G y) : Acc G fun i => x i+y i := by
  obtain ⟨a,ha,he⟩ := h.compute
  obtain ⟨b,hb,hf⟩ := g.compute
  refine ⟨(h.bound.add g.bound).mono (fun _ => abs_add_le _ _),_,ha.qadd hb,(he.add hf).mono ?_⟩
  intro i
  simp only [Rat.cast_add]
  rw [show (a i:ℝ)+b i-(x i+y i) = (a i-x i)+(b i-y i) by ring]
  exact abs_add_le _ _

theorem sub (h : Acc G x) (g : Acc G y) : Acc G fun i => x i-y i := h.add g.neg

theorem mul (h : Acc G x) (g : Acc G y) : Acc G fun i => x i*y i := by
  obtain ⟨a,ha,he⟩ := h.compute
  obtain ⟨b,hb,hv,hf⟩ := g.part
  refine ⟨(h.bound.mul g.bound (fun _ => abs_nonneg _)).mono (fun _ => (abs_mul ..).le),_,
    ha.qmul hb,((he.mul hv (fun _ => abs_nonneg _)).add
      (hf.mul h.bound (fun _ => abs_nonneg _))).mono ?_⟩
  intro i
  simp only [Rat.cast_mul]
  rw [show (a i:ℝ)*b i-x i*y i = (a i-x i)*b i + (b i-y i)*x i by ring,
    ← abs_mul,← abs_mul]
  exact abs_add_le _ _

theorem pow (h : Acc G x) (n : ℕ) : Acc G fun i => (x i)^n := by
  induction n with
  | zero => exact (one _).congr fun _ => (pow_zero _).symm
  | succ n ih => exact (ih.mul h).congr fun _ => (pow_succ _ _).symm

theorem abs (h : Acc G x) : Acc G fun i => |x i| := by
  obtain ⟨a,ha,he⟩ := h.compute
  have hh : Calc G.C (fun i => |a i|) := by
    apply (((Calc.const _ 0).qle ha).ite ha ha.qneg).congr
    intro i;by_cases hh : 0 ≤ a i
    · simp [hh,abs_of_nonneg hh]
    simp [hh,abs_of_neg (not_le.mp hh)]
  refine ⟨h.bound.mono (fun _ => by simp),_,hh,he.mono fun i => ?_⟩
  simp only [Rat.cast_abs]
  exact abs_abs_sub_abs_le _ _

theorem max (h : Acc G x) (g : Acc G y) : Acc G fun i => Max.max (x i) (y i) := by
  apply (((h.add g).add (h.sub g).abs).mul (const G (1/2))).congr
  intro i
  push_cast;rcases le_total (x i) (y i) with he|he
  · rw [max_eq_right he,abs_of_nonpos (sub_nonpos.mpr he)];ring
  rw [max_eq_left he,abs_of_nonneg (sub_nonneg.mpr he)];ring

theorem reciprocal (x y : ℝ) (hx : x ≠ 0) (hy : |y-x| * |x⁻¹| ≤ 1/2) :
    |y⁻¹-x⁻¹| ≤ |y-x| * (2*|x⁻¹|^2) := by
  rw [abs_inv,← div_eq_mul_inv,div_le_iff₀ (abs_pos.mpr hx)] at hy
  have hu : |x| ≤ 2*|y| := by linarith [abs_lift x y,abs_sub_comm x y]
  have hv : 0 < |y| := by linarith [abs_pos.mpr hx]
  have hn : y ≠ 0 := abs_pos.mp hv
  rw [show y⁻¹-x⁻¹ = (x-y) * (y⁻¹*x⁻¹) by field_simp,abs_mul,abs_mul,abs_sub_comm x]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_inv,abs_inv]
  have h₀ := abs_pos.mpr hx
  field_simp
  linarith

theorem inv (h : Acc G x) (hx : ∀ i,x i ≠ 0)
    (hmin : Moderate G.w (fun i => |(x i)⁻¹|)) : Acc G fun i => (x i)⁻¹ := by
  obtain ⟨a,ha,he⟩ := h.compute
  obtain ⟨k,hk⟩ := (he.mul hmin (fun _ => abs_nonneg _)).half (G := G)
  apply of_high (k := k) hmin
  have hb := (hmin.pow (fun _ => abs_nonneg _) (Small.const _ 2)).scale 2 (by norm_num)
  refine ⟨hmin.pull _,_,(Calc.const _ 1).qdiv (ha.restrict _),
    ((he.mul hb (by intros;positivity)).pull _).mono ?_⟩
  intro i
  simp only [one_div,Rat.cast_inv]
  exact reciprocal _ _ (hx _) (hk i.val i.property)

theorem div (h : Acc G x) (g : Acc G y) (hy : ∀ i,y i ≠ 0)
    (hmin : Moderate G.w (fun i => |(y i)⁻¹|)) : Acc G fun i => x i/y i :=
  (h.mul (g.inv hy hmin)).congr fun _ => (div_eq_mul_inv ..).symm

end Acc


end JointAreaLaws.Shadow
