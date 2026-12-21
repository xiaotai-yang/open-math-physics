import JointAreaLaws.Ray.Split
import JointAreaLaws.Plane.Far

/-! Conditional information with a movable cut on a fixed lead. The correlation estimate reads a parity string ending at a single interior spin. -/
noncomputable section
namespace JointAreaLaws.Ray
open Real Finset Gibbs Matrix CkgGap Equiv Plane
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m k : ℕ} (i : Fin m)

theorem flip_eq (x : Cut i) :
    firstFlip (hopFlip i.castSucc (relabel i x)) = relabel i ((detector i).move x) := by
  change ((!(!x.1.1),turn i.castSucc (paste i x.1.2 x.2.1)),x.2.2) =
    ((x.1.1,paste i x.1.2 (switch i x.2).1),x.2.2)
  rw [Bool.not_not,paste_switch]

theorem sign_eq (x : Cut i) : mark i.castSucc (relabel i x) = (detector i).scale x := by
  have he : i.castSucc ≠ Fin.last m := fun h => i.isLt.ne (congrArg Fin.val h)
  simp only [mark,ending,if_neg he,mul_one]
  change bitSign x.1.1 * parity i.castSucc (paste i x.1.2 x.2.1) = _
  rw [parity_eq];rfl

theorem test_eq (hk : i.val = 4*k) :
    ((cliff m).wave i.castSucc.succ * (cliff m).wave 0).submatrix (relabel i) (relabel i) =
      -(detector i).test := by
  have hs : (-Complex.I)^(i.val+1) = -Complex.I := by
    rw [hk,pow_succ,pow_mul,show (-Complex.I)^4 = 1 by
      rw [show 4=2*2 by decide,pow_mul,neg_sq,Complex.I_sq];norm_num,one_pow,one_mul]
  change (((-Complex.I)^(i.val+1) • jordan i.castSucc) *
    ((-Complex.I)^0 • headOp m)).submatrix (relabel i) (relabel i) = _
  rw [hs,pow_zero,one_smul,Matrix.smul_mul,jordan,headOp,mono_pair]
  ext x y
  simp only [submatrix_apply,Matrix.smul_apply,smul_eq_mul,mono_entry,Function.comp_apply,
    flip_eq,(relabel i).injective.eq_iff,sign_eq,mul_one,Detector.test,Matrix.neg_apply]
  split
  · rw [← mul_assoc,neg_mul_neg,Complex.I_mul_I,neg_one_mul]
  simp

theorem info {t : ℝ} (ht : 1 ≤ t) (hk : i.val = 4*k) :
    floorSignal (i.val+1) t ^ 6 / 8388608 ≤ conditional (state i t) := by
  have hp := zero_lt_one.trans_le ht
  have h₁ : floorSignal (i.val+1) t ≤ 1 := by
    apply le_trans _ (signal_le (i.val+1) hp)
    exact div_le_self (signal_pos (i.val+1) t).le (by nlinarith : 1 ≤ 2*t^2)
  refine Detector.bound (covariance i t) (fun _ => (lead m t).faithful _)
    (classical_bit _ _) (floor_pos _ hp) h₁ ?_
  have hv := observe ht i.isLt hk
  have hh := (lead m t).gibbs.relabel_mean (relabel i)
    ((cliff m).wave i.castSucc.succ * (cliff m).wave 0)
  rw [test_eq i hk,State.mean_neg] at hh
  rw [show (state i t).mean (detector i).test =
      -((lead m t).gibbs.mean ((cliff m).wave i.castSucc.succ * (cliff m).wave 0)) by
        simpa only [neg_neg,state] using congrArg Neg.neg hh,Complex.neg_re]
  exact hv

theorem rate {t : ℝ} (ht : 1 ≤ t) (hk : i.val = 4*k) (h₀ : 1 ≤ k) :
    Plane.constant * exp (-(30*π)*k/t) / (2*t^2)^6 ≤ conditional (state i t) := by
  apply le_trans _ (info i ht hk)
  rw [floorSignal,hk,div_pow,div_right_comm (signal _ _ ^ 6)]
  exact div_le_div_of_nonneg_right (Plane.lead_rate (zero_lt_one.trans_le ht) h₀) (by positivity)


end JointAreaLaws.Ray
