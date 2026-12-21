import JointAreaLaws.Distill.Partial

/-! Duality for a Bell-output test. A protocol with output dimension d
and error ε witnesses partial transpose norm at least d(1-ε). -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {A B X Y O : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [Fintype O] [DecidableEq O] [Nonempty O]

omit [DecidableEq O] [Nonempty O] in
theorem overlap (p : X → ℝ) (u : X → Vec O O) :
    ∑ x,p x * ‖∑ i,u x (i,i)‖^2 = ∑ i,∑ j, (moment p u (i,i) (j,j)).re := by
  have he (z : ℂ) : (z * star z).re = ‖z‖^2 := (mul_comm z (star z)) ▸ pairing_self z
  simp_rw [← he]
  conv_rhs =>
    arg 2;ext i
    simp only [moment,Complex.re_sum]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [star_sum,sum_mul,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc (p x : ℂ),Complex.mul_re (p x:ℂ)]
  simp

omit [DecidableEq O] [Nonempty O] in
theorem flip_test (v : Vec O O) :
    ‖∑ i,∑ j,v (j,i)*star (v (i,j))‖ ≤ mass v := by
  apply le_trans (norm_sum_le _ _)
  apply le_trans (sum_le_sum (fun i _ => norm_sum_le _ _))
  let a (z : O × O) := ‖v z.swap‖
  let b (z : O × O) := ‖v z‖
  have h := sum_mul_sq_le_sq_mul_sq univ a b
  have hh : ∑ z,a z^2 = mass v := (Equiv.prodComm O O).sum_comp (fun z => ‖v z‖^2)
  rw [hh,show (∑ z,b z^2)=mass v from rfl,← sq] at h
  simp only [norm_mul,norm_star]
  rw [← Fintype.sum_prod_type' (fun i j => ‖v (j,i)‖*‖v (i,j)‖)]
  exact le_of_sq_le_sq h (mass_nn _)

omit [DecidableEq O] [Nonempty O] in
theorem weighted_flip (q : Y → ℝ) (v : Y → Vec O O) :
    ∑ i,∑ j,(moment q v (j,i) (i,j)).re ≤ ∑ y,|q y| * mass (v y) := by
  simp only [moment,Complex.re_sum]
  conv_lhs => arg 2;ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  simp only [mul_assoc,← Complex.re_sum,← mul_sum]
  apply Complex.re_le_norm _ |>.trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (flip_test _) (abs_nonneg _)

theorem LOCC.transpose_bound {f : Vec A B → ℝ} (hf : LOCC O f)
    (p : X → ℝ) (u : X → Vec A B) (q : Y → ℝ) (v : Y → Vec A B)
    (h : ∀ a b a' b',moment q v (a,b) (a',b') = moment p u (a',b) (a,b')) :
    ∑ x,p x * (Fintype.card O * (mass (u x) - f (u x))) ≤ ∑ y,|q y| * mass (v y) := by
  induction hf with
  | stop =>
    have he (x : Vec O O) : Fintype.card O * (mass x - mass (rest x)) = ‖∑ i,x (i,i)‖^2 := by
      rw [← eq_sub_iff_add_eq'.mpr (rest_loss x),mul_div_cancel₀ _ (by positivity : (Fintype.card O:ℝ) ≠ 0)]
    simp only [he]
    rw [overlap]
    apply le_trans _ (weighted_flip q v)
    simp only [h,le_refl]
  | round P Q g hp ih =>
    have hs := sum_le_sum (s := univ) fun z _ =>
      ih z (fun x => P.both Q z (u x)) (fun y => P.conjugated.both Q z (v y))
        (P.transpose_action Q z p u q v h)
    rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset Y))] at hs
    simp only [← mul_sum,sum_sub_distrib,Instrument.both_total] at hs
    exact hs

end JointAreaLaws.Distill
