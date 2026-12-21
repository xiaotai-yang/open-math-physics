import JointAreaLaws.Distill.Robust

/-! Dimension checks for the operational definition. Local operations
preserve product vectors in each branch. Applying Cauchy–Schwarz before
summing the branches gives the usual dimension bound. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Gibbs

variable {A B C D X Y O : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype O] [DecidableEq O] [Nonempty O]

def simple (x : A → ℂ) (y : B → ℂ) : Vec A B := fun z => x z.1*y z.2

theorem simple_mass (x : A → ℂ) (y : B → ℂ) :
    mass (simple x y) = mass x * mass y := by
  rw [mass,Fintype.sum_prod_type,mass,mass,sum_mul]
  simp only [simple,norm_mul,mul_pow,mul_sum]

theorem simple_map {I J : Type} [Fintype I] [Fintype J]
    (P : Instrument A C I) (Q : Instrument B D J)
    (a : A → ℂ) (b : B → ℂ) (z : I × J) :
    P.both Q z (simple a b) = simple (P.op z.1 a) (Q.op z.2 b) := by
  have h (x) (y) : P.west z.1 (simple a b) (x,y) = P.op z.1 a x * b y := by
    change P.op z.1 (fun i => a i * b y) x = _
    have hh : (fun i => a i * b y) = b y • a := funext fun i => mul_comm _ _
    rw [hh,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  funext p
  change Q.op z.2 (fun j => P.west z.1 (simple a b) (p.1,j)) p.2 = _
  simp_rw [h]
  change Q.op z.2 (P.op z.1 a p.1 • b) p.2 = _
  rw [map_smul];rfl

omit [DecidableEq O] [Nonempty O] in
theorem simple_trace (u : O → ℂ) (v : O → ℂ) :
    ‖∑ i,simple u v (i,i)‖^2 ≤ mass (simple u v) := by
  rw [simple_mass]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [simple,norm_mul]
  exact sum_mul_sq_le_sq_mul_sq univ (fun i => ‖u i‖) (fun i => ‖v i‖)

theorem simple_many (u v : X → O → ℂ) :
    (Fintype.card O:ℝ)*(mass (∑ i,simple (u i) (v i)) -
      mass (rest (∑ i,simple (u i) (v i)))) ≤
    Fintype.card X * (∑ i,mass (simple (u i) (v i))) := by
  rw [← eq_sub_iff_add_eq'.mpr (rest_loss (∑ i,simple (u i) (v i))),
    mul_div_cancel₀ _ (by positivity : (Fintype.card O:ℝ) ≠ 0)]
  simp only [sum_apply]
  rw [sum_comm]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ))
    (fun i => ‖∑ j,simple (u i) (v i) (j,j)‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => simple_trace _ _) (Nat.cast_nonneg _)

theorem LOCC.converse {f : Vec A B → ℝ} (h : LOCC O f) (u : X → A → ℂ) (v : X → B → ℂ) :
    (Fintype.card O:ℝ)*(mass (∑ i,simple (u i) (v i)) - f (∑ i,simple (u i) (v i))) ≤
    Fintype.card X * (∑ i,mass (simple (u i) (v i))) := by
  induction h with
  | stop => exact simple_many u v
  | round P Q g hp ih =>
    have he (z) : P.both Q z (∑ i,simple (u i) (v i)) =
        ∑ i,simple (P.op z.1 (u i)) (Q.op z.2 (v i)) := by
      let T := Instrument.linear (P.both Q z) (P.both_add Q z)
      change T _ = _
      rw [map_sum]
      exact sum_congr rfl fun i _ => simple_map P Q _ _ _
    have hsum := sum_le_sum (s := univ) fun z _ =>
      ih z (fun i => P.op z.1 (u i)) (fun i => Q.op z.2 (v i))
    simp only [← he,← mul_sum,sum_sub_distrib,Instrument.both_total] at hsum
    simp only [← simple_map P Q] at hsum
    refine hsum.trans_eq ?_
    rw [sum_comm (f := fun z i => mass (P.both Q z (simple (u i) (v i))))]
    simp only [Instrument.both_total]

end JointAreaLaws.Distill
