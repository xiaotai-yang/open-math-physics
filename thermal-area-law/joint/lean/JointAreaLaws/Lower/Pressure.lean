import JointAreaLaws.Lower.Subspace

/-! A comparison principle for the full partition function. The legal
subspace is embedded isometrically after decoding. The complement is
charged a uniform penalty. No commutation hypothesis is needed. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Matrix Real Finset
variable {m n : ℕ} [NeZero m] (E : Energy (Space m n)) (R : Energy (Extended m n)) (L : ℝ)

theorem penalty_tangent {a b h z r : ℝ} (hab : a+b = 1) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hh : h+L*b ≤ z) (hr : exp (-z)*(a*(1+z)-h) ≤ r) : exp (-z) ≤ r + exp (-L) := by
  have h₁ := mul_le_mul_of_nonneg_left (exp_tan (-L) (-z)) hb
  have h₂ := mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith) (exp_pos (-L)).le
  have h₃ := mul_le_mul_of_nonneg_left hh (exp_pos (-z)).le
  rw [show a = 1-b from by linarith] at hr
  linarith

theorem half_compare (h : ∀ v, form R.mat (expand v) + L*off v ≤ form E.mat v / 2) :
    halfZ E ≤ R.Z + Fintype.card (Space m n)*exp (-L) := by
  let v := column E.gibbs
  let w (i : Space m n) (j : Extended m n) := ‖(R.Uᴴ *ᵥ expand (v i)) j‖^2
  have hi (i : Space m n) :
      exp (-(E.E i/2)) ≤ (∑ j, w i j * exp (-R.E j)) + exp (-L) := by
    have ht := h (v i)
    rw [show form E.mat (v i) = E.E i from energy_mean _ _ rfl] at ht
    exact penalty_tangent L ((expand_mass (v i)).trans (norm_column _ _)) (off_nonneg _) (mass_nn _)
      ht (spec_tan R _ _)
  apply (sum_le_sum (fun i _ => hi i)).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm]
  refine add_le_add (sum_le_sum fun j _ => ?_) le_rfl
  rw [← sum_mul]
  exact mul_le_of_le_one_left (exp_pos _).le (expand_columns _ _ _)

omit [NeZero m] in
theorem rate_size (hn : n+1 = 2^m) : (m:ℝ) ≤ (n:ℝ)+1 := by
  have h := Nat.lt_two_pow_self (n := m)
  exact_mod_cast (h.le.trans_eq hn.symm)

theorem reference_bound (hn : n+1 = 2^m) :
    ∃ R : Energy (Extended m n), log R.Z ≤ 20*((n:ℝ)+1) ∧
      ∀ v, form R.mat (expand v) ≤ 1000000000*rate m n*form (ham m n) v := by
  obtain ⟨D,hD,he⟩ := data_pressure hn
  let F := tensorHeat (Fin n) (clockHeat m)
  refine ⟨paired F D,?_,?_⟩
  · rw [paired_Z,log_mul F.Z_pos.ne' D.Z_pos.ne',show F.Z = _ from tensorHeat_Z _,
      Fintype.card_fin,log_pow]
    have hc := (log_le_sub_one_of_pos (clockHeat m).Z_pos).trans (by linarith [clockHeat_Z m] :
      (clockHeat m).Z - 1 ≤ 3)
    nlinarith
  intro v
  rw [paired_form,registers_form]
  apply (add_le_add (clocks_form v) (he v)).trans
  have hc : (m:ℝ) ≤ (n+1:ℝ)^2 := by nlinarith [rate_size hn]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (ham_nonneg _)
  unfold rate
  nlinarith [mul_le_mul_of_nonneg_right hc (cube_pos m).le,mul_pos
    (Nat.cast_pos.mpr (NeZero.pos m) : 0 < (m:ℝ)) (cube_pos m)]

theorem cube_ge (m : ℕ) [NeZero m] : (m:ℝ) ≤ cube m := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hm (n := 2)) (by positivity : 0 ≤ (m:ℝ))
  unfold cube; nlinarith

theorem rate_volume (m n : ℕ) [NeZero m] : ((n:ℝ)+1)*m ≤ rate m n := by
  unfold rate
  exact mul_le_mul (by nlinarith) (cube_ge _) (by positivity) (by positivity)

theorem dim_bound (m n : ℕ) [NeZero m] :
    log (Fintype.card (Space m n)) ≤ 20*rate m n := by
  have hc : Fintype.card (Space m n) = (2^m)^(n+1)*(4^(2*m)*2^(2*m))^n := by
    rw [← Fintype.card_congr (physical m n)]
    simp [Raw,Data,Board,TapeState,Track,Bits,Line,show Fintype.card Letter = 4 by decide]
  rw [hc]
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have ht : 9*((n:ℝ)+1)*m ≤ 20*rate m n := by
    linarith [rate_volume m n,rate_pos (m := m) (n := n)]
  refine le_trans ?_ ht
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ ((n:ℝ)+1)*m by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n:ℝ)*m by positivity),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ (n:ℝ)*m by positivity)]

theorem pressure_bound (hn : n+1 = 2^m) {β : ℝ} (hb : 3000000000*rate m n ≤ β)
    (he : E.mat = (β:ℂ) • ham m n) : halfZ E ≤ exp (21*(n+1:ℝ)) := by
  obtain ⟨D,hD,h⟩ := reference_bound hn
  let L := 20*rate m n
  have hp := rate_pos (m := m) (n := n)
  have hl : Fintype.card (Space m n) * exp (-L) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    exact (log_le_iff_le_exp (by exact_mod_cast (Fintype.card_pos (α := Space m n)))).mp
      (dim_bound _ _)
  have hu : D.Z ≤ exp (20*(n+1:ℝ)) := (log_le_iff_le_exp D.Z_pos).mp hD
  refine (half_compare E D L ?_).trans ((add_le_add hu hl).trans ?_)
  · intro v
    rw [he,form_scale]
    refine (add_le_add (h v) (mul_le_mul_of_nonneg_left (off_bound v)
      (show 0 ≤ L by unfold L; positivity))).trans ?_
    unfold L
    nlinarith [mul_le_mul_of_nonneg_right hb (ham_nonneg v),mul_nonneg hp.le (ham_nonneg v)]
  · rw [show 21*(n+1:ℝ) = 20*(n+1:ℝ)+(n+1) by ring,exp_add]
    have ha : 1 ≤ exp (20*(n+1:ℝ)) := one_le_exp_iff.mpr (by positivity)
    nlinarith [add_one_le_exp ((n:ℝ)+1),show 0 ≤ (n:ℝ) by positivity]

end JointAreaLaws.Lower.Tape
