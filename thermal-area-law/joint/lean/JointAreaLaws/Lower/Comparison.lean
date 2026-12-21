import JointAreaLaws.Lower.Signed
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Pointwise comparison of a signed heat step with binary exclusion on one
half of an interval. The input may already have been smoothed independently
in each child. We take a genuine matrix-exponential limit of Euler steps.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Equiv Matrix Real Gibbs Finset Filter
open scoped Matrix.Norms.L2Operator Topology

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable {J A : Finset I} {δ : ℝ}

omit [Fintype I] in
theorem walk_conjugate {p : Equiv.Perm I} (hp : acts J p) (g : Finset I → ℝ) :
    ∑ i ∈ J, ∑ j ∈ J, g (A.map (p*Equiv.swap i j).toEmbedding) =
      ∑ i ∈ J, ∑ j ∈ J, g (sw i j (A.map p.toEmbedding)) := by
  simp only [map_swap]
  rw [hp.sum (fun i => ∑ j ∈ J,g (sw i (p j) (A.map p.toEmbedding)))]
  exact sum_congr rfl fun i _ => hp.sum (fun j => g (sw i j (A.map p.toEmbedding)))

theorem update_estimate (hd : 0 ≤ δ) (h1 : δ*(J.card:ℝ)^2 ≤ 1)
    {x : I → C} {v : (I → C) → ℂ} {g : Finset I → ℝ}
    (h : ∀ p : Equiv.Perm I, acts J p → ‖v (x ∘ p)‖ ≤ g (A.map p.toEmbedding))
    (p : Equiv.Perm I) (hp : acts J p) :
    ‖(updateOp C J δ *ᵥ v) (x ∘ p)‖ ≤ walk J δ g (A.map p.toEmbedding) := by
  rw [update_apply,walk]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hd,Real.norm_of_nonneg (sub_nonneg.mpr h1)]
  apply add_le_add (mul_le_mul_of_nonneg_left (h _ hp) (sub_nonneg.mpr h1))
  apply mul_le_mul_of_nonneg_left _ hd
  rw [← walk_conjugate hp g]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_signed]
  exact h _ (hp.mul (acts.swap hi hj))

theorem iterate_estimate (hd : 0 ≤ δ) (h1 : δ*(J.card:ℝ)^2 ≤ 1)
    {x : I → C} {v : (I → C) → ℂ} {g : Finset I → ℝ}
    (h : ∀ p : Equiv.Perm I, acts J p → ‖v (x ∘ p)‖ ≤ g (A.map p.toEmbedding))
    (n : ℕ) (p : Equiv.Perm I) (hp : acts J p) :
    ‖(updateOp C J δ ^ n *ᵥ v) (x ∘ p)‖ ≤
      (walk J δ)^[n] g (A.map p.toEmbedding) := by
  induction n generalizing p with
  | zero => rw [pow_zero,one_mulVec]; exact h _ hp
  | succ n ih =>
    rw [pow_succ',← mulVec_mulVec,Function.iterate_succ_apply']
    exact update_estimate hd h1 ih p hp

omit [Fintype C] [DecidableEq C] in
theorem majorant_bound {m : ℕ} (ha : A ⊆ J) (hm : A.card = m) (hj : J.card = 2*m)
    (hd : 0 ≤ δ) (hd' : 2*δ*(J.card:ℝ)^2 ≤ 1) (n : ℕ)
    (f : (I → C) → ℂ) (x : I → C) :
    (walk J δ)^[n] (majorant J A f x) A ≤
      density m m * (1 + 15*(1-δ*(2*m:ℝ))^n)^m * orbit J f x := by
  let F := fun p : Equiv.Perm I => fun U => ‖f (x ∘ p)‖ * hit (A.map p.toEmbedding) U
  change (walk J δ)^[n] (fun U => ∑ p ∈ perms J, F p U) A ≤ _
  rw [steps_sum,orbit, Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hmap : A.map p.toEmbedding ⊆ J := by
    rw [← (in_perms.mp hp).map_self]
    exact Finset.map_subset_map.mpr ha
  have ht := walk_probability hj ha hm hd hd' n hmap (by rw [card_map,hm])
  rw [card_map,hm] at ht
  unfold F
  rw [steps_scale,mul_comm _ ‖_‖]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

def exchangeHeat (J : Finset I) (t : ℝ) (C : Type) [Fintype C] [DecidableEq C] :=
  NormedSpace.exp ((-(t/(J.card:ℝ)):ℝ) • complete C J)

theorem euler_limit [Nonempty C] (J : Finset I) (t : ℝ) :
    Tendsto (fun n : ℕ => updateOp C J (t / J.card / n) ^ n) atTop (𝓝 (exchangeHeat J t C)) := by
  let K := (-(t/(J.card:ℝ)):ℝ) • complete C J
  let F := fun x : ℝ => (1 : Op (I → C)) + x • K
  have he : HasDerivAt F K 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const K).const_add (1:Op (I→C)))
  have h0 : F 0 = 1 := by unfold F; exact (congrArg (fun a => (1:Op (I → C))+a) (zero_smul ℝ _)).trans (add_zero _)
  have h := product_formula h0 he
  refine h.congr fun n => ?_
  congr 1
  unfold F K updateOp
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul, Complex.real_smul]
  ring

theorem heat_estimate [Nonempty C] {m : ℕ} {t c : ℝ} (ha : A ⊆ J) (hm : A.card = m)
    (hj : J.card = 2*m) (hm' : 0 < m) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (x : I → C) (v f : (I → C) → ℂ)
    (h : ∀ p : Equiv.Perm I, acts J p →
      ‖v (x ∘ p)‖ ≤ c * majorant J A f x (A.map p.toEmbedding)) :
    ‖(exchangeHeat J t C *ᵥ v) x‖ ≤
      c * (density m m * exp (m*(15*exp (-t))) * orbit J f x) := by
  have hj' : (0:ℝ) < J.card := by exact_mod_cast (show 0 < J.card by omega)
  have hcon : Continuous (fun X : Op (I → C) => ‖(X *ᵥ v) x‖) := by
    simp only [mulVec,dotProduct]
    fun_prop
  apply le_of_tendsto ((hcon.tendsto _).comp (euler_limit J t))
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*t*J.card))] with n hn hn'
  let δ := t / J.card / n
  have np : (0:ℝ)<n := by positivity
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hd' : 2*δ*(J.card:ℝ)^2 ≤ 1 := by
    unfold δ
    field_simp
    linarith
  have hδ : δ*(2*m:ℝ) = t/n := by
    rw [← show (J.card:ℝ) = 2*m by exact_mod_cast hj]
    unfold δ; field_simp
  have h1 : δ*(J.card:ℝ)^2 ≤ 1 := by nlinarith
  have he := iterate_estimate hd h1 (g := fun U => c * majorant J A f x U) h n 1 (acts.id _)
  rw [steps_scale,show A.map (1:Equiv.Perm I).toEmbedding = A from (acts.id A).map_self] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hc
  apply (majorant_bound ha hm hj hd hd' n f x).trans
  apply mul_le_mul_of_nonneg_right _ (orbit_nonneg _ _ _)
  apply mul_le_mul_of_nonneg_left _ (density_pos le_rfl).le
  have ht' : t/n ≤ 1 := by
    have hh : (1:ℝ) ≤ J.card := by exact_mod_cast (show 1 ≤ J.card by omega)
    rw [div_le_iff₀ np,one_mul]
    nlinarith
  have hpow : (1-δ*(2*m:ℝ))^n ≤ exp (-t) := by
    rw [hδ]
    have hu : 1-t/n ≤ exp (-(t/n)) := by linarith [add_one_le_exp (-(t/n))]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr ht') hu n).trans_eq ?_
    rw [← exp_nat_mul,mul_neg,mul_div_cancel₀ _ np.ne']
  rw [exp_nat_mul]
  apply pow_le_pow_left₀ (by rw [hδ]; have := sub_nonneg.mpr ht'; positivity)
  linarith [add_one_le_exp (15*exp (-t))]

end JointAreaLaws.Lower
