import Gibbs.Polymer.Scale

/-! # A common activity radius for nonvanishing and correlation bounds -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Polymer
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d} {x y : α}
  {S T A B C : Finset α} {P Q U : Finset (Finset α)} {X Y : Region d}

structure Scale (d R L : ℕ) where
  s : ℝ
  q : ℝ
  pos : 0 < q
  small : q ≤ 1
  s0 : 0 < s
  s1 : s ≤ 1
  price : 3 * (q * exp 2) = s
  incident : Admissible d R L s

theorem scale (d R L : ℕ) : Nonempty (Scale d R L) := by
  obtain ⟨s,a,b,c⟩ := admissible d R L
  refine ⟨s,s / exp 2 / 3,by positivity,?_,a,b,?_,c⟩
  · have p : 1 ≤ exp 2 := one_le_exp_iff.mpr (by norm_num)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3),div_le_iff₀ (exp_pos _)]
    linarith
  · rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (exp_pos _).ne']
    ring

variable (c : Scale d R L)

lemma Scale.edges (h : Sparse loc S) :
    Budget (link loc L) (chunks (grid loc R) S) (weight c.s) size := by
  intro A i
  have u := (mem_chunks.mp i).2.1
  have e := c.incident h (A.image loc)
  apply le_trans _ (e.trans (Nat.cast_le.mpr card_image_le))
  apply sum_le_sum_of_subset_of_nonneg
  · intro B v
    obtain ⟨j,k⟩ := mem_touch.mp v
    exact mem_filter.mpr ⟨j,edge_hits u k⟩
  · exact fun _ _ _ => pow_nonneg c.s0.le _

omit [DecidableEq α] in
lemma Scale.price_le (n : A.Nonempty) :
    3 * weight c.q A * exp (2*size A) ≤ weight c.s A := by
  have a : (3:ℝ) ≤ 3^A.card := le_self_pow₀ (by norm_num) (card_pos.mpr n).ne'
  rw [weight,weight,← c.price,mul_pow,mul_pow,size,mul_comm (2:ℝ),exp_nat_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right a (mul_nonneg (pow_nonneg c.pos.le _)
    (pow_nonneg (exp_pos _).le _))

lemma Scale.reserve (h : Sparse loc S) :
    Reserve (link loc L) (chunks (grid loc R) S) (weight c.q) (weight c.s) size := by
  refine ⟨fun _ _ => pow_nonneg c.pos.le _,fun _ _ => pow_nonneg c.s0.le _,
    fun _ _ => pow_le_one₀ c.s0.le c.s1,?_,c.edges h⟩
  intro C i
  have a := c.price_le (mem_chunks.mp i).2.1
  have b := mul_nonneg (pow_nonneg c.pos.le C.card) (exp_pos (2*size C)).le
  unfold weight at *
  nlinarith

theorem Scale.correlation (h : Sparse loc S) {r : ℕ} (w : Apart r X Y)
    {u : Finset (Finset α) → ℝ} {a b e : Finset (Finset α) → ℂ}
    (t : Tests (link loc L) (chunks (grid loc R) S) (hits loc L X) (hits loc L Y) u a b e)
    (k : Major (chunks (grid loc R) S) u (weight c.q)) :
    let D := chunks (grid loc R) S
    ‖Z e D * ((Z u D : ℝ) : ℂ) - Z a D * Z b D‖ ≤
      2 * X.card * exp (-spanRate R L * r) * (Z u D * Z u D) := by
  refine (t.correlation (c.edges h) (span w) k (fun _ _ => pow_nonneg c.pos.le _)
    (fun _ _ => pow_le_one₀ c.pos.le c.small) (fun _ i => c.price_le (mem_chunks.mp i).2.1)).trans ?_
  rw [neg_mul,mul_assoc (2:ℝ) (X.card : ℝ),mul_comm (X.card : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (c.incident h X) (exp_pos _).le) (by norm_num))
    (mul_self_nonneg _)


end Gibbs.Polymer
