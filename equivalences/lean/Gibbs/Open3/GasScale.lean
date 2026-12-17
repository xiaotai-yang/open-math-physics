import Gibbs.Open3.Root

/-! # Quantitative constants for connected subsets of marked lattice sites -/
noncomputable section
open Finset Real Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d}
  {S A : Finset α} {P : Finset (Finset α)} {X : Region d} {a η : ℝ}
  {w : Finset α → ℂ}

structure Parameters (d R L : ℕ) where
  c : Scale d R L
  order : R ≤ L
  a : ℝ
  decay : 0 ≤ a
  η : ℝ
  pos : 0 < η
  small : η ≤ 1

namespace Parameters
variable (g : Parameters d R L)

def radius : ℝ := g.η/4 * (g.c.s * exp (-(g.a+1)))
def activity : ℝ := g.c.q * g.radius

lemma radius_pos : 0 < g.radius :=
  mul_pos (by linarith [g.pos]) (mul_pos g.c.s0 (exp_pos _))

lemma radius_lt : g.radius < 1 := by
  have h : exp (-(g.a+1)) ≤ 1 := exp_le_one_iff.mpr (by linarith [g.decay])
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith [g.pos])
    (mul_le_one₀ g.c.s1 (exp_pos _).le h)) (by linarith [g.small])

lemma activity_pos : 0 < g.activity := mul_pos g.c.pos g.radius_pos
lemma activity_le : g.activity ≤ g.c.q :=
  mul_le_of_le_one_right g.c.pos.le g.radius_lt.le

lemma disk (h : Sparse loc S) :
    Disk (link loc L) (chunks (grid loc R) S)
      (weight g.c.q) (weight g.c.s) size (weight g.radius) := by
  refine ⟨g.c.reserve h,fun _ _ => pow_pos g.radius_pos _,?_⟩
  intro T i
  exact pow_lt_one₀ g.radius_pos.le g.radius_lt (card_pos.mpr (mem_chunks.mp i).2.1).ne'

lemma reduced_gas (b : Bound S g.activity w) (G : Graph α) :
    Major (chunks G S) (gas G w) (fun x => weight g.c.q x * weight g.radius x) := by
  rw [show (fun x : Finset α => weight g.c.q x * weight g.radius x) = weight g.activity by
    funext A; rw [weight,weight,weight,activity,mul_pow]]
  exact b.gas g.activity_pos.le G

lemma safe (h : Sparse loc S) (f : Splits loc R L S w)
    (b : Bound S g.activity w) (e : w ∅ = 1) :
    Safe (link loc L) (chunks (grid loc R) S) (weight g.c.q) (weight g.c.s) size
      (gas (grid loc R) w) :=
  (g.disk h).safe (reduced (g.reduced_gas b _)) (f.gas g.order) (by rwa [gas_empty])

omit [DecidableEq α] in
lemma one_bound (u : A.Nonempty) :
    4 * weight g.radius A ≤
      g.η * (weight g.c.s A * exp (-(g.a+1) * size A)) := by
  have t : 0 ≤ g.η/4 := by linarith [g.pos]
  have b : (g.η/4)^A.card ≤ g.η/4 := by
    simpa only [pow_one] using pow_le_pow_of_le_one t
      (by linarith [g.small] : g.η/4 ≤ 1) (card_pos.mpr u)
  rw [weight,radius,mul_pow,mul_pow,← exp_nat_mul,weight,size,
    mul_comm (A.card : ℝ) (-(g.a+1)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg g.c.s0.le _) (exp_pos _).le)

def majorant (P : Finset (Finset α)) := envelope (weight g.c.s) size g.η g.a P

omit [DecidableEq α] in
lemma majorant_nonneg (P : Finset (Finset α)) : 0 ≤ g.majorant P :=
  envelope_nonneg g.pos.le (fun _ _ => pow_nonneg g.c.s0.le _) (Subset.refl P)

omit [DecidableEq α] in
lemma prod_bound (h : P ⊆ chunks (grid loc R) S) (n : P.Nonempty) :
    ∏ x ∈ P, 4 * weight g.radius x ≤ g.majorant P := by
  apply (prod_le_prod (s := P) (fun x _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (pow_nonneg g.radius_pos.le x.card)) (fun _ i => g.one_bound (mem_chunks.mp (h i)).2.1)).trans
  rw [prod_mul_distrib,prod_const,majorant,envelope]
  have l : g.η^P.card ≤ g.η := by
    simpa only [pow_one] using pow_le_pow_of_le_one g.pos.le g.small (card_pos.mpr n)
  exact mul_le_mul_of_nonneg_right l (prod_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg g.c.s0.le _) (exp_pos _).le)

theorem coeff_bound (h : Sparse loc S) (f : Splits loc R L S w)
    (b : Bound S g.activity w) (e : w ∅ = 1) (u : P ⊆ chunks (grid loc R) S) :
    ‖coeff (gas (grid loc R) w) P‖ ≤ g.majorant P := by
  rcases P.eq_empty_or_nonempty with l|n
  · rw [l,coeff_empty,norm_zero]
    exact g.majorant_nonneg _
  exact ((g.disk h).major (f.gas g.order) (g.reduced_gas b _) (by rwa [gas_empty]) _ u).trans
    (g.prod_bound u n)

end Parameters
end Gibbs.Open3.Gas
