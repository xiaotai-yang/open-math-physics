import JointAreaLaws.Lower.Adjacent
import JointAreaLaws.Lower.Comparison

/-!
Build an auxiliary Hermitian operator by dyadic subdivision. Its quadratic
form is dominated by the path energy and its exponential is dominated
pointwise by an orbit average. The rate doubles at each descent.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Gibbs Real Finset Equiv
open scoped Matrix.Norms.L2Operator

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def Generated (J : Finset I) (X : Op (I → C)) : Prop :=
  ∀ Y, (∀ i ∈ J, ∀ j ∈ J, Commute Y (bond C i j)) → Commute Y X

def Smooth (J : Finset I) (t : ℝ) (X : Op (I → C)) : Prop :=
  ∀ (v : (I → C) → ℂ) (x : I → C),
    ‖(NormedSpace.exp (-X) *ᵥ v) x‖ ≤
      exp (15*J.card/t) / J.card.factorial * orbit J v x

theorem disjoint_bonds {A B : Finset I} (h : Disjoint A B)
    {i j k l : I} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ B) (hl : l ∈ B) :
    Commute (bond C i j) (bond C k l) := by
  have e : Commute (onSlots C (Equiv.swap i j)) (bond C k l) := by
    unfold Commute SemiconjBy
    have h₁ : k ≠ i := fun e => disjoint_left.mp h hi (e ▸ hk)
    have h₂ : k ≠ j := fun e => disjoint_left.mp h hj (e ▸ hk)
    have h₃ : l ≠ i := fun e => disjoint_left.mp h hi (e ▸ hl)
    have h₄ : l ≠ j := fun e => disjoint_left.mp h hj (e ▸ hl)
    rw [perm_bond,swap_apply_of_ne_of_ne h₁ h₂,swap_apply_of_ne_of_ne h₃ h₄]
  by_cases he : i = j
  · subst j; rw [bond_self]; exact Commute.zero_left _
  rw [bond,signed,if_neg he]
  exact (Commute.one_left _).sub_left e.neg_left

variable {A B J : Finset I} {X Y : Op (I → C)}

theorem Generated.disjoint (hx : Generated A X) (hy : Generated B Y) (h : Disjoint A B) :
    Commute X Y := hy X fun _ hi _ hj =>
  (hx _ fun _ hk _ hl => disjoint_bonds h.symm hi hj hk hl).symm

theorem Generated.parent (hx : Generated A X) (h : A ⊆ J) : Commute (complete C J) X :=
  hx _ fun _ hi _ hj => (bond_complete (h hi) (h hj)).symm

theorem commute_complete {P : Op (I → C)} (h : ∀ i ∈ J, ∀ j ∈ J, Commute P (bond C i j)) :
    Commute P (complete C J) := by
  unfold Commute SemiconjBy complete
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun j hj => (h i hi j hj).eq

def node (C : Type) [DecidableEq C] (J : Finset I) (t : ℝ) :=
  ((t/J.card:ℝ):ℂ) • complete C J

omit [Fintype C] in
theorem node_star (J : Finset I) (t : ℝ) : (node C J t)ᴴ = node C J t := by
  rw [node,conjTranspose_smul,complete_star,Complex.star_def,Complex.conj_ofReal]

theorem Generated.combine (hx : Generated A X) (hy : Generated B Y) (he : A ∪ B = J) (t : ℝ) :
    Generated J (node C J t + (X+Y)) := by
  intro P h
  subst J
  exact ((commute_complete h).smul_right _).add_right ((hx P fun _ hi _ hj =>
    h _ (mem_union_left _ hi) _ (mem_union_left _ hj)).add_right
    (hy P fun _ hi _ hj => h _ (mem_union_right _ hi) _ (mem_union_right _ hj)))

theorem heat_decompose (hx : Generated A X) (hy : Generated B Y) (hd : Disjoint A B)
    (he : A ∪ B = J) (t : ℝ) :
    NormedSpace.exp (-(node C J t + (X+Y))) =
      exchangeHeat J t C * (NormedSpace.exp (-X) * NormedSpace.exp (-Y)) := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op (I → C))
  subst J
  have hc : Commute (node C (A ∪ B) t) (X+Y) :=
    ((hx.parent subset_union_left).add_right (hy.parent subset_union_right)).smul_left _
  rw [neg_add, NormedSpace.exp_add_of_commute hc.neg_left.neg_right, neg_add,
    NormedSpace.exp_add_of_commute (hx.disjoint hy hd).neg_left.neg_right, node,
    exchangeHeat,← neg_smul,← Complex.ofReal_neg,Complex.coe_smul]
  rfl

private theorem scalar_step {m : ℕ} {t : ℝ} (_hm : 0 < m) (ht : 0 < t) :
    (exp (15*m/(2*t))/m.factorial)^2 * (density m m * exp (m*(15*exp (-t)))) ≤
    exp (15*(2*m)/t)/(2*m).factorial := by
  have hc : Nat.choose (2*m) m * m.factorial * m.factorial = (2*m).factorial := by
    simpa [show 2*m-m=m by omega] using Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m by omega)
  have h₁ : exp (-t) ≤ 1/t := by
    rw [Real.exp_neg,one_div]
    exact one_div_le_one_div_of_le ht (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp t)) |>.trans_eq (by rw [one_div])
      |>.trans' (le_of_eq (one_div _).symm)
  rw [density_half,← hc]
  push_cast
  have he : 0 < (Nat.choose (2*m) m:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₂ : 0 < (m.factorial:ℝ) := by positivity
  field_simp
  rw [sq,← exp_add,← exp_add,exp_le_exp]
  field_simp at h₁ ⊢
  nlinarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (m:ℝ))]

variable [Nonempty C]

theorem smooth_parent {m : ℕ} {t : ℝ} (hm : 0 < m) (ha : A.card = m) (hb : B.card = m)
    (hd : Disjoint A B) (he : A ∪ B = J) (ht : 0 < t)
    (hx : Generated A X) (hy : Generated B Y) (sx : Smooth A (2*t) X) (sy : Smooth B (2*t) Y) :
    Smooth J t (node C J t + (X+Y)) := by
  have hj : J.card = 2*m := by rw [← he,card_union_of_disjoint hd,ha,hb,two_mul]
  let c := exp (15*m/(2*t))/m.factorial
  have cp : 0 ≤ c := by unfold c; positivity
  intro v x
  let w := NormedSpace.exp (-Y) *ᵥ v
  let u := NormedSpace.exp (-X) *ᵥ w
  have h (p : Equiv.Perm I) (hp : acts J p) :
      ‖u (x ∘ p)‖ ≤ c^2 * majorant J A v x (A.map p.toEmbedding) := by
    have h₁ := sx w (x ∘ p)
    rw [ha] at h₁
    apply h₁.trans
    have h₂ : orbit A w (x ∘ p) ≤ c * majorant J A v x (A.map p.toEmbedding) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (child_sum hd he hp v x) cp)
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro q _
      simpa only [hb] using sy v ((x ∘ p) ∘ q)
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ cp
  rw [heat_decompose hx hy hd he, ← mulVec_mulVec,← mulVec_mulVec,hj,Nat.cast_mul,Nat.cast_ofNat]
  refine (heat_estimate (show A ⊆ J by rw [← he]; exact subset_union_left)
    ha hj hm ht.le (sq_nonneg c) x u v h).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (scalar_step hm ht) (orbit_nonneg _ _ _)

end JointAreaLaws.Lower
