import GibbsDepth.WeightedFlow
import GibbsDepth.AlternatingSum
import GibbsDepth.TorusGeometry

/-!
# A norm that charges for the size of a support

For Section 17.4 the thermal corrections have to be expanded into operators on few sites, with
coefficients that decay with the number of sites. The paper obtains this from the explicit words of
Proposition 6. For the geometric statements the existence of such an expansion is enough. It is encoded
here in a submultiplicative norm

`‖A‖_ω = inf { ∑ ω(S) ‖A_S‖ : A = ∑ A_S, A_S supported on S }`,

where `ω` is a submultiplicative weight on supports, for instance `e^{κ (number of cells met by S)}`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- A submultiplicative weight on supports. -/
structure SupportWeight (V : Type*) [DecidableEq V] where
  w : Finset V → ℝ
  one_le : ∀ S, 1 ≤ w S
  empty : w ∅ = 1
  union_le : ∀ S T, w (S ∪ T) ≤ w S * w T

namespace SupportWeight
variable (ω : SupportWeight V)

theorem pos (S : Finset V) : 0 < ω.w S := zero_lt_one.trans_le (ω.one_le S)

/-- `D` decomposes `A` into operators with the indicated supports. -/
def Decomp (A : Op V q) (D : Finset V → Op V q) : Prop := (∀ S, SupportedOn S (D S)) ∧ ∑ S, D S = A

/-- The weighted cost of a decomposition. -/
def cost (D : Finset V → Op V q) : ℝ := ∑ S, ω.w S * ‖D S‖

theorem cost_nonneg (D : Finset V → Op V q) : 0 ≤ ω.cost D :=
  sum_nonneg fun S _ => mul_nonneg (ω.pos S).le (norm_nonneg _)

/-- The weighted norm. -/
def wnorm (A : Op V q) : ℝ := sInf {r | ∃ D, Decomp A D ∧ ω.cost D = r}

theorem bddBelow (A : Op V q) : BddBelow {r | ∃ D, Decomp A D ∧ ω.cost D = r} :=
  ⟨0, by rintro r ⟨D, _, rfl⟩; exact ω.cost_nonneg D⟩

theorem decomp_single {A : Op V q} {S : Finset V} (h : SupportedOn S A) :
    Decomp A (fun T => if T = S then A else 0) ∧
      ω.cost (fun T => if T = S then A else 0) = ω.w S * ‖A‖ := by
  refine ⟨⟨fun T => ?_, ?_⟩, ?_⟩
  · beta_reduce
    split_ifs with hT
    · rw [hT]; exact h
    · exact supportedOn_zero T
  · simp
  · rw [cost, sum_eq_single S]
    · simp
    · intro T _ hT; simp [hT]
    · intro hS; exact absurd (mem_univ S) hS

theorem nonempty (A : Op V q) : {r | ∃ D, Decomp A D ∧ ω.cost D = r}.Nonempty :=
  ⟨_, _, (ω.decomp_single (SupportedOn.univ A)).1, rfl⟩

theorem wnorm_le_cost {A : Op V q} {D : Finset V → Op V q} (h : Decomp A D) : ω.wnorm A ≤ ω.cost D :=
  csInf_le (ω.bddBelow A) ⟨D, h, rfl⟩

theorem wnorm_nonneg (A : Op V q) : 0 ≤ ω.wnorm A :=
  le_csInf (ω.nonempty A) (by rintro r ⟨D, _, rfl⟩; exact ω.cost_nonneg D)

/-- An operator supported on `S` has weighted norm at most `ω(S)` times its norm. -/
theorem wnorm_le_of_supported {A : Op V q} {S : Finset V} (h : SupportedOn S A) :
    ω.wnorm A ≤ ω.w S * ‖A‖ := by
  obtain ⟨h1, h2⟩ := ω.decomp_single h
  exact (ω.wnorm_le_cost h1).trans_eq h2

theorem exists_decomp {A : Op V q} {r : ℝ} (h : ω.wnorm A < r) : ∃ D, Decomp A D ∧ ω.cost D < r := by
  obtain ⟨_, ⟨D, hD, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (ω.nonempty A) h
  exact ⟨D, hD, hr⟩

theorem norm_le_wnorm (A : Op V q) : ‖A‖ ≤ ω.wnorm A := by
  refine le_csInf (ω.nonempty A) ?_
  rintro r ⟨D, hD, rfl⟩
  rw [← hD.2]
  refine (norm_sum_le _ _).trans (sum_le_sum fun S _ => ?_)
  exact le_mul_of_one_le_left (norm_nonneg _) (ω.one_le S)

theorem wnorm_add_le (A B : Op V q) : ω.wnorm (A + B) ≤ ω.wnorm A + ω.wnorm B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hD, h1⟩ := ω.exists_decomp (A := A) (r := ω.wnorm A + ε / 2) (by linarith)
  obtain ⟨D', hD', h2⟩ := ω.exists_decomp (A := B) (r := ω.wnorm B + ε / 2) (by linarith)
  have h3 : Decomp (A + B) (fun S => D S + D' S) :=
    ⟨fun S => (hD.1 S).add (hD'.1 S), by rw [sum_add_distrib, hD.2, hD'.2]⟩
  refine (ω.wnorm_le_cost h3).trans ?_
  have h4 : ω.cost (fun S => D S + D' S) ≤ ω.cost D + ω.cost D' := by
    rw [cost, cost, cost, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (ω.pos S).le
  linarith

theorem wnorm_smul_le (c : ℂ) (A : Op V q) : ω.wnorm (c • A) ≤ ‖c‖ * ω.wnorm A := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < ‖c‖ + 1 := by positivity
  obtain ⟨D, hD, h1⟩ := ω.exists_decomp (A := A) (r := ω.wnorm A + ε / (‖c‖ + 1))
    (by have := div_pos hε hc; linarith)
  have h2 : Decomp (c • A) (fun S => c • D S) :=
    ⟨fun S => (hD.1 S).smul c, by rw [← smul_sum, hD.2]⟩
  refine (ω.wnorm_le_cost h2).trans ?_
  have h3 : ω.cost (fun S => c • D S) = ‖c‖ * ω.cost D := by
    rw [cost, cost, mul_sum]
    exact sum_congr rfl fun S _ => by rw [norm_smul]; ring
  rw [h3]
  have h4 : ‖c‖ * (ε / (‖c‖ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith [norm_nonneg c]
  calc ‖c‖ * ω.cost D ≤ ‖c‖ * (ω.wnorm A + ε / (‖c‖ + 1)) :=
        mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)
    _ ≤ ‖c‖ * ω.wnorm A + ε := by rw [mul_add]; linarith

theorem wnorm_smul (c : ℂ) (A : Op V q) : ω.wnorm (c • A) = ‖c‖ * ω.wnorm A := by
  refine le_antisymm (ω.wnorm_smul_le c A) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [norm_zero, zero_mul]; exact ω.wnorm_nonneg _
  · have h := ω.wnorm_smul_le c⁻¹ (c • A)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
    have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc ‖c‖ * ω.wnorm A ≤ ‖c‖ * (‖c‖⁻¹ * ω.wnorm (c • A)) := mul_le_mul_of_nonneg_left h hn.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

theorem wnorm_mul_le (A B : Op V q) : ω.wnorm (A * B) ≤ ω.wnorm A * ω.wnorm B := by
  -- compare with arbitrary decompositions of the two factors
  have key : ∀ D D' : Finset V → Op V q, Decomp A D → Decomp B D' →
      ω.wnorm (A * B) ≤ ω.cost D * ω.cost D' := by
    intro D D' hD hD'
    have h1 : Decomp (A * B) (fun S => ∑ x : Finset V × Finset V with x.1 ∪ x.2 = S, D x.1 * D' x.2) := by
      refine ⟨fun S => SupportedOn.sum fun x hx => ?_, ?_⟩
      · rw [mem_filter] at hx
        rw [← hx.2]
        exact ((hD.1 x.1).mono subset_union_left).mul ((hD'.1 x.2).mono subset_union_right)
      · rw [sum_fiberwise (s := univ) (g := fun x : Finset V × Finset V => x.1 ∪ x.2)
          (f := fun x => D x.1 * D' x.2), Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        rw [hD.2, hD'.2]
    refine (ω.wnorm_le_cost h1).trans ?_
    calc ω.cost (fun S => ∑ x : Finset V × Finset V with x.1 ∪ x.2 = S, D x.1 * D' x.2)
        ≤ ∑ S, ∑ x : Finset V × Finset V with x.1 ∪ x.2 = S,
            (ω.w x.1 * ‖D x.1‖) * (ω.w x.2 * ‖D' x.2‖) := by
          refine sum_le_sum fun S _ => ?_
          rw [show ∑ x : Finset V × Finset V with x.1 ∪ x.2 = S,
            (ω.w x.1 * ‖D x.1‖) * (ω.w x.2 * ‖D' x.2‖) = ∑ x : Finset V × Finset V with x.1 ∪ x.2 = S,
            (ω.w x.1 * ω.w x.2) * (‖D x.1‖ * ‖D' x.2‖) from sum_congr rfl fun x _ => by ring]
          refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (ω.pos S).le).trans ?_
          rw [mul_sum]
          refine sum_le_sum fun x hx => ?_
          rw [mem_filter] at hx
          refine mul_le_mul ?_ (norm_mul_le _ _) (norm_nonneg _)
            (mul_nonneg (ω.pos _).le (ω.pos _).le)
          rw [← hx.2]; exact ω.union_le _ _
      _ = ω.cost D * ω.cost D' := by
          rw [sum_fiberwise (s := univ) (g := fun x : Finset V × Finset V => x.1 ∪ x.2)
            (f := fun x => (ω.w x.1 * ‖D x.1‖) * (ω.w x.2 * ‖D' x.2‖)), Fintype.sum_prod_type, cost, cost,
            sum_mul_sum]
  -- pass to the infima
  have h1 : ∀ D, Decomp A D → ω.wnorm (A * B) ≤ ω.cost D * ω.wnorm B := by
    intro D hD
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < ω.cost D + 1 := by linarith [ω.cost_nonneg D]
    obtain ⟨D', hD', h2⟩ := ω.exists_decomp (A := B) (r := ω.wnorm B + ε / (ω.cost D + 1))
      (by have := div_pos hε hc; linarith)
    have h3 : ω.cost D * (ε / (ω.cost D + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith [ω.cost_nonneg D]
    calc ω.wnorm (A * B) ≤ ω.cost D * ω.cost D' := key D D' hD hD'
      _ ≤ ω.cost D * (ω.wnorm B + ε / (ω.cost D + 1)) :=
          mul_le_mul_of_nonneg_left h2.le (ω.cost_nonneg D)
      _ ≤ _ := by rw [mul_add]; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < ω.wnorm B + 1 := by linarith [ω.wnorm_nonneg B]
  obtain ⟨D, hD, h2⟩ := ω.exists_decomp (A := A) (r := ω.wnorm A + ε / (ω.wnorm B + 1))
    (by have := div_pos hε hc; linarith)
  have h3 : ε / (ω.wnorm B + 1) * ω.wnorm B ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]; nlinarith [ω.wnorm_nonneg B]
  calc ω.wnorm (A * B) ≤ ω.cost D * ω.wnorm B := h1 D hD
    _ ≤ (ω.wnorm A + ε / (ω.wnorm B + 1)) * ω.wnorm B :=
        mul_le_mul_of_nonneg_right h2.le (ω.wnorm_nonneg B)
    _ ≤ _ := by rw [add_mul]; linarith

/-- The weighted norm as a submultiplicative matrix norm. -/
def matNorm (q : ℕ) : MatNorm (Word V q) where
  toFun := ω.wnorm
  add_le' := ω.wnorm_add_le
  smul' := ω.wnorm_smul
  mul_le' := ω.wnorm_mul_le
  one_le' := by
    refine (ω.wnorm_le_of_supported (SupportedOn.one ∅)).trans ?_
    rw [ω.empty, one_mul]; exact norm_one_matrix_le
  norm_le' := ω.norm_le_wnorm

theorem matNorm_apply (A : Op V q) : ω.matNorm q A = ω.wnorm A := rfl

/-- **Cutting off large supports.** An operator of weighted norm below `r` is within `r/Θ` of a sum of
operators whose supports have weight at most `Θ`. -/
theorem exists_truncation {A : Op V q} {r Θ : ℝ} (h : ω.wnorm A < r) (hΘ : 0 < Θ) :
    ∃ D : Finset V → Op V q, (∀ S, SupportedOn S (D S)) ∧ (∀ S, Θ < ω.w S → D S = 0) ∧
      ω.cost D < r ∧ ‖A - ∑ S, D S‖ ≤ r / Θ := by
  obtain ⟨D, hD, hr⟩ := ω.exists_decomp h
  refine ⟨fun S => if ω.w S ≤ Θ then D S else 0, fun S => ?_, fun S hS => if_neg (not_le.mpr hS), ?_, ?_⟩
  · beta_reduce
    split_ifs
    · exact hD.1 S
    · exact supportedOn_zero S
  · refine lt_of_le_of_lt (sum_le_sum fun S _ => ?_) hr
    refine mul_le_mul_of_nonneg_left ?_ (ω.pos S).le
    beta_reduce
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  · have e : A - ∑ S, (if ω.w S ≤ Θ then D S else 0) = ∑ S, if ω.w S ≤ Θ then 0 else D S := by
      rw [← hD.2, ← sum_sub_distrib]
      refine sum_congr rfl fun S _ => ?_
      split_ifs <;> simp
    rw [e, le_div_iff₀ hΘ, mul_comm]
    refine le_trans ?_ hr.le
    calc Θ * ‖∑ S, if ω.w S ≤ Θ then 0 else D S‖ ≤ Θ * ∑ S, ‖if ω.w S ≤ Θ then 0 else D S‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hΘ.le
      _ ≤ ω.cost D := by
          rw [mul_sum]
          refine sum_le_sum fun S _ => ?_
          split_ifs with hS
          · rw [norm_zero, mul_zero]; exact mul_nonneg (ω.pos S).le (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_right (not_le.mp hS).le (norm_nonneg _)

end SupportWeight

/-! ### Components with respect to a family of cells -/

section Cells
variable {I : Type*} [DecidableEq I] {C : I → Finset V}

theorem real_smul_eq (c : ℝ) (X : Op V q) : c • X = (c : ℂ) • X := (Complex.coe_smul c X).symm

theorem dev_empty (C : I → Finset V) (A : Op V q) : dev C ∅ A = expect ∅ A := by
  rw [dev, powerset_empty, sum_singleton, card_empty, pow_zero, biUnion_empty, real_smul_eq,
    Complex.ofReal_one, one_smul]

theorem expect_empty (A : Op V q) : expect ∅ A = A := by
  refine expect_eq_self ?_
  rw [compl_empty]; exact SupportedOn.univ A

theorem dev_insert (C : I → Finset V) {J : Finset I} {i : I} (hi : i ∉ J) (A : Op V q) :
    dev C (insert i J) A = dev C J A - expect (C i) (dev C J A) := by
  have e : ∀ T ∈ J.powerset, (-1 : ℝ) ^ #(insert i T) • expect ((insert i T).biUnion C) A =
      -((-1 : ℝ) ^ #T • expect (C i) (expect (T.biUnion C) A)) := by
    intro T hT
    have hT' : i ∉ T := fun h => hi (mem_powerset.mp hT h)
    rw [card_insert_of_notMem hT', biUnion_insert, expect_expect, pow_succ, mul_neg_one, real_smul_eq,
      real_smul_eq, Complex.ofReal_neg, neg_smul]
  have e2 : expect (C i) (dev C J A) =
      ∑ T ∈ J.powerset, (-1 : ℝ) ^ #T • expect (C i) (expect (T.biUnion C) A) := by
    rw [dev, map_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [real_smul_eq, real_smul_eq, map_smul]
  rw [dev, sum_powerset_insert hi, sum_congr rfl e, sum_neg_distrib, e2, ← sub_eq_add_neg]
  rfl

theorem dev_expect (C : I → Finset V) (J : Finset I) (Z : Finset V) (A : Op V q) :
    dev C J (expect Z A) = expect Z (dev C J A) := by
  induction J using Finset.induction_on with
  | empty => rw [dev_empty, dev_empty, expect_empty, expect_empty]
  | insert i J hi ih => rw [dev_insert C hi, dev_insert C hi, ih, map_sub, expect_comm Z (C i)]

/-- More cores cost at most a factor of two each. -/
theorem norm_dev_le_of_subset (C : I → Finset V) {J K : Finset I} (h : J ⊆ K) (A : Op V q) :
    ‖dev C K A‖ ≤ 2 ^ #(K \ J) * ‖dev C J A‖ := by
  have key : ∀ M : Finset I, Disjoint M J → ‖dev C (M ∪ J) A‖ ≤ 2 ^ #M * ‖dev C J A‖ := by
    intro M
    induction M using Finset.induction_on with
    | empty => intro _; rw [empty_union, card_empty, pow_zero, one_mul]
    | insert i M hi ih =>
      intro hd
      rw [disjoint_insert_left] at hd
      have hi' : i ∉ M ∪ J := by rw [mem_union]; tauto
      rw [insert_union, dev_insert C hi', card_insert_of_notMem hi, pow_succ]
      have h1 := ih hd.2
      have h2 := norm_expect_le (C i) (dev C (M ∪ J) A)
      calc _ ≤ ‖dev C (M ∪ J) A‖ + ‖expect (C i) (dev C (M ∪ J) A)‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
  have h1 := key (K \ J) sdiff_disjoint
  rwa [sdiff_union_of_subset h] at h1

theorem norm_dev_le_two_pow (C : I → Finset V) (K : Finset I) (A : Op V q) :
    ‖dev C K A‖ ≤ 2 ^ #K * ‖A‖ := by
  have h := norm_dev_le_of_subset C (empty_subset K) A
  rwa [sdiff_empty, dev_empty, expect_empty] at h

/-- The component of `A` that depends on exactly the cells in `S`, among the cells in `K`. -/
def comp (C : I → Finset V) (K S : Finset I) (A : Op V q) : Op V q :=
  dev C S (expect ((K \ S).biUnion C) A)

/-- The components sum to the operator. -/
theorem sum_comp (C : I → Finset V) (K : Finset I) (A : Op V q) :
    ∑ S ∈ K.powerset, comp C K S A = A := by
  induction K using Finset.induction_on with
  | empty => simp [comp, dev_empty, expect_empty]
  | insert i K hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun S hS => ?_) ih
    have hS' : i ∉ S := fun h => hi (mem_powerset.mp hS h)
    have e1 : (insert i K \ S) = insert i (K \ S) := insert_sdiff_of_notMem K hS'
    have e2 : (insert i K \ insert i S) = K \ S := by
      ext x; simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, by rintro (rfl | h); exacts [hi h1, h2 h]⟩
    rw [comp, comp, comp, e1, e2, dev_insert C hS', biUnion_insert, ← expect_expect, dev_expect]
    abel

theorem norm_comp_le (C : I → Finset V) (K : Finset I) {J S : Finset I} (h : J ⊆ S) (A : Op V q) :
    ‖comp C K S A‖ ≤ 2 ^ #(S \ J) * ‖dev C J A‖ := by
  rw [comp, dev_expect]
  exact (norm_expect_le _ _).trans (norm_dev_le_of_subset C h A)

theorem norm_comp_le_two_pow (C : I → Finset V) (K S : Finset I) (A : Op V q) :
    ‖comp C K S A‖ ≤ 2 ^ #S * ‖A‖ := by
  rw [comp, dev_expect]
  exact (norm_expect_le _ _).trans (norm_dev_le_two_pow C S A)

theorem supportedOn_dev {Z : Finset V} {A : Op V q} (h : SupportedOn Z A) (C : I → Finset V)
    (J : Finset I) : SupportedOn Z (dev C J A) := by
  induction J using Finset.induction_on with
  | empty => rw [dev_empty, expect_empty]; exact h
  | insert i J hi ih => rw [dev_insert C hi]; exact ih.sub ((ih.expect (C i)).mono sdiff_subset)

/-- The component on `S` is supported on the cells in `S`, if the cells in `K` cover the support. -/
theorem supportedOn_comp {Z : Finset V} {A : Op V q} (h : SupportedOn Z A) {K S : Finset I}
    (hK : Z ⊆ K.biUnion C) : SupportedOn (S.biUnion C) (comp C K S A) := by
  refine supportedOn_dev ((h.expect _).mono fun x hx => ?_) C S
  rw [mem_sdiff] at hx
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hK hx.1)
  by_cases hiS : i ∈ S
  · exact mem_biUnion.mpr ⟨i, hiS, hxi⟩
  · exact absurd (mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hi, hiS⟩, hxi⟩) hx.2

/-- The weight `e^{κ N(S)}`, where `N(S)` is the number of cells that meet `S`. -/
def cellWeight [Fintype I] (C : I → Finset V) {κ : ℝ} (hκ : 0 ≤ κ) : SupportWeight V where
  w S := Real.exp (κ * #{i | ¬ Disjoint (C i) S})
  one_le S := Real.one_le_exp (by positivity)
  empty := by simp
  union_le S T := by
    rw [← Real.exp_add, ← mul_add]
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_left ?_ hκ
    have h1 : (univ.filter fun i => ¬ Disjoint (C i) (S ∪ T)) ⊆
        (univ.filter fun i => ¬ Disjoint (C i) S) ∪ univ.filter fun i => ¬ Disjoint (C i) T := by
      intro i hi
      rw [mem_filter, disjoint_union_right, not_and_or] at hi
      rw [mem_union, mem_filter, mem_filter]
      exact hi.2.imp (fun h => ⟨mem_univ i, h⟩) fun h => ⟨mem_univ i, h⟩
    exact_mod_cast (card_le_card h1).trans (card_union_le _ _)

theorem cellWeight_biUnion_le [Fintype I] (hC : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {κ : ℝ}
    (hκ : 0 ≤ κ) (S : Finset I) : (cellWeight C hκ).w (S.biUnion C) ≤ Real.exp (κ * #S) := by
  apply Real.exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_left ?_ hκ
  have h1 : (univ.filter fun i => ¬ Disjoint (C i) (S.biUnion C)) ⊆ S := by
    intro i hi
    rw [mem_filter, disjoint_biUnion_right] at hi
    have h2 := hi.2
    push Not at h2
    obtain ⟨j, hj, hij⟩ := h2
    by_contra hiS
    exact hij (hC i j (by rintro rfl; exact hiS hj))
  exact_mod_cast card_le_card h1

/-- The weighted norm is bounded by the weighted sum of the components. -/
theorem wnorm_le_sum_comp [Fintype I] (hC : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {κ : ℝ} (hκ : 0 ≤ κ)
    {Z : Finset V} {A : Op V q} (h : SupportedOn Z A) {K : Finset I} (hK : Z ⊆ K.biUnion C) :
    (cellWeight C hκ).wnorm A ≤ ∑ S ∈ K.powerset, Real.exp (κ * #S) * ‖comp C K S A‖ := by
  have h1 := ((cellWeight C hκ).matNorm q).sum_le K.powerset fun S => comp C K S A
  rw [sum_comp] at h1
  refine h1.trans (sum_le_sum fun S _ => ?_)
  refine ((cellWeight C hκ).wnorm_le_of_supported (supportedOn_comp h hK)).trans ?_
  exact mul_le_mul_of_nonneg_right (cellWeight_biUnion_le hC hκ S) (norm_nonneg _)

end Cells

end GibbsDepth
