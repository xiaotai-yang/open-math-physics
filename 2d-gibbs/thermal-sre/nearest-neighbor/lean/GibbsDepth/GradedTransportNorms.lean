import GibbsDepth.GradedTransportAux

/-!
# Graded transport: weighted norms and clusters (Section 17.5 with a formal parameter)

Two tools for the kept terms of the graded transport.

**Weighted norms.** `wn T N φ = ∑_{n<N} ‖φ_n‖ Tⁿ` is submultiplicative (`wn_mul_le`). The distance
`dn T N φ = wn (φ - 1)` from the identity obeys `1 + dn (φ ψ) ≤ (1 + dn φ) (1 + dn ψ)`, also for the
inverses, so the graded ratios `1 - F⁻¹ F'` are small (`dn_ratio_le`). A step of the transport changes
the weighted norm by a factor close to one (`wn_step_le`, `wn_lev_le`, `wn_kept_le`).

**Clusters.** `fewOn Z M` is the span of the operators whose support has at most `M` sites in `Z`.
Steps of the transport preserve it, with a gain of a bounded number of sites for each degree
(`fewBelow_step`). An operator on `Z` in `fewOn Z M` is the sum of its cluster components `comp S`,
`S ⊆ Z`, `#S ≤ M`, and `‖comp S A‖ ≤ 2^#S ‖A‖` (`eq_sum_comp`). So no histories have to be counted.
-/

noncomputable section
open Matrix Finset PowerSeries
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace GradedTransport
open Transport

/-! ### Möbius inversion on subsets -/

section Moebius
variable {α M : Type*} [DecidableEq α] [AddCommGroup M]

/-- The alternating sum of `f` over the subsets of `S`. -/
def altSum (f : Finset α → M) (S : Finset α) : M := ∑ T ∈ S.powerset, (-1 : ℤ) ^ (#S + #T) • f T

theorem altSum_insert (f : Finset α → M) {a : α} {S : Finset α} (ha : a ∉ S) :
    altSum f (insert a S) = altSum (fun T => f (insert a T)) S - altSum f S := by
  rw [altSum, sum_powerset_insert ha, add_comm, sub_eq_add_neg]
  congr 1
  · refine sum_congr rfl fun T hT => ?_
    have haT : a ∉ T := fun h => ha (mem_powerset.mp hT h)
    rw [card_insert_of_notMem ha, card_insert_of_notMem haT, show #S + 1 + (#T + 1) = #S + #T + 2 by ring,
      pow_add, neg_one_sq, mul_one]
  · rw [altSum, ← sum_neg_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [card_insert_of_notMem ha, show #S + 1 + #T = #S + #T + 1 by ring, pow_succ, mul_neg_one, neg_smul]

/-- **Möbius inversion.** -/
theorem sum_altSum (f : Finset α → M) (S : Finset α) : ∑ T ∈ S.powerset, altSum f T = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [altSum]
  | insert a S ha ih =>
    rw [sum_powerset_insert ha, ← ih fun T => f (insert a T), ← sum_add_distrib]
    refine sum_congr rfl fun T hT => ?_
    rw [altSum_insert f fun h => ha (mem_powerset.mp hT h)]
    abel

/-- The alternating sum vanishes if one element of the set does not matter. -/
theorem altSum_eq_zero (f : Finset α → M) {S : Finset α} {a : α} (ha : a ∈ S)
    (h : ∀ T, f (insert a T) = f T) : altSum f S = 0 := by
  rw [← insert_erase ha, altSum_insert f (notMem_erase a S)]
  simp only [h, sub_self]

end Moebius

/-! ### Cluster components -/

section Clusters
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The component of `A` in the cluster `S`: `∏_{x ∈ S} (1 - E_x) ∏_{x ∉ S} E_x A` with the normalized
partial traces `E_x`. -/
def comp (S : Finset V) (A : Op V q) : Op V q := altSum (fun T => expect Tᶜ A) S

theorem supportedOn_comp (S : Finset V) (A : Op V q) : SupportedOn S (comp S A) :=
  SupportedOn.sum fun T hT => by
    rw [← Int.cast_smul_eq_zsmul ℂ]
    exact ((supportedOn_expect_compl T A).mono (mem_powerset.mp hT)).smul _

theorem norm_comp_le (S : Finset V) (A : Op V q) : ‖comp S A‖ ≤ 2 ^ #S * ‖A‖ := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ T ∈ S.powerset, ‖(-1 : ℤ) ^ (#S + #T) • expect Tᶜ A‖ ≤ ‖A‖ := fun T _ => by
    rcases neg_one_pow_eq_or ℤ (#S + #T) with h | h <;> rw [h]
    · rw [one_smul]
      exact norm_expect_le _ _
    · rw [neg_smul, one_smul, norm_neg]
      exact norm_expect_le _ _
  refine (sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
  rw [card_powerset, nsmul_eq_mul]
  push_cast
  ring

theorem comp_add (S : Finset V) (A B : Op V q) : comp S (A + B) = comp S A + comp S B := by
  simp only [comp, altSum, map_add, smul_add, sum_add_distrib]

theorem comp_zero (S : Finset V) : comp S (0 : Op V q) = 0 := by
  simp [comp, altSum]

theorem comp_smul (S : Finset V) (c : ℂ) (A : Op V q) : comp S (c • A) = c • comp S A := by
  simp only [comp, altSum, map_smul, smul_sum]
  exact sum_congr rfl fun T _ => smul_comm _ _ _

/-- The component of an operator on `S₀` vanishes for `S ⊄ S₀`. -/
theorem comp_eq_zero {S₀ S : Finset V} {A : Op V q} (hA : SupportedOn S₀ A) (hS : ¬ S ⊆ S₀) :
    comp S A = 0 := by
  obtain ⟨x, hx, hx₀⟩ := Finset.not_subset.mp hS
  refine altSum_eq_zero _ hx fun T => ?_
  have h1 : expect {x} A = A := expect_eq_self (hA.mono fun y hy => by
    rw [mem_compl, mem_singleton]
    rintro rfl
    exact hx₀ hy)
  by_cases hxT : x ∈ T
  · simp only [insert_eq_of_mem hxT]
  · have h2 : Tᶜ = (insert x T)ᶜ ∪ {x} := by
      ext y
      simp only [mem_compl, mem_union, mem_singleton, mem_insert]
      by_cases hy : y = x
      · subst hy
        simp [hxT]
      · simp [hy]
    simp only [h2]
    rw [← expect_expect, h1]

/-- An operator on `S₀` is the sum of its components on the subsets of `S₀`. -/
theorem sum_comp {S₀ : Finset V} {A : Op V q} (hA : SupportedOn S₀ A) :
    ∑ S ∈ S₀.powerset, comp S A = A :=
  (sum_altSum (fun T => expect Tᶜ A) S₀).trans (expect_compl_eq_self hA)

/-- The span of the operators whose support has at most `M` sites in `Z`. -/
def fewOn (q : ℕ) (Z : Finset V) (M : ℕ) : Submodule ℂ (Op V q) :=
  Submodule.span ℂ {A | ∃ S, SupportedOn S A ∧ #(S ∩ Z) ≤ M}

theorem mem_fewOn {Z S : Finset V} {M : ℕ} {A : Op V q} (hA : SupportedOn S A) (hS : #(S ∩ Z) ≤ M) :
    A ∈ fewOn q Z M := Submodule.subset_span ⟨S, hA, hS⟩

theorem fewOn_mono (Z : Finset V) {M M' : ℕ} (h : M ≤ M') : fewOn q Z M ≤ fewOn q Z M' :=
  Submodule.span_mono fun _ ⟨S, hS, hM⟩ => ⟨S, hS, hM.trans h⟩

theorem mul_mem_fewOn {Z S : Finset V} {β M : ℕ} {K A : Op V q} (hK : SupportedOn S K)
    (hS : #(S ∩ Z) ≤ β) (hA : A ∈ fewOn q Z M) : K * A ∈ fewOn q Z (β + M) := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨S', hS', hM⟩ := hA
    refine mem_fewOn ((hK.mono subset_union_left).mul (hS'.mono (subset_union_right (s₁ := S)))) ?_
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (add_le_add hS hM)
  | zero => rw [Matrix.mul_zero]; exact zero_mem _
  | add A B _ _ hA hB => rw [Matrix.mul_add]; exact add_mem hA hB
  | smul c A _ hA => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hA

/-- A one-site average keeps the number of sites. -/
theorem ptrace_mem_fewOn {Z : Finset V} {M : ℕ} {x : V} {A ξ : Op V q} (hξ : SupportedOn {x} ξ)
    (hA : A ∈ fewOn q Z M) : ptrace {x} (A * ξ) ∈ fewOn q Z M := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨S, hS, hM⟩ := hA
    have h : SupportedOn S (ptrace {x} (A * ξ)) := by
      rw [ptrace_apply]
      refine ((((hS.mono subset_union_left).mul (hξ.mono (subset_union_right (s₁ := S)))).expect
        {x}).smul _).mono fun y hy => ?_
      rw [mem_sdiff, mem_union] at hy
      exact hy.1.resolve_right hy.2
    exact mem_fewOn h hM
  | zero => rw [Matrix.zero_mul, map_zero]; exact zero_mem _
  | add A B _ _ hA hB => rw [Matrix.add_mul, map_add]; exact add_mem hA hB
  | smul c A _ hA => rw [Matrix.smul_mul, map_smul]; exact Submodule.smul_mem _ c hA

/-- **Cluster decomposition.** An operator on `Z` in the span of the operators with at most `M` sites in
`Z` is the sum of its components on the sets `S ⊆ Z` with `#S ≤ M`. -/
theorem eq_sum_comp {Z : Finset V} {M : ℕ} {A : Op V q} (hZ : SupportedOn Z A)
    (hA : A ∈ fewOn q Z M) : A = ∑ S ∈ Z.powerset.filter (#· ≤ M), comp S A := by
  suffices h : expect Zᶜ A = ∑ S ∈ Z.powerset.filter (#· ≤ M), comp S (expect Zᶜ A) by
    rwa [expect_compl_eq_self hZ] at h
  clear hZ
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨S₀, hS, hM⟩ := hA
    have h1 : SupportedOn (S₀ ∩ Z) (expect Zᶜ A) := (hS.expect Zᶜ).mono fun y hy => by
      rw [mem_sdiff, mem_compl, not_not] at hy
      exact mem_inter.mpr hy
    refine (sum_comp h1).symm.trans (sum_subset (fun S hS => ?_) fun S _ hS' => ?_)
    · rw [mem_powerset] at hS
      exact mem_filter.mpr ⟨mem_powerset.mpr (hS.trans inter_subset_right), (card_le_card hS).trans hM⟩
    · exact comp_eq_zero h1 fun h => hS' (mem_powerset.mpr h)
  | zero => simp [comp_zero]
  | add A B _ _ hA hB =>
    simp only [map_add, comp_add, sum_add_distrib]
    rw [← hA, ← hB]
  | smul c A _ hA =>
    simp only [map_smul, comp_smul, ← smul_sum]
    rw [← hA]

end Clusters

/-! ### Weighted norms -/

section Weighted
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Truncated Cauchy products are bounded by the products of the truncated sums. -/
theorem cauchy_le {b c h : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n) {T : ℝ} (hT : 0 ≤ T)
    (hh : ∀ n, h n ≤ ∑ p ∈ antidiagonal n, b p.1 * c p.2) (N : ℕ) :
    ∑ n ∈ range N, h n * T ^ n ≤ (∑ n ∈ range N, b n * T ^ n) * ∑ n ∈ range N, c n * T ^ n := by
  have h1 : ∑ n ∈ range N, h n * T ^ n ≤
      ∑ n ∈ range N, ∑ p ∈ antidiagonal n, (b p.1 * T ^ p.1) * (c p.2 * T ^ p.2) := by
    refine sum_le_sum fun n _ => (mul_le_mul_of_nonneg_right (hh n) (pow_nonneg hT n)).trans
      (le_of_eq ?_)
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.mp hp, pow_add]
    ring
  refine h1.trans ?_
  rw [sum_mul_sum, ← sum_product']
  have h2 : ∑ n ∈ range N, ∑ p ∈ antidiagonal n, (b p.1 * T ^ p.1) * (c p.2 * T ^ p.2) =
      ∑ p ∈ (range N ×ˢ range N).filter fun p => p.1 + p.2 < N,
        (b p.1 * T ^ p.1) * (c p.2 * T ^ p.2) := by
    rw [← sum_fiberwise_of_maps_to (t := range N) (g := fun p : ℕ × ℕ => p.1 + p.2)
      fun p hp => mem_range.mpr (mem_filter.mp hp).2]
    refine sum_congr rfl fun n hn => sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [mem_antidiagonal, mem_filter, mem_product, mem_range]
    have := mem_range.mp hn
    omega
  rw [h2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
    mul_nonneg (mul_nonneg (hb _) (pow_nonneg hT _)) (mul_nonneg (hc _) (pow_nonneg hT _))

/-- The weighted norm `∑_{n<N} ‖φ_n‖ Tⁿ`. -/
def wn (T : ℝ) (N : ℕ) (φ : (Op V q)⟦X⟧) : ℝ := ∑ n ∈ range N, ‖coeff n φ‖ * T ^ n

/-- The weighted distance from the identity. -/
def dn (T : ℝ) (N : ℕ) (φ : (Op V q)⟦X⟧) : ℝ := wn T N (φ - 1)

variable {T : ℝ} {N : ℕ} {φ ψ A : (Op V q)⟦X⟧}

theorem wn_nonneg (hT : 0 ≤ T) (φ : (Op V q)⟦X⟧) : 0 ≤ wn T N φ :=
  sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (pow_nonneg hT n)

theorem dn_nonneg (hT : 0 ≤ T) (φ : (Op V q)⟦X⟧) : 0 ≤ dn T N φ := wn_nonneg hT _

theorem wn_add_le (hT : 0 ≤ T) (φ ψ : (Op V q)⟦X⟧) : wn T N (φ + ψ) ≤ wn T N φ + wn T N ψ := by
  rw [wn, wn, wn, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hT n)

theorem wn_neg (φ : (Op V q)⟦X⟧) : wn T N (-φ) = wn T N φ := by
  simp only [wn, map_neg, norm_neg]

theorem wn_sub_le (hT : 0 ≤ T) (φ ψ : (Op V q)⟦X⟧) : wn T N (φ - ψ) ≤ wn T N φ + wn T N ψ := by
  rw [sub_eq_add_neg, ← wn_neg ψ]
  exact wn_add_le hT _ _

theorem wn_mul_le (hT : 0 ≤ T) (φ ψ : (Op V q)⟦X⟧) : wn T N (φ * ψ) ≤ wn T N φ * wn T N ψ :=
  cauchy_le (fun n => norm_nonneg _) (fun n => norm_nonneg _) hT (fun n => by
    rw [coeff_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun p _ => norm_mul_le _ _)) N

theorem wn_zero : wn T N (0 : (Op V q)⟦X⟧) = 0 := by simp [wn]

theorem wn_sum_le (hT : 0 ≤ T) {ι : Type*} (s : Finset ι) (φ : ι → (Op V q)⟦X⟧) :
    wn T N (∑ i ∈ s, φ i) ≤ ∑ i ∈ s, wn T N (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wn_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (wn_add_le hT _ _).trans (add_le_add le_rfl ih)

/-- Cutting off coefficients does not increase the weighted norm. -/
theorem wn_le_of_coeff (hT : 0 ≤ T) (h : ∀ n, ‖coeff n φ‖ ≤ ‖coeff n ψ‖) : wn T N φ ≤ wn T N ψ :=
  sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (h n) (pow_nonneg hT n)

theorem wn_trunc_le (hT : 0 ≤ T) (m : ℕ) (φ : (Op V q)⟦X⟧) : wn T N (trunc m φ) ≤ wn T N φ :=
  wn_le_of_coeff hT fun n => by
    rw [trunc, coeff_mk]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _

theorem wn_lo_le (hT : 0 ≤ T) (m : ℕ) (φ : (Op V q)⟦X⟧) : wn T N (lo m φ) ≤ wn T N φ :=
  wn_le_of_coeff hT fun n => by
    rw [lo, coeff_mk]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _

theorem wn_hi_le (hT : 0 ≤ T) (m : ℕ) (φ : (Op V q)⟦X⟧) : wn T N (hi m φ) ≤ wn T N φ :=
  wn_le_of_coeff hT fun n => by
    rw [hi, coeff_mk]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _

/-- One coefficient from the weighted norm. -/
theorem norm_coeff_le_wn (hT : 0 < T) (φ : (Op V q)⟦X⟧) {n : ℕ} (hn : n < N) :
    ‖coeff n φ‖ ≤ wn T N φ * (T⁻¹) ^ n := by
  have h : ‖coeff n φ‖ * T ^ n ≤ wn T N φ := single_le_sum
    (f := fun n => ‖coeff n φ‖ * T ^ n) (fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hT.le i))
    (mem_range.mpr hn)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hT n)]
  exact h

/-! ### Distances from the identity -/

/-- Products: `1 + dn (φ ψ) ≤ (1 + dn φ) (1 + dn ψ)`. -/
theorem one_add_dn_mul_le (hT : 0 ≤ T) (φ ψ : (Op V q)⟦X⟧) :
    1 + dn T N (φ * ψ) ≤ (1 + dn T N φ) * (1 + dn T N ψ) := by
  have e : φ * ψ - 1 = (φ - 1) * (ψ - 1) + (φ - 1) + (ψ - 1) := by noncomm_ring
  have h1 := wn_mul_le (N := N) hT (φ - 1) (ψ - 1)
  have h2 := wn_add_le (N := N) hT ((φ - 1) * (ψ - 1) + (φ - 1)) (ψ - 1)
  have h3 := wn_add_le (N := N) hT ((φ - 1) * (ψ - 1)) (φ - 1)
  rw [dn, dn, dn, e]
  nlinarith

theorem dn_one : dn T N (1 : (Op V q)⟦X⟧) = 0 := by rw [dn, sub_self, wn_zero]

/-- Inverses: `dn (φ⁻¹) ≤ 2 dn φ` if `dn φ ≤ 1/2`. -/
theorem dn_sinv_le (hT : 0 ≤ T) (h0 : coeff 0 φ = 1) (h : dn T N φ ≤ 1 / 2) :
    dn T N (sinv φ) ≤ 2 * dn T N φ := by
  have e : sinv φ - 1 = -((φ - 1) * (sinv φ - 1) + (φ - 1)) := by
    have : φ * sinv φ = 1 := mul_sinv h0
    have e' : (φ - 1) * (sinv φ - 1) + (φ - 1) = φ * sinv φ - sinv φ := by noncomm_ring
    rw [e', this, neg_sub]
  have h1 : dn T N (sinv φ) ≤ dn T N φ * dn T N (sinv φ) + dn T N φ := by
    conv_lhs => rw [dn, e, wn_neg]
    exact (wn_add_le hT _ _).trans (add_le_add (wn_mul_le hT _ _) le_rfl)
  have h2 := dn_nonneg (N := N) hT (sinv φ)
  nlinarith

end Weighted

section WeightedAdj
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {T : ℝ} {N : ℕ}

theorem wn_adj (φ : (Op V q)⟦X⟧) : wn T N (Graded.adj φ) = wn T N φ := by
  simp only [wn, Graded.coeff_adj, l2_opNorm_conjTranspose]

theorem adj_sub (φ ψ : (Op V q)⟦X⟧) : Graded.adj (φ - ψ) = Graded.adj φ - Graded.adj ψ :=
  PowerSeries.ext fun n => by
    rw [Graded.coeff_adj, map_sub, map_sub, conjTranspose_sub, Graded.coeff_adj, Graded.coeff_adj]

theorem dn_adj (φ : (Op V q)⟦X⟧) : dn T N (Graded.adj φ) = dn T N φ := by
  rw [dn, dn, ← wn_adj (φ - 1), adj_sub, adj_one]

variable {E : Type*} {gate : E → Gate V q} {dg : E → ℕ}

/-- The weighted size of the graded gates of a list. -/
def wsize (gate : E → Gate V q) (dg : E → ℕ) (T : ℝ) (l : List E) : ℝ :=
  (l.map fun e => ‖(gate e).op - 1‖ * T ^ dg e).sum

omit [NeZero q] in
theorem wsize_nonneg (hT : 0 ≤ T) (l : List E) : 0 ≤ wsize gate dg T l :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hT _)

omit [NeZero q] in
theorem wsize_cons (e : E) (l : List E) :
    wsize gate dg T (e :: l) = ‖(gate e).op - 1‖ * T ^ dg e + wsize gate dg T l := by
  simp [wsize]

omit [NeZero q] in
theorem wsize_filter_le (hT : 0 ≤ T) (p : E → Bool) (l : List E) :
    wsize gate dg T (l.filter p) ≤ wsize gate dg T l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    have h := mul_nonneg (norm_nonneg ((gate e).op - 1)) (pow_nonneg hT (dg e))
    by_cases hp : p e
    · rw [List.filter_cons_of_pos hp, wsize_cons, wsize_cons]
      linarith
    · rw [List.filter_cons_of_neg hp, wsize_cons]
      linarith

theorem dn_gS_le (hT : 0 ≤ T) (e : E) : dn T N (gS gate dg e) ≤ ‖(gate e).op - 1‖ * T ^ dg e := by
  rw [dn, gS, add_sub_cancel_left, wn]
  have e1 : ∀ n, ‖coeff n (monomial (dg e) ((gate e).op - 1))‖ * T ^ n =
      if n = dg e then ‖(gate e).op - 1‖ * T ^ dg e else 0 := fun n => by
    rw [coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [norm_zero, zero_mul]
  simp only [e1]
  rw [sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (norm_nonneg _) (pow_nonneg hT _)

theorem one_add_dn_gpS_le (hT : 0 ≤ T) (l : List E) :
    1 + dn T N (gpS gate dg l) ≤ Real.exp (wsize gate dg T l) := by
  induction l with
  | nil => rw [gpS_nil, dn_one, wsize, List.map_nil, List.sum_nil, Real.exp_zero, add_zero]
  | cons e l ih =>
    rw [gpS_cons, wsize_cons, Real.exp_add]
    refine (one_add_dn_mul_le hT _ _).trans (mul_le_mul ?_ ih ?_ (Real.exp_pos _).le)
    · have h1 := dn_gS_le (gate := gate) (dg := dg) (N := N) hT e
      have h2 := Real.add_one_le_exp (‖(gate e).op - 1‖ * T ^ dg e)
      linarith
    · have := dn_nonneg (N := N) hT (gpS gate dg l)
      linarith

theorem one_add_dn_giS_le (hT : 0 ≤ T) {l : List E} (hdg : ∀ e ∈ l, 1 ≤ dg e)
    (hs : ∀ e ∈ l, ‖(gate e).op - 1‖ * T ^ dg e ≤ 1 / 2) :
    1 + dn T N (giS gate dg l) ≤ Real.exp (2 * wsize gate dg T l) := by
  induction l with
  | nil => rw [giS_nil, dn_one, wsize, List.map_nil, List.sum_nil, mul_zero, Real.exp_zero, add_zero]
  | cons e l ih =>
    have ih' := ih (fun e' he' => hdg e' (List.mem_cons_of_mem e he'))
      fun e' he' => hs e' (List.mem_cons_of_mem e he')
    have he := hdg e List.mem_cons_self
    have h0 := dn_gS_le (gate := gate) (dg := dg) (N := N) hT e
    have h1 := dn_sinv_le (N := N) hT (coeff_zero_gS (gate := gate) he)
      (h0.trans (hs e List.mem_cons_self))
    rw [giS_cons, wsize_cons, mul_add, Real.exp_add, mul_comm (Real.exp _)]
    refine (one_add_dn_mul_le hT _ _).trans (mul_le_mul ih' ?_ ?_ (Real.exp_pos _).le)
    · have h2 := Real.add_one_le_exp (2 * (‖(gate e).op - 1‖ * T ^ dg e))
      linarith
    · have := dn_nonneg (N := N) hT (sinv (gS gate dg e))
      linarith

/-- **The graded ratios are close to the identity.** -/
theorem dn_ratio_le (hT : 0 ≤ T) {l : List E} (hdg : ∀ e ∈ l, 1 ≤ dg e)
    (hs : ∀ e ∈ l, ‖(gate e).op - 1‖ * T ^ dg e ≤ 1 / 2) (keep : E → Bool) :
    1 + dn T N (gramInvS gate dg l * gramS gate dg (l.filter keep)) ≤
      Real.exp (6 * wsize gate dg T l) := by
  have h1 := one_add_dn_giS_le (N := N) hT hdg hs
  have h2 := one_add_dn_gpS_le (gate := gate) (dg := dg) (N := N) hT (l.filter keep)
  have h3 := wsize_filter_le (gate := gate) (dg := dg) hT keep l
  have h4 : 1 + dn T N (gpS gate dg (l.filter keep)) ≤ Real.exp (wsize gate dg T l) :=
    h2.trans (Real.exp_le_exp.mpr h3)
  have p1 := dn_nonneg (N := N) hT (giS gate dg l)
  have p2 := dn_nonneg (N := N) hT (gpS gate dg (l.filter keep))
  have g1 : 1 + dn T N (gramInvS gate dg l) ≤ Real.exp (4 * wsize gate dg T l) := by
    refine (one_add_dn_mul_le hT _ _).trans ?_
    rw [dn_adj]
    refine (mul_le_mul h1 h1 (by linarith) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    ring_nf
  have g2 : 1 + dn T N (gramS gate dg (l.filter keep)) ≤ Real.exp (2 * wsize gate dg T l) := by
    refine (one_add_dn_mul_le hT _ _).trans ?_
    rw [dn_adj]
    refine (mul_le_mul h4 h4 (by linarith) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    ring_nf
  have p3 := dn_nonneg (N := N) hT (gramS gate dg (l.filter keep))
  refine (one_add_dn_mul_le hT _ _).trans ((mul_le_mul g1 g2 (by linarith)
    (Real.exp_pos _).le).trans (le_of_eq ?_))
  rw [← Real.exp_add]
  ring_nf

end WeightedAdj

/-! ### Steps of the transport: weighted norms -/

section Steps
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {T : ℝ} {N : ℕ}

theorem norm_prodDens_singleton_le (x : V) (M : Matrix (Fin q) (Fin q) ℂ) :
    ‖(prodDens {x} fun _ => M : Op V q)‖ ≤ ‖M‖ := by
  rcases eq_or_ne M 0 with rfl | hM
  · have : (prodDens {x} fun _ => (0 : Matrix (Fin q) (Fin q) ℂ) : Op V q) = 0 := by
      ext i j
      rw [prodDens_apply, prod_singleton]
      simp
    rw [this, norm_zero, norm_zero]
  · have h0 : 0 < ‖M‖ := norm_pos_iff.mpr hM
    have e : (prodDens {x} fun _ => M : Op V q) =
        (‖M‖ : ℂ) • prodDens {x} fun _ => ((‖M‖ : ℂ)⁻¹) • M := by
      ext i j
      rw [Matrix.smul_apply, prodDens_apply, prodDens_apply, prod_singleton, prod_singleton]
      split_ifs
      · rw [Matrix.smul_apply, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0.ne'), one_smul]
      · rw [smul_zero]
    rw [e, norm_smul, Complex.norm_real, norm_norm]
    refine mul_le_of_le_one_right h0.le (norm_prodDens_le _ _ fun y _ => ?_)
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h0.ne']

/-- The partial trace against a one-site matrix is bounded by `q ‖M‖`. -/
theorem norm_ptrace_mul_le (x : V) (A : Op V q) (M : Matrix (Fin q) (Fin q) ℂ) :
    ‖ptrace {x} (A * prodDens {x} fun _ => M)‖ ≤ ‖A‖ * (q * ‖M‖) := by
  rw [ptrace_apply, card_singleton, pow_one, norm_smul, Complex.norm_natCast]
  calc (q : ℝ) * ‖expect {x} (A * prodDens {x} fun _ => M)‖ ≤ q * (‖A‖ * ‖M‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_expect_le _ _).trans ((norm_mul_le _ _).trans ?_))
          (Nat.cast_nonneg q)
        exact mul_le_mul_of_nonneg_left (norm_prodDens_singleton_le x M) (norm_nonneg _)
    _ = _ := by ring

/-- **One-site averages** change the weighted norm by a factor `1 + ε`, if the leading coefficient of
the one-site series is a density and the others are small. -/
theorem wn_avg_le (hT : 0 ≤ T) {x : V} {c : ℕ → Matrix (Fin q) (Fin q) ℂ} (h0 : (c 0).PosSemidef)
    (h1 : trace (c 0) = 1) {ε : ℝ} (hε : ∑ m ∈ (range N).erase 0, q * ‖c m‖ * T ^ m ≤ ε)
    (A : (Op V q)⟦X⟧) : wn T N (avg x (siteS x c) A) ≤ (1 + ε) * wn T N A := by
  have hc : ∀ m, 0 ≤ (if m = 0 then 1 else q * ‖c m‖ : ℝ) := fun m => by
    split_ifs
    · exact zero_le_one
    · positivity
  have h := cauchy_le (b := fun n => ‖coeff n A‖) (c := fun m => if m = 0 then 1 else q * ‖c m‖)
    (h := fun n => ‖coeff n (avg x (siteS x c) A)‖) (fun n => norm_nonneg _) hc hT (fun n => by
      dsimp only
      rw [avg, coeff_pt, coeff_mul, map_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
      rw [siteS, coeff_mk]
      split_ifs with hp
      · rw [hp, mul_one, ← ptrace_mul_comm (supportedOn_prodDens {x} _)]
        exact norm_ptrace_prodDens_mul_le (fun y _ => ⟨h0, h1⟩) _
      · exact norm_ptrace_mul_le x _ _) N
  refine h.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (wn_nonneg hT A)
  refine le_trans ?_ (add_le_add_left hε 1 |>.trans (le_of_eq (add_comm _ _)))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [← add_sum_erase _ _ (mem_range.mpr hN), if_pos rfl, one_mul, pow_zero, add_comm]
    refine add_le_add (le_of_eq (sum_congr rfl fun m hm => ?_)) le_rfl
    rw [if_neg (mem_erase.mp hm).1]

/-- **A step changes the weighted norm by a factor close to one.** -/
theorem wn_step_le (hT : 0 ≤ T) {Fi Fx ξx : (Op V q)⟦X⟧} {x : V} {κ ε : ℝ} (hκ : 0 ≤ κ)
    (hK : wn T N (1 - Fi * Fx) ≤ κ)
    (havg : ∀ B : (Op V q)⟦X⟧, wn T N (avg x ξx B) ≤ (1 + ε) * wn T N B) (A : (Op V q)⟦X⟧) :
    wn T N (step Fi Fx x ξx A) ≤ (1 + ε + κ * (2 + ε)) * wn T N A := by
  have h1 := havg A
  have h2 := wn_sub_le (N := N) hT A (avg x ξx A)
  have h3 := wn_mul_le (N := N) hT (1 - Fi * Fx) (A - avg x ξx A)
  have h4 := wn_nonneg (N := N) hT (A - avg x ξx A)
  have h5 : wn T N ((1 - Fi * Fx) * (A - avg x ξx A)) ≤ κ * ((2 + ε) * wn T N A) := by
    refine h3.trans (mul_le_mul hK (h2.trans (by linarith)) h4 hκ)
  refine (wn_add_le hT _ _).trans ((add_le_add h1 h5).trans (le_of_eq ?_))
  ring

variable {Fi : (Op V q)⟦X⟧} {Fx ξ : V → (Op V q)⟦X⟧} {ρ : ℝ}

theorem wn_sweep_le (hρ : 0 ≤ ρ) {L : List V}
    (h : ∀ x ∈ L, ∀ A : (Op V q)⟦X⟧, wn T N (step Fi (Fx x) x (ξ x) A) ≤ ρ * wn T N A)
    (A : (Op V q)⟦X⟧) : wn T N (sweep Fi Fx ξ L A) ≤ ρ ^ L.length * wn T N A := by
  induction L generalizing A with
  | nil => rw [sweep_nil, List.length_nil, pow_zero, one_mul]
  | cons x L ih =>
    rw [sweep_cons, List.length_cons, pow_succ, mul_assoc]
    exact (ih (fun y hy => h y (List.mem_cons_of_mem x hy)) _).trans
      (mul_le_mul_of_nonneg_left (h x List.mem_cons_self A) (pow_nonneg hρ _))

theorem wn_sweeps_le (hρ : 0 ≤ ρ) {L : List V}
    (h : ∀ x ∈ L, ∀ A : (Op V q)⟦X⟧, wn T N (step Fi (Fx x) x (ξ x) A) ≤ ρ * wn T N A) (k : ℕ)
    (A : (Op V q)⟦X⟧) : wn T N (sweeps Fi Fx ξ L k A) ≤ (ρ ^ L.length) ^ k * wn T N A := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ k ih =>
    rw [sweeps, Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (wn_sweep_le hρ h _).trans (mul_le_mul_of_nonneg_left ih (pow_nonneg hρ _))

/-- **The weighted norms of the levels.** -/
theorem wn_lev_le (hT : 0 ≤ T) (hρ : 1 ≤ ρ) {L : ℕ → List V} {Λ : ℕ} (hΛ : ∀ j, (L j).length ≤ Λ)
    (h : ∀ j, ∀ x ∈ L j, ∀ A : (Op V q)⟦X⟧, wn T N (step Fi (Fx x) x (ξ x) A) ≤ ρ * wn T N A)
    (θ : ℕ → ℕ) (n₀ : ℕ) (A₀ : (Op V q)⟦X⟧) (j : ℕ) :
    wn T N (lev Fi Fx ξ L θ n₀ A₀ j) ≤ ρ ^ (j * (Λ * n₀)) * wn T N A₀ := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  induction j with
  | zero => rw [zero_mul, pow_zero, one_mul]; exact le_rfl
  | succ j ih =>
    rw [lev]
    refine (wn_trunc_le hT _ _).trans ((wn_sweeps_le hρ0 (h (j + 1)) n₀ _).trans ?_)
    rw [Nat.succ_mul, add_comm (j * _), pow_add, mul_assoc]
    refine mul_le_mul ?_ ((wn_hi_le hT _ _).trans ih) (wn_nonneg hT _) (pow_nonneg hρ0 _)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hρ (Nat.mul_le_mul_right _ (hΛ _))

/-- **The weighted norm of the kept part.** -/
theorem wn_kept_le (hT : 0 ≤ T) (hρ : 1 ≤ ρ) {L : ℕ → List V} {Λ : ℕ} (hΛ : ∀ j, (L j).length ≤ Λ)
    (h : ∀ j, ∀ x ∈ L j, ∀ A : (Op V q)⟦X⟧, wn T N (step Fi (Fx x) x (ξ x) A) ≤ ρ * wn T N A)
    (θ : ℕ → ℕ) (n₀ : ℕ) (A₀ : (Op V q)⟦X⟧) (J : ℕ) :
    wn T N (kept Fi Fx ξ L θ n₀ A₀ J) ≤ (J + 1) * (ρ ^ (J * (Λ * n₀)) * wn T N A₀) := by
  rw [kept]
  refine (wn_sum_le hT _ _).trans ((sum_le_card_nsmul _ _ (ρ ^ (J * (Λ * n₀)) * wn T N A₀)
    fun j hj => ?_).trans (le_of_eq ?_))
  · refine (wn_lo_le hT _ _).trans ((wn_lev_le hT hρ hΛ h θ n₀ A₀ j).trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ (Nat.mul_le_mul_right _
      (Nat.lt_succ_iff.mp (mem_range.mp hj)))) (wn_nonneg hT _)
  · rw [card_range, nsmul_eq_mul]
    push_cast
    ring

/-! ### Steps of the transport: few sites -/

/-- The coefficient `n ≤ θ` is in the span of the operators with at most `β (n - m)` sites in `Z`. -/
def FewBelow (Z : Finset V) (β m θ : ℕ) (A : (Op V q)⟦X⟧) : Prop :=
  ∀ n ≤ θ, coeff n A ∈ fewOn q Z (β * (n - m))

/-- **A step keeps the few-site property**: every degree adds at most `β` sites in `Z`. -/
theorem fewBelow_step {Z : Finset V} {β m θ : ℕ} {x : V} {ξx Fi Fx A : (Op V q)⟦X⟧}
    (hξs : SSupp {x} ξx) (hK0 : coeff 0 (1 - Fi * Fx) = 0)
    (hK : ∀ d ≤ θ - m, ∃ S, SupportedOn S (coeff d (1 - Fi * Fx)) ∧ #(S ∩ Z) ≤ β)
    (hA0 : ZeroBelow m A) (hA : FewBelow Z β m θ A) : FewBelow Z β m θ (step Fi Fx x ξx A) := by
  have havg : FewBelow Z β m θ (avg x ξx A) := fun n hn => by
    rw [avg, coeff_pt, coeff_mul, map_sum]
    refine sum_mem fun p hp => ?_
    have := antidiagonal.fst_le hp
    exact fewOn_mono Z (Nat.mul_le_mul_left β (by omega))
      (ptrace_mem_fewOn (hξs p.2) (hA p.1 (by omega)))
  intro n hn
  rw [step, map_add, coeff_mul]
  refine add_mem (havg n hn) (sum_mem fun p hp => ?_)
  rw [mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.1 with h | h
  · rw [h, hK0, Matrix.zero_mul]
    exact zero_mem _
  by_cases h2 : p.2 < m
  · rw [show coeff p.2 (A - avg x ξx A) = 0 by
      rw [map_sub, hA0 p.2 h2, zeroBelow_avg hA0 x ξx p.2 h2, sub_zero], Matrix.mul_zero]
    exact zero_mem _
  obtain ⟨S, hS, hSβ⟩ := hK p.1 (by omega)
  have h3 : coeff p.2 (A - avg x ξx A) ∈ fewOn q Z (β * (p.2 - m)) := by
    rw [map_sub (coeff p.2) A (avg x ξx A)]
    exact sub_mem (hA p.2 (by omega)) (havg p.2 (by omega))
  refine fewOn_mono Z ?_ (mul_mem_fewOn hS hSβ h3)
  calc β + β * (p.2 - m) = β * (1 + (p.2 - m)) := by ring
    _ ≤ β * (n - m) := Nat.mul_le_mul_left β (by omega)

variable {I : Finset V} {F Ξ : (Op V q)⟦X⟧}

theorem fewBelow_sweep (H : SiteData I F Fi Ξ Fx ξ) {Z : Finset V} {β m θ : ℕ} {L : List V}
    (hL : ∀ x ∈ L, x ∈ I)
    (hK : ∀ x ∈ I, ∀ d ≤ θ - m, ∃ S, SupportedOn S (coeff d (1 - Fi * Fx x)) ∧ #(S ∩ Z) ≤ β)
    {A : (Op V q)⟦X⟧} (hA0 : ZeroBelow m A) (hA : FewBelow Z β m θ A) :
    FewBelow Z β m θ (sweep Fi Fx ξ L A) := by
  induction L generalizing A with
  | nil => exact hA
  | cons x L ih =>
    have hx := hL x List.mem_cons_self
    rw [sweep_cons]
    exact ih (fun y hy => hL y (List.mem_cons_of_mem x hy)) (zeroBelow_step hA0 (H.const x hx) x (ξ x))
      (fewBelow_step (H.supp x hx) (H.const x hx) (hK x hx) hA0 hA)

theorem fewBelow_sweeps (H : SiteData I F Fi Ξ Fx ξ) {Z : Finset V} {β m θ : ℕ} {L : List V}
    (hL : ∀ x ∈ L, x ∈ I)
    (hK : ∀ x ∈ I, ∀ d ≤ θ - m, ∃ S, SupportedOn S (coeff d (1 - Fi * Fx x)) ∧ #(S ∩ Z) ≤ β) (k : ℕ)
    {A : (Op V q)⟦X⟧} (hA0 : ZeroBelow m A) (hA : FewBelow Z β m θ A) :
    FewBelow Z β m θ (sweeps Fi Fx ξ L k A) := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    rw [sweeps, Function.iterate_succ_apply']
    exact fewBelow_sweep H hL hK (zeroBelow_sweeps H hL k hA0) ih

end Steps

end GradedTransport
end GibbsDepth
