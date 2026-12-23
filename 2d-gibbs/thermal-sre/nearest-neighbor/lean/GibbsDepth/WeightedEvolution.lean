import GibbsDepth.CellWeights

/-!
# Evolved local operators in the cell-weighted norm

Cut the torus into tiles of side `ρ = L / n`, the cells. The norm `(cellWeight (tileCell L n) hκ).wnorm`
charges a factor `e^κ` for every cell on which an operator depends. This file bounds the norm of an
evolved local operator uniformly in the size of the region, provided `ρ` is at least a multiple of the
logarithm of the number of cells. For the geometric statements it replaces the expansion into words of
Section 8.

* `wnorm_le_of_dev`, `wnorm_le_of_dev_of_small`: small deviations on many separated cells bound the
  weighted norm.
* `Interaction.norm_dev_far_le`: the deviation of an evolved operator on many far cells is at most a
  product of small factors, as in the proof of Lemma 17, "for larger `a`".
* `Interaction.wnorm_evo_le`, `Interaction.wnorm_evo_sub_le`: the weighted norm of an evolved operator
  and of the difference of two evolutions, with explicit parameters.
* `Interaction.wnorm_evo_le_const`, `Interaction.wnorm_evo_sub_le_const`: the same bounds for
  `ρ ≥ C₁ (1 + b T + κ + log N₀ + log T)`, where `N₀` bounds the number of cells of the region and
  `C₁ = evoSideConst r₀` depends only on the range. `Interaction.wnorm_evo_le_exp` is valid for all times.
* `Interaction.wnorm_flowGen_le`, `Interaction.wnorm_stepV_le`: the generators and the right factor of
  one restoration, Eqs. (87) and (89). `Interaction.wnorm_flowGen_sub_le` and
  `Interaction.wnorm_stepGen_sub_le` compare two real-time Hamiltonians.

The Hamiltonian is the sum of any finite set of terms of an interaction. All statements apply to
Hamiltonians `∑ a_Z h_Z` with real coefficients `|a_Z| ≤ 1` through `Interaction.rescale`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### From deviations on separated cells to the weighted norm -/

section Abstract
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [DecidableEq I]
  {C : I → Finset V}

/-- Summation over the subsets of `K`, if every element costs `a` and those outside `N` gain `x`. -/
theorem WeightedEvolution.sum_powerset_le (K N : Finset I) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    ∑ S ∈ K.powerset, a ^ #S * x ^ #(S \ N) ≤ (1 + a) ^ #N * (1 + a * x) ^ #K := by
  have h1 : ∀ S ∈ K.powerset, a ^ #S * x ^ #(S \ N) = ∏ i ∈ S, a * (if i ∈ N then 1 else x) := by
    intro S _
    rw [prod_mul_distrib, prod_const, prod_ite, prod_const_one, one_mul, prod_const,
      filter_notMem_eq_sdiff]
  have h2 : ∀ i ∈ K, 1 + a * (if i ∈ N then 1 else x) = if i ∈ N then 1 + a else 1 + a * x := by
    intro i _; split_ifs <;> simp
  have h3 : 0 ≤ a * x := mul_nonneg ha hx
  rw [sum_congr rfl h1, ← prod_one_add, prod_congr rfl h2, prod_ite, prod_const, prod_const]
  refine mul_le_mul (pow_le_pow_right₀ (by linarith) (card_le_card fun i hi => ?_))
    (pow_le_pow_right₀ (by linarith) (card_le_card (filter_subset _ _))) (by positivity) (by positivity)
  exact (mem_filter.mp hi).2

/-- If a set `S` of cells contains a subset `J` that is large and has a small deviation, then the
component on `S` is small. -/
theorem WeightedEvolution.norm_comp_le_of_dev {A : Op V q} {K N S J : Finset I} (hJS : J ⊆ S)
    {Kc : ℕ} (hcard : #(S \ N) ≤ Kc * #J) {z ζ B : ℝ} (hz : 0 ≤ z) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hzζ : z ≤ ζ ^ Kc) (hB : 0 ≤ B) (hJ : ‖dev C J A‖ ≤ z ^ #J * B) :
    ‖comp C K S A‖ ≤ 2 ^ #S * ζ ^ #(S \ N) * B := by
  have h1 : z ^ #J ≤ ζ ^ #(S \ N) :=
    calc z ^ #J ≤ (ζ ^ Kc) ^ #J := pow_le_pow_left₀ hz hzζ _
      _ = ζ ^ (Kc * #J) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_of_le_one hζ0 hζ1 hcard
  calc ‖comp C K S A‖ ≤ 2 ^ #(S \ J) * ‖dev C J A‖ := norm_comp_le C K hJS A
    _ ≤ 2 ^ #S * (ζ ^ #(S \ N) * B) := by
        refine mul_le_mul (pow_le_pow_right₀ one_le_two (card_le_card sdiff_subset))
          (hJ.trans (mul_le_mul_of_nonneg_right h1 hB)) (norm_nonneg _) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

variable [Fintype I]

/-- A bound on all components that decays with the number of cells outside `N` bounds the weighted
norm. -/
theorem WeightedEvolution.wnorm_le_of_comp (hC : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {κ : ℝ}
    (hκ : 0 ≤ κ) {Z : Finset V} {A : Op V q} (hA : SupportedOn Z A) {K N : Finset I}
    (hK : Z ⊆ K.biUnion C) {ζ B : ℝ} (hζ : 0 ≤ ζ) (hB : 0 ≤ B)
    (h : ∀ S ⊆ K, ‖comp C K S A‖ ≤ 2 ^ #S * ζ ^ #(S \ N) * B) :
    (cellWeight C hκ).wnorm A ≤ (1 + 2 * Real.exp κ) ^ #N * (1 + 2 * Real.exp κ * ζ) ^ #K * B := by
  have hE := Real.exp_pos κ
  calc (cellWeight C hκ).wnorm A
      ≤ ∑ S ∈ K.powerset, Real.exp (κ * #S) * ‖comp C K S A‖ := wnorm_le_sum_comp hC hκ hA hK
    _ ≤ ∑ S ∈ K.powerset, ((2 * Real.exp κ) ^ #S * ζ ^ #(S \ N)) * B := by
        refine sum_le_sum fun S hS => ?_
        have e : Real.exp (κ * #S) = Real.exp κ ^ #S := by rw [mul_comm, Real.exp_nat_mul]
        rw [e, mul_pow]
        calc Real.exp κ ^ #S * ‖comp C K S A‖
            ≤ Real.exp κ ^ #S * (2 ^ #S * ζ ^ #(S \ N) * B) :=
              mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS)) (by positivity)
          _ = _ := by ring
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (WeightedEvolution.sum_powerset_le K N (by positivity) hζ) hB

/-- **From deviations to the weighted norm.** Let the cells in `K` cover the support of `A`. Suppose
every set `S` of cells contains a set `J` that has at least a `1 / Kc` fraction of the cells of `S`
outside `N`, and the deviation of `A` on `J` is at most `z^|J| B`. If `z ≤ ζ^Kc`, the norm that charges
`e^κ` for every cell is at most `(1 + 2 e^κ)^|N| (1 + 2 e^κ ζ)^|K| B`. -/
theorem wnorm_le_of_dev (hC : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {κ : ℝ} (hκ : 0 ≤ κ)
    {Z : Finset V} {A : Op V q} (hA : SupportedOn Z A) {K N : Finset I} (hK : Z ⊆ K.biUnion C)
    {Kc : ℕ} {z ζ B : ℝ} (hz : 0 ≤ z) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hzζ : z ≤ ζ ^ Kc) (hB : 0 ≤ B)
    (h : ∀ S ⊆ K, ∃ J ⊆ S, #(S \ N) ≤ Kc * #J ∧ ‖dev C J A‖ ≤ z ^ #J * B) :
    (cellWeight C hκ).wnorm A ≤ (1 + 2 * Real.exp κ) ^ #N * (1 + 2 * Real.exp κ * ζ) ^ #K * B := by
  refine WeightedEvolution.wnorm_le_of_comp hC hκ hA hK hζ0 hB fun S hS => ?_
  obtain ⟨J, hJS, hcard, hJ⟩ := h S hS
  exact WeightedEvolution.norm_comp_le_of_dev hJS hcard hz hζ0 hζ1 hzζ hB hJ

/-- **Small operators.** If the norm of `A` is at most `η B` and `z ≤ (ζ²)^Kc`, the bound of
`wnorm_le_of_dev` improves by the factor `√η`. -/
theorem wnorm_le_of_dev_of_small (hC : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {κ : ℝ} (hκ : 0 ≤ κ)
    {Z : Finset V} {A : Op V q} (hA : SupportedOn Z A) {K N : Finset I} (hK : Z ⊆ K.biUnion C)
    {Kc : ℕ} {z ζ B η : ℝ} (hz : 0 ≤ z) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hzζ : z ≤ (ζ ^ 2) ^ Kc)
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hAη : ‖A‖ ≤ η * B)
    (h : ∀ S ⊆ K, ∃ J ⊆ S, #(S \ N) ≤ Kc * #J ∧ ‖dev C J A‖ ≤ z ^ #J * B) :
    (cellWeight C hκ).wnorm A ≤
      √η * (1 + 2 * Real.exp κ) ^ #N * (1 + 2 * Real.exp κ * ζ) ^ #K * B := by
  have h1 := WeightedEvolution.wnorm_le_of_comp (N := N) hC hκ hA hK hζ0
    (mul_nonneg (Real.sqrt_nonneg η) hB) fun S hS => ?_
  · exact h1.trans_eq (by ring)
  obtain ⟨J, hJS, hcard, hJ⟩ := h S hS
  -- the geometric mean of the two bounds
  have b1 : ‖comp C K S A‖ ≤ 2 ^ #S * (ζ ^ 2) ^ #(S \ N) * B :=
    WeightedEvolution.norm_comp_le_of_dev hJS hcard hz (sq_nonneg ζ) (pow_le_one₀ hζ0 hζ1) hzζ hB hJ
  have b2 : ‖comp C K S A‖ ≤ 2 ^ #S * (η * B) :=
    (norm_comp_le_two_pow C K S A).trans (mul_le_mul_of_nonneg_left hAη (by positivity))
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖comp C K S A‖ ^ 2 = ‖comp C K S A‖ * ‖comp C K S A‖ := sq _
    _ ≤ (2 ^ #S * (ζ ^ 2) ^ #(S \ N) * B) * (2 ^ #S * (η * B)) :=
        mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
    _ = (2 ^ #S * ζ ^ #(S \ N) * B) ^ 2 * η := by rw [← pow_mul, mul_comm 2, pow_mul]; ring
    _ = (2 ^ #S * ζ ^ #(S \ N) * B) ^ 2 * √η ^ 2 := by rw [Real.sq_sqrt hη]
    _ = _ := by ring

end Abstract

/-! ### Rescaled interactions -/

section Rescale
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ}

/-- The interaction whose terms are multiplied by real coefficients of absolute value at most one. -/
def Interaction.rescale (H : Interaction L q r₀ b) (a : Finset (Site L) → ℝ) (ha : ∀ Z, |a Z| ≤ 1) :
    Interaction L q r₀ b where
  term Z := (a Z : ℂ) • H.term Z
  hermitian Z := by
    rw [IsHermitian, conjTranspose_smul, (H.hermitian Z).eq, Complex.star_def, Complex.conj_ofReal]
  support Z := (H.support Z).smul _
  range Z h := H.range Z fun h0 => h (by rw [h0, smul_zero])
  strength i := (sum_le_sum fun Z _ => by
    rw [norm_smul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha Z)).trans (H.strength i)

theorem Interaction.rescale_term (H : Interaction L q r₀ b) (a : Finset (Site L) → ℝ)
    (ha : ∀ Z, |a Z| ≤ 1) (Z : Finset (Site L)) : (H.rescale a ha).term Z = (a Z : ℂ) • H.term Z := rfl

end Rescale

/-! ### Far cells on the torus -/

/-- A deviation for a subfamily of cells. -/
theorem WeightedEvolution.dev_map {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I I' : Type*}
    [DecidableEq I] [DecidableEq I'] (C : I → Finset V) (e : I' ↪ I) (J : Finset I') (A : Op V q) :
    dev C (J.map e) A = dev (fun i => C (e i)) J A := by
  induction J using Finset.induction_on with
  | empty => rw [map_empty, dev_empty, dev_empty]
  | insert i J hi ih =>
    rw [map_insert, dev_insert C (by simpa using hi), dev_insert (fun i => C (e i)) hi, ih]

theorem WeightedEvolution.dev_eq_univ {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*}
    [DecidableEq I] (C : I → Finset V) (J : Finset I) (A : Op V q) :
    dev C J A = dev (fun i : J => C i) univ A := by
  have h := WeightedEvolution.dev_map C (Function.Embedding.subtype (· ∈ J)) univ A
  rw [univ_eq_attach, attach_map_val] at h
  exact h

section Torus
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ}

/-- The tiles of the torus as cells. There are `n` arcs on each axis. -/
def tileCell (L : ℕ) [NeZero L] (n : ℕ) (i : Fin n × Fin n) : Finset (Site L) := tile L n (i.1, i.2)

theorem tileCell_disjoint {n : ℕ} {i j : Fin n × Fin n} (h : i ≠ j) :
    Disjoint (tileCell L n i) (tileCell L n j) :=
  disjoint_tile fun e => h (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))

theorem WeightedEvolution.strength_nonneg (H : Interaction L q r₀ b) : 0 ≤ b :=
  (sum_nonneg fun _ _ => norm_nonneg _).trans (H.strength 0)

/-- The error of one far cell: twice the total norm `b (6 ρ + 1)²` of the terms at the boundary of its
enlargement, times the number `(2 r₀ + 1)²` of sites of a term, times the Lieb-Robinson factor of Eq. (97)
for `m + 1` steps up to time `T`. -/
def farRate (r₀ : ℕ) (b : ℝ) (ρ m : ℕ) (T : ℝ) : ℝ :=
  2 * (2 * r₀ + 1) ^ 2 * b * (6 * ρ + 1) ^ 2 *
    ((2 * (2 * r₀ + 1) ^ 2 * b * T) ^ (m + 1) / (m + 1).factorial)

theorem farRate_nonneg (hb : 0 ≤ b) (r₀ ρ m : ℕ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ farRate r₀ b ρ m T := by
  unfold farRate; positivity

/-- The terms at the boundary of a region `Λ`, evolved for a time `v`, almost commute with every unitary
on a set `Y` that is more than `m` steps away from them. -/
theorem WeightedEvolution.norm_commutator_perimeter_le (H : Interaction L q r₀ b)
    {B G : Finset (Finset (Site L))} {Y Λ : Finset (Site L)} {m N : ℕ} (h0 : ∀ Z ∈ B, H.term Z ≠ 0)
    (hΛ : ∀ Z ∈ B, ¬ Disjoint Z Λ) (hN : #Λ ≤ N)
    (hfar : ∀ Z ∈ B, ∀ x ∈ Z, ∀ y ∈ Y, m * r₀ < Site.dist x y) {U : Op (Site L) q}
    (hU : U ∈ unitary (Op (Site L) q)) (hUs : SupportedOn Y U) {v T : ℝ} (hv : |v| ≤ T) :
    ‖evo (∑ Z ∈ G, H.term Z) v (∑ Z ∈ B, H.term Z) * U -
      U * evo (∑ Z ∈ G, H.term Z) v (∑ Z ∈ B, H.term Z)‖ ≤
        N * b * (2 * (2 * r₀ + 1) ^ 2 *
          ((2 * (2 * r₀ + 1) ^ 2 * b * T) ^ (m + 1) / (m + 1).factorial)) := by
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg H
  have hT : 0 ≤ T := (abs_nonneg v).trans hv
  set E : ℝ := (2 * (2 * r₀ + 1) ^ 2 * b * T) ^ (m + 1) / (m + 1).factorial with hE
  have hE0 : 0 ≤ E := by positivity
  set K := ∑ Z ∈ G, H.term Z with hK
  have e2 : evo K v (∑ Z ∈ B, H.term Z) * U - U * evo K v (∑ Z ∈ B, H.term Z) =
      ∑ Z ∈ B, (evo K v (H.term Z) * U - U * evo K v (H.term Z)) := by
    rw [evo_sum, Finset.sum_mul, Finset.mul_sum, sum_sub_distrib]
  have h2 : ∀ Z ∈ B, ‖evo K v (H.term Z) * U - U * evo K v (H.term Z)‖ ≤
      ‖H.term Z‖ * (2 * (2 * r₀ + 1) ^ 2 * E) := by
    intro Z hZ
    refine (H.lieb_robinson G (H.support Z) hUs (hfar Z hZ) v).trans ?_
    have h4 : ((min #Z #Y : ℕ) : ℝ) ≤ (2 * r₀ + 1) ^ 2 := by
      exact_mod_cast (min_le_left _ _).trans (EvoAux.card_le_of_diamLE (H.range Z (h0 Z hZ)))
    have h5 : (2 * (2 * r₀ + 1) ^ 2 * b * |v|) ^ (m + 1) / (m + 1).factorial ≤ E := by
      rw [hE]; gcongr
    have h7 := norm_unitary_le hU
    calc 2 * ‖H.term Z‖ * ‖U‖ * (((min #Z #Y : ℕ) : ℝ) *
          ((2 * (2 * r₀ + 1) ^ 2 * b * |v|) ^ (m + 1) / (m + 1).factorial))
        ≤ 2 * ‖H.term Z‖ * 1 * ((2 * r₀ + 1) ^ 2 * E) := by gcongr
      _ = _ := by ring
  have h3 : ∑ Z ∈ B, ‖H.term Z‖ ≤ N * b := by
    have h4 := EvoAux.sum_touching_le (J := B) (w := fun Z => ‖H.term Z‖) (S := id) (X := Λ)
      (b := b) (fun Z _ => norm_nonneg _) fun x _ =>
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ B))
          fun Z _ _ => norm_nonneg _).trans (H.strength x)
    have h5 : {Z ∈ B | (id Z ∩ Λ).Nonempty} = B :=
      filter_true_of_mem fun Z hZ => not_disjoint_iff_nonempty_inter.mp (hΛ Z hZ)
    rw [h5] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hb)
  rw [e2]
  calc _ ≤ ∑ Z ∈ B, ‖H.term Z‖ * (2 * (2 * r₀ + 1) ^ 2 * E) :=
        (norm_sum_le _ _).trans (sum_le_sum h2)
    _ = (∑ Z ∈ B, ‖H.term Z‖) * (2 * (2 * r₀ + 1) ^ 2 * E) := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

/-- Splitting a sum over sets that meet at most one of the regions `Λ i`: the sets that miss all
regions, those at the boundary of a region and those inside a region. -/
theorem WeightedEvolution.sum_split {V M J : Type*} [DecidableEq V] [AddCommGroup M] [Fintype J]
    [DecidableEq J] (F : Finset (Finset V)) (f : Finset V → M) (Λ : J → Finset V)
    (h : ∀ Z ∈ F, ∀ i j, i ≠ j → ¬ Disjoint Z (Λ i) → Disjoint Z (Λ j)) :
    ∑ Z ∈ F, f Z = ∑ Z ∈ F with ∀ i, Disjoint Z (Λ i), f Z +
      ∑ i, (∑ Z ∈ F with ¬ Disjoint Z (Λ i) ∧ ¬ Z ⊆ Λ i, f Z +
        ∑ Z ∈ F with ¬ Disjoint Z (Λ i) ∧ Z ⊆ Λ i, f Z) := by
  have e1 : ∀ i, ∑ Z ∈ F with ¬ Disjoint Z (Λ i) ∧ ¬ Z ⊆ Λ i, f Z +
      ∑ Z ∈ F with ¬ Disjoint Z (Λ i) ∧ Z ⊆ Λ i, f Z = ∑ Z ∈ F, if Disjoint Z (Λ i) then 0 else f Z := by
    intro i
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun Z _ => by
      by_cases h1 : Disjoint Z (Λ i) <;> by_cases h2 : Z ⊆ Λ i <;> simp [h1, h2]
  rw [sum_congr rfl fun i _ => e1 i, sum_comm, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun Z hZ => ?_
  by_cases h1 : ∀ i, Disjoint Z (Λ i)
  · rw [if_pos h1, sum_eq_zero fun i _ => if_pos (h1 i), add_zero]
  · rw [if_neg h1, zero_add]
    push Not at h1
    obtain ⟨i, hi⟩ := h1
    rw [sum_eq_single i (fun j _ hj => if_pos (h Z hZ i j hj.symm hi)) (by simp), if_neg hi]

/-- **Many far cells.** Let the cells in `J` be farther apart than the side `ρ = L / n`, with
`w`-neighborhoods that miss the support of `O`. Then the deviation on `J` of the evolution of `O` is at
most `(e^{2 ε T} - 1)^|J| ‖O‖` with `ε = farRate r₀ b ρ m T`. The Hamiltonian is the sum of any set of
terms, and `m + 1` steps of the range fit in the margin `w`. -/
theorem Interaction.norm_dev_far_le (H : Interaction L q r₀ b) (F : Finset (Finset (Site L)))
    {n m w : ℕ} (hw : (m + 1) * r₀ ≤ w) (hwρ : 2 * w + r₀ < L / n) {J : Finset (Fin n × Fin n)}
    (hJ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ tileCell L n i, ∀ y ∈ tileCell L n j, L / n < Site.dist x y)
    {S₀ : Finset (Site L)} (hS₀ : ∀ i ∈ J, Disjoint (thicken (tileCell L n i) w) S₀) {O : Op (Site L) q}
    (hO : SupportedOn S₀ O) {t T : ℝ} (ht : |t| ≤ T) :
    ‖dev (tileCell L n) J (evo (∑ Z ∈ F, H.term Z) t O)‖ ≤
      (Real.exp (2 * farRate r₀ b (L / n) m T * T) - 1) ^ #J * ‖O‖ := by
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg H
  have hn : 1 ≤ n := (Nat.div_pos_iff.mp (Nat.zero_lt_of_lt hwρ)).1
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hε0 : 0 ≤ farRate r₀ b (L / n) m T := farRate_nonneg hb r₀ _ m hT
  -- the enlarged cells
  let C : J → Finset (Site L) := fun i => tileCell L n i
  let Λ : J → Finset (Site L) := fun i => thicken (tileCell L n i) w
  have hCΛ : ∀ i, C i ⊆ Λ i := fun i => subset_thicken _ _
  let F' : Finset (Finset (Site L)) := {Z ∈ F | H.term Z ≠ 0}
  have hF' : ∀ Z ∈ F', H.term Z ≠ 0 := fun Z hZ => (mem_filter.mp hZ).2
  -- a nonzero term meets at most one enlarged cell
  have hone : ∀ Z ∈ F', ∀ i j : J, i ≠ j → ¬ Disjoint Z (Λ i) → Disjoint Z (Λ j) := by
    intro Z hZ i j hij hi
    by_contra hj
    obtain ⟨x, hxZ, hx⟩ := not_disjoint_iff.mp hi
    obtain ⟨y, hyZ, hy⟩ := not_disjoint_iff.mp hj
    obtain ⟨x', hx', h1⟩ := mem_thicken.mp hx
    obtain ⟨y', hy', h2⟩ := mem_thicken.mp hy
    have h3 := hJ i i.2 j j.2 (fun e => hij (Subtype.ext e)) x' hx' y' hy'
    have h4 := H.range Z (hF' Z hZ) x hxZ y hyZ
    have h5 := Site.dist_triangle x' x y'
    have h6 := Site.dist_triangle x y y'
    rw [Site.dist_comm x' x] at h5
    omega
  have hΛ : ∀ i j, i ≠ j → Disjoint (Λ i) (Λ j) := by
    intro i j hij
    refine disjoint_thicken fun x hx y hy => ?_
    have h3 := hJ i i.2 j j.2 (fun e => hij (Subtype.ext e)) x hx y hy
    omega
  -- a term that leaves an enlarged cell stays away from the cell
  have hfar : ∀ Z ∈ F', ∀ i : J, ¬ Z ⊆ Λ i → ∀ x ∈ Z, ∀ y ∈ C i, m * r₀ < Site.dist x y := by
    intro Z hZF i hZ x hx y hy
    obtain ⟨z, hz, hzΛ⟩ := not_subset.mp hZ
    have h1 : w < Site.dist z y := by
      by_contra hle
      exact hzΛ (mem_thicken.mpr ⟨y, hy, not_lt.mp hle⟩)
    have h2 := H.range Z (hF' Z hZF) z hz x hx
    have h3 := Site.dist_triangle z x y
    rw [add_mul, one_mul] at hw
    omega
  -- split the terms
  let FR : Finset (Finset (Site L)) := {Z ∈ F' | ∀ i, Disjoint Z (Λ i)}
  let FB : J → Finset (Finset (Site L)) := fun i => {Z ∈ F' | ¬ Disjoint Z (Λ i) ∧ ¬ Z ⊆ Λ i}
  let FH : J → Finset (Finset (Site L)) := fun i => {Z ∈ F' | ¬ Disjoint Z (Λ i) ∧ Z ⊆ Λ i}
  let P : J → Finset (Site L) := fun i => (univ.biUnion C ∪ (univ.erase i).biUnion Λ)ᶜ
  have hherm : ∀ G : Finset (Finset (Site L)), (∑ Z ∈ G, H.term Z).IsHermitian := fun G => by
    rw [IsHermitian, conjTranspose_sum]; exact sum_congr rfl fun Z _ => (H.hermitian Z).eq
  have hsplit : ∑ Z ∈ F, H.term Z =
      ∑ Z ∈ FR, H.term Z + ∑ i, (∑ Z ∈ FB i, H.term Z + ∑ Z ∈ FH i, H.term Z) := by
    rw [← sum_filter_ne_zero]; exact WeightedEvolution.sum_split F' H.term Λ hone
  -- the perimeter terms move only a little when seen from the cell
  have hcomm : ∀ i, ∀ U ∈ unitary (Op (Site L) q), SupportedOn (C i) U → ∀ v, |v| ≤ |t| →
      ‖evo (∑ Z ∈ FR, H.term Z + ∑ Z ∈ FH i, H.term Z) v (∑ Z ∈ FB i, H.term Z) * U -
        U * evo (∑ Z ∈ FR, H.term Z + ∑ Z ∈ FH i, H.term Z) v (∑ Z ∈ FB i, H.term Z)‖ ≤
          farRate r₀ b (L / n) m T := by
    intro i U hU hUs v hv
    have h1 : Disjoint FR (FH i) := disjoint_left.mpr fun Z h h' =>
      (mem_filter.mp h').2.1 ((mem_filter.mp h).2 i)
    have h5 : #(Λ i) ≤ (6 * (L / n) + 1) ^ 2 := by
      have h6 : DiamLE (Λ i) (3 * (L / n)) := ((tile_diamLE hn _).thicken w).mono (by omega)
      exact (EvoAux.card_le_of_diamLE h6).trans_eq (by ring)
    rw [← sum_union h1]
    refine (WeightedEvolution.norm_commutator_perimeter_le H (Λ := Λ i)
      (fun Z hZ => hF' Z (mem_filter.mp hZ).1) (fun Z hZ => (mem_filter.mp hZ).2.1) h5
      (fun Z hZ => hfar Z (mem_filter.mp hZ).1 i (mem_filter.mp hZ).2.2) hU hUs
      (hv.trans ht)).trans_eq ?_
    rw [farRate]; push_cast; ring
  have hmain := norm_dev_evo_le (C := C) (Λ := Λ) (P := P) hCΛ hΛ (R := ∑ Z ∈ FR, H.term Z) (O := O)
    (B := fun i => ∑ Z ∈ FB i, H.term Z) (Hin := fun i => ∑ Z ∈ FH i, H.term Z) (hherm _)
    (fun i => hherm _) (fun i => hherm _) ?_ ?_ ?_ ?_ ?_ ?_ (ε := fun _ => farRate r₀ b (L / n) m T)
    (fun _ => hε0) (t := t) hcomm
  · rw [WeightedEvolution.dev_eq_univ, hsplit]
    refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [altBound, prod_const, card_univ, Fintype.card_coe]
    have h1 : 2 * farRate r₀ b (L / n) m T * |t| ≤ 2 * farRate r₀ b (L / n) m T * T :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
      (sub_le_sub_right (Real.exp_le_exp.mpr h1) 1) _
  · -- the exterior terms
    refine SupportedOn.sum fun Z hZ => (H.support Z).compl_of_disjoint ?_
    rw [disjoint_biUnion_right]
    exact fun i _ => (mem_filter.mp hZ).2 i
  · refine hO.compl_of_disjoint ?_
    rw [disjoint_biUnion_right]
    exact fun i _ => (hS₀ i i.2).symm
  · -- the perimeter terms
    intro i
    refine SupportedOn.sum fun Z hZ => (H.support Z).compl_of_disjoint ?_
    obtain ⟨hZF, hZd, hZΛ⟩ := mem_filter.mp hZ
    rw [disjoint_union_right, disjoint_biUnion_right, disjoint_biUnion_right]
    refine ⟨fun j _ => ?_, fun j hj => hone Z hZF i j (ne_of_mem_erase hj).symm hZd⟩
    rcases eq_or_ne j i with rfl | hji
    · refine disjoint_left.mpr fun x hx hx' => ?_
      have := hfar Z hZF j hZΛ x hx x hx'
      rw [Site.dist_self] at this
      exact Nat.not_lt_zero _ this
    · exact (hone Z hZF i j hji.symm hZd).mono_right (hCΛ j)
  · exact fun i => SupportedOn.sum fun Z hZ => (H.support Z).mono (mem_filter.mp hZ).2.2
  · exact fun i j => disjoint_compl_right.mono_left fun x hx =>
      mem_union_left _ (mem_biUnion.mpr ⟨j, mem_univ j, hx⟩)
  · exact fun i j hij => disjoint_compl_right.mono_left fun x hx =>
      mem_union_right _ (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hij.symm, mem_univ j⟩, hx⟩)

end Torus

/-! ### Assembly -/

namespace WeightedEvolution

theorem supportedOn_evo {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Z : Finset V} {H X : Op V q}
    (hH : SupportedOn Z H) (hX : SupportedOn Z X) (t : ℝ) : SupportedOn Z (evo H t X) :=
  ((hH.smul _).exp.mul hX).mul (hH.smul _).exp

theorem dev_sub {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [DecidableEq I]
    (C : I → Finset V) (J : Finset I) (A B : Op V q) : dev C J (A - B) = dev C J A - dev C J B := by
  induction J using Finset.induction_on with
  | empty => rw [dev_empty, dev_empty, dev_empty, map_sub]
  | insert i J hi ih =>
    rw [dev_insert C hi, dev_insert C hi, dev_insert C hi, ih, map_sub]
    abel

end WeightedEvolution

section Assembly
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ}

/-- The cells that meet `W`. -/
def cellsMeeting (L : ℕ) [NeZero L] (n : ℕ) (W : Finset (Site L)) : Finset (Fin n × Fin n) :=
  {i | ¬ Disjoint (tileCell L n i) W}

/-- The cells whose `w`-neighborhoods meet `S₀`. -/
def nearCells (L : ℕ) [NeZero L] (n w : ℕ) (S₀ : Finset (Site L)) : Finset (Fin n × Fin n) :=
  {i | ¬ Disjoint (thicken (tileCell L n i) w) S₀}

/-- A set is covered by the cells that meet it. -/
theorem subset_biUnion_cellsMeeting {n : ℕ} (hn : 1 ≤ n) (W : Finset (Site L)) :
    W ⊆ (cellsMeeting L n W).biUnion (tileCell L n) := fun x hx => by
  have h : x ∈ tileCell L n (⟨arcIdx n x.1, arcIdx_lt hn x.1⟩, ⟨arcIdx n x.2, arcIdx_lt hn x.2⟩) :=
    mem_tile_self n x
  exact mem_biUnion.mpr ⟨_, (mem_filter_univ _).mpr (not_disjoint_iff.mpr ⟨x, h, hx⟩), h⟩

/-- A set meets at most as many cells as it has sites. -/
theorem card_cellsMeeting_le (n : ℕ) (W : Finset (Site L)) : #(cellsMeeting L n W) ≤ #W := by
  have h : ∀ i ∈ cellsMeeting L n W, ∃ x ∈ W, x ∈ tileCell L n i := fun i hi => by
    obtain ⟨x, hx, hxW⟩ := not_disjoint_iff.mp ((mem_filter_univ i).mp hi)
    exact ⟨x, hxW, hx⟩
  choose! f hf hfc using h
  refine card_le_card_of_injOn f hf fun i hi j hj hij => ?_
  by_contra hne
  exact disjoint_left.mp (tileCell_disjoint hne) (hfc i hi) (hij ▸ hfc j hj)

/-- At most nine cells are near a set whose diameter is at most half the side. -/
theorem card_nearCells_le {n w : ℕ} (hwρ : 2 * w < L / n) {S₀ : Finset (Site L)}
    (hS₀ : DiamLE S₀ (L / n / 2)) : #(nearCells L n w S₀) ≤ 9 := by
  have hn : 1 ≤ n := (Nat.div_pos_iff.mp (Nat.zero_lt_of_lt hwρ)).1
  have h1 := card_tiles_meeting_le hn (w := L / n) (by omega) le_rfl hS₀ w
  rw [Nat.div_eq_of_lt (by omega), add_zero, one_pow, mul_one] at h1
  refine (card_le_card_of_injOn (fun i : Fin n × Fin n => ((i.1 : ℕ), (i.2 : ℕ))) (fun i hi => ?_)
    fun i _ j _ hij => ?_).trans h1
  · obtain ⟨y, hy, hyS⟩ := not_disjoint_iff.mp ((mem_filter_univ i).mp hi)
    obtain ⟨x, hx, hxy⟩ := mem_thicken.mp hy
    exact mem_filter.mpr ⟨mem_tileIndices.mpr ⟨i.1.2, i.2.2⟩, x, hx, y, hyS, by rwa [Site.dist_comm]⟩
  · exact Prod.ext (Fin.ext (congrArg Prod.fst hij)) (Fin.ext (congrArg Prod.snd hij))

/-- Any set of cells contains a sixteenth of its cells that are away from `S₀` and pairwise farther apart
than the side. -/
theorem WeightedEvolution.exists_far_cells {n : ℕ} (hn : 1 ≤ n) (w : ℕ) (S₀ : Finset (Site L))
    (S : Finset (Fin n × Fin n)) : ∃ J ⊆ S, #(S \ nearCells L n w S₀) ≤ 16 * #J ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ tileCell L n i, ∀ y ∈ tileCell L n j, L / n < Site.dist x y) ∧
      ∀ i ∈ J, Disjoint (thicken (tileCell L n i) w) S₀ := by
  let color : Fin n × Fin n → Fin (2 * (1 + 1)) × Fin (2 * (1 + 1)) := fun i => tileColor 1 n (i.1, i.2)
  set S' := S \ nearCells L n w S₀ with hS'
  obtain ⟨c, hc⟩ := Finite.exists_max fun c => #{i ∈ S' | color i = c}
  refine ⟨{i ∈ S' | color i = c}, (filter_subset _ _).trans sdiff_subset, ?_, ?_, fun i hi => ?_⟩
  · calc #S' = ∑ c', #{i ∈ S' | color i = c'} := card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      _ ≤ ∑ _c' : Fin (2 * (1 + 1)) × Fin (2 * (1 + 1)), #{i ∈ S' | color i = c} :=
          sum_le_sum fun c' _ => hc c'
      _ = 16 * #{i ∈ S' | color i = c} := by simp
  · intro i hi j hj hij x hx y hy
    have h1 : color i = color j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have hx' : tileIdx n x = ((i.1 : ℕ), (i.2 : ℕ)) := mem_tile.mp hx
    have hy' : tileIdx n y = ((j.1 : ℕ), (j.2 : ℕ)) := mem_tile.mp hy
    have h2 := lt_dist_of_tileColor (j := 1) hn (x := x) (y := y) (by
      rw [hx', hy']
      exact fun e => hij (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))))
      (by rw [hx', hy']; exact h1)
    rwa [one_mul] at h2
  · have h1 := (mem_sdiff.mp (mem_filter.mp hi).1).2
    by_contra h2
    exact h1 ((mem_filter_univ i).mpr h2)

/-- The evolution of an operator stays in a region that contains all terms. -/
theorem Interaction.supportedOn_evo (H : Interaction L q r₀ b) {F : Finset (Finset (Site L))}
    {W S₀ : Finset (Site L)} (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hSW : S₀ ⊆ W) {O : Op (Site L) q}
    (hO : SupportedOn S₀ O) (t : ℝ) : SupportedOn W (evo (∑ Z ∈ F, H.term Z) t O) := by
  refine WeightedEvolution.supportedOn_evo (SupportedOn.sum fun Z hZ => ?_) (hO.mono hSW) t
  by_cases h0 : H.term Z = 0
  · rw [h0]; exact supportedOn_zero W
  · exact (H.support Z).mono (hF Z hZ h0)

/-- **The weighted norm of an evolved local operator.** Let `O` be supported on a set `S₀` of diameter at
most half the side `ρ = L / n` of the cells, and let the terms in `F` and `S₀` lie in a region `W` that
is covered by the cells in `K`. If the error `ε = farRate r₀ b ρ m T` of one far cell is so small that
`e^{2 ε T} - 1 ≤ ζ^16`, the norm that charges `e^κ` for every cell grows at most by the factor
`(1 + 2 e^κ)^9 (1 + 2 e^κ ζ)^|K|` up to time `T`. The number of colors of the tiles is `16`. -/
theorem Interaction.wnorm_evo_le (H : Interaction L q r₀ b) {F : Finset (Finset (Site L))}
    {n m w : ℕ} (hw : (m + 1) * r₀ ≤ w) (hwρ : 2 * w + r₀ < L / n) {W S₀ : Finset (Site L)}
    (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hSW : S₀ ⊆ W) (hS₀ : DiamLE S₀ (L / n / 2))
    {K : Finset (Fin n × Fin n)} (hK : W ⊆ K.biUnion (tileCell L n)) {O : Op (Site L) q}
    (hO : SupportedOn S₀ O) {κ : ℝ} (hκ : 0 ≤ κ) {t T ζ : ℝ} (ht : |t| ≤ T) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hζ : Real.exp (2 * farRate r₀ b (L / n) m T * T) - 1 ≤ ζ ^ 16) :
    (cellWeight (tileCell L n) hκ).wnorm (evo (∑ Z ∈ F, H.term Z) t O) ≤
      (1 + 2 * Real.exp κ) ^ 9 * (1 + 2 * Real.exp κ * ζ) ^ #K * ‖O‖ := by
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg H
  have hn : 1 ≤ n := (Nat.div_pos_iff.mp (Nat.zero_lt_of_lt hwρ)).1
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hz : 0 ≤ Real.exp (2 * farRate r₀ b (L / n) m T * T) - 1 := sub_nonneg.mpr
    (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two (farRate_nonneg hb r₀ _ m hT)) hT))
  have hE := Real.exp_pos κ
  have h1 := wnorm_le_of_dev (N := nearCells L n w S₀) (fun i j h => tileCell_disjoint h) hκ
    (H.supportedOn_evo hF hSW hO t) hK hz hζ0 hζ1 hζ (norm_nonneg O) fun S _ => by
      obtain ⟨J, hJS, hc, hJ1, hJ2⟩ := WeightedEvolution.exists_far_cells hn w S₀ S
      exact ⟨J, hJS, hc, H.norm_dev_far_le F hw hwρ hJ1 hJ2 hO ht⟩
  refine h1.trans ?_
  have h2 := card_nearCells_le (by omega : 2 * w < L / n) hS₀
  gcongr
  linarith

/-- **The weighted norm of the difference of two evolutions.** If the difference has norm at most
`η ‖O‖` and `e^{2 ε T} - 1 ≤ ζ^32`, the bound of `wnorm_evo_le` gains the factor `2 √η`. -/
theorem Interaction.wnorm_evo_sub_le (H H' : Interaction L q r₀ b) {F F' : Finset (Finset (Site L))}
    {n m w : ℕ} (hw : (m + 1) * r₀ ≤ w) (hwρ : 2 * w + r₀ < L / n) {W S₀ : Finset (Site L)}
    (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hF' : ∀ Z ∈ F', H'.term Z ≠ 0 → Z ⊆ W) (hSW : S₀ ⊆ W)
    (hS₀ : DiamLE S₀ (L / n / 2)) {K : Finset (Fin n × Fin n)} (hK : W ⊆ K.biUnion (tileCell L n))
    {O : Op (Site L) q} (hO : SupportedOn S₀ O) {κ : ℝ} (hκ : 0 ≤ κ) {t T ζ η : ℝ} (ht : |t| ≤ T)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hζ : Real.exp (2 * farRate r₀ b (L / n) m T * T) - 1 ≤ ζ ^ 32) (hη : 0 ≤ η)
    (hd : ‖evo (∑ Z ∈ F, H.term Z) t O - evo (∑ Z ∈ F', H'.term Z) t O‖ ≤ η * ‖O‖) :
    (cellWeight (tileCell L n) hκ).wnorm
        (evo (∑ Z ∈ F, H.term Z) t O - evo (∑ Z ∈ F', H'.term Z) t O) ≤
      2 * √η * (1 + 2 * Real.exp κ) ^ 9 * (1 + 2 * Real.exp κ * ζ) ^ #K * ‖O‖ := by
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg H
  have hn : 1 ≤ n := (Nat.div_pos_iff.mp (Nat.zero_lt_of_lt hwρ)).1
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hz : 0 ≤ Real.exp (2 * farRate r₀ b (L / n) m T * T) - 1 := sub_nonneg.mpr
    (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two (farRate_nonneg hb r₀ _ m hT)) hT))
  have hE := Real.exp_pos κ
  have h1 := wnorm_le_of_dev_of_small (Kc := 16) (N := nearCells L n w S₀)
    (fun i j h => tileCell_disjoint h) hκ
    ((H.supportedOn_evo hF hSW hO t).sub (H'.supportedOn_evo hF' hSW hO t)) hK hz hζ0 hζ1
    (hζ.trans_eq (pow_mul ζ 2 16)) (B := 2 * ‖O‖) (by positivity) hη (hd.trans (mul_le_mul_of_nonneg_left
      (by linarith [norm_nonneg O]) hη)) fun S _ => by
      obtain ⟨J, hJS, hc, hJ1, hJ2⟩ := WeightedEvolution.exists_far_cells hn w S₀ S
      refine ⟨J, hJS, hc, ?_⟩
      rw [WeightedEvolution.dev_sub]
      have h2 := H.norm_dev_far_le F hw hwρ hJ1 hJ2 hO ht
      have h3 := H'.norm_dev_far_le F' hw hwρ hJ1 hJ2 hO ht
      exact (norm_sub_le _ _).trans ((add_le_add h2 h3).trans_eq (by ring))
  refine h1.trans ?_
  have h2 := card_nearCells_le (by omega : 2 * w < L / n) hS₀
  calc √η * (1 + 2 * Real.exp κ) ^ #(nearCells L n w S₀) * (1 + 2 * Real.exp κ * ζ) ^ #K * (2 * ‖O‖)
      ≤ √η * (1 + 2 * Real.exp κ) ^ 9 * (1 + 2 * Real.exp κ * ζ) ^ #K * (2 * ‖O‖) := by
        gcongr
        linarith
    _ = _ := by ring

/-- A crude bound for all times. -/
theorem Interaction.wnorm_evo_le_exp (H : Interaction L q r₀ b) {F : Finset (Finset (Site L))} {n : ℕ}
    {W S₀ : Finset (Site L)} (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hSW : S₀ ⊆ W)
    {K : Finset (Fin n × Fin n)} (hK : W ⊆ K.biUnion (tileCell L n)) {O : Op (Site L) q}
    (hO : SupportedOn S₀ O) {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) :
    (cellWeight (tileCell L n) hκ).wnorm (evo (∑ Z ∈ F, H.term Z) t O) ≤ Real.exp (κ * #K) * ‖O‖ := by
  have hherm : (∑ Z ∈ F, H.term Z).IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]; exact sum_congr rfl fun Z _ => (H.hermitian Z).eq
  have h1 := (cellWeight (tileCell L n) hκ).wnorm_le_of_supported
    ((H.supportedOn_evo hF hSW hO t).mono hK)
  rw [norm_evo hherm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (cellWeight_biUnion_le (fun i j h => tileCell_disjoint h) hκ K) (norm_nonneg O))

end Assembly

/-! ### Choice of the parameters -/

/-- The constant `C₁` in the lower bound on the side of a cell. It depends only on the range. -/
def evoSideConst (r₀ : ℕ) : ℝ := 10 * (r₀ + 1) * (8 * (2 * r₀ + 1) ^ 2 + 280 * (r₀ + 1) + 100)

theorem one_le_evoSideConst (r₀ : ℕ) : 1 ≤ evoSideConst r₀ := by
  have h : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg r₀
  unfold evoSideConst
  nlinarith [sq_nonneg (2 * (r₀ : ℝ) + 1), mul_nonneg h (sq_nonneg (2 * (r₀ : ℝ) + 1))]

namespace WeightedEvolution

theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]; nlinarith

/-- For a large side there is a margin such that the error of a far cell is tiny. -/
theorem exists_margin {r₀ : ℕ} {b κ T N₀ : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hT : 1 ≤ T) (hN₀ : 1 ≤ N₀)
    {ρ : ℕ} (hρ : evoSideConst r₀ * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ ρ) :
    ∃ m : ℕ, 2 * ((m + 1) * r₀) + r₀ < ρ ∧ Real.exp (2 * farRate r₀ b ρ m T * T) - 1 ≤
      Real.exp (-(2 + κ + Real.log N₀)) ^ 32 := by
  have hlN : 0 ≤ Real.log N₀ := Real.log_nonneg hN₀
  have hlT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hbT : 0 ≤ b * T := mul_nonneg hb (by linarith)
  have hr0 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg r₀
  set r : ℝ := (r₀ : ℝ) + 1 with hr
  have hr1 : 1 ≤ r := by linarith
  set c : ℝ := (2 * (r₀ : ℝ) + 1) ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  -- `y = ρ / (10 r)` measures the side in units of the range
  set y : ℝ := (ρ : ℝ) / (10 * r) with hy
  have hρy : (ρ : ℝ) = 10 * r * y := by rw [hy]; field_simp
  have hy1 : 8 * c * (b * T) + 280 * r + 100 * (1 + κ + Real.log N₀) ≤ y := by
    have h1 : (8 * c + 280 * r + 100) * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ y := by
      rw [hy, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) hρ
      rw [evoSideConst]; ring
    refine le_trans ?_ h1
    have h2 : 0 ≤ 8 * c * (1 + κ + Real.log N₀ + Real.log T) := by positivity
    have h3 : 0 ≤ 280 * r * (b * T + κ + Real.log N₀ + Real.log T) := by positivity
    have h4 : 0 ≤ 100 * (b * T + Real.log T) := by positivity
    linarith
  have hy100 : 100 ≤ y := by
    have h2 : 0 ≤ 8 * c * (b * T) + 280 * r + 100 * (κ + Real.log N₀) := by positivity
    linarith
  have hρ5 : 5 * (r₀ + 1) ≤ ρ := by
    have : (5 * r : ℝ) ≤ ρ := by rw [hρy]; nlinarith
    rw [hr] at this
    exact_mod_cast this
  set M : ℕ := ρ / (5 * (r₀ + 1)) with hM
  have hM1 : 1 ≤ M := (Nat.one_le_div_iff (by omega)).mpr hρ5
  have hM2 : M * (5 * (r₀ + 1)) ≤ ρ := Nat.div_mul_le_self _ _
  have hM3 : 2 * y ≤ M + 1 := by
    have h1 : ρ < M * (5 * (r₀ + 1)) + 5 * (r₀ + 1) := Nat.lt_div_mul_add (by omega)
    have h2 : (ρ : ℝ) < M * (5 * r) + 5 * r := by rw [hr]; exact_mod_cast h1
    rw [hρy] at h2
    have h3 : 5 * r * (2 * y) < 5 * r * (M + 1) := by linarith
    exact (lt_of_mul_lt_mul_left h3 (by positivity)).le
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = M := ⟨M - 1, by omega⟩
  refine ⟨m, ?_, ?_⟩
  · rw [hm]
    have h1 : M * r₀ ≤ M * (r₀ + 1) := Nat.mul_le_mul_left M (Nat.le_succ r₀)
    have h2 : r₀ + 1 ≤ M * (r₀ + 1) := Nat.le_mul_of_pos_left _ hM1
    have h3 : M * (5 * (r₀ + 1)) = 5 * (M * (r₀ + 1)) := by ring
    omega
  -- the exponent
  set A : ℝ := 2 * c * b * T with hA
  have hA0 : 0 ≤ A := by positivity
  have e1 : 2 * farRate r₀ b ρ m T * T = 2 * A * (6 * ρ + 1) ^ 2 * (A ^ M / M.factorial) := by
    rw [farRate, hm, hA, hc]; ring
  have b1 : A ^ M / M.factorial ≤ Real.exp (1 - 2 * y + 3 * A) := by
    refine (EvoAux.pow_div_factorial_le_decay hA0 hM1 1).trans ?_
    have h1 : Real.exp (Real.exp 1 * A) ≤ Real.exp (3 * A) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hA0)
    calc Real.exp (-1 * M) * (Real.exp (Real.exp 1 * A) - 1)
        ≤ Real.exp (1 - 2 * y) * Real.exp (3 * A) := by
          refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (by linarith) ?_ (Real.exp_pos _).le
          exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
      _ = _ := (Real.exp_add _ _).symm
  have b2 : (6 * (ρ : ℝ) + 1) ^ 2 ≤ Real.exp (280 * r + y) := by
    have h1 : 6 * (ρ : ℝ) + 1 ≤ 140 * r * Real.exp (y / 2) := by
      have h2 := Real.add_one_le_exp (y / 2)
      have h3 : 140 * r * (y / 2) ≤ 140 * r * Real.exp (y / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : 1 ≤ 10 * r * y := by nlinarith
      rw [hρy]; linarith
    have h2 : 140 * r ≤ Real.exp (140 * r) := by linarith [Real.add_one_le_exp (140 * r)]
    calc (6 * (ρ : ℝ) + 1) ^ 2 ≤ (Real.exp (140 * r) * Real.exp (y / 2)) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) (h1.trans ?_) 2
          exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have b3 : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  set X := 2 * farRate r₀ b ρ m T * T with hX
  have hX0 : 0 ≤ X := by rw [e1]; positivity
  have b4 : X ≤ 2 * Real.exp (-99 - 100 * (κ + Real.log N₀)) := by
    rw [e1]
    calc 2 * A * (6 * ρ + 1) ^ 2 * (A ^ M / M.factorial)
        ≤ 2 * Real.exp A * Real.exp (280 * r + y) * Real.exp (1 - 2 * y + 3 * A) := by gcongr
      _ = 2 * Real.exp (A + (280 * r + y) + (1 - 2 * y + 3 * A)) := by
          rw [Real.exp_add (A + (280 * r + y)), Real.exp_add A]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
          have h1 : 4 * A = 8 * c * (b * T) := by rw [hA]; ring
          linarith
  have b5 : 4 * Real.exp (-99 - 100 * (κ + Real.log N₀)) ≤
      Real.exp (-(2 + κ + Real.log N₀)) ^ 32 := by
    calc 4 * Real.exp (-99 - 100 * (κ + Real.log N₀))
        ≤ Real.exp 2 * Real.exp (-99 - 100 * (κ + Real.log N₀)) :=
          mul_le_mul_of_nonneg_right four_le_exp_two (Real.exp_pos _).le
      _ = Real.exp (2 + (-99 - 100 * (κ + Real.log N₀))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((32 : ℕ) * -(2 + κ + Real.log N₀)) := by
          refine Real.exp_le_exp.mpr ?_
          push_cast
          linarith
      _ = _ := Real.exp_nat_mul _ _
  have b6 : Real.exp (-(2 + κ + Real.log N₀)) ^ 32 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  have b7 := Real.abs_exp_sub_one_le (x := X) (by rw [abs_of_nonneg hX0]; linarith)
  rw [abs_of_nonneg hX0] at b7
  linarith [le_abs_self (Real.exp X - 1)]

/-- With this choice the factor for the number of cells is at most two. -/
theorem one_add_pow_le_two {κ N₀ : ℝ} (hN₀ : 1 ≤ N₀) {k : ℕ} (hk : (k : ℝ) ≤ N₀) :
    (1 + 2 * Real.exp κ * Real.exp (-(2 + κ + Real.log N₀))) ^ k ≤ 2 := by
  have hN : 0 < N₀ := by linarith
  have e : 2 * Real.exp κ * Real.exp (-(2 + κ + Real.log N₀)) = 2 * Real.exp (-2) / N₀ := by
    rw [show -(2 + κ + Real.log N₀) = -2 + (-κ + -Real.log N₀) by ring, Real.exp_add, Real.exp_add,
      Real.exp_neg κ, Real.exp_neg (Real.log N₀), Real.exp_log hN]
    have := Real.exp_pos κ
    field_simp
  have h1 : Real.exp (-2) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) four_le_exp_two
  have h0 := Real.exp_pos (-2)
  set x := 2 * Real.exp (-2) / N₀ with hx
  have hx0 : 0 ≤ x := by positivity
  have h2 : (k : ℝ) * x ≤ 1 / 2 := by
    calc (k : ℝ) * x ≤ N₀ * x := mul_le_mul_of_nonneg_right hk hx0
      _ = 2 * Real.exp (-2) := by rw [hx]; field_simp
      _ ≤ _ := by linarith
  rw [e]
  have h3 : 0 ≤ (k : ℝ) * x := by positivity
  have h4 := Real.abs_exp_sub_one_le (x := (k : ℝ) * x) (by rw [abs_of_nonneg h3]; linarith)
  rw [abs_of_nonneg h3] at h4
  calc (1 + x) ^ k ≤ Real.exp x ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k
    _ = Real.exp (k * x) := (Real.exp_nat_mul _ _).symm
    _ ≤ 2 := by linarith [le_abs_self (Real.exp (k * x) - 1)]

end WeightedEvolution

/-- The side is at least twice the range. -/
theorem WeightedEvolution.two_mul_range_le {r₀ : ℕ} {b κ T N₀ : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ)
    (hT : 1 ≤ T) (hN₀ : 1 ≤ N₀) {ρ : ℕ}
    (hρ : evoSideConst r₀ * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ ρ) : 2 * r₀ ≤ ρ := by
  obtain ⟨m, hm, -⟩ := WeightedEvolution.exists_margin hb hκ hT hN₀ hρ
  have : r₀ ≤ (m + 1) * r₀ := Nat.le_mul_of_pos_left r₀ (Nat.succ_pos m)
  omega

section Constants
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ}

/-- **Evolved local operators have bounded weighted norm.** Let the terms in `F` and the support `S₀` of
`O` lie in a region `W` covered by at most `N₀` cells of side `ρ = L / n`. If `ρ` is at least
`C₁ (1 + b T + κ + log N₀ + log T)` with `C₁ = evoSideConst r₀`, the norm that charges `e^κ` for every cell
grows at most by the factor `2 (1 + 2 e^κ)^9` up to time `T`. -/
theorem Interaction.wnorm_evo_le_const (H : Interaction L q r₀ b) {F : Finset (Finset (Site L))}
    {n : ℕ} {W S₀ : Finset (Site L)} (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hSW : S₀ ⊆ W)
    (hS₀ : DiamLE S₀ (L / n / 2)) {K : Finset (Fin n × Fin n)} (hK : W ⊆ K.biUnion (tileCell L n))
    {N₀ : ℝ} (hN₀ : 1 ≤ N₀) (hKN : (#K : ℝ) ≤ N₀) {O : Op (Site L) q} (hO : SupportedOn S₀ O) {κ : ℝ}
    (hκ : 0 ≤ κ) {T : ℝ} (hT : 1 ≤ T)
    (hρ : evoSideConst r₀ * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ (L / n : ℕ)) {t : ℝ}
    (ht : |t| ≤ T) :
    (cellWeight (tileCell L n) hκ).wnorm (evo (∑ Z ∈ F, H.term Z) t O) ≤
      2 * (1 + 2 * Real.exp κ) ^ 9 * ‖O‖ := by
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg H
  obtain ⟨m, hm, hz⟩ := WeightedEvolution.exists_margin hb hκ hT hN₀ hρ
  have hlN : 0 ≤ Real.log N₀ := Real.log_nonneg hN₀
  set ζ := Real.exp (-(2 + κ + Real.log N₀)) with hζ
  have hζ0 : 0 ≤ ζ := (Real.exp_pos _).le
  have hζ1 : ζ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hz' : ζ ^ 32 ≤ ζ ^ 16 := pow_le_pow_of_le_one hζ0 hζ1 (by norm_num)
  have h1 := H.wnorm_evo_le le_rfl hm hF hSW hS₀ hK hO hκ ht hζ0 hζ1 (hz.trans hz')
  have h2 := WeightedEvolution.one_add_pow_le_two (κ := κ) hN₀ hKN
  have hE := Real.exp_pos κ
  calc _ ≤ (1 + 2 * Real.exp κ) ^ 9 * (1 + 2 * Real.exp κ * ζ) ^ #K * ‖O‖ := h1
    _ ≤ (1 + 2 * Real.exp κ) ^ 9 * 2 * ‖O‖ := by gcongr
    _ = _ := by ring

/-- **Differences of evolutions.** In the setting of `wnorm_evo_le_const`, if the difference of two
evolutions of `O` has norm at most `η ‖O‖`, its weighted norm is at most `4 √η (1 + 2 e^κ)^9 ‖O‖`. -/
theorem Interaction.wnorm_evo_sub_le_const (H H' : Interaction L q r₀ b)
    {F F' : Finset (Finset (Site L))} {n : ℕ} {W S₀ : Finset (Site L)}
    (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hF' : ∀ Z ∈ F', H'.term Z ≠ 0 → Z ⊆ W) (hSW : S₀ ⊆ W)
    (hS₀ : DiamLE S₀ (L / n / 2)) {K : Finset (Fin n × Fin n)} (hK : W ⊆ K.biUnion (tileCell L n))
    {N₀ : ℝ} (hN₀ : 1 ≤ N₀) (hKN : (#K : ℝ) ≤ N₀) {O : Op (Site L) q} (hO : SupportedOn S₀ O) {κ : ℝ}
    (hκ : 0 ≤ κ) {T : ℝ} (hT : 1 ≤ T)
    (hρ : evoSideConst r₀ * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ (L / n : ℕ)) {t : ℝ}
    (ht : |t| ≤ T) {η : ℝ} (hη : 0 ≤ η)
    (hd : ‖evo (∑ Z ∈ F, H.term Z) t O - evo (∑ Z ∈ F', H'.term Z) t O‖ ≤ η * ‖O‖) :
    (cellWeight (tileCell L n) hκ).wnorm
        (evo (∑ Z ∈ F, H.term Z) t O - evo (∑ Z ∈ F', H'.term Z) t O) ≤
      4 * √η * (1 + 2 * Real.exp κ) ^ 9 * ‖O‖ := by
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg H
  obtain ⟨m, hm, hz⟩ := WeightedEvolution.exists_margin hb hκ hT hN₀ hρ
  have hlN : 0 ≤ Real.log N₀ := Real.log_nonneg hN₀
  set ζ := Real.exp (-(2 + κ + Real.log N₀)) with hζ
  have hζ0 : 0 ≤ ζ := (Real.exp_pos _).le
  have hζ1 : ζ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 := H.wnorm_evo_sub_le H' le_rfl hm hF hF' hSW hS₀ hK hO hκ ht hζ0 hζ1 hz hη hd
  have h2 := WeightedEvolution.one_add_pow_le_two (κ := κ) hN₀ hKN
  have hE := Real.exp_pos κ
  calc _ ≤ 2 * √η * (1 + 2 * Real.exp κ) ^ 9 * (1 + 2 * Real.exp κ * ζ) ^ #K * ‖O‖ := h1
    _ ≤ 2 * √η * (1 + 2 * Real.exp κ) ^ 9 * 2 * ‖O‖ := by gcongr
    _ = _ := by ring

end Constants

/-! ### Restorations -/

/-- The constant `c₂` for one restoration. It depends only on `κ`. -/
def stepWeightConst (κ : ℝ) : ℝ := flowConst * (2 * (1 + 2 * Real.exp κ) ^ 9 + 1)

theorem stepWeightConst_nonneg (κ : ℝ) : 0 ≤ stepWeightConst κ :=
  mul_nonneg flowConst_nonneg (by have := Real.exp_pos κ; positivity)

/-- A real time after which the kernels beat the crude bound `e^{κ N₀}`. -/
def stepTime (κ N₀ : ℝ) : ℝ := Real.log (10 * (κ * N₀ + 2)) + 1

theorem one_le_stepTime {κ N₀ : ℝ} (hκ : 0 ≤ κ) (hN₀ : 0 ≤ N₀) : 1 ≤ stepTime κ N₀ := by
  have h : 0 ≤ κ * N₀ := mul_nonneg hκ hN₀
  have := Real.log_nonneg (x := 10 * (κ * N₀ + 2)) (by linarith)
  unfold stepTime; linarith

theorem le_exp_stepTime {κ N₀ : ℝ} (hκ : 0 ≤ κ) (hN₀ : 0 ≤ N₀) :
    5 * (κ * N₀) ≤ Real.exp (stepTime κ N₀) := by
  have h : 0 ≤ κ * N₀ := mul_nonneg hκ hN₀
  have h1 : Real.exp (Real.log (10 * (κ * N₀ + 2))) ≤ Real.exp (stepTime κ N₀) :=
    Real.exp_le_exp.mpr (by unfold stepTime; linarith)
  rw [Real.exp_log (by linarith)] at h1
  linarith

section Steps
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ}

theorem WeightedEvolution.isHermitian_sum (H : Interaction L q r₀ b) (F : Finset (Finset (Site L))) :
    (∑ Z ∈ F, H.term Z).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]; exact sum_congr rfl fun Z _ => (H.hermitian Z).eq

/-- **A generator in the weighted norm.** Besides the lower bound on the side of a cell, the time `T`
has to be so large that `e^T ≥ 5 κ N₀`. -/
theorem Interaction.wnorm_flowGen_le (H : Interaction L q r₀ b) {F : Finset (Finset (Site L))}
    {n : ℕ} {W S₀ : Finset (Site L)} (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hSW : S₀ ⊆ W)
    (hS₀ : DiamLE S₀ (L / n / 2)) {K : Finset (Fin n × Fin n)} (hK : W ⊆ K.biUnion (tileCell L n))
    {N₀ : ℝ} (hN₀ : 1 ≤ N₀) (hKN : (#K : ℝ) ≤ N₀) {P : Op (Site L) q} (hP : SupportedOn S₀ P) {κ : ℝ}
    (hκ : 0 ≤ κ) {T : ℝ} (hT : 1 ≤ T) (hT' : 5 * (κ * N₀) ≤ Real.exp T)
    (hρ : evoSideConst r₀ * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ (L / n : ℕ)) {ν : ℝ → ℂ}
    (hν : RapidKernel ν) :
    (cellWeight (tileCell L n) hκ).matNorm q (flowGen ν (∑ Z ∈ F, H.term Z) P) ≤ stepWeightConst κ * ‖P‖ := by
  have hE := Real.exp_pos κ
  have h1 := ((cellWeight (tileCell L n) hκ).matNorm q).flowGen_le hν
    (WeightedEvolution.isHermitian_sum H F) P (T := T) (δ := 2 * (1 + 2 * Real.exp κ) ^ 9 * ‖P‖)
    (M := Real.exp (κ * N₀) * ‖P‖) (by linarith) (by positivity) (by positivity)
    (fun t ht => H.wnorm_evo_le_const hF hSW hS₀ hK hN₀ hKN hP hκ hT hρ ht)
    (fun t => (H.wnorm_evo_le_exp hF hSW hK hP hκ t).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hKN hκ)) (norm_nonneg P)))
  refine h1.trans ?_
  have h2 : Real.exp (κ * N₀) * Real.exp (-(1 / 5) * Real.exp T) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  rw [stepWeightConst, mul_assoc flowConst]
  refine mul_le_mul_of_nonneg_left ?_ flowConst_nonneg
  calc 2 * (1 + 2 * Real.exp κ) ^ 9 * ‖P‖ + Real.exp (κ * N₀) * ‖P‖ * Real.exp (-(1 / 5) * Real.exp T)
      = 2 * (1 + 2 * Real.exp κ) ^ 9 * ‖P‖ +
          Real.exp (κ * N₀) * Real.exp (-(1 / 5) * Real.exp T) * ‖P‖ := by ring
    _ ≤ 2 * (1 + 2 * Real.exp κ) ^ 9 * ‖P‖ + 1 * ‖P‖ := by gcongr
    _ = _ := by ring

/-- **The difference of two generators in the weighted norm.** If the two evolutions of the slope differ
by at most `η ‖P‖` up to time `T`, the generators differ by `O(√η + e^{κ N₀ - e^T / 5}) ‖P‖`. -/
theorem Interaction.wnorm_flowGen_sub_le (H H' : Interaction L q r₀ b)
    {F F' : Finset (Finset (Site L))} {n : ℕ} {W S₀ : Finset (Site L)}
    (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hF' : ∀ Z ∈ F', H'.term Z ≠ 0 → Z ⊆ W) (hSW : S₀ ⊆ W)
    (hS₀ : DiamLE S₀ (L / n / 2)) {K : Finset (Fin n × Fin n)} (hK : W ⊆ K.biUnion (tileCell L n))
    {N₀ : ℝ} (hN₀ : 1 ≤ N₀) (hKN : (#K : ℝ) ≤ N₀) {P : Op (Site L) q} (hP : SupportedOn S₀ P) {κ : ℝ}
    (hκ : 0 ≤ κ) {T : ℝ} (hT : 1 ≤ T)
    (hρ : evoSideConst r₀ * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ (L / n : ℕ)) {ν : ℝ → ℂ}
    (hν : RapidKernel ν) {η : ℝ} (hη : 0 ≤ η)
    (hd : ∀ t, |t| ≤ T →
      ‖evo (∑ Z ∈ F, H.term Z) t P - evo (∑ Z ∈ F', H'.term Z) t P‖ ≤ η * ‖P‖) :
    (cellWeight (tileCell L n) hκ).matNorm q
        (flowGen ν (∑ Z ∈ F, H.term Z) P - flowGen ν (∑ Z ∈ F', H'.term Z) P) ≤
      flowConst * (4 * √η * (1 + 2 * Real.exp κ) ^ 9 +
        2 * Real.exp (κ * N₀ - 1 / 5 * Real.exp T)) * ‖P‖ := by
  have hE := Real.exp_pos κ
  have hcrude : ∀ t, (cellWeight (tileCell L n) hκ).matNorm q
      (evo (∑ Z ∈ F, H.term Z) t P - evo (∑ Z ∈ F', H'.term Z) t P) ≤
        2 * Real.exp (κ * N₀) * ‖P‖ := fun t => by
    have h1 := H.wnorm_evo_le_exp hF hSW hK hP hκ t
    have h2 := H'.wnorm_evo_le_exp hF' hSW hK hP hκ t
    have h3 : Real.exp (κ * #K) * ‖P‖ ≤ Real.exp (κ * N₀) * ‖P‖ := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hKN hκ)) (norm_nonneg P)
    refine (((cellWeight (tileCell L n) hκ).matNorm q).sub_le _ _).trans ?_
    rw [SupportWeight.matNorm_apply, SupportWeight.matNorm_apply]
    linarith
  have h1 := ((cellWeight (tileCell L n) hκ).matNorm q).flowGen_sub_le hν
    (WeightedEvolution.isHermitian_sum H F) (WeightedEvolution.isHermitian_sum H' F') P (T := T)
    (δ := 4 * √η * (1 + 2 * Real.exp κ) ^ 9 * ‖P‖) (M := 2 * Real.exp (κ * N₀) * ‖P‖) (by linarith)
    (by positivity) (by positivity) 1 1
    (fun t ht => by
      rw [Matrix.one_mul, Matrix.mul_one]
      exact H.wnorm_evo_sub_le_const H' hF hF' hSW hS₀ hK hN₀ hKN hP hκ hT hρ ht hη (hd t ht))
    (fun t => by rw [Matrix.one_mul, Matrix.mul_one]; exact hcrude t)
  rw [Matrix.one_mul, Matrix.mul_one] at h1
  refine h1.trans_eq ?_
  rw [show κ * N₀ - 1 / 5 * Real.exp T = κ * N₀ + -(1 / 5) * Real.exp T by ring, Real.exp_add]
  ring

/-- The interaction in which only the term `Z₀` is multiplied by `w`. -/
def Interaction.partly (H : Interaction L q r₀ b) (Z₀ : Finset (Site L)) {w : ℝ} (hw : |w| ≤ 1) :
    Interaction L q r₀ b :=
  H.rescale (fun Z => if Z = Z₀ then w else 1) fun Z => by
    beta_reduce; split_ifs; exacts [hw, abs_one.le]

/-- During a restoration the Hamiltonian is a sum of rescaled terms. -/
theorem Interaction.sum_partly (H : Interaction L q r₀ b) {F : Finset (Finset (Site L))}
    {Z₀ : Finset (Site L)} (hZ₀ : Z₀ ∉ F) {w : ℝ} (hw : |w| ≤ 1) :
    ∑ Z ∈ insert Z₀ F, (H.partly Z₀ hw).term Z = ∑ Z ∈ F, H.term Z + (w : ℂ) • H.term Z₀ := by
  rw [sum_insert hZ₀, add_comm]
  congr 1
  · refine sum_congr rfl fun Z hZ => ?_
    have hne : Z ≠ Z₀ := by rintro rfl; exact hZ₀ hZ
    rw [Interaction.partly, Interaction.rescale_term, if_neg hne, Complex.ofReal_one, one_smul]
  · rw [Interaction.partly, Interaction.rescale_term, if_pos rfl]

theorem Interaction.partly_support (H : Interaction L q r₀ b) {F : Finset (Finset (Site L))}
    {Z₀ W : Finset (Site L)} (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) {w : ℝ} (hw : |w| ≤ 1) :
    ∀ Z ∈ F, (H.partly Z₀ hw).term Z ≠ 0 → Z ⊆ W := fun Z hZ h =>
  hF Z hZ fun h0 => h (by rw [Interaction.partly, Interaction.rescale_term, h0, smul_zero])

/-- A term acts on a set of diameter at most half the side of a cell. -/
theorem WeightedEvolution.exists_slope_support (H : Interaction L q r₀ b) {Z₀ W : Finset (Site L)}
    (hW : H.term Z₀ ≠ 0 → Z₀ ⊆ W) {ρ : ℕ} (hρ : 2 * r₀ ≤ ρ) :
    ∃ S₀ ⊆ W, DiamLE S₀ (ρ / 2) ∧ SupportedOn S₀ (H.term Z₀) := by
  by_cases h0 : H.term Z₀ = 0
  · exact ⟨∅, empty_subset W, diamLE_empty _, by rw [h0]; exact supportedOn_zero ∅⟩
  · exact ⟨Z₀, hW h0, (H.range Z₀ h0).mono (by omega), H.support Z₀⟩

/-- The generators of the restoration of one term `H.term Z₀` are bounded in the weighted norm. -/
theorem Interaction.wnorm_stepGen_le (H : Interaction L q r₀ b) {F : Finset (Finset (Site L))}
    {Z₀ : Finset (Site L)} (hZ₀ : Z₀ ∉ F) {n : ℕ} {W : Finset (Site L)}
    (hF : ∀ Z ∈ insert Z₀ F, H.term Z ≠ 0 → Z ⊆ W) {K : Finset (Fin n × Fin n)}
    (hK : W ⊆ K.biUnion (tileCell L n)) {N₀ : ℝ} (hN₀ : 1 ≤ N₀) (hKN : (#K : ℝ) ≤ N₀) {κ : ℝ} (hκ : 0 ≤ κ)
    {T : ℝ} (hT : 1 ≤ T) (hT' : 5 * (κ * N₀) ≤ Real.exp T)
    (hρ : evoSideConst r₀ * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ (L / n : ℕ)) {ν : ℝ → ℂ}
    (hν : RapidKernel ν) {w : ℝ} (hw : |w| ≤ 1) :
    (cellWeight (tileCell L n) hκ).matNorm q (stepGen ν (∑ Z ∈ F, H.term Z) (H.term Z₀) w) ≤
      stepWeightConst κ * ‖H.term Z₀‖ := by
  obtain ⟨S₀, hSW, hS₀, hP⟩ := WeightedEvolution.exists_slope_support H (hF Z₀ (mem_insert_self Z₀ F))
    (WeightedEvolution.two_mul_range_le (WeightedEvolution.strength_nonneg H) hκ hT hN₀ hρ)
  rw [stepGen, ← H.sum_partly hZ₀ hw]
  exact (H.partly Z₀ hw).wnorm_flowGen_le (H.partly_support hF hw) hSW hS₀ hK hN₀ hKN hP hκ hT hT' hρ hν

/-- **The difference of two generators during a restoration.** The Hamiltonians are the sums over `F` and
`F'` together with the partly restored term. This is the input of `MatNorm.propagator_le`, Eq. (250). -/
theorem Interaction.wnorm_stepGen_sub_le (H : Interaction L q r₀ b) {F F' : Finset (Finset (Site L))}
    {Z₀ : Finset (Site L)} (hZ₀ : Z₀ ∉ F) (hZ₀' : Z₀ ∉ F') {n : ℕ} {W : Finset (Site L)}
    (hF : ∀ Z ∈ insert Z₀ F, H.term Z ≠ 0 → Z ⊆ W) (hF' : ∀ Z ∈ insert Z₀ F', H.term Z ≠ 0 → Z ⊆ W)
    {K : Finset (Fin n × Fin n)} (hK : W ⊆ K.biUnion (tileCell L n)) {N₀ : ℝ} (hN₀ : 1 ≤ N₀)
    (hKN : (#K : ℝ) ≤ N₀) {κ : ℝ} (hκ : 0 ≤ κ) {T : ℝ} (hT : 1 ≤ T)
    (hρ : evoSideConst r₀ * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ (L / n : ℕ)) {ν : ℝ → ℂ}
    (hν : RapidKernel ν) {w : ℝ} (hw : |w| ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (hd : ∀ t, |t| ≤ T → ‖evo (∑ Z ∈ F, H.term Z + (w : ℂ) • H.term Z₀) t (H.term Z₀) -
      evo (∑ Z ∈ F', H.term Z + (w : ℂ) • H.term Z₀) t (H.term Z₀)‖ ≤ η * ‖H.term Z₀‖) :
    (cellWeight (tileCell L n) hκ).matNorm q (stepGen ν (∑ Z ∈ F, H.term Z) (H.term Z₀) w -
        stepGen ν (∑ Z ∈ F', H.term Z) (H.term Z₀) w) ≤
      flowConst * (4 * √η * (1 + 2 * Real.exp κ) ^ 9 +
        2 * Real.exp (κ * N₀ - 1 / 5 * Real.exp T)) * ‖H.term Z₀‖ := by
  obtain ⟨S₀, hSW, hS₀, hP⟩ := WeightedEvolution.exists_slope_support H (hF Z₀ (mem_insert_self Z₀ F))
    (WeightedEvolution.two_mul_range_le (WeightedEvolution.strength_nonneg H) hκ hT hN₀ hρ)
  simp only [stepGen, ← H.sum_partly hZ₀ hw, ← H.sum_partly hZ₀' hw] at hd ⊢
  exact (H.partly Z₀ hw).wnorm_flowGen_sub_le (H.partly Z₀ hw) (H.partly_support hF hw)
    (H.partly_support hF' hw) hSW hS₀ hK hN₀ hKN hP hκ hT hρ hν hη hd

/-- **One restoration in the weighted norm.** The propagators of the restoration of one term `H.term Z₀`
and their inverses have weighted norm at most `exp (c₂ ‖H.term Z₀‖)`, with `c₂ = stepWeightConst κ`. They are
within `exp (c₂ ‖H.term Z₀‖) - 1` of the identity. -/
theorem Interaction.wnorm_prop_stepGen_le (H : Interaction L q r₀ b) {F : Finset (Finset (Site L))}
    {Z₀ : Finset (Site L)} (hZ₀ : Z₀ ∉ F) {n : ℕ} {W : Finset (Site L)}
    (hF : ∀ Z ∈ insert Z₀ F, H.term Z ≠ 0 → Z ⊆ W) {K : Finset (Fin n × Fin n)}
    (hK : W ⊆ K.biUnion (tileCell L n)) {N₀ : ℝ} (hN₀ : 1 ≤ N₀) (hKN : (#K : ℝ) ≤ N₀) {κ : ℝ} (hκ : 0 ≤ κ)
    {T : ℝ} (hT : 1 ≤ T) (hT' : 5 * (κ * N₀) ≤ Real.exp T)
    (hρ : evoSideConst r₀ * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ (L / n : ℕ)) {ν : ℝ → ℂ}
    (hν : RapidKernel ν) :
    let p := (cellWeight (tileCell L n) hκ).matNorm q
    let A := stepGen ν (∑ Z ∈ F, H.term Z) (H.term Z₀)
    let c := stepWeightConst κ * ‖H.term Z₀‖
    p (prop A 1) ≤ Real.exp c ∧ p (propInv A 1) ≤ Real.exp c ∧
      p (prop A 1 - 1) ≤ Real.exp c - 1 ∧ p (propInv A 1 - 1) ≤ Real.exp c - 1 := by
  intro p A c
  have hA : Continuous A :=
    continuous_stepGen hν (WeightedEvolution.isHermitian_sum H F) (H.hermitian Z₀)
  have hc : 0 ≤ c := mul_nonneg (stepWeightConst_nonneg κ) (norm_nonneg _)
  have h : ∀ s ∈ Set.Icc (0 : ℝ) 1, p (A s) ≤ c := fun s hs =>
    H.wnorm_stepGen_le hZ₀ hF hK hN₀ hKN hκ hT hT' hρ hν (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  exact ⟨p.prop_le hA hc h, p.propInv_le hA hc h, p.prop_sub_one_le hA hc h,
    p.propInv_sub_one_le hA hc h⟩

/-- **The right factor of one restoration in the weighted norm**, Eq. (89). If the side `ρ = L / n` of
the cells is at least `C₁ (1 + b T + κ + log N₀ + log T)` with `T = log (10 (κ N₀ + 2)) + 1`, then
`stepV K P` and its inverse have weighted norm at most `exp (c₂ ‖P‖)`. Here `K` is the sum of the terms in
`F`, `P = H.term Z₀` is another term, and all of them act in a region covered by at most `N₀` cells. -/
theorem Interaction.wnorm_stepV_le (H : Interaction L q r₀ b) {F : Finset (Finset (Site L))}
    {Z₀ : Finset (Site L)} (hZ₀ : Z₀ ∉ F) {n : ℕ} {W : Finset (Site L)}
    (hF : ∀ Z ∈ insert Z₀ F, H.term Z ≠ 0 → Z ⊆ W) {K : Finset (Fin n × Fin n)}
    (hK : W ⊆ K.biUnion (tileCell L n)) {N₀ : ℝ} (hN₀ : 1 ≤ N₀) (hKN : (#K : ℝ) ≤ N₀) {κ : ℝ} (hκ : 0 ≤ κ)
    (hρ : evoSideConst r₀ * (1 + b * stepTime κ N₀ + κ + Real.log N₀ + Real.log (stepTime κ N₀)) ≤
      (L / n : ℕ)) :
    (cellWeight (tileCell L n) hκ).matNorm q (stepV (∑ Z ∈ F, H.term Z) (H.term Z₀)) ≤
        Real.exp (stepWeightConst κ * ‖H.term Z₀‖) ∧
      (cellWeight (tileCell L n) hκ).matNorm q (stepVi (∑ Z ∈ F, H.term Z) (H.term Z₀)) ≤
        Real.exp (stepWeightConst κ * ‖H.term Z₀‖) := by
  have hN : 0 ≤ N₀ := by linarith
  have h := H.wnorm_prop_stepGen_le hZ₀ hF hK hN₀ hKN hκ (one_le_stepTime hκ hN) (le_exp_stepTime hκ hN)
    hρ rapid_F
  exact ⟨h.1, h.2.1⟩

end Steps

end GibbsDepth
