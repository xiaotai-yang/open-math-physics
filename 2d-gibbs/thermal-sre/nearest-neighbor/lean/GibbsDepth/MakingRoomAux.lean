import GibbsDepth.ScaleForm
import GibbsDepth.LocalStability
import GibbsDepth.TorusGeometry

/-!
# Tools for Lemma 25 and Section 17.4

* `MakingRoom.optCost`: the least logarithmic cost of a gate, and the cost of the gates of a list with
  `LocalCost` in a cone, `MakingRoom.LocalCost.sum_hit_le`.
* `MakingRoom.noisy_resolution`: **Lemma 25**, Eqs. (418)-(421). The exact resolution of `V Vᴴ` stays
  exact after the noise of Eq. (418) on every input, if every branch is multiplied on the left by
  `V K_z V⁻¹`, a product of one weak gate per site.
* `MakingRoom.exists_relayer`: lists of commuting gates with bounded overlaps, sorted into disjoint
  layers of weak gates with lengths and centers.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

namespace MakingRoom

/-! ### Costs -/

section Cost
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The least logarithmic cost of a gate. -/
def optCost (g : Gate V q) : ℝ := Real.log (max (max ‖g.op‖ ‖g.inv‖) 1)

theorem optCost_nonneg (g : Gate V q) : 0 ≤ optCost g :=
  Real.log_nonneg (le_max_right _ _)

theorem costLE_optCost (g : Gate V q) : g.CostLE (optCost g) := by
  have h : 0 < max (max ‖g.op‖ ‖g.inv‖) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [Gate.CostLE, optCost, Real.exp_log h]
  exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩

theorem optCost_le {g : Gate V q} {b : ℝ} (h : g.CostLE b) (hb : 0 ≤ b) : optCost g ≤ b := by
  rw [optCost, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
  exact max_le (max_le h.1 h.2) (Real.one_le_exp hb)

theorem optCost_symm (g : Gate V q) : optCost g.symm = optCost g := by
  simp only [optCost, Gate.symm, max_comm ‖g.inv‖ ‖g.op‖]

/-- A sum over a filter is at most the sum over two filters that cover it. -/
theorem sum_filter_le_add {α : Type*} (l : List α) (P P₁ P₂ : α → Prop) [DecidablePred P]
    [DecidablePred P₁] [DecidablePred P₂] (f : α → ℝ) (hf : ∀ a ∈ l, 0 ≤ f a)
    (h : ∀ a ∈ l, P a → P₁ a ∨ P₂ a) :
    ((l.filter fun a => P a).map f).sum ≤
      ((l.filter fun a => P₁ a).map f).sum + ((l.filter fun a => P₂ a).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
      fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := hf a List.mem_cons_self
    have ha' := h a List.mem_cons_self
    by_cases h1 : P a <;> by_cases h2 : P₁ a <;> by_cases h3 : P₂ a <;>
      simp [h1, h2, h3] at ih ha' ⊢ <;> linarith

variable {L : ℕ} [NeZero L]

/-- The cost function of a list with `LocalCost`, summed over the gates that meet a set `W`, is at
most `#W K`. -/
theorem LocalCost.exists_cost {ρ : ℕ} {K : ℝ} {l : List (Gate (Site L) q)} (h : LocalCost ρ K l) :
    ∃ κ : Gate (Site L) q → ℝ, (∀ g ∈ l, 0 ≤ κ g ∧ g.CostLE (κ g)) ∧ 0 ≤ K ∧
      ∀ W : Finset (Site L), ((l.filter fun g => ¬ Disjoint g.supp W).map κ).sum ≤ #W * K := by
  obtain ⟨κ, hκ, hK⟩ := h.cost
  have h0 : 0 ≤ K := by
    have := hK ∅ (fun x hx => absurd hx (notMem_empty x))
    simpa using this
  refine ⟨κ, hκ, h0, fun W => ?_⟩
  induction W using Finset.induction_on with
  | empty => simp
  | insert x W hx ih =>
    have h1 := hK {x} (fun a ha b hb => by
      rw [mem_singleton] at ha hb; subst ha hb; rw [Site.dist_self]; exact Nat.zero_le _)
    have h2 := sum_filter_le_add l (fun g => ¬ Disjoint g.supp (insert x W))
      (fun g => ¬ Disjoint g.supp {x}) (fun g => ¬ Disjoint g.supp W) κ (fun g hg => (hκ g hg).1)
      fun g _ hg => by
        simp only at hg ⊢
        rw [disjoint_insert_right, not_and_or, not_not] at hg
        rcases hg with hg | hg
        · exact Or.inl (by rwa [disjoint_singleton_right, not_not])
        · exact Or.inr hg
    rw [card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

/-- The cost of the gates in a cone of a list with `LocalCost`. -/
theorem LocalCost.sum_hit_le {ρ : ℕ} {K : ℝ} {l : List (Gate (Site L) q)} (h : LocalCost ρ K l)
    {Z W : Finset (Site L)} (hW : cone l Z ⊆ W) : ((hit l Z).map optCost).sum ≤ #W * K := by
  obtain ⟨κ, hκ, -, hK⟩ := LocalCost.exists_cost h
  refine le_trans (List.sum_le_sum fun g hg => ?_) ((GibbsDepth.sum_hit_le
    (fun g hg => (hκ g hg).1) hW).trans (hK W))
  have hg' := mem_of_mem_hit hg
  exact optCost_le (hκ g hg').2 (hκ g hg').1

/-- The same for the list read from its last gate. -/
theorem LocalCost.sum_hit_reverse_le {ρ : ℕ} {K : ℝ} {l : List (Gate (Site L) q)}
    (h : LocalCost ρ K l) {Z W : Finset (Site L)} (hW : cone l.reverse Z ⊆ W) :
    ((hit l.reverse Z).map optCost).sum ≤ #W * K := by
  obtain ⟨κ, hκ, -, hK⟩ := LocalCost.exists_cost h
  have hκ' : ∀ g ∈ l.reverse, 0 ≤ κ g := fun g hg => (hκ g (List.mem_reverse.mp hg)).1
  refine le_trans (List.sum_le_sum fun g hg => ?_) ((GibbsDepth.sum_hit_le hκ' hW).trans ?_)
  · have hg' := List.mem_reverse.mp (mem_of_mem_hit hg)
    exact optCost_le (hκ g hg').2 (hκ g hg').1
  · rw [List.filter_reverse, List.map_reverse, List.sum_reverse]
    exact hK W

end Cost


/-! ### The noise of Eq. (418) and its products -/

section Noise
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- The product matrix `K_z` is a product of one weak gate per site. -/
theorem exists_noiseGates {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 6) (z : V → NoiseIndex q) :
    ∃ n : V → Gate V q, (∀ x, (n x).supp = {x}) ∧ (∀ x, (n x).size ≤ 9 * t) ∧
      noiseAll t z = gprod ((univ : Finset V).toList.map n) := by
  have hJ := fun x : V => exists_inv_noiseOn h0 h1 {x} z
  choose J _ hJ1 _ hJ3 using hJ
  refine ⟨fun x => Gate.ofMulEqOne {x} (noiseOn t {x} z) (J x)
    (LocalStability.supportedOn_noiseOn t {x} z) (hJ1 x), fun x => rfl, fun x => ?_, ?_⟩
  · have h2 := norm_noiseOn_sub_one_le h0 (by linarith) {x} z
    have h3 := hJ3 x
    rw [card_singleton, pow_one] at h2 h3
    change ‖noiseOn t {x} z - 1‖ + ‖J x - 1‖ ≤ 9 * t
    linarith
  · rw [noiseAll_eq_prod t z ((univ : Finset V).toList.map fun x => ({x} : Finset V))
      (List.Pairwise.map _ (fun a b hab => disjoint_singleton.mpr hab) (nodup_toList univ))
      fun x => ⟨{x}, List.mem_map.mpr ⟨x, mem_toList.mpr (mem_univ x), rfl⟩, mem_singleton_self x⟩,
      gprod, List.map_map, List.map_map]
    rfl

omit [NeZero q] in
/-- The noise of Eq. (418) turns the input of a branch into the noisy input. -/
theorem inputNoise_inputDens [NeZero q] (δ : ℝ) (w : Word V q) (R : Finset V) :
    inputNoise δ (inputDens w R) = productOp (noisyDens δ w R) := by
  rw [inputDens, inputNoise_productOp]
  congr 1
  funext x
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  by_cases hx : x ∈ R
  · simp only [hx, if_true, noisyDens, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    rw [inv_mul_cancel₀ hq, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  · simp only [hx, if_false, noisyDens, trace_single_eq_same]
    congr 1
    push_cast
    rw [mul_one_div]

end Noise

/-! ### Lemma 25 -/

section Resolution
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q]

/-- **Lemma 25 (making room for perturbations)**, Eqs. (418)-(421). Let `V Vᴴ` have an exact resolution
into branches `G_z P_z G_zᴴ`, where `V` is a list with `LocalCost`. Apply the noise of Eq. (418) to every
input. If the noise is weak compared with `t^{2s}`, the resolution stays exact once every branch is
multiplied on the left by a product `V K V⁻¹` of one weak gate per site, with positive weights. The gate at
`x` is `V K_x V⁻¹`, on the cone of `x`, and has size at most `9 t e^{2 (2ρ + 1)² K}`. -/
theorem noisy_resolution {k₁ y ρ : ℕ} {K η δ t : ℝ} {lV : List (Gate (Site L) q)}
    (hV : LocalCost ρ K lV) (hB : BranchSum k₁ y η (gprod lV * (gprod lV)ᴴ))
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 6) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hsmall : (stabilityConst q / t ^ 2) ^ ((2 * (k₁ * y + ρ) + 1) ^ 2) *
      (2 * Real.exp (4 * ((((2 * (k₁ * y + ρ) + 1) ^ 2 : ℕ) : ℝ) * K +
        ((k₁ * (2 * (k₁ * y) + 1) ^ 2 : ℕ) : ℝ) * max η 0)) * (δ / (1 - δ))) ≤
        1 / (1000 * ((max 2 ((4 * (k₁ * y + ρ) + 1) ^ 2) : ℕ) : ℝ))) :
    ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (G : Z → List (List (Gate (Site L) q)))
      (w : Z → Word (Site L) q) (R : Z → Finset (Site L)) (n : Z → Site L → Gate (Site L) q),
      (∀ z, 0 ≤ c z) ∧ (∀ z, IsBranch k₁ y η (G z)) ∧ (∀ z x, ∃ r ∈ R z, Site.dist x r ≤ y) ∧
      (∀ z x, (n z x).supp ⊆ nbhd {x} ρ) ∧
      (∀ z x, (n z x).size ≤ 9 * t * Real.exp (2 * ((((2 * ρ + 1) ^ 2 : ℕ) : ℝ) * K))) ∧
      (∀ z x x', x ≠ x' → Commute (n z x).op (n z x').op) ∧
      gprod lV * (gprod lV)ᴴ = ∑ z, (c z : ℂ) •
        ((gprod ((univ : Finset (Site L)).toList.map (n z)) * gprod (G z).flatten) *
          productOp (noisyDens δ (w z) (R z)) *
          (gprod ((univ : Finset (Site L)).toList.map (n z)) * gprod (G z).flatten)ᴴ) := by
  obtain ⟨κ, _, c, G, w, R, hc, hG, hR, hsum⟩ := hB
  obtain ⟨-, -, hK0, -⟩ := LocalCost.exists_cost hV
  set ρ₂ := k₁ * y + ρ with hρ₂
  -- the branch products seen from the input of `V`
  set ℓ : κ → List (Gate (Site L) q) := fun z => lV.reverse.map Gate.symm ++ (G z).flatten with hℓ
  have hℓ1 : ∀ z, gprod (ℓ z) = ginv lV * gprod (G z).flatten := fun z => by
    rw [hℓ, gprod_append, ← ginv_eq_gprod]
  have hsum' : ∑ z, (c z : ℂ) • (gprod (ℓ z) * inputDens (w z) (R z) * (gprod (ℓ z))ᴴ) = 1 := by
    have h1 : ginv lV * (gprod lV * (gprod lV)ᴴ) * (ginv lV)ᴴ = 1 := by
      rw [← Matrix.mul_assoc, ginv_mul_gprod, Matrix.one_mul, ← conjTranspose_mul, ginv_mul_gprod,
        conjTranspose_one]
    rw [hsum, Matrix.mul_sum, Matrix.sum_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hℓ1, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hrev : ∀ z, (ℓ z).reverse = (G z).flatten.reverse ++ lV.map Gate.symm := fun z => by
    rw [hℓ, List.reverse_append, List.map_reverse, List.reverse_reverse]
  have hcone0 : ∀ z x, cone (G z).flatten.reverse {x} ⊆ nbhd {x} (k₁ * y) := fun z x =>
    (hG z).1.cone_reverse_subset_nbhd {x}
  have hcone1 : ∀ z x, cone lV (cone (G z).flatten.reverse {x}) ⊆ nbhd {x} ρ₂ := fun z x => by
    refine (hV.cone_subset _).trans ?_
    rw [hρ₂, ← nbhd_nbhd]
    exact nbhd_mono (hcone0 z x) le_rfl
  have hcone : ∀ z x, cone (ℓ z).reverse {x} ⊆ nbhd {x} ρ₂ := fun z x => by
    rw [hrev, cone_append, cone_map_of_supp_eq Gate.symm (fun _ => rfl)]
    exact hcone1 z x
  -- the factors of `R_z` in the cone of a site and off the site
  set Gx : κ → Site L → Op (Site L) q := fun z x => gprod (hit (ℓ z).reverse {x}).reverse with hGx
  set G'x : κ → Site L → Op (Site L) q := fun z x => ginv (hit (ℓ z).reverse {x}).reverse
    with hG'x
  set Fx : κ → Site L → Op (Site L) q := fun z x => G'x z x * gprod (ℓ z) with hFx
  have hsupp : ∀ z x, ∀ g ∈ (hit (ℓ z).reverse {x}).reverse, g.supp ⊆ nbhd {x} ρ₂ :=
    fun z x g hg => (supp_subset_cone (List.mem_reverse.mp hg)).trans (hcone z x)
  have hF : ∀ z x, SupportedOn {x}ᶜ (Fx z x) := fun z x => by
    obtain ⟨m, -, hm, -, he⟩ := gprod_eq_hit_reverse_mul (ℓ z) {x}
    have e : Fx z x = gprod m := by
      simp only [hFx, hG'x]
      rw [he, ginv_mul_gprod_mul]
    rw [e]
    exact supportedOn_gprod fun g hg => subset_compl_iff_disjoint_right.mpr (hm g hg)
  -- the cost of the gates in the cone
  have hS : ∀ z x, ((hit (ℓ z).reverse {x}).map optCost).sum ≤
      (((2 * ρ₂ + 1) ^ 2 : ℕ) : ℝ) * K + ((k₁ * (2 * (k₁ * y) + 1) ^ 2 : ℕ) : ℝ) * max η 0 := by
    intro z x
    rw [hrev, hit_append, hit_map_of_supp_eq Gate.symm (fun _ => rfl), List.map_append,
      List.sum_append, List.map_map]
    have e : (optCost ∘ Gate.symm : Gate (Site L) q → ℝ) = optCost := funext optCost_symm
    rw [e, add_comm]
    refine add_le_add ?_ ?_
    · refine (LocalCost.sum_hit_le hV (hcone1 z x)).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_nbhd_singleton_le x ρ₂)) hK0
    · have h1 : ∀ g ∈ hit (G z).flatten.reverse {x}, optCost g ≤ max η 0 := fun g hg => by
        have hg' := List.mem_reverse.mp (mem_of_mem_hit hg)
        exact optCost_le (Gate.costLE_of_isUnitary_or_size_le (((hG z).2 g hg').imp_right
          fun h => h.trans (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
      have h2 := List.sum_le_card_nsmul _ _ fun a ha => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
        exact h1 g hg
      rw [List.length_map, nsmul_eq_mul] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (le_max_right _ _))
      have h3 := (hG z).1.reverse.length_hit_le {x}
      rw [← List.reverse_flatten, card_singleton, one_mul] at h3
      exact_mod_cast h3
  obtain ⟨wt, hwt, heq⟩ := noise_restored (cone := fun _ x => nbhd {x} ρ₂) (G := Gx) (G' := G'x)
    (F := Fx) ht0 (by linarith) hδ0 hδ1 hsum'
    (fun z x => mem_nbhd_singleton.mpr (by rw [Site.dist_self]; exact Nat.zero_le _))
    (fun z x => supportedOn_gprod (hsupp z x))
    (fun z x => supportedOn_ginv (hsupp z x))
    (fun z x => ginv_mul_gprod _) hF
    (fun z x => by simp only [hFx, hG'x, hGx]; rw [gprod_mul_ginv_mul])
    (fun z x => by
      have h1 := norm_gprod_le_exp (fun g (_ : g ∈ (hit (ℓ z).reverse {x}).reverse) =>
        costLE_optCost g)
      have h2 := norm_ginv_le_exp (fun g (_ : g ∈ (hit (ℓ z).reverse {x}).reverse) =>
        costLE_optCost g)
      rw [List.map_reverse, List.sum_reverse] at h1 h2
      have h3 := Real.exp_le_exp.mpr (hS z x)
      have h4 : ‖Gx z x‖ ^ 2 * ‖G'x z x‖ ^ 2 ≤ Real.exp ((hit (ℓ z).reverse {x}).map optCost).sum ^ 2 *
          Real.exp ((hit (ℓ z).reverse {x}).map optCost).sum ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
          (by positivity) (by positivity)
      refine h4.trans ?_
      rw [← pow_add, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have h5 := hS z x
      push_cast at h5 ⊢
      linarith)
    (fun z x => card_nbhd_singleton_le x ρ₂) (le_max_left _ _)
    (fun z x => by
      refine le_trans (card_le_card fun x' hx' => ?_) ((card_nbhd_singleton_le x (ρ₂ + ρ₂)).trans
        (le_trans (by ring_nf; exact le_rfl) (le_max_right _ _)))
      rw [mem_filter] at hx'
      have h1 := hx'.2
      rw [disjoint_nbhd_nbhd, disjoint_singleton_left, not_not, mem_nbhd_singleton] at h1
      rw [mem_nbhd_singleton, Site.dist_comm]
      exact h1)
    hsmall
  -- the noise gates
  have hn := fun z : Site L → NoiseIndex q => exists_noiseGates ht0.le ht1 z
  choose n₀ hn₀s hn₀size hn₀prod using hn
  refine ⟨κ × (Site L → NoiseIndex q), inferInstance, fun p => c p.1 * wt p.1 p.2, fun p => G p.1,
    fun p => w p.1, fun p => R p.1, fun p x => Gate.push lV (n₀ p.2 x),
    fun p => mul_nonneg (hc p.1) (hwt p.1 p.2).le, fun p => hG p.1, fun p => hR p.1,
    fun p x => ?_, fun p x => ?_, fun p x x' hxx' => ?_, ?_⟩
  · rw [Gate.push_supp, hn₀s]
    exact hV.cone_reverse_subset {x}
  · refine (Gate.size_push_le (c := optCost) fun g _ => costLE_optCost g).trans ?_
    rw [hn₀s]
    refine mul_le_mul (hn₀size p.2 x) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine (LocalCost.sum_hit_reverse_le hV (hV.cone_reverse_subset {x})).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_nbhd_singleton_le x ρ)) hK0
  · refine Gate.commute_push (Gate.commute ?_) lV
    rw [hn₀s, hn₀s]
    exact disjoint_singleton.mpr hxx'
  · have key : ∀ z (u : Site L → NoiseIndex q), gprod lV * (noiseAll t u * (gprod (ℓ z) *
        inputNoise δ (inputDens (w z) (R z)) * (gprod (ℓ z))ᴴ) * (noiseAll t u)ᴴ) * (gprod lV)ᴴ =
        (gprod ((univ : Finset (Site L)).toList.map fun x => Gate.push lV (n₀ u x)) *
          gprod (G z).flatten) * productOp (noisyDens δ (w z) (R z)) *
        (gprod ((univ : Finset (Site L)).toList.map fun x => Gate.push lV (n₀ u x)) *
          gprod (G z).flatten)ᴴ := fun z u => by
      have e : ((univ : Finset (Site L)).toList.map fun x => Gate.push lV (n₀ u x)) =
          ((univ : Finset (Site L)).toList.map (n₀ u)).map (Gate.push lV) := by
        rw [List.map_map]; rfl
      rw [e, gprod_map_push, ← hn₀prod, hℓ1, inputNoise_inputDens]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have h1 : gprod lV * (gprod lV)ᴴ = gprod lV * 1 * (gprod lV)ᴴ := by rw [Matrix.mul_one]
    rw [h1, ← heq, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, key]

end Resolution

/-! ### Disjoint layers of weak gates -/

section Relayer
variable {L : ℕ} {q : ℕ}

/-- A point of a nonempty set, used as the center of a weak gate. -/
def centerOf (S : Finset (Site L)) : Site L := if h : S.Nonempty then h.choose else 0

theorem centerOf_mem {S : Finset (Site L)} (h : S.Nonempty) : centerOf S ∈ S := by
  rw [centerOf, dif_pos h]; exact h.choose_spec

theorem dist_centerOf_le {S : Finset (Site L)} {d : ℕ} (hS : DiamLE S d) {x : Site L} (hx : x ∈ S) :
    Site.dist (centerOf S) x ≤ d := hS _ (centerOf_mem ⟨x, hx⟩) x hx

variable [NeZero L]

/-- A gate with a length and its center. -/
def mkW (len : ℕ) (g : Gate (Site L) q) : WGate L q := ⟨g, len, centerOf g.supp⟩

/-- A list of commuting gates with a common length, a bound on overlaps and on diameters. -/
structure Block (L : ℕ) [NeZero L] (q : ℕ) where
  gates : List (Gate (Site L) q)
  len : ℕ
  deg : ℕ
  diam : ℕ

/-- The gates of a block commute, each support meets at most `deg` supports in the block, and
all diameters are at most `diam`. -/
def Block.Good (b : Block L q) : Prop :=
  b.gates.Pairwise (fun g h => Commute g.op h.op) ∧
    (∀ g ∈ b.gates, b.gates.countP (fun g' => ¬ Disjoint g.supp g'.supp) ≤ b.deg) ∧
    ∀ g ∈ b.gates, DiamLE g.supp b.diam

/-- Disjoint layers of weak gates for one block. -/
theorem exists_block_layers {b : Block L q} (hb : b.Good) :
    ∃ ls : List (List (WGate L q)), ls.length = b.deg + 1 ∧
      (∀ m ∈ ls, (m.Pairwise fun e e' => Disjoint e.gate.supp e'.gate.supp) ∧
        ∀ e ∈ m, e.gate ∈ b.gates ∧ e.len = b.len ∧ e.center = centerOf e.gate.supp) ∧
      (ls.flatten.map WGate.gate).Perm b.gates ∧
      gprod (ls.flatten.map WGate.gate) = gprod b.gates := by
  obtain ⟨hc, hD, -⟩ := hb
  have hD' : ∀ i : Fin b.gates.length, #{j : Fin b.gates.length | j ≠ i ∧
      ¬ Disjoint (b.gates.get i).supp (b.gates.get j).supp} ≤ b.deg := fun i => by
    calc #{j : Fin b.gates.length | j ≠ i ∧ ¬ Disjoint (b.gates.get i).supp (b.gates.get j).supp}
        ≤ #{j : Fin b.gates.length | ¬ Disjoint (b.gates.get i).supp (b.gates.get j).supp} :=
          card_le_card fun j hj => by
            simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.2
      _ = b.gates.countP (fun g' => ¬ Disjoint (b.gates.get i).supp g'.supp) :=
          LocalStability.card_filter_get b.gates (fun g' => ¬ Disjoint (b.gates.get i).supp g'.supp)
      _ ≤ b.deg := hD _ (List.get_mem _ _)
  obtain ⟨ls, h1, h2, h3, h4, -⟩ := exists_layers_of_commute hc hD'
  have e : ∀ m : List (Gate (Site L) q), (m.map (mkW b.len)).map WGate.gate = m := fun m => by
    rw [List.map_map]; exact List.map_id'' (fun _ => rfl) m
  refine ⟨ls.map (List.map (mkW b.len)), by rw [List.length_map]; exact h1, fun m hm => ?_, ?_, ?_⟩
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    refine ⟨List.pairwise_map.mpr (h2 m' hm').1, fun e he => ?_⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    exact ⟨(h2 m' hm').2.subset hg, rfl, rfl⟩
  · rw [← List.map_flatten, e]; exact h3
  · rw [← List.map_flatten, e]; exact h4

/-- The supports of weak gates. -/
abbrev wsupp (e : WGate L q) : Finset (Site L) := e.gate.supp

/-- **Re-layering.** The gates of a list of good blocks, sorted into disjoint layers of weak gates. The
layers of the gates of length at most `w` have total diameter at most the sum over the blocks. -/
theorem exists_relayer (bs : List (Block L q)) (h : ∀ b ∈ bs, b.Good) :
    ∃ lss : List (List (WGate L q)),
      (∀ e ∈ lss.flatten, ∃ b ∈ bs, e.gate ∈ b.gates ∧ e.len = b.len ∧
        e.center = centerOf e.gate.supp) ∧
      gprod (lss.flatten.map WGate.gate) = gprod (bs.flatMap Block.gates) ∧
      (lss.flatten.map WGate.gate).Perm (bs.flatMap Block.gates) ∧
      ∀ w : ℕ, TotalDiamLE wsupp (lss.map (List.filter fun e => e.len ≤ w))
        (bs.map fun b => (b.deg + 1) * if b.len ≤ w then b.diam else 0).sum := by
  induction bs with
  | nil => exact ⟨[], by simp, by simp, by simp, fun w => by simpa using TotalDiamLE.nil wsupp⟩
  | cons b bs ih =>
    obtain ⟨lss, h1, h2, h3, h4⟩ := ih fun b' hb' => h b' (List.mem_cons_of_mem b hb')
    have hb := h b List.mem_cons_self
    obtain ⟨ls, h5, h6, h7, h8⟩ := exists_block_layers hb
    refine ⟨ls ++ lss, fun e he => ?_, ?_, ?_, fun w => ?_⟩
    · rw [List.flatten_append, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨m, hm, hem⟩ := List.mem_flatten.mp he
        exact ⟨b, List.mem_cons_self, (h6 m hm).2 e hem⟩
      · obtain ⟨b', hb', h9⟩ := h1 e he
        exact ⟨b', List.mem_cons_of_mem b hb', h9⟩
    · rw [List.flatten_append, List.map_append, gprod_append, h2, h8, List.flatMap_cons,
        gprod_append]
    · rw [List.flatten_append, List.map_append, List.flatMap_cons]
      exact h7.append h3
    · rw [List.map_append, List.map_cons, List.sum_cons]
      refine TotalDiamLE.append ?_ (h4 w)
      refine TotalDiamLE.of_le (by simp [h5]) fun m hm => ?_
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      refine ⟨(h6 m' hm').1.sublist List.filter_sublist, fun e he => ?_⟩
      obtain ⟨he1, he2⟩ := List.mem_filter.mp he
      obtain ⟨hg, hlen, -⟩ := (h6 m' hm').2 e he1
      rw [if_pos (by rw [← hlen]; simpa using he2)]
      exact hb.2.2 _ hg

end Relayer

/-! ### Moving the unitary frame to the left, Section 17.4 -/

section Frame
variable {L : ℕ} [NeZero L] {q : ℕ}

/-- The `r`-neighborhood of a set of diameter `d` has at most `(2 (d + r) + 1)²` sites. -/
theorem card_nbhd_le_of_diamLE {Z : Finset (Site L)} {d : ℕ} (hZ : DiamLE Z d) (r : ℕ) :
    #(nbhd Z r) ≤ (2 * (d + r) + 1) ^ 2 := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · have h : nbhd (∅ : Finset (Site L)) r = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨y, hy, -⟩ := mem_nbhd.mp hx
      exact notMem_empty y hy
    rw [h, card_empty]; exact Nat.zero_le _
  · refine (card_le_card ?_).trans (card_nbhd_singleton_le z (d + r))
    rw [← nbhd_nbhd]
    exact nbhd_mono (hZ.subset_nbhd_singleton hz) le_rfl

/-- Two conjugated supports meet only if the supports are close. -/
theorem not_disjoint_of_cone {U : List (Gate (Site L) q)} {r : ℕ} (hU : ∀ Z, cone U Z ⊆ nbhd Z r)
    {S S' : Finset (Site L)} (h : ¬ Disjoint (cone U S) (cone U S')) :
    ¬ Disjoint S' (nbhd S (2 * r)) := fun hd => by
  rw [two_mul, ← disjoint_nbhd_nbhd] at hd
  exact h (disjoint_of_subset_left (hU S) (disjoint_of_subset_right (hU S') hd.symm))

/-- A conjugated support meets `A` only if the support is close to `A`. -/
theorem not_disjoint_of_cone' {U : List (Gate (Site L) q)} {r : ℕ} (hU : ∀ Z, cone U Z ⊆ nbhd Z r)
    {S A : Finset (Site L)} (h : ¬ Disjoint (cone U S) A) : ¬ Disjoint S (nbhd A r) := fun hd => by
  rw [← disjoint_nbhd_comm] at hd
  exact h (disjoint_of_subset_left (hU S) hd)

/-- **Section 17.4.** In one branch, put the thermal corrections `T` and the noise gates at the output,
`T (V K V⁻¹) G_z`, and move the unitaries of the branch product `G_z` to the left. All other gates are
conjugated by these unitaries, and are sorted into disjoint layers of weak gates. Each of them is a
conjugated thermal gate, a conjugated noise gate, or a conjugated weak change of the branch. -/
theorem exists_frame {k₁ y ρ p ℓs : ℕ} {η : ℝ} {G : List (List (Gate (Site L) q))}
    (hG : IsBranch k₁ y η G) {n : Site L → Gate (Site L) q} (hn : ∀ x, (n x).supp ⊆ nbhd {x} ρ)
    (hnc : ∀ x x', x ≠ x' → Commute (n x).op (n x').op)
    {D : ℕ → List (List (Gate (Site L) q))} {dT degT lenT : ℕ → ℕ}
    (hDlay : ∀ j < p, ∀ m ∈ D j, DisjointLayer m)
    (hDdiam : ∀ j < p, ∀ g ∈ (D j).flatten, DiamLE g.supp (dT j))
    (hDdeg : ∀ j < p, ∀ g ∈ (D j).flatten,
      (D j).flatten.countP (fun g' => ¬ Disjoint g'.supp (nbhd g.supp (2 * (k₁ * y)))) ≤ degT j) :
    ∃ (us : List (List (Gate (Site L) q))) (lss : List (List (WGate L q))),
      Layered k₁ y us ∧ (∀ g ∈ us.flatten, g.IsUnitary) ∧
      thermalProd p D * (gprod ((univ : Finset (Site L)).toList.map n) * gprod G.flatten) =
        gprod us.flatten * wprod lss.flatten ∧
      (∀ e ∈ lss.flatten, e.center = centerOf e.gate.supp ∧
        ((∃ j < p, ∃ g ∈ (D j).flatten, IsFramed (k₁ * y) e.gate g ∧ e.gate.size = g.size ∧
            e.gate.supp ⊆ nbhd g.supp (k₁ * y) ∧ e.len = lenT j) ∨
          (∃ x, e.gate.size = (n x).size ∧ e.gate.supp ⊆ nbhd {x} (ρ + k₁ * y) ∧ e.len = ℓs) ∨
          (e.gate.size ≤ η ∧ DiamLE e.gate.supp (y + 2 * (k₁ * y) + 2 * (k₁ * y)) ∧ e.len = ℓs))) ∧
      (∀ A : Finset (Site L), (lss.flatten.filter fun e => ¬ Disjoint e.gate.supp A).length ≤
        ∑ j ∈ range p, (D j).flatten.countP (fun g => ¬ Disjoint g.supp (nbhd A (k₁ * y))) +
          #(nbhd A (ρ + k₁ * y)) + k₁ * (#(nbhd A (k₁ * y)) * (2 * (k₁ * y) + 1) ^ 2)) ∧
      ∀ w : ℕ, TotalDiamLE wsupp (lss.map (List.filter fun e => e.len ≤ w))
        (∑ j ∈ range p, (D j).length * ((degT j + 1) *
            if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0) +
          ((2 * (2 * (ρ + k₁ * y)) + 1) ^ 2 + 1) * (2 * (ρ + k₁ * y)) +
          k₁ * (((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 * (2 * (k₁ * y) + 1) ^ 2 + 1) *
            (y + 2 * (k₁ * y) + 2 * (k₁ * y)))) := by
  obtain ⟨ws, us, hGwu, hus, husu, hwsl, hws⟩ := hG.exists_weak_mul_unitary
  set U := us.flatten with hU
  set r := k₁ * y with hr
  set ρ' := ρ + r with hρ'
  have hUc : ∀ Z, cone U Z ⊆ nbhd Z r := hus.cone_subset_nbhd
  have hnU : ∀ x, cone U (n x).supp ⊆ nbhd {x} ρ' := fun x => by
    refine (hUc _).trans ?_
    rw [hρ', ← nbhd_nbhd]
    exact nbhd_mono (hn x) le_rfl
  -- the blocks
  set blkT : ℕ → List (Gate (Site L) q) → Block L q := fun j m =>
    ⟨m.map (Gate.conj U), lenT j, degT j, dT j + 2 * r⟩ with hblkT
  set bT : List (Block L q) := (List.range p).reverse.flatMap fun j => (D j).map (blkT j) with hbT
  set bN : Block L q := ⟨(univ : Finset (Site L)).toList.map (fun x => Gate.conj U (n x)), ℓs,
    (2 * (2 * ρ') + 1) ^ 2, 2 * ρ'⟩ with hbN
  set blkW : List (Gate (Site L) q) → Block L q := fun w => ⟨w.map (Gate.conj U), ℓs,
    (2 * (y + 2 * r + 2 * r) + 1) ^ 2 * (2 * r + 1) ^ 2, y + 2 * r + 2 * r⟩ with hblkW
  set bW : List (Block L q) := ws.map blkW with hbW
  have hgoodT : ∀ j < p, ∀ m ∈ D j, (blkT j m).Good := fun j hj m hm => by
    refine ⟨List.pairwise_map.mpr ((hDlay j hj m hm).imp fun hd => Gate.commute_conj
      (Gate.commute hd) U), fun g' hg' => ?_, fun g' hg' => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      simp only [hblkT]
      rw [List.countP_map]
      refine (List.countP_mono_left fun g'' _ h => ?_).trans
        (((List.sublist_flatten_of_mem hm).countP_le).trans (hDdeg j hj g
          (List.mem_flatten.mpr ⟨m, hm, hg⟩)))
      simp only [Function.comp_apply, Gate.conj_supp, decide_eq_true_eq] at h ⊢
      exact not_disjoint_of_cone hUc h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      exact GateCalculus.diamLE_mono ((hDdiam j hj g (List.mem_flatten.mpr ⟨m, hm, hg⟩)).nbhd r)
        (hUc g.supp) le_rfl
  have hgoodN : bN.Good := by
    refine ⟨List.pairwise_map.mpr ((nodup_toList univ).imp fun hne => Gate.commute_conj
      (hnc _ _ hne) U), fun g' hg' => ?_, fun g' hg' => ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hg'
      simp only [hbN]
      rw [List.countP_map]
      have e := LocalStability.countP_toList (univ : Finset (Site L))
        (fun x' => ¬ Disjoint (Gate.conj U (n x)).supp (Gate.conj U (n x')).supp)
      refine (le_of_eq e).trans ((card_le_card fun x' hx' => ?_).trans
        (card_nbhd_singleton_le x (2 * ρ')))
      have h1 := (mem_filter.mp hx').2
      simp only [Gate.conj_supp] at h1
      have h2 : ¬ Disjoint (nbhd {x} ρ') (nbhd {x'} ρ') := fun hd =>
        h1 (disjoint_of_subset_left (hnU x) (disjoint_of_subset_right (hnU x') hd))
      rw [disjoint_nbhd_nbhd, disjoint_singleton_left, not_not, mem_nbhd_singleton,
        ← two_mul] at h2
      rw [mem_nbhd_singleton, Site.dist_comm]
      exact h2
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hg'
      exact GateCalculus.diamLE_mono (diamLE_nbhd_singleton x ρ') (hnU x) le_rfl
  have hgoodW : ∀ w ∈ ws, (blkW w).Good := fun w hw => by
    obtain ⟨hw1, hw2, hw3⟩ := hws w hw
    refine ⟨List.pairwise_map.mpr (hw1.imp fun hc => Gate.commute_conj hc U), fun g' hg' => ?_,
      fun g' hg' => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      simp only [hblkW]
      rw [List.countP_map]
      refine (List.countP_mono_left (q := fun g'' => ¬ Disjoint g''.supp (nbhd g.supp (2 * r)))
        fun g'' _ h => ?_).trans ?_
      · simp only [Function.comp_apply, Gate.conj_supp, decide_eq_true_eq] at h ⊢
        exact not_disjoint_of_cone hUc h
      · rw [List.countP_eq_length_filter]
        refine (length_filter_not_disjoint_le (S := Gate.supp) hw3 _).trans
          (Nat.mul_le_mul_right _ ?_)
        exact card_nbhd_le_of_diamLE (hw2 g hg).2 _
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      exact GateCalculus.diamLE_mono (((hw2 g hg).2).nbhd r) (hUc g.supp) le_rfl
  have hgood : ∀ b ∈ bT ++ [bN] ++ bW, b.Good := fun b hb => by
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨j, hj, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
        exact hgoodT j (List.mem_range.mp (List.mem_reverse.mp hj)) m hm
      · rw [List.mem_singleton.mp hb]; exact hgoodN
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
      exact hgoodW w hw
  obtain ⟨lss, h1, h2, h3, h4⟩ := exists_relayer (bT ++ [bN] ++ bW) hgood
  set Tl := (List.range p).reverse.flatMap fun j => (D j).flatten with hTl
  set nl := (univ : Finset (Site L)).toList.map n with hnl
  have hflat : (bT ++ [bN] ++ bW).flatMap Block.gates = (Tl ++ nl ++ ws.flatten).map (Gate.conj U) := by
    simp only [List.flatMap_append, List.map_append, hbT, hTl, hbW, hnl, hbN, List.flatMap_map,
      hblkT, hblkW, List.map_flatMap, List.flatMap_singleton, List.map_map, List.map_flatten,
      List.flatMap_assoc]
    simp only [List.flatMap_def]
    rfl
  refine ⟨us, lss, hus, husu, ?_, fun e he => ?_, fun A => ?_, fun w => ?_⟩
  · -- the product
    have hT : thermalProd p D = gprod Tl := by
      rw [thermalProd, hTl, List.flatMap_def, gprod_flatten, List.map_map]
      rfl
    rw [wprod, h2, hflat, gprod_map_conj, hT, hGwu, gprod_append, gprod_append, ← hU]
    simp only [← Matrix.mul_assoc, gprod_mul_ginv, Matrix.one_mul]
  · -- the origin of each weak gate
    obtain ⟨b, hb, hgb, hlen, hcen⟩ := h1 e he
    refine ⟨hcen, ?_⟩
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨j, hj, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
        obtain ⟨g, hg, hge⟩ := List.mem_map.mp hgb
        have hj' := List.mem_range.mp (List.mem_reverse.mp hj)
        refine Or.inl ⟨j, hj', g, List.mem_flatten.mpr ⟨m, hm, hg⟩, ⟨U, husu, hUc, ?_, ?_⟩, ?_, ?_,
          hlen⟩
        · rw [← hge]; rfl
        · rw [← hge]; rfl
        · rw [← hge]; exact Gate.size_conj_of_isUnitary husu g
        · rw [← hge]; exact hUc g.supp
      · rw [List.mem_singleton.mp hb] at hgb hlen
        obtain ⟨x, -, hx⟩ := List.mem_map.mp hgb
        refine Or.inr (Or.inl ⟨x, ?_, ?_, hlen⟩)
        · rw [← hx]; exact Gate.size_conj_of_isUnitary husu _
        · rw [← hx]; exact hnU x
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
      obtain ⟨g, hg, hge⟩ := List.mem_map.mp hgb
      have hw2 := ((hws w hw).2.1 g hg)
      refine Or.inr (Or.inr ⟨?_, ?_, hlen⟩)
      · rw [← hge, Gate.size_conj_of_isUnitary husu g]; exact hw2.1
      · rw [← hge]; exact GateCalculus.diamLE_mono (hw2.2.nbhd r) (hUc g.supp) le_rfl
  · -- counting
    have e1 : (lss.flatten.filter fun e => ¬ Disjoint e.gate.supp A).length =
        ((Tl ++ nl ++ ws.flatten).map (Gate.conj U)).countP fun g => ¬ Disjoint g.supp A := by
      rw [← List.countP_eq_length_filter, ← hflat, ← h3.countP_eq, List.countP_map]
      rfl
    rw [e1, List.countP_map, List.countP_append, List.countP_append]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine (List.countP_mono_left (q := fun g => ¬ Disjoint g.supp (nbhd A r))
        fun g _ h => ?_).trans (le_of_eq ?_)
      · simp only [Function.comp_apply, Gate.conj_supp, decide_eq_true_eq] at h ⊢
        exact not_disjoint_of_cone' hUc h
      · rw [hTl, List.countP_flatMap, List.map_reverse, List.sum_reverse,
          ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
        rfl
    · rw [hnl, List.countP_map]
      have e := LocalStability.countP_toList (univ : Finset (Site L))
        (fun x => ¬ Disjoint (Gate.conj U (n x)).supp A)
      refine (le_of_eq e).trans (card_le_card fun x hx => ?_)
      have h5 := (mem_filter.mp hx).2
      simp only [Gate.conj_supp] at h5
      have h6 : ¬ Disjoint (nbhd {x} ρ') A := fun hd => h5 (disjoint_of_subset_left (hnU x) hd)
      rw [disjoint_nbhd_comm, disjoint_singleton_left, not_not] at h6
      exact h6
    · rw [List.countP_flatten]
      have h5 : ∀ c ∈ ws.map (List.countP ((fun g => decide ¬ Disjoint g.supp A) ∘ Gate.conj U)),
          c ≤ #(nbhd A r) * (2 * r + 1) ^ 2 := fun c hc => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
        refine (List.countP_mono_left (q := fun g => ¬ Disjoint g.supp (nbhd A r))
          fun g _ h => ?_).trans ?_
        · simp only [Function.comp_apply, Gate.conj_supp, decide_eq_true_eq] at h ⊢
          exact not_disjoint_of_cone' hUc h
        · rw [List.countP_eq_length_filter]
          exact length_filter_not_disjoint_le (S := Gate.supp) (hws w hw).2.2 _
      refine (List.sum_le_card_nsmul _ _ h5).trans ?_
      rw [List.length_map, smul_eq_mul, hwsl]
      exact Nat.mul_le_mul_right _ hG.1.1
  · -- cones
    refine (h4 w).mono ?_
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
    refine add_le_add (add_le_add (le_of_eq ?_) ?_) ?_
    · rw [hbT, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
        List.map_reverse, List.sum_reverse, ← List.sum_toFinset _ List.nodup_range,
        List.toFinset_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp_apply, List.map_map]
      have e : ((fun b : Block L q => (b.deg + 1) * if b.len ≤ w then b.diam else 0) ∘ blkT j) =
          fun _ => (degT j + 1) * if lenT j ≤ w then dT j + 2 * r else 0 := rfl
      rw [e, List.map_const', List.sum_replicate, smul_eq_mul]
    · simp only [List.map_singleton, List.sum_singleton, hbN]
      exact Nat.mul_le_mul_left _ (by split_ifs <;> simp)
    · rw [hbW, List.map_map]
      refine (List.sum_le_card_nsmul _ ((((2 * (y + 2 * r + 2 * r) + 1) ^ 2 * (2 * r + 1) ^ 2 + 1) *
        (y + 2 * r + 2 * r))) fun c hc => ?_).trans ?_
      · obtain ⟨w', -, rfl⟩ := List.mem_map.mp hc
        exact Nat.mul_le_mul_left _ (by simp only [hblkW]; split_ifs <;> simp)
      · rw [List.length_map, smul_eq_mul, hwsl]
        exact Nat.mul_le_mul_right _ hG.1.1

end Frame

end MakingRoom

end GibbsDepth
