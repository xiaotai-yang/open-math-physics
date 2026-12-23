import GibbsDepth.Restoration
import GibbsDepth.WeightedFlow

/-!
# Tools for the thermal list

Technical lemmas for `ThermalList.lean`, in the namespace `Restoration`.

* `adjLayers`: the adjoint of a layered product. `ginv_mul_gprod_eq` is Eq. (92) for a whole list: the
  ratio of two products is the ordered product of the single corrections, conjugated by the old suffix.
* `rootGate`: the square root of a local Gibbs operator as a gate.
* Estimates in a general submultiplicative norm `P : MatNorm`: `ratio_sub_one_le` compares two steps,
  `conj_le` bounds a conjugation by the cost of the gates in the cone, and `gprod_map_sub_one_le` bounds a
  product of weak changes.
* `sizeThreshold`, `exponent_le`: the factorial tail absorbs the costs `e^{O(b r)}`.
* `evo_path_sub_le`, `factorial_tail_le`: the Lieb-Robinson estimate (94)-(97) for the slope of a
  restoration, and its exponential form for real times up to `√r`, with the rate `tailRate r₀` and the
  explicit threshold `tailThreshold r₀`. `kernel_tail_le` is the tail of the kernel beyond that time.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Lists of layers -/

namespace Restoration

section Lists
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The adjoint gates in the opposite order, layer by layer. -/
def adjLayers (ls : List (List (Gate V q))) : List (List (Gate V q)) :=
  (ls.map fun l => (l.map Gate.adj).reverse).reverse

theorem flatten_adjLayers (ls : List (List (Gate V q))) :
    (adjLayers ls).flatten = ls.flatten.reverse.map Gate.adj := by
  rw [adjLayers, List.reverse_flatten, List.map_flatten, List.map_reverse, List.map_map]
  simp only [Function.comp_def, List.map_reverse]

theorem gprod_adjLayers (ls : List (List (Gate V q))) :
    gprod (adjLayers ls).flatten = (gprod ls.flatten)ᴴ := by
  rw [flatten_adjLayers, conjTranspose_gprod]

theorem mem_adjLayers {ls : List (List (Gate V q))} {g : Gate V q} :
    g ∈ (adjLayers ls).flatten ↔ ∃ g' ∈ ls.flatten, g'.adj = g := by
  rw [flatten_adjLayers, List.mem_map]
  simp only [List.mem_reverse]

theorem layered_adjLayers {L k r : ℕ} [NeZero L] {ls : List (List (Gate (Site L) q))}
    (h : Layered k r ls) : Layered k r (adjLayers ls) := by
  refine ⟨by simpa [adjLayers] using h.1, fun m hm => ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
  obtain ⟨h₁, h₂⟩ := h.2 l hl
  refine ⟨(h₁.map Gate.adj fun g _ => Subset.rfl).reverse, fun g hg => ?_⟩
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
  exact h₂ g' hg'

/-- The entries after `Z` in a list without repetitions. -/
def after [DecidableEq ι] (l : List ι) (Z : ι) : List ι := (l.dropWhile fun Y => decide (Y ≠ Z)).tail

theorem after_cons_self [DecidableEq ι] (l : List ι) (Z : ι) : after (Z :: l) Z = l := by
  rw [after, List.dropWhile_cons_of_neg (by simp), List.tail_cons]

theorem after_cons_of_ne [DecidableEq ι] {Y Z : ι} (l : List ι) (h : Y ≠ Z) :
    after (Y :: l) Z = after l Z := by
  rw [after, List.dropWhile_cons_of_pos (by simpa using h), after]

theorem after_sublist [DecidableEq ι] (l : List ι) (Z : ι) : (after l Z).Sublist l :=
  (List.tail_sublist _).trans (List.dropWhile_sublist _)

/-- **Eq. (92) for a whole list.** The ratio of two products is the ordered product of the single
corrections, each conjugated by the old gates after it. -/
theorem ginv_mul_gprod_eq [DecidableEq ι] (G G' : ι → Gate V q) (l : List ι) (hl : l.Nodup) :
    ginv (l.map G) * gprod (l.map G') =
      gprod (l.map fun Z => Gate.conj ((after l Z).map G) ((G Z).symm.mul (G' Z))) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have e : (l.map fun Z => Gate.conj ((after (a :: l) Z).map G) ((G Z).symm.mul (G' Z))) =
        l.map fun Z => Gate.conj ((after l Z).map G) ((G Z).symm.mul (G' Z)) :=
      List.map_congr_left fun Z hZ => by
        have h : a ≠ Z := fun h => hl.1 (h ▸ hZ)
        rw [after_cons_of_ne l h]
    rw [List.map_cons, List.map_cons, List.map_cons, gprod_cons, gprod_cons, ginv_cons, e, ← ih hl.2,
      after_cons_self, Gate.conj_op, Gate.mul_op]
    simp only [Matrix.mul_assoc, gprod_mul_ginv_mul]
    rfl

/-- A list sorted by `f` is the list of its small entries followed by the list of its large ones. -/
theorem filter_append_filter {f : ι → ℕ} (j : ℕ) {l : List ι} (h : l.Pairwise fun a b => f a ≤ f b) :
    (l.filter fun a => decide (f a ≤ j)) ++ (l.filter fun a => decide (j < f a)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    by_cases ha : f a ≤ j
    · rw [List.filter_cons_of_pos (by simpa using ha), List.filter_cons_of_neg (by simpa using ha),
        List.cons_append, ih h.2]
    · have h₁ : (l.filter fun a => decide (f a ≤ j)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have := h.1 b hb
        simp only [decide_eq_true_eq]
        omega
      have h₂ : (l.filter fun a => decide (j < f a)) = l := by
        rw [List.filter_eq_self]
        intro b hb
        have := h.1 b hb
        simp only [decide_eq_true_eq]
        omega
      rw [List.filter_cons_of_neg (by simpa using ha), List.filter_cons_of_pos (by simpa using ha), h₁,
        h₂, List.nil_append]

end Lists

section Roots
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_exp_le_exp (K : Matrix n n ℂ) : ‖NormedSpace.exp K‖ ≤ Real.exp ‖K‖ := by
  have h : ∀ k : ℕ, ‖((k.factorial : ℂ)⁻¹) • K ^ k‖ ≤ ‖K‖ ^ k / k.factorial := fun k => by
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases k with _ | k
    · rw [pow_zero, pow_zero]; exact norm_one_matrix_le
    · exact norm_pow_le' K (Nat.succ_pos k)
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine tsum_of_norm_bounded ?_ h
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial _).hasSum

theorem gibbsRoot_add {A B : Matrix n n ℂ} (h : Commute A B) :
    gibbsRoot (A + B) = gibbsRoot A * gibbsRoot B := by
  rw [gibbsRoot, smul_add, Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)]
  rfl

theorem gibbsRoot_zero : gibbsRoot (0 : Matrix n n ℂ) = 1 := by
  rw [gibbsRoot, smul_zero, NormedSpace.exp_zero]

theorem gibbsRoot_list_sum {ι : Type*} (K : ι → Matrix n n ℂ) (l : List ι)
    (h : l.Pairwise fun i j => Commute (K i) (K j)) :
    gibbsRoot (l.map K).sum = (l.map fun i => gibbsRoot (K i)).prod := by
  induction l with
  | nil => simp [gibbsRoot_zero]
  | cons i l ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, ← ih h.2]
    refine gibbsRoot_add (Commute.list_sum_right _ _ fun A hA => ?_)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
    exact h.1 j hj

end Roots

/-- The square root of a local Gibbs operator as a gate. -/
def rootGate {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (Z : Finset V) (K : Op V q)
    (hK : SupportedOn Z K) : Gate V q where
  supp := Z
  op := gibbsRoot K
  inv := NormedSpace.exp ((1 / 2 : ℂ) • K)
  supp_op := (hK.smul _).exp
  supp_inv := (hK.smul _).exp
  op_inv := EvoAux.exp_neg_mul_exp K (1 / 2)
  inv_op := EvoAux.exp_mul_exp_neg K (1 / 2)

theorem rootGate_costLE {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (Z : Finset V) (K : Op V q)
    (hK : SupportedOn Z K) : (rootGate Z K hK).CostLE ‖K‖ := by
  have h : ∀ c : ℂ, ‖c‖ ≤ 1 → ‖NormedSpace.exp (c • K)‖ ≤ Real.exp ‖K‖ := fun c hc => by
    refine (norm_exp_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  exact ⟨h _ (by norm_num), h _ (by norm_num)⟩

/-- The gates of a list of blocks that meet a set `A` are at most as many as disjoint blocks can. -/
theorem length_filter_blockLayers_le {L q : ℕ} [NeZero L] {ι κ : Type*} [DecidableEq κ] {l : List ι}
    {g : ι → Gate (Site L) q} {β : ι → κ} {W : κ → Finset (Site L)}
    (hW : ∀ i ∈ l, (g i).supp ⊆ W (β i)) {f : κ → ℕ} {N B : ℕ} (A : Finset (Site L))
    (h : ∀ bs : List κ, bs.Nodup → (∀ b ∈ bs, (∃ i ∈ l, β i = b) ∧ ¬ Disjoint (W b) A) →
      (∃ a, ∀ b ∈ bs, f b = a) → bs.length ≤ B) :
    ((blockLayers l g β W hW f N).flatten.filter fun g' => decide (¬ Disjoint g'.supp A)).length ≤
      N * B := by
  have h₁ : ∀ m ∈ blockLayers l g β W hW f N,
      (m.filter fun g' => decide (¬ Disjoint g'.supp A)).length ≤ B := by
    intro m hm
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hm
    rw [List.filter_map, List.length_map]
    refine h _ (((List.nodup_dedup _).filter _).filter _) (fun b hb => ?_) ⟨a, fun b hb => ?_⟩
    · obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hb
      exact ⟨(mem_blocksAt.mp h₁).1, of_decide_eq_true h₂⟩
    · exact (mem_blocksAt.mp (List.mem_filter.mp hb).1).2
  have h₂ : (blockLayers l g β W hW f N).length = N := by simp [blockLayers]
  rw [List.filter_flatten, List.length_flatten, List.map_map]
  refine (List.sum_le_card_nsmul _ B fun x hx => ?_).trans_eq ?_
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact h₁ m hm
  · rw [List.length_map, h₂, smul_eq_mul]

theorem length_filter_adjLayers {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (ls : List (List (Gate V q))) (A : Finset V) :
    ((adjLayers ls).flatten.filter fun g => decide (¬ Disjoint g.supp A)).length =
      (ls.flatten.filter fun g => decide (¬ Disjoint g.supp A)).length := by
  rw [flatten_adjLayers, List.filter_map, List.length_map, List.filter_reverse, List.length_reverse]
  rfl

/-! ### Estimates in a general submultiplicative norm -/

section GeneralNorm
variable {n : Type*} [Fintype n] [DecidableEq n] (P : MatNorm n)

/-- The norm of the adjoint. -/
def starNorm : MatNorm n where
  toFun A := P Aᴴ
  add_le' A B := by rw [conjTranspose_add]; exact P.add_le _ _
  smul' c A := by rw [conjTranspose_smul, P.csmul, norm_star]
  mul_le' A B := by rw [conjTranspose_mul, mul_comm (P Aᴴ)]; exact P.mul_le _ _
  one_le' := by rw [conjTranspose_one]; exact P.one_le
  norm_le' A := by rw [← l2_opNorm_conjTranspose A]; exact P.norm_le _

theorem starNorm_apply (A : Matrix n n ℂ) : starNorm P A = P Aᴴ := rfl

theorem starNorm_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) : starNorm P A = P A := by
  rw [starNorm_apply, hA.eq]

section Propagator
variable {A B : ℝ → Matrix n n ℂ} {M : ℝ}

/-- A propagator at a time in the unit interval. -/
theorem prop_le_of_mem (hA : Continuous A) (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, P (A s) ≤ M)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) : P (prop A w) ≤ Real.exp M := by
  have hd : ∀ s, HasDerivAt (fun s => prop A (w * s)) (w • (prop A (w * s) * A (w * s))) s := fun s => by
    have h₁ := (hasDerivAt_id' s).const_mul w
    rw [mul_one] at h₁
    exact (hasDerivAt_prop hA (w * s)).scomp s h₁
  have hg := P.gronwall hd (M := M) (ε := 0) fun s hs => by
    have hm : w * s ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hw.1 hs.1, mul_le_one₀ hw.2 hs.1 hs.2⟩
    have h₂ := h _ hm
    have h₃ := P.nonneg (prop A (w * s))
    have e : w • (prop A (w * s) * A (w * s)) = (w : ℂ) • (prop A (w * s) * A (w * s)) := rfl
    rw [e, P.csmul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw.1, add_zero]
    calc w * P (prop A (w * s) * A (w * s)) ≤ 1 * (P (prop A (w * s)) * M) :=
          mul_le_mul hw.2 ((P.mul_le _ _).trans (mul_le_mul_of_nonneg_left h₂ h₃)) (P.nonneg _) zero_le_one
      _ = _ := by ring
  simp only [mul_one, mul_zero, prop_zero] at hg
  rw [gronwallBound_ε0, mul_one] at hg
  exact hg.trans (mul_le_of_le_one_left (Real.exp_pos _).le P.one_le)

theorem propInv_le_of_mem (hA : Continuous A) (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, P (A s) ≤ M)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) : P (propInv A w) ≤ Real.exp M := by
  have hd : ∀ s, HasDerivAt (fun s => propInv A (w * s)) (w • -(A (w * s) * propInv A (w * s))) s :=
    fun s => by
      have h₁ := (hasDerivAt_id' s).const_mul w
      rw [mul_one] at h₁
      exact (hasDerivAt_propInv hA (w * s)).scomp s h₁
  have hg := P.gronwall hd (M := M) (ε := 0) fun s hs => by
    have hm : w * s ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hw.1 hs.1, mul_le_one₀ hw.2 hs.1 hs.2⟩
    have h₂ := h _ hm
    have h₃ := P.nonneg (propInv A (w * s))
    have e : w • -(A (w * s) * propInv A (w * s)) = (w : ℂ) • -(A (w * s) * propInv A (w * s)) := rfl
    rw [e, P.csmul, P.neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw.1, add_zero]
    calc w * P (A (w * s) * propInv A (w * s)) ≤ 1 * (M * P (propInv A (w * s))) :=
          mul_le_mul hw.2 ((P.mul_le _ _).trans (mul_le_mul_of_nonneg_right h₂ h₃)) (P.nonneg _) zero_le_one
      _ = _ := by ring
  simp only [mul_one, mul_zero, propInv_zero] at hg
  rw [gronwallBound_ε0, mul_one] at hg
  exact hg.trans (mul_le_of_le_one_left (Real.exp_pos _).le P.one_le)

/-- The ratio of two steps whose generators differ by `δ`. Only the generator of the old step `B` needs a
bound. -/
theorem ratio_sub_one_le (hA : Continuous A) (hB : Continuous B)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, P (B s) ≤ M) {δ : ℝ} (hδ : 0 ≤ δ)
    (h' : ∀ s ∈ Set.Icc (0 : ℝ) 1, P (A s - B s) ≤ δ) :
    P (propInv B 1 * prop A 1 - 1) ≤ Real.exp (Real.exp (4 * M) * δ) - 1 ∧
      P (propInv A 1 * prop B 1 - 1) ≤ Real.exp (Real.exp (4 * M) * δ) - 1 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨h₁, h₂⟩ := P.interval_le hA hB (M := 1) (Mi := 1) (Matrix.mul_one 1)
    (ε := Real.exp (4 * M) * δ) (by positivity) fun w hw => by
      rw [Matrix.one_mul, Matrix.mul_one]
      have e₁ : P (propInv B 1 * prop B w) ≤ Real.exp M * Real.exp M := (P.mul_le _ _).trans
        (mul_le_mul (propInv_le_of_mem P hB h h1) (prop_le_of_mem P hB h hw) (P.nonneg _)
          (Real.exp_pos _).le)
      have e₂ : P (propInv B w * prop B 1) ≤ Real.exp M * Real.exp M := (P.mul_le _ _).trans
        (mul_le_mul (propInv_le_of_mem P hB h hw) (prop_le_of_mem P hB h h1) (P.nonneg _)
          (Real.exp_pos _).le)
      calc _ ≤ P (propInv B 1 * prop B w) * P (A w - B w) * P (propInv B w * prop B 1) :=
            P.mul_three_le _ _ _
        _ ≤ (Real.exp M * Real.exp M) * δ * (Real.exp M * Real.exp M) :=
            mul_le_mul (mul_le_mul e₁ (h' w hw) (P.nonneg _) (by positivity)) e₂ (P.nonneg _)
              (by positivity)
        _ = _ := by
            rw [show 4 * M = M + M + (M + M) by ring, Real.exp_add, Real.exp_add]; ring
  rw [Matrix.one_mul, Matrix.mul_one] at h₁ h₂
  exact ⟨h₂, h₁⟩

end Propagator

end GeneralNorm

section GateNorms
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (P : MatNorm (Word V q)) {ι : Type*}
  {G : ι → Gate V q} {c : ι → ℝ} {l : List ι}

theorem gprod_map_le (h : ∀ i ∈ l, P (G i).op ≤ Real.exp (c i)) :
    P (gprod (l.map G)) ≤ Real.exp (l.map c).sum := by
  induction l with
  | nil => simpa using P.one_le
  | cons i l ih =>
    rw [List.map_cons, gprod_cons, List.map_cons, List.sum_cons, Real.exp_add]
    exact (P.mul_le _ _).trans (mul_le_mul (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem i hj)) (P.nonneg _) (Real.exp_pos _).le)

theorem ginv_map_le (h : ∀ i ∈ l, P (G i).inv ≤ Real.exp (c i)) :
    P (ginv (l.map G)) ≤ Real.exp (l.map c).sum := by
  induction l with
  | nil => simpa using P.one_le
  | cons i l ih =>
    rw [List.map_cons, ginv_cons, List.map_cons, List.sum_cons, add_comm, Real.exp_add]
    exact (P.mul_le _ _).trans (mul_le_mul (ih fun j hj => h j (List.mem_cons_of_mem i hj))
      (h i List.mem_cons_self) (P.nonneg _) (Real.exp_pos _).le)

theorem gprod_map_sub_one_le (h : ∀ i ∈ l, P ((G i).op - 1) ≤ Real.exp (c i) - 1) :
    P (gprod (l.map G) - 1) ≤ Real.exp (l.map c).sum - 1 := by
  induction l with
  | nil => simp [P.zero]
  | cons i l ih =>
    rw [List.map_cons, gprod_cons, List.map_cons, List.sum_cons]
    exact P.mul_sub_one_le (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem ginv_map_sub_one_le (h : ∀ i ∈ l, P ((G i).inv - 1) ≤ Real.exp (c i) - 1) :
    P (ginv (l.map G) - 1) ≤ Real.exp (l.map c).sum - 1 := by
  induction l with
  | nil => simp [P.zero]
  | cons i l ih =>
    rw [List.map_cons, ginv_cons, List.map_cons, List.sum_cons, add_comm]
    exact P.mul_sub_one_le (ih fun j hj => h j (List.mem_cons_of_mem i hj)) (h i List.mem_cons_self)

/-- **The cost of a conjugation** is the cost of the gates in the cone. -/
theorem conj_le (h : ∀ i ∈ l, P (G i).op ≤ Real.exp (c i) ∧ P (G i).inv ≤ Real.exp (c i)) {Z : Finset V}
    {A : Op V q} (hA : SupportedOn Z A) {S : ℝ}
    (hS : ∀ m : List ι, m.Sublist l → (∀ i ∈ m, (G i).supp ⊆ cone (l.map G) Z) → (m.map c).sum ≤ S) :
    P (ginv (l.map G) * A * gprod (l.map G)) ≤ Real.exp (2 * S) * P A := by
  obtain ⟨m, h₁, hm⟩ := List.sublist_map_iff.mp (hit_sublist (l.map G) Z)
  have h₂ := hS m h₁ fun i hi => supp_subset_cone (by rw [hm]; exact List.mem_map_of_mem hi)
  rw [conj_eq_hit _ hA, hm]
  have h₃ := gprod_map_le P (l := m) (G := G) (c := c) fun i hi => (h i (h₁.subset hi)).1
  have h₄ := ginv_map_le P (l := m) (G := G) (c := c) fun i hi => (h i (h₁.subset hi)).2
  have h₅ := Real.exp_le_exp.mpr h₂
  calc _ ≤ P (ginv (m.map G)) * P A * P (gprod (m.map G)) := P.mul_three_le _ _ _
    _ ≤ Real.exp S * P A * Real.exp S := mul_le_mul (mul_le_mul_of_nonneg_right (h₄.trans h₅)
        (P.nonneg _)) (h₃.trans h₅) (P.nonneg _) (mul_nonneg (Real.exp_pos _).le (P.nonneg _))
    _ = _ := by rw [two_mul, Real.exp_add]; ring

end GateNorms

/-! ### Comparison of exponents -/

/-- If `log r ≥ C₀ (1 + b)`, then `K y ≤ ε r log r` for each of the quantities `1`, `b`, `b r`, `log r` and
`b log r` in place of `y`, as soon as `K ≤ ε C₀`. -/
theorem le_mul_log {C₀ b r ε K : ℝ} (hC : 1 ≤ C₀) (hb : 0 ≤ b) (hr : 0 < r)
    (h : C₀ * (1 + b) ≤ Real.log r) (hε : 0 ≤ ε) (hK : K ≤ ε * C₀) :
    K ≤ ε * (r * Real.log r) ∧ K * b ≤ ε * (r * Real.log r) ∧ K * (b * r) ≤ ε * (r * Real.log r) ∧
      K * Real.log r ≤ ε * (r * Real.log r) ∧ K * (b * Real.log r) ≤ ε * (r * Real.log r) := by
  set x := Real.log r with hx
  have h₁ : C₀ ≤ x := le_trans (by nlinarith) h
  have h₂ : C₀ * b ≤ x := le_trans (by nlinarith) h
  have h₃ : x ≤ r := (Real.log_le_sub_one_of_pos hr).trans (by linarith)
  have hx1 : 1 ≤ x := hC.trans h₁
  have hr1 : 1 ≤ r := hx1.trans h₃
  have key : ∀ y : ℝ, 0 ≤ y → C₀ * y ≤ r * x → K * y ≤ ε * (r * x) := fun y hy h =>
    calc K * y ≤ ε * C₀ * y := mul_le_mul_of_nonneg_right hK hy
      _ = ε * (C₀ * y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hε
  refine ⟨?_, key b hb ?_, key _ (by positivity) ?_, key x (by linarith) ?_, key _ (by positivity) ?_⟩
  · have := key 1 zero_le_one (by nlinarith)
    rwa [mul_one] at this
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- The threshold for `log r / (1 + b)` beyond which the factorial tail with rate `c` absorbs all costs.
`A` bounds the generators of the old steps and `F` is the prefactor of the tail. -/
def sizeThreshold (r₀ M : ℕ) (A F c : ℝ) : ℝ :=
  max 1 (10 / c * (8 * F * M ^ 4 + 1152 * A * r₀ * M ^ 5 + 4 * A + 2))

theorem one_le_sizeThreshold (r₀ M : ℕ) (A F c : ℝ) : 1 ≤ sizeThreshold r₀ M A F c := le_max_left _ _

/-- The factorial tail `e^{-c r log r}` absorbs the cost `e^{O(b r)}` and all polynomial factors. -/
theorem exponent_le {r₀ M : ℕ} {A F c b r S N : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (hc : 0 < c) (hb : 0 ≤ b)
    (hr : 0 < r) (h : sizeThreshold r₀ M A F c * (1 + b) ≤ Real.log r)
    (hS : S ≤ 576 * r₀ * M ^ 5 * (b * r)) (hN : N ≤ M ^ 4 * r ^ 2) :
    4 * (Real.exp (2 * (A * S)) * (2 * (Real.exp (4 * (A * b)) *
      (F * Real.exp (-c * (r * Real.log r))))) * (N * b)) ≤
      Real.exp (-(c / 2) * (r * Real.log r)) := by
  set C₀ := sizeThreshold r₀ M A F c with hC₀
  have hC : 1 ≤ C₀ := le_max_left _ _
  have hC' : 8 * F * M ^ 4 + 1152 * A * r₀ * M ^ 5 + 4 * A + 2 ≤ c / 10 * C₀ := by
    have h₁ : 10 / c * (8 * F * M ^ 4 + 1152 * A * r₀ * M ^ 5 + 4 * A + 2) ≤ C₀ := le_max_right _ _
    calc 8 * F * M ^ 4 + 1152 * A * r₀ * M ^ 5 + 4 * A + 2
        = c / 10 * (10 / c * (8 * F * M ^ 4 + 1152 * A * r₀ * M ^ 5 + 4 * A + 2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have e₁ : 0 ≤ 8 * F * (M : ℝ) ^ 4 := by positivity
  have e₂ : 0 ≤ 1152 * A * r₀ * (M : ℝ) ^ 5 := by positivity
  have hε : 0 ≤ c / 10 := by positivity
  set X := r * Real.log r with hX
  have t₁ := (le_mul_log hC hb hr h hε (K := 8 * F * M ^ 4) (by linarith)).1
  have t₂ := (le_mul_log hC hb hr h hε (K := 1152 * A * r₀ * M ^ 5) (by linarith)).2.2.1
  have t₃ := (le_mul_log hC hb hr h hε (K := 4 * A) (by linarith)).2.1
  have t₄ := (le_mul_log hC hb hr h hε (K := 2) (by linarith)).2.2.2.1
  have t₅ := (le_mul_log hC hb hr h hε (K := 1) (by linarith)).2.1
  rw [← hX] at t₁ t₂ t₃ t₄ t₅
  have hr2 : r ^ 2 = Real.exp (2 * Real.log r) := by
    rw [two_mul, Real.exp_add, Real.exp_log hr, sq]
  have b₁ : 8 * F * (M : ℝ) ^ 4 ≤ Real.exp (c / 10 * X) := by
    have := Real.add_one_le_exp (c / 10 * X); linarith
  have b₂ : Real.exp (2 * (A * S)) ≤ Real.exp (c / 10 * X) := by
    refine Real.exp_le_exp.mpr (le_trans ?_ t₂)
    calc 2 * (A * S) ≤ 2 * (A * (576 * r₀ * M ^ 5 * (b * r))) := by gcongr
      _ = _ := by ring
  have b₃ : Real.exp (4 * (A * b)) ≤ Real.exp (c / 10 * X) :=
    Real.exp_le_exp.mpr (le_trans (le_of_eq (by ring)) t₃)
  have b₄ : r ^ 2 ≤ Real.exp (c / 10 * X) := by rw [hr2]; exact Real.exp_le_exp.mpr t₄
  have b₅ : b ≤ Real.exp (c / 10 * X) := by
    have := Real.add_one_le_exp (c / 10 * X); linarith
  set Y := Real.exp (c / 10 * X) with hY
  have hY0 : 0 < Y := Real.exp_pos _
  calc 4 * (Real.exp (2 * (A * S)) * (2 * (Real.exp (4 * (A * b)) * (F * Real.exp (-c * X)))) * (N * b))
      ≤ 4 * (Real.exp (2 * (A * S)) * (2 * (Real.exp (4 * (A * b)) * (F * Real.exp (-c * X)))) *
          (M ^ 4 * r ^ 2 * b)) := by gcongr
    _ = (8 * F * M ^ 4) * Real.exp (2 * (A * S)) * Real.exp (4 * (A * b)) * r ^ 2 * b *
          Real.exp (-c * X) := by ring
    _ ≤ Y * Y * Y * Y * Y * Real.exp (-c * X) := by gcongr
    _ = _ := by
        rw [hY, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring

/-! ### The Lieb-Robinson estimate for the operator norm -/

section Local
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b)

/-- The interaction in which one term is multiplied by a number in `[0, 1]`. -/
def scaleTerm (Z : Finset (Site L)) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) : Interaction L q r₀ b where
  term Y := if Y = Z then (w : ℂ) • H.term Y else H.term Y
  hermitian Y := by
    split_ifs
    · rw [IsHermitian, conjTranspose_smul, (H.hermitian Y).eq, Complex.star_def, Complex.conj_ofReal]
    · exact H.hermitian Y
  support Y := by
    split_ifs
    exacts [(H.support Y).smul _, H.support Y]
  range Y h := H.range Y fun h₀ => h (by rw [h₀, smul_zero, ite_self])
  strength x := by
    refine (sum_le_sum fun Y _ => ?_).trans (H.strength x)
    split_ifs
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hw.2
    · exact le_rfl

/-- **Locality of a restriction.** Omitting terms that are farther than `m r₀` from `Z` changes the
evolution of the slope `H.term Z` by a factorially small amount, along the whole path of its own
restoration. -/
theorem evo_path_sub_le {F F' : Finset (Finset (Site L))} (hF : F ⊆ F') {Z : Finset (Site L)}
    (hZ : Z ∉ F') {m : ℕ} (hfar : ∀ Y ∈ F', Y ∉ F → H.term Y ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Y,
      m * r₀ < Site.dist x y) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ‖evo (∑ Y ∈ F', H.term Y + (w : ℂ) • H.term Z) t (H.term Z) -
        evo (∑ Y ∈ F, H.term Y + (w : ℂ) • H.term Z) t (H.term Z)‖ ≤
      ‖H.term Z‖ * (#Z * ((2 * (2 * r₀ + 1) ^ 2 * b * |t|) ^ (m + 2) / (m + 2).factorial *
        Real.exp (2 * (2 * r₀ + 1) ^ 2 * b * |t|))) := by
  classical
  have e : ∀ F₁ : Finset (Finset (Site L)), Z ∉ F₁ → ∑ Y ∈ insert Z F₁, (scaleTerm H Z hw).term Y =
      ∑ Y ∈ F₁, H.term Y + (w : ℂ) • H.term Z := by
    intro F₁ h₁
    rw [sum_insert h₁, add_comm]
    congr 1
    · refine sum_congr rfl fun Y hY => if_neg fun h => h₁ (by rw [← h]; exact hY)
    · exact if_pos rfl
  have h := (scaleTerm H Z hw).evo_restrict (insert_subset_insert Z hF) (H.support Z) (m := m)
    (fun Y hY h₀ x hx y hy => by
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hY
      rw [mem_insert, not_or] at h₂
      refine hfar Y ((mem_insert.mp h₁).resolve_left h₂.1) h₂.2 (fun h₃ => h₀ ?_) x hx y hy
      change (if Y = Z then (w : ℂ) • H.term Y else H.term Y) = 0
      rw [if_neg h₂.1, h₃]) t
  rwa [e F' hZ, e F fun h => hZ (hF h)] at h

end Local

/-- The rate of the factorial tail for interactions of range `r₀`. -/
def tailRate (r₀ : ℕ) : ℝ := 1 / (1600 * (r₀ + 1))

theorem tailRate_pos (r₀ : ℕ) : 0 < tailRate r₀ := by unfold tailRate; positivity

theorem tailRate_le (r₀ : ℕ) : tailRate r₀ ≤ 1 / 1600 := by
  unfold tailRate
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  linarith

/-- The threshold for `log r / (1 + b)` beyond which the factorial wins. -/
def tailThreshold (r₀ : ℕ) : ℝ :=
  max 1 (8 * Real.exp 1 * (2 * r₀ + 1) ^ 2 * (200 * (r₀ + 1)) + 4 * (2 * r₀ + 1) ^ 2 / tailRate r₀)

theorem one_le_tailThreshold (r₀ : ℕ) : 1 ≤ tailThreshold r₀ := le_max_left _ _

/-- **Eq. (97) with exponents.** For real times up to `√r` and paths of `m ≥ c r` steps the factorial
wins, as in Eq. (8). -/
theorem factorial_tail_le {r₀ m : ℕ} {b r t : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (h : tailThreshold r₀ * (1 + b) ≤ Real.log r) (hm : r ≤ 200 * (r₀ + 1) * (m + 1)) (ht : |t| ≤ √r) :
    (2 * r₀ + 1) ^ 2 * ((2 * (2 * r₀ + 1) ^ 2 * b * |t|) ^ (m + 2) / (m + 2).factorial *
      Real.exp (2 * (2 * r₀ + 1) ^ 2 * b * |t|)) ≤ Real.exp (-tailRate r₀ * (r * Real.log r)) := by
  set c := tailRate r₀ with hc
  have hc0 : 0 < c := tailRate_pos r₀
  set d : ℝ := (2 * r₀ + 1) ^ 2 with hd
  have hd0 : 0 < d := by positivity
  set ρ : ℝ := 200 * (r₀ + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  set C₀ := tailThreshold r₀ with hC₀
  have hC : 1 ≤ C₀ := one_le_tailThreshold r₀
  have hC2 : 8 * Real.exp 1 * d * ρ + 4 * d / c ≤ C₀ := le_max_right _ _
  have hK0 : 0 ≤ 8 * Real.exp 1 * d * ρ := by positivity
  have hdc : 0 ≤ 4 * d / c := by positivity
  have hC3 : 2 * d ≤ c / 2 * C₀ := by
    calc 2 * d = c / 2 * (4 * d / c) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  set l := Real.log r with hl
  have hε : 0 ≤ c / 2 := by positivity
  have t₁ := (le_mul_log hC hb hr h hε (K := d) (by linarith)).1
  have t₂ := (le_mul_log hC hb hr h hε (K := 2 * d) hC3).2.2.1
  rw [← hl] at t₁ t₂
  have hl1 : 1 ≤ l := hC.trans (le_trans (by nlinarith) h)
  have hr1 : 1 ≤ r := by
    have := Real.log_le_sub_one_of_pos hr
    linarith
  have hsqrt : √r = Real.exp (l / 2) := by
    rw [hl, Real.exp_half, Real.exp_log hr]
  have hsqrt1 : √r ≤ r := by
    rw [Real.sqrt_le_left hr.le, sq]
    exact le_mul_of_one_le_left hr.le hr1
  have hbl : 8 * Real.exp 1 * d * ρ * b ≤ l := by
    refine le_trans ?_ h
    calc 8 * Real.exp 1 * d * ρ * b ≤ C₀ * b := mul_le_mul_of_nonneg_right (by linarith) hb
      _ ≤ _ := by nlinarith
  set x := 2 * d * b * |t| with hx
  have hx0 : 0 ≤ x := by positivity
  have hxX : x ≤ 2 * d * b * √r := by rw [hx]; gcongr
  -- the base of the power is at most `r^{-1/4}`
  have hbase : Real.exp 1 * x / ((m + 2 : ℕ) : ℝ) ≤ Real.exp (-(l / 4)) := by
    have hm0 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hm0]
    have h₁ : r ≤ ρ * ((m + 2 : ℕ) : ℝ) := hm.trans (by push_cast; nlinarith)
    have h₂ : 2 * Real.exp 1 * d * ρ * b ≤ Real.exp (l / 4) := by
      have := Real.add_one_le_exp (l / 4)
      linarith
    have h₃ : Real.exp (l / 4) * √r = Real.exp (-(l / 4)) * r := by
      rw [hsqrt, ← Real.exp_add]
      conv_rhs => rw [← Real.exp_log hr, ← hl, ← Real.exp_add]
      congr 1; ring
    refine le_of_mul_le_mul_right ?_ hρ0
    calc Real.exp 1 * x * ρ ≤ Real.exp 1 * (2 * d * b * √r) * ρ := by gcongr
      _ = 2 * Real.exp 1 * d * ρ * b * √r := by ring
      _ ≤ Real.exp (l / 4) * √r := by gcongr
      _ = Real.exp (-(l / 4)) * r := h₃
      _ ≤ Real.exp (-(l / 4)) * (ρ * ((m + 2 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  have hpow : x ^ (m + 2) / (m + 2).factorial ≤ Real.exp (-(2 * c) * (r * l)) := by
    refine (EvoAux.pow_div_factorial_le hx0 (m + 2)).trans
      ((pow_le_pow_left₀ (by positivity) hbase (m + 2)).trans ?_)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h₁ : 2 * c * r ≤ (m + 1) / 4 := by
      have h₂ : 2 * c * (ρ * (m + 1)) = (m + 1) / 4 := by
        rw [hc, tailRate, hρ]; field_simp; ring
      rw [← h₂]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ l)
    push_cast
    linarith
  have hexp : Real.exp x ≤ Real.exp (c / 2 * (r * l)) := by
    refine Real.exp_le_exp.mpr (hxX.trans (le_trans ?_ t₂))
    calc 2 * d * b * √r ≤ 2 * d * b * r := by gcongr
      _ = _ := by ring
  have hdle : d ≤ Real.exp (c / 2 * (r * l)) := by
    have := Real.add_one_le_exp (c / 2 * (r * l)); linarith
  calc d * (x ^ (m + 2) / (m + 2).factorial * Real.exp x)
      ≤ Real.exp (c / 2 * (r * l)) * (Real.exp (-(2 * c) * (r * l)) * Real.exp (c / 2 * (r * l))) := by
        gcongr
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- The kernel tail beyond real time `√r` is smaller than the factorial tail. -/
theorem kernel_tail_le (r₀ : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    Real.exp (-(1 / 5) * Real.exp √r) ≤ Real.exp (-tailRate r₀ * (r * Real.log r)) := by
  refine Real.exp_le_exp.mpr ?_
  have hr0 : 0 < r := by linarith
  have hy : 0 < √r := Real.sqrt_pos.mpr hr0
  have h₁ : √r ^ 3 / 6 ≤ Real.exp √r := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp √r hy.le 3
  have h₂ : Real.log r ≤ 2 * √r := by
    have h₃ : Real.log √r ≤ √r := (Real.log_le_sub_one_of_pos hy).trans (by linarith)
    rw [Real.log_sqrt hr0.le] at h₃
    linarith
  have h₃ : r * Real.log r ≤ 12 * Real.exp √r := by
    have h₄ : r = √r * √r := (Real.mul_self_sqrt hr0.le).symm
    calc r * Real.log r ≤ r * (2 * √r) := mul_le_mul_of_nonneg_left h₂ hr0.le
      _ = 2 * √r ^ 3 := by nth_rewrite 1 [h₄]; ring
      _ ≤ _ := by linarith
  have h₅ : 0 ≤ r * Real.log r := mul_nonneg hr0.le (Real.log_nonneg hr)
  have h₆ := mul_le_mul (tailRate_le r₀) h₃ h₅ (by norm_num)
  have h₇ := Real.exp_pos √r
  linarith

/-- A crude bound `M₁` on an evolution is paid by half of the exponent of the kernel tail, and the other
half is smaller than `e^{-y}` as soon as `e^T ≥ 10 y`. -/
theorem crude_tail_le {M₁ T y : ℝ} (h : M₁ * Real.exp (-(1 / 10) * Real.exp T) ≤ 1)
    (hy : 10 * y ≤ Real.exp T) : M₁ * Real.exp (-(1 / 5) * Real.exp T) ≤ Real.exp (-y) := by
  have e : Real.exp (-(1 / 5) * Real.exp T) =
      Real.exp (-(1 / 10) * Real.exp T) * Real.exp (-(1 / 10) * Real.exp T) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le h).trans (Real.exp_le_exp.mpr (by linarith))

end Restoration

end GibbsDepth
