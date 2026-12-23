import GibbsDepth.ThermalAux
import GibbsDepth.CellWeights

/-!
# Regular amplitudes and exact cut identities, Section 12.2

A regular amplitude is a product `L = (∏ U a)† S(0) ∏ V a`. The initial root `S(0)` is the Gibbs root of the
terms that are present from the beginning, and every restored term contributes a unitary gate `U a` on the
left and an invertible gate `V a` on the right.

**Schedules and gate rules.** The combinatorial data are separated from the operators.

* `Schedule`: the supports of the atoms, the root atoms, and the list of the restored atoms, the anchors.
  `Schedule.Ops` are operators for the atoms, and `Ops.cut C` replaces those of the atoms in `C` by zero.
* `Schedule.Layout`: for every anchor `a` a region `Ω a` and the atoms `data a` on which its gate depends.
  `Layout.reach C` lists the anchors reached from those that are affected by a change of the atoms in `C`,
  and `Layout.zone C` is the union of their regions. On the torus `Layout.ConeLE R` says that cones have
  radius `R`. This follows from layers or from blocks of regions, and then the zone lies in the
  `R`-neighborhood of the affected regions, see `ConeLE.zone_subset`.
* `GateRule`: a rule that assigns local gates to all families of operators. `GateRule.amp L R k` is the
  amplitude for a left rule `L`, a right rule `R` and the operators `k`, and `GateRule.ratio` is the ratio of
  the products for two families of operators.

**Exact cuts, Eq. (251), for any two rules.**

* `GateRule.exact_cut`: `U_∂ L = L' G_∂`, where the atoms in `C` are deleted in `L'`, and `U_∂`, `G_∂` are the
  ratios of the left and the right rule. `supportedOn_ratio`, `ratioGate_costLE`: their supports and costs.
* `GateRule.cut_eq_prod_keep`, `cut_eq_inside_mul_outside`: `L'` is the product of the amplitudes of the
  pieces. In a piece the operators of the other atoms are zero. By `amp_sub` these atoms can also be removed
  from the schedule. `GateRule.exact_cuts` is Eq. (251) for several cuts and several pieces at once.
* `ratio_cut_union`: separated cuts have separate ratios.
* `ratio_cut_congr`, `ratio_eq_of_sameIn`, `amp_keep_congr`: a ratio depends only on the data at the reached
  anchors, and a piece depends only on its own atoms. The last two compare different schedules.

**The flow (87).** `Patchwork` is a schedule with operators and regions, `Patchwork.amp` is its amplitude with
the restricted real-time evolutions, and `flowRule` is the corresponding gate rule.

* `Patchwork.amp_eq`: `L = Z e^{-K/2} E` with `Z` unitary, Eq. (249). `amp_rule_eq` allows any right rule.
* `right_error_of_gen`, `EvoClose.right_error`, `norm_right_error_le`: the relative error `E` is close to one
  after a similarity, by Eq. (250), from bounds on the generators or on the evolutions. The same for `Z`, for
  the inverses and for the adjoints. `norm_errors_le_of_wnorm` reduces the hypothesis to a bound for the
  evolutions in a weighted norm. `modified_right_error` allows small changes of the right gates.
* `Patchwork.cut_identity`, `supportedOn_cut`, `norm_cutG_le`, `exact_cut_two_sides`, `SameIn.cut_eq`: the
  results on cuts for the flow.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Technical lemmas -/

namespace RegularAmplitude

section Lists
variable {ι : Type*} [DecidableEq ι]

theorem after_eq {l₁ l₂ : List ι} {a : ι} (h : (l₁ ++ a :: l₂).Nodup) :
    Restoration.after (l₁ ++ a :: l₂) a = l₂ := by
  induction l₁ with
  | nil => exact Restoration.after_cons_self _ _
  | cons b l₁ ih =>
    rw [List.cons_append, List.nodup_cons] at h
    have hb : b ≠ a := fun e => h.1 (e ▸ by simp)
    rw [List.cons_append, Restoration.after_cons_of_ne _ hb, ih h.2]

/-- Filtering a list and cutting it at `a` can be exchanged if `a` is kept. -/
theorem takeWhile_filter (p : ι → Bool) {a : ι} (ha : p a = true) (l : List ι) :
    (l.filter p).takeWhile (fun c => decide (c ≠ a)) =
      (l.takeWhile fun c => decide (c ≠ a)).filter p := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb
      rw [List.filter_cons_of_pos ha, List.takeWhile_cons_of_neg (by simp),
        List.takeWhile_cons_of_neg (by simp)]
      rfl
    · rw [List.takeWhile_cons_of_pos (by simpa using hb)]
      cases hp : p b
      · rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_neg (by simp [hp]), ih]
      · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hp,
          List.takeWhile_cons_of_pos (by simpa using hb), ih]

end Lists

section Reached
variable {V ι : Type*} [DecidableEq V] {S : ι → Finset V}

/-- With two kinds of marks and two starts, every included position is included for one of them. -/
theorem mem_reached_or {D₁ D₂ : ι → Prop} [DecidablePred D₁] [DecidablePred D₂] (l : List ι)
    (Z₁ Z₂ : Finset V) (j : ι) :
    j ∈ reached S (fun i => D₁ i ∨ D₂ i) l (Z₁ ∪ Z₂) ↔
      j ∈ reached S D₁ l Z₁ ∨ j ∈ reached S D₂ l Z₂ := by
  induction l generalizing Z₁ Z₂ with
  | nil => simp
  | cons i l ih =>
    have e : (D₁ i ∨ D₂ i) ∨ ¬ Disjoint (S i) (Z₁ ∪ Z₂) ↔
        (D₁ i ∨ ¬ Disjoint (S i) Z₁) ∨ (D₂ i ∨ ¬ Disjoint (S i) Z₂) := by
      rw [disjoint_union_right]; tauto
    by_cases h1 : D₁ i ∨ ¬ Disjoint (S i) Z₁ <;> by_cases h2 : D₂ i ∨ ¬ Disjoint (S i) Z₂
    · rw [reached_cons_of_pos (e.mpr (Or.inl h1)), reached_cons_of_pos h1, reached_cons_of_pos h2,
        show Z₁ ∪ Z₂ ∪ S i = (Z₁ ∪ S i) ∪ (Z₂ ∪ S i) by
          rw [union_union_union_comm, union_self], List.mem_cons, ih, List.mem_cons, List.mem_cons]
      tauto
    · rw [reached_cons_of_pos (e.mpr (Or.inl h1)), reached_cons_of_pos h1, reached_cons_of_neg h2,
        union_right_comm, List.mem_cons, ih, List.mem_cons]
      tauto
    · rw [reached_cons_of_pos (e.mpr (Or.inr h2)), reached_cons_of_neg h1, reached_cons_of_pos h2,
        union_assoc, List.mem_cons, ih, List.mem_cons]
      tauto
    · rw [reached_cons_of_neg fun h => (e.mp h).elim h1 h2, reached_cons_of_neg h1,
        reached_cons_of_neg h2, ih]

/-- Without marks nothing is reached. -/
theorem reached_eq_nil {D : ι → Prop} [DecidablePred D] {l : List ι} (h : ∀ i ∈ l, ¬ D i) :
    reached S D l ∅ = [] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h1 := h i List.mem_cons_self
    rw [reached_cons_of_neg (by simp [h1]), ih fun j hj => h j (List.mem_cons_of_mem i hj)]

/-- What is reached from marked positions lies in the cone of any set that contains the marked supports. -/
theorem suppUnion_reached_subset_cone {D : ι → Prop} [DecidablePred D] (l : List ι) {Z W : Finset V}
    (hZ : Z ⊆ W) (hD : ∀ i ∈ l, D i → S i ⊆ W) : Z ∪ suppUnion S (reached S D l Z) ⊆
      W ∪ suppUnion S (reached S (fun _ => False) l W) := by
  induction l generalizing Z W with
  | nil => simpa using hZ
  | cons i l ih =>
    have hD' : ∀ j ∈ l, D j → S j ⊆ W := fun j hj => hD j (List.mem_cons_of_mem i hj)
    have hD'' : ∀ j ∈ l, D j → S j ⊆ W ∪ S i := fun j hj h => (hD' j hj h).trans subset_union_left
    by_cases h : D i ∨ ¬ Disjoint (S i) Z
    · rw [reached_cons_of_pos h, suppUnion_cons, ← union_assoc]
      by_cases h' : Disjoint (S i) W
      · rw [reached_cons_of_neg (by simpa using h')]
        have hi : S i ⊆ W := h.elim (hD i List.mem_cons_self) fun h1 =>
          absurd (disjoint_of_subset_right hZ h') h1
        exact ih (union_subset hZ hi) hD'
      · rw [reached_cons_of_pos (Or.inr h'), suppUnion_cons, ← union_assoc]
        exact ih (union_subset_union hZ Subset.rfl) hD''
    · rw [reached_cons_of_neg h]
      by_cases h' : Disjoint (S i) W
      · rw [reached_cons_of_neg (by simpa using h')]
        exact ih hZ hD'
      · rw [reached_cons_of_pos (Or.inr h'), suppUnion_cons, ← union_assoc]
        exact ih (hZ.trans subset_union_left) hD''

/-- Unmarked positions whose sets miss everything that is reached can be deleted from the list. -/
theorem reached_filter {D : ι → Prop} [DecidablePred D] (p : ι → Bool) {W : Finset V} (l : List ι)
    (Z : Finset V) (hp : ∀ i ∈ l, p i = false → ¬ D i ∧ Disjoint (S i) W)
    (hW : Z ∪ suppUnion S (reached S D (l.filter p) Z) ⊆ W) :
    reached S D l Z = reached S D (l.filter p) Z := by
  induction l generalizing Z with
  | nil => rfl
  | cons i l ih =>
    have hp' := fun j hj => hp j (List.mem_cons_of_mem i hj)
    cases hi : p i
    · rw [List.filter_cons_of_neg (by simp [hi])] at hW ⊢
      obtain ⟨h1, h2⟩ := hp i List.mem_cons_self hi
      have hZ : Disjoint (S i) Z := disjoint_of_subset_right (subset_union_left.trans hW) h2
      rw [reached_cons_of_neg (by tauto), ih Z hp' hW]
    · rw [List.filter_cons_of_pos hi] at hW ⊢
      by_cases h : D i ∨ ¬ Disjoint (S i) Z
      · rw [reached_cons_of_pos h] at hW ⊢
        rw [reached_cons_of_pos h, ih (Z ∪ S i) hp' (by rwa [suppUnion_cons, ← union_assoc] at hW)]
      · rw [reached_cons_of_neg h] at hW ⊢
        rw [reached_cons_of_neg h, ih Z hp' hW]

end Reached

section Propagators
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem prop_zero_gen (t : ℝ) : prop (fun _ => (0 : Matrix n n ℂ)) t = 1 := by
  have h := prop_unique (A := fun _ => (0 : Matrix n n ℂ)) continuous_const (X := fun _ => 1)
    (fun s => by simpa using hasDerivAt_const s (1 : Matrix n n ℂ)) t
  simpa using h.symm

/-- A step with slope zero has no generator. -/
theorem stepGen_zero (ν : ℝ → ℂ) (K : Matrix n n ℂ) : stepGen ν K 0 = fun _ => 0 := by
  have h : ∀ (K : Matrix n n ℂ) u, timeInt K 0 u = 0 := fun K u => by
    simp only [timeInt, evo_map_zero, intervalIntegral.integral_zero]
  funext w
  simp only [stepGen, flowGen, h, smul_zero, MeasureTheory.integral_zero]

/-- The rest of a propagator, from the parameter `w` on, is a propagator over the unit interval. -/
theorem rest_eq_prop {A : ℝ → Matrix n n ℂ} (hA : Continuous A) (w : ℝ) :
    propInv A w * prop A 1 = prop (fun s => ((1 - w : ℝ) : ℂ) • A (w + (1 - w) * s)) 1 := by
  have hc : Continuous fun s : ℝ => ((1 - w : ℝ) : ℂ) • A (w + (1 - w) * s) :=
    (hA.comp (by fun_prop)).const_smul _
  have h : ∀ s, HasDerivAt (fun s : ℝ => propInv A w * prop A (w + (1 - w) * s))
      ((propInv A w * prop A (w + (1 - w) * s)) *
        (((1 - w : ℝ) : ℂ) • A (w + (1 - w) * s))) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => w + (1 - w) * s) (1 - w) s := by
      simpa using ((hasDerivAt_id' s).const_mul (1 - w)).const_add w
    have h2 := ((hasDerivAt_prop hA (w + (1 - w) * s)).scomp s h1).const_mul (propInv A w)
    have e : propInv A w * ((1 - w) • (prop A (w + (1 - w) * s) * A (w + (1 - w) * s))) =
        (propInv A w * prop A (w + (1 - w) * s)) * (((1 - w : ℝ) : ℂ) • A (w + (1 - w) * s)) := by
      have e1 : ∀ M : Matrix n n ℂ, (1 - w) • M = ((1 - w : ℝ) : ℂ) • M := fun _ => rfl
      rw [e1, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [← e]; exact h2
  have h3 := prop_unique hc h 1
  rwa [mul_zero, add_zero, mul_one, add_sub_cancel, propInv_mul_prop hA, Matrix.one_mul] at h3

/-- A right inverse of a propagator is the inverse propagator. -/
theorem eq_propInv {A : ℝ → Matrix n n ℂ} (hA : Continuous A) {B : Matrix n n ℂ} {t : ℝ}
    (h : prop A t * B = 1) : B = propInv A t := by
  calc B = propInv A t * prop A t * B := by rw [propInv_mul_prop hA, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

theorem rest_inv_eq_propInv {A : ℝ → Matrix n n ℂ} (hA : Continuous A) (w : ℝ) :
    propInv A 1 * prop A w = propInv (fun s => ((1 - w : ℝ) : ℂ) • A (w + (1 - w) * s)) 1 := by
  have hc : Continuous fun s : ℝ => ((1 - w : ℝ) : ℂ) • A (w + (1 - w) * s) :=
    (hA.comp (by fun_prop)).const_smul _
  refine eq_propInv hc ?_
  rw [← rest_eq_prop hA, Matrix.mul_assoc, ← Matrix.mul_assoc (prop A 1), prop_mul_propInv hA,
    Matrix.one_mul, propInv_mul_prop hA]

/-- A similarity of a propagator is the propagator of the transformed generators. -/
theorem conj_prop {A : ℝ → Matrix n n ℂ} (hA : Continuous A) {M Mi : Matrix n n ℂ} (hM : M * Mi = 1)
    (t : ℝ) : Mi * prop A t * M = prop (fun s => Mi * A s * M) t := by
  have hc : Continuous fun s => Mi * A s * M := (continuous_const.mul hA).mul continuous_const
  have h : ∀ s, HasDerivAt (fun s => Mi * prop A s * M) ((Mi * prop A s * M) * (Mi * A s * M)) s :=
    fun s => by
      have h1 := ((hasDerivAt_prop hA s).const_mul Mi).mul_const M
      have e : Mi * (prop A s * A s) * M = (Mi * prop A s * M) * (Mi * A s * M) := by
        calc Mi * (prop A s * A s) * M = Mi * prop A s * 1 * A s * M := by
              rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [← hM]; simp only [Matrix.mul_assoc]
      rw [← e]; exact h1
  have h3 := prop_unique hc h t
  rwa [prop_zero, Matrix.mul_one, mul_eq_one_comm.mp hM, Matrix.one_mul] at h3

theorem conj_propInv {A : ℝ → Matrix n n ℂ} (hA : Continuous A) {M Mi : Matrix n n ℂ}
    (hM : M * Mi = 1) (t : ℝ) : Mi * propInv A t * M = propInv (fun s => Mi * A s * M) t := by
  have hc : Continuous fun s => Mi * A s * M := (continuous_const.mul hA).mul continuous_const
  refine eq_propInv hc ?_
  rw [← conj_prop hA hM]
  calc Mi * prop A t * M * (Mi * propInv A t * M) = Mi * prop A t * (M * Mi) * propInv A t * M := by
        simp only [Matrix.mul_assoc]
    _ = Mi * (prop A t * propInv A t) * M := by rw [hM, Matrix.mul_one, Matrix.mul_assoc Mi]
    _ = 1 := by rw [prop_mul_propInv hA, Matrix.mul_one, mul_eq_one_comm.mp hM]

variable {ι : Type*}

/-- `MatNorm.propagator_le` with a bound that depends on the position: Eq. (250) for a list `l` of
positions, with the exact generators `A a` and the restricted generators `B a`. -/
theorem propagator_sum_le (p : MatNorm n) {A B : ι → ℝ → Matrix n n ℂ} (l : List ι)
    (hA : ∀ a, Continuous (A a)) (hB : ∀ a, Continuous (B a)) {G Gi : Matrix n n ℂ}
    (hG : G * Gi = 1) {ε : ι → ℝ}
    (h : ∀ l₁ a l₂, l = l₁ ++ a :: l₂ → ∀ w ∈ Set.Icc (0 : ℝ) 1,
      p (Gi * propListInv (l₂.map B) * (propInv (B a) 1 * prop (B a) w) * (A a w - B a w) *
        (propInv (B a) w * prop (B a) 1) * (propList (l₂.map B) * G)) ≤ ε a) :
    p (Gi * (propListInv (l.map A) * propList (l.map B)) * G - 1) ≤ Real.exp (l.map ε).sum - 1 ∧
      p (Gi * (propListInv (l.map B) * propList (l.map A)) * G - 1) ≤
        Real.exp (l.map ε).sum - 1 := by
  have hG' : Gi * G = 1 := mul_eq_one_comm.mp hG
  induction l with
  | nil => simp [propList, propListInv, hG', p.zero]
  | cons s l ih =>
    obtain ⟨i1, i2⟩ := ih fun l₁ t l₂ e => h (s :: l₁) t l₂ (by rw [e]; rfl)
    have hBl : propList (l.map B) * propListInv (l.map B) = 1 :=
      propList_mul_inv fun C hC => by obtain ⟨t, -, rfl⟩ := List.mem_map.mp hC; exact hB t
    have hM : propList (l.map B) * G * (Gi * propListInv (l.map B)) = 1 := by
      calc _ = propList (l.map B) * (G * Gi) * propListInv (l.map B) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hG, Matrix.mul_one, hBl]
    have hs := h [] s l rfl
    have hε : 0 ≤ ε s := (p.nonneg _).trans (hs 0 ⟨le_rfl, zero_le_one⟩)
    obtain ⟨j1, j2⟩ := p.interval_le (hA s) (hB s) hM hε hs
    have c1 : propListInv ((s :: l).map A) = propListInv (l.map A) * propInv (A s) 1 := by
      simp [propListInv]
    have c2 : propList ((s :: l).map B) = prop (B s) 1 * propList (l.map B) := by simp [propList]
    have c3 : propListInv ((s :: l).map B) = propListInv (l.map B) * propInv (B s) 1 := by
      simp [propListInv]
    have c4 : propList ((s :: l).map A) = prop (A s) 1 * propList (l.map A) := by simp [propList]
    set PB := propList (l.map B)
    set PBi := propListInv (l.map B)
    set PA := propList (l.map A)
    set PAi := propListInv (l.map A)
    rw [show ((s :: l).map ε).sum = ε s + (l.map ε).sum from List.sum_cons]
    constructor
    · have e : Gi * (propListInv ((s :: l).map A) * propList ((s :: l).map B)) * G =
          (Gi * (PAi * PB) * G) * (Gi * PBi * (propInv (A s) 1 * prop (B s) 1) * (PB * G)) := by
        rw [c1, c2]
        calc Gi * (PAi * propInv (A s) 1 * (prop (B s) 1 * PB)) * G
            = Gi * PAi * ((PB * PBi) * (propInv (A s) 1 * prop (B s) 1)) * PB * G := by
              rw [hBl, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = Gi * PAi * (PB * ((G * Gi) * PBi) * (propInv (A s) 1 * prop (B s) 1)) * PB * G := by
              rw [hG, Matrix.one_mul]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [e, add_comm]
      exact p.mul_sub_one_le i1 j1
    · have e : Gi * (propListInv ((s :: l).map B) * propList ((s :: l).map A)) * G =
          (Gi * PBi * (propInv (B s) 1 * prop (A s) 1) * (PB * G)) * (Gi * (PBi * PA) * G) := by
        rw [c3, c4]
        calc Gi * (PBi * propInv (B s) 1 * (prop (A s) 1 * PA)) * G
            = Gi * PBi * (propInv (B s) 1 * prop (A s) 1) * ((PB * PBi) * PA) * G := by
              rw [hBl, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = Gi * PBi * (propInv (B s) 1 * prop (A s) 1) * (PB * ((G * Gi) * PBi) * PA) * G := by
              rw [hG, Matrix.one_mul]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [e]
      exact p.mul_sub_one_le j2 i2

end Propagators

section Gates
variable {V κ : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Gates equal to the identity can be left out, for a list of positions. -/
theorem gprod_map_filter {ι : Type*} (p : ι → Bool) (G : ι → Gate V q) (l : List ι)
    (h : ∀ i ∈ l, p i = false → (G i).op = 1) : gprod ((l.filter p).map G) = gprod (l.map G) := by
  rw [← gprod_map_idle p fun _ => ∅]
  refine gprod_map_congr fun i hi => ?_
  cases hp : p i
  · rw [if_neg (by simp), h i hi hp]; rfl
  · rw [if_pos rfl]

/-- Products over disjoint pieces can be combined piece by piece. -/
theorem prod_triple {X : κ → Finset V} {js : List κ} (hX : js.Pairwise fun i j => Disjoint (X i) (X j))
    {A B C : κ → Op V q} (hA : ∀ j ∈ js, SupportedOn (X j) (A j))
    (hB : ∀ j ∈ js, SupportedOn (X j) (B j)) (hC : ∀ j ∈ js, SupportedOn (X j) (C j)) :
    (js.map A).prodᴴ * (js.map B).prod * (js.map C).prod =
      (js.map fun j => (A j)ᴴ * B j * C j).prod := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.pairwise_cons] at hX
    have hd : Disjoint (X j) (suppUnion X js) := disjoint_suppUnion_right.mpr hX.1
    have hs : ∀ F : κ → Op V q, (∀ i ∈ j :: js, SupportedOn (X i) (F i)) →
        SupportedOn (suppUnion X js) (js.map F).prod := fun F hF => SupportedOn.list_prod fun M hM => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hM
      exact (hF i (List.mem_cons_of_mem j hi)).mono (subset_suppUnion hi)
    have ih := ih hX.2 (fun i hi => hA i (List.mem_cons_of_mem j hi))
      (fun i hi => hB i (List.mem_cons_of_mem j hi)) fun i hi => hC i (List.mem_cons_of_mem j hi)
    have hj : j ∈ j :: js := List.mem_cons_self
    simp only [List.map_cons, List.prod_cons]
    rw [← ih, conjTranspose_mul]
    set PA := (js.map A).prod
    set PB := (js.map B).prod
    set PC := (js.map C).prod
    have c1 : (A j)ᴴ * B j * PAᴴ = PAᴴ * ((A j)ᴴ * B j) :=
      ((hA j hj).conjTranspose.mul (hB j hj)).mul_comm (hs A hA).conjTranspose hd
    have c2 : C j * (PAᴴ * PB) = PAᴴ * PB * C j :=
      (hC j hj).mul_comm ((hs A hA).conjTranspose.mul (hs B hB)) hd
    calc PAᴴ * (A j)ᴴ * (B j * PB) * (C j * PC) = PAᴴ * ((A j)ᴴ * B j) * PB * C j * PC := by
          simp only [Matrix.mul_assoc]
      _ = (A j)ᴴ * B j * (PAᴴ * PB * C j) * PC := by rw [← c1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← c2]; simp only [Matrix.mul_assoc]

/-- If a weight `ω` on supports pays for a similarity, the norm after the similarity is at most the
weighted norm. -/
theorem norm_conj_le_wnorm (ω : SupportWeight V) {l : List (Gate V q)}
    (h : ∀ (W : Finset V) (D : Op V q), SupportedOn W D →
      ‖ginv l * D * gprod l‖ ≤ ω.w W * ‖D‖) (D : Op V q) :
    ‖ginv l * D * gprod l‖ ≤ ω.wnorm D := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨F, ⟨h1, h2⟩, h3⟩ := ω.exists_decomp hr
  refine lt_of_le_of_lt ?_ h3
  rw [← h2, Matrix.mul_sum, Matrix.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun W _ => h W (F W) (h1 W))

/-- Relative changes multiply after a similarity. -/
theorem conj_mul_sub_one_le (p : MatNorm (Word V q)) {X Xi : Op V q} (hX : X * Xi = 1) {M N : Op V q}
    {a b : ℝ} (hM : p (Xi * (M - 1) * X) ≤ Real.exp a - 1) (hN : p (Xi * (N - 1) * X) ≤ Real.exp b - 1) :
    p (Xi * (M * N - 1) * X) ≤ Real.exp (a + b) - 1 := by
  have e : ∀ M : Op V q, Xi * (M - 1) * X = Xi * M * X - 1 := fun M => by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_eq_one_comm.mp hX]
  have e1 : Xi * (M * N) * X = (Xi * M * X) * (Xi * N * X) := by
    calc Xi * (M * N) * X = Xi * M * 1 * N * X := by
          rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hX]; simp only [Matrix.mul_assoc]
  rw [e] at hM hN ⊢
  rw [e1]
  exact p.mul_sub_one_le hM hN

/-- A product of small changes after a similarity, in any norm. -/
theorem conj_gprod_sub_one_le {ι : Type*} (p : MatNorm (Word V q)) {X Xi : Op V q} (hX : X * Xi = 1)
    {g : ι → Gate V q} {δ : ι → ℝ} {l : List ι}
    (h : ∀ a ∈ l, p (Xi * ((g a).op - 1) * X) ≤ δ a) :
    p (Xi * (gprod (l.map g) - 1) * X) ≤ Real.exp (l.map δ).sum - 1 := by
  induction l with
  | nil => simp [p.zero]
  | cons a l ih =>
    rw [List.map_cons, gprod_cons, List.map_cons, List.sum_cons]
    exact conj_mul_sub_one_le p hX ((h a List.mem_cons_self).trans
      (by linarith [Real.add_one_le_exp (δ a)])) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

theorem conj_ginv_sub_one_le {ι : Type*} (p : MatNorm (Word V q)) {X Xi : Op V q} (hX : X * Xi = 1)
    {g : ι → Gate V q} {δ : ι → ℝ} {l : List ι}
    (h : ∀ a ∈ l, p (Xi * ((g a).inv - 1) * X) ≤ δ a) :
    p (Xi * (ginv (l.map g) - 1) * X) ≤ Real.exp (l.map δ).sum - 1 := by
  have h1 := conj_gprod_sub_one_le p hX (g := fun a => (g a).symm) (δ := δ) (l := l.reverse)
    fun a ha => h a (List.mem_reverse.mp ha)
  rwa [gprod_map_symm, List.reverse_reverse, List.map_reverse, List.sum_reverse] at h1

end Gates

/-- The adjoint of a relative change, seen in the adjoint norm. -/
theorem conj_adjoint_sub_one {n : Type*} [Fintype n] [DecidableEq n] (p : MatNorm n)
    (X Xi F : Matrix n n ℂ) :
    p (Xi * (Fᴴ - 1) * X) = Restoration.starNorm p (Xᴴ * (F - 1) * Xiᴴ) := by
  rw [Restoration.starNorm_apply, conjTranspose_mul, conjTranspose_mul, conjTranspose_sub,
    conjTranspose_one, conjTranspose_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The operator norm is invariant under adjoints. -/
theorem starNorm_op {n : Type*} [Fintype n] [DecidableEq n] :
    Restoration.starNorm (MatNorm.op n) = MatNorm.op n := by
  have h : (Restoration.starNorm (MatNorm.op n)).toFun = (MatNorm.op n).toFun :=
    funext fun A => l2_opNorm_conjTranspose A
  revert h
  generalize Restoration.starNorm (MatNorm.op n) = a
  generalize MatNorm.op n = b
  intro h
  cases a; cases b
  simpa using h

end RegularAmplitude

open RegularAmplitude

/-! ### Schedules -/

/-- The combinatorial data of a product of restorations. The atoms `a : ι` have supports `S a`. The atoms
in `root` are present from the beginning. The atoms in the list `order`, the *anchors*, are restored one
after another. Other values of `a` are not used. -/
structure Schedule (V ι : Type*) where
  S : ι → Finset V
  root : Finset ι
  order : List ι
  nodup : order.Nodup
  notMem_root : ∀ a ∈ order, a ∉ root

namespace Schedule

variable {V ι : Type*} [DecidableEq ι] (σ : Schedule V ι)

/-- The restored atoms. -/
def anchors : Finset ι := σ.order.toFinset

/-- All atoms. -/
def atoms : Finset ι := σ.root ∪ σ.anchors

/-- The atoms that are present when `a` is restored: the root atoms and the anchors before `a`. -/
def before (a : ι) : Finset ι := σ.root ∪ (σ.order.takeWhile fun c => decide (c ≠ a)).toFinset

/-- The anchors after `a`, in their order. -/
def after (a : ι) : List ι := Restoration.after σ.order a

variable {σ} {a c : ι}

theorem mem_anchors : a ∈ σ.anchors ↔ a ∈ σ.order := List.mem_toFinset

theorem mem_atoms : a ∈ σ.atoms ↔ a ∈ σ.root ∨ a ∈ σ.order := by
  rw [atoms, mem_union, mem_anchors]

theorem mem_atoms_of_mem_root (h : a ∈ σ.root) : a ∈ σ.atoms := mem_atoms.mpr (Or.inl h)

theorem mem_atoms_of_mem_order (h : a ∈ σ.order) : a ∈ σ.atoms := mem_atoms.mpr (Or.inr h)

theorem mem_atoms_of_mem_before (h : c ∈ σ.before a) : c ∈ σ.atoms := by
  rcases mem_union.mp h with h | h
  · exact mem_atoms_of_mem_root h
  · exact mem_atoms_of_mem_order ((List.takeWhile_sublist _).subset (List.mem_toFinset.mp h))

/-- For an anchor in the list `l₁ ++ a :: l₂` the present atoms are `l₁` and the root, and `l₂` comes
after. -/
theorem before_eq {l₁ l₂ : List ι} (h : σ.order = l₁ ++ a :: l₂) :
    σ.before a = σ.root ∪ l₁.toFinset := by
  rw [before, h, Restoration.takeWhile_eq (h ▸ σ.nodup)]

theorem after_eq {l₁ l₂ : List ι} (h : σ.order = l₁ ++ a :: l₂) : σ.after a = l₂ := by
  rw [after, h, RegularAmplitude.after_eq (h ▸ σ.nodup)]

variable (σ)

theorem disjoint_root_takeWhile (a : ι) :
    Disjoint σ.root (σ.order.takeWhile fun c => decide (c ≠ a)).toFinset :=
  Finset.disjoint_left.mpr fun c hc h => σ.notMem_root c
    ((List.takeWhile_sublist _).subset (List.mem_toFinset.mp h)) hc

theorem disjoint_root_anchors : Disjoint σ.root σ.anchors :=
  Finset.disjoint_left.mpr fun c hc h => σ.notMem_root c (mem_anchors.mp h) hc

/-- A sum over the anchors is a sum over the list. -/
theorem sum_order {M : Type*} [AddCommMonoid M] (f : ι → M) :
    (σ.order.map f).sum = ∑ a ∈ σ.anchors, f a := (List.sum_toFinset f σ.nodup).symm

/-- The anchor `a` and the later ones form a sublist of the order. -/
theorem cons_after_sublist {a : ι} (ha : a ∈ σ.order) : (a :: σ.after a).Sublist σ.order := by
  obtain ⟨l₁, l₂, e⟩ := List.append_of_mem ha
  rw [after_eq e, e]
  exact List.sublist_append_right _ _

/-- The part of a schedule formed by the atoms with `A a`, in their inherited order. -/
def sub (A : ι → Prop) [DecidablePred A] : Schedule V ι where
  S := σ.S
  root := σ.root.filter A
  order := σ.order.filter fun a => A a
  nodup := σ.nodup.filter _
  notMem_root a ha h := σ.notMem_root a (List.mem_filter.mp ha).1 (mem_filter.mp h).1

section Sub
variable {σ} {A : ι → Prop} [DecidablePred A]

theorem mem_sub_order {a : ι} : a ∈ (σ.sub A).order ↔ a ∈ σ.order ∧ A a := by
  change a ∈ σ.order.filter (fun a => A a) ↔ _
  rw [List.mem_filter, decide_eq_true_eq]

theorem sub_atoms : (σ.sub A).atoms = σ.atoms.filter A := by
  ext a
  rw [mem_filter, mem_atoms, mem_atoms, mem_sub_order]
  change a ∈ σ.root.filter A ∨ _ ↔ _
  rw [mem_filter]
  tauto

theorem sub_before {a : ι} (ha : A a) : (σ.sub A).before a = (σ.before a).filter A := by
  rw [before, before, filter_union]
  change σ.root.filter A ∪ ((σ.order.filter fun a => A a).takeWhile fun c => decide (c ≠ a)).toFinset = _
  rw [takeWhile_filter _ (by simpa using ha), List.toFinset_filter]
  simp

end Sub

/-! ### Operators on a schedule -/

/-- Operators for the atoms of a schedule: Hermitian matrices with the prescribed supports. -/
structure Ops (σ : Schedule V ι) (q : ℕ) where
  toFun : ι → Op V q
  herm : ∀ a, (toFun a).IsHermitian
  supp : ∀ a, SupportedOn (σ.S a) (toFun a)

namespace Ops
variable {σ} {q : ℕ}

instance : CoeFun (σ.Ops q) fun _ => ι → Op V q := ⟨Ops.toFun⟩

@[ext] theorem ext {k k' : σ.Ops q} (h : ∀ a, k a = k' a) : k = k' := by
  cases k; cases k'; congr; exact funext h

variable (k k' : σ.Ops q)

/-- Keep the operators of the atoms with `A a` and replace the others by zero. The deleted atoms keep
their positions in the schedule. -/
def keep (A : ι → Prop) [DecidablePred A] : σ.Ops q where
  toFun a := if A a then k a else 0
  herm a := by split_ifs; exacts [k.herm a, isHermitian_zero]
  supp a := by split_ifs; exacts [k.supp a, supportedOn_zero _]

/-- Delete the atoms in `C`. -/
def cut (C : Finset ι) : σ.Ops q := k.keep fun a => a ∉ C

variable {k k'} {A B : ι → Prop} [DecidablePred A] [DecidablePred B] {C C₁ C₂ : Finset ι}

theorem keep_of_pos {a : ι} (h : A a) : k.keep A a = k a := if_pos h

theorem keep_of_neg {a : ι} (h : ¬ A a) : k.keep A a = 0 := if_neg h

theorem cut_of_mem {a : ι} (h : a ∈ C) : k.cut C a = 0 := if_neg (not_not.mpr h)

theorem cut_of_notMem {a : ι} (h : a ∉ C) : k.cut C a = k a := if_pos h

theorem keep_keep : (k.keep A).keep B = k.keep fun a => A a ∧ B a := by
  ext1 a
  by_cases h1 : A a <;> by_cases h2 : B a
  · rw [keep_of_pos h2, keep_of_pos h1, keep_of_pos ⟨h1, h2⟩]
  · rw [keep_of_neg h2, keep_of_neg fun h => h2 h.2]
  · rw [keep_of_pos h2, keep_of_neg h1, keep_of_neg fun h => h1 h.1]
  · rw [keep_of_neg h2, keep_of_neg fun h => h2 h.2]

theorem keep_congr (h : ∀ a, A a ↔ B a) : k.keep A = k.keep B := by
  ext1 a
  by_cases h1 : A a
  · rw [keep_of_pos h1, keep_of_pos ((h a).mp h1)]
  · rw [keep_of_neg h1, keep_of_neg fun h2 => h1 ((h a).mpr h2)]

/-- Only the operators that are kept matter. -/
theorem keep_eq_keep (h : ∀ a, A a → k' a = k a) : k'.keep A = k.keep A := by
  ext1 a
  by_cases h1 : A a
  · rw [keep_of_pos h1, keep_of_pos h1, h a h1]
  · rw [keep_of_neg h1, keep_of_neg h1]

theorem cut_cut : (k.cut C₂).cut C₁ = k.cut (C₁ ∪ C₂) := by
  rw [cut, cut, keep_keep, cut]
  exact keep_congr fun a => by rw [mem_union, not_or, and_comm]

theorem cut_empty : k.cut ∅ = k := by
  ext1 a; exact cut_of_notMem (notMem_empty a)

/-- The operators of a part of the schedule. -/
def sub (k : σ.Ops q) (A : ι → Prop) [DecidablePred A] : (σ.sub A).Ops q := ⟨k.toFun, k.herm, k.supp⟩

/-- Operators for a part of the schedule, extended by zero. -/
def extend (k : (σ.sub A).Ops q) : σ.Ops q := (⟨k.toFun, k.herm, k.supp⟩ : σ.Ops q).keep A

theorem extend_sub (k : σ.Ops q) (A : ι → Prop) [DecidablePred A] : (k.sub A).extend = k.keep A := rfl

variable (k)

/-- The Hamiltonian of the root atoms. -/
def K₀ : Op V q := ∑ a ∈ σ.root, k a

/-- The total Hamiltonian. -/
def K : Op V q := ∑ a ∈ σ.atoms, k a

/-- The square root of the initial Gibbs operator, `S(0)` in Eq. (249). -/
def S₀ [Fintype V] [DecidableEq V] : Op V q := gibbsRoot k.K₀

theorem sum_isHermitian (s : Finset ι) : (∑ c ∈ s, k c).IsHermitian :=
  EvoAux.isHermitian_sum fun c _ => k.herm c

/-- A sum of operators with supports in `X`. Zero operators do not matter. -/
theorem supportedOn_sum [Fintype V] [DecidableEq V] {k : σ.Ops q} {X : Finset V} {s : Finset ι}
    (h : ∀ c ∈ s, k c ≠ 0 → σ.S c ⊆ X) : SupportedOn X (∑ c ∈ s, k c) := SupportedOn.sum fun c hc => by
  by_cases h0 : k c = 0
  · rw [h0]; exact supportedOn_zero _
  · exact (k.supp c).mono (h c hc h0)

/-- A sum over atoms is the sum over the pieces of a partition. -/
theorem sum_eq_sum_keep {κ : Type*} [DecidableEq κ] {k : σ.Ops q} {β : ι → κ} {js : List κ}
    (hjs : js.Nodup) {s : Finset ι} (h : ∀ c ∈ s, k c ≠ 0 → β c ∈ js) :
    ∑ c ∈ s, k c = (js.map fun j => ∑ c ∈ s, (k.keep fun c => β c = j) c).sum := by
  rw [← List.sum_toFinset _ hjs, sum_comm]
  refine sum_congr rfl fun c hc => ?_
  change k c = ∑ j ∈ js.toFinset, if β c = j then k c else 0
  rw [sum_ite_eq]
  split_ifs with h1
  · rfl
  · by_contra h0
    exact h1 (List.mem_toFinset.mpr (h c hc h0))

/-- The operators of the atoms inside `X` after the deletion of `C`. Atoms with empty support are counted
here. -/
def inside [DecidableEq V] (C : Finset ι) (X : Finset V) : σ.Ops q := k.keep fun c => c ∉ C ∧ σ.S c ⊆ X

/-- The operators of the atoms outside `X` after the deletion of `C`. -/
def outside [DecidableEq V] (C : Finset ι) (X : Finset V) : σ.Ops q :=
  k.keep fun c => c ∉ C ∧ ¬ σ.S c ⊆ X

/-- The initial roots agree if no root atom is changed. -/
theorem K₀_congr {k k' : σ.Ops q} (h : ∀ a ∈ σ.root, k' a = k a) : k'.K₀ = k.K₀ := sum_congr rfl h

theorem K₀_cut {C : Finset ι} (hC : Disjoint C σ.root) : (k.cut C).K₀ = k.K₀ :=
  K₀_congr fun _ ha => cut_of_notMem fun h => Finset.disjoint_left.mp hC h ha

end Ops

/-! ### Regions, affected anchors and zones -/

/-- For every anchor `a` the region `Ω a` of its gate, and the atoms `data a` on which this gate depends.
The supports of these atoms lie in the region. -/
structure Layout (σ : Schedule V ι) where
  Ω : ι → Finset V
  data : ι → Finset ι
  self_mem : ∀ a ∈ σ.order, a ∈ data a
  data_atoms : ∀ a ∈ σ.order, ∀ c ∈ data a, c ∈ σ.atoms
  data_subset : ∀ a ∈ σ.order, ∀ c ∈ data a, σ.S c ⊆ Ω a

/-- The layout in which the gate at `a` can depend on all atoms with supports in the region `Ω a`. -/
def regionLayout [DecidableEq V] (Ω : ι → Finset V) (hΩ : ∀ a ∈ σ.order, σ.S a ⊆ Ω a) : σ.Layout where
  Ω := Ω
  data a := {c ∈ σ.atoms | σ.S c ⊆ Ω a}
  self_mem a ha := mem_filter.mpr ⟨mem_atoms_of_mem_order ha, hΩ a ha⟩
  data_atoms _ _ _ hc := (mem_filter.mp hc).1
  data_subset _ _ _ hc := (mem_filter.mp hc).2

namespace Layout
variable {σ} (Λ : σ.Layout)

theorem subset {a : ι} (ha : a ∈ σ.order) : σ.S a ⊆ Λ.Ω a := Λ.data_subset a ha a (Λ.self_mem a ha)

/-- An anchor is *affected* by a change of the atoms in `C` if its gate depends on one of them. -/
def Affected (C : Finset ι) (a : ι) : Prop := ∃ c ∈ C, c ∈ Λ.data a

instance (C : Finset ι) : DecidablePred (Λ.Affected C) := fun a => by
  unfold Affected; infer_instance

variable [DecidableEq V]

/-- The anchors reached from the affected ones: the affected anchors, and the anchors whose regions meet
the region of an earlier reached anchor, see `reached`. -/
def reach (C : Finset ι) : List ι := reached Λ.Ω (Λ.Affected C) σ.order ∅

/-- The union of the regions of the reached anchors. -/
def zone (C : Finset ι) : Finset V := suppUnion Λ.Ω (Λ.reach C)

/-- The union of the regions of the affected anchors. -/
def affectedZone (C : Finset ι) : Finset V := suppUnion Λ.Ω (σ.order.filter fun a => Λ.Affected C a)

variable {Λ} {C C₁ C₂ : Finset ι} {a : ι}

theorem reach_sublist (Λ : σ.Layout) (C : Finset ι) : (Λ.reach C).Sublist σ.order :=
  reached_sublist _ _ _ _

theorem mem_order_of_mem_reach (h : a ∈ Λ.reach C) : a ∈ σ.order := (Λ.reach_sublist C).subset h

theorem nodup_reach (Λ : σ.Layout) (C : Finset ι) : (Λ.reach C).Nodup :=
  σ.nodup.sublist (Λ.reach_sublist C)

theorem mem_reach_of_affected (ha : a ∈ σ.order) (h : Λ.Affected C a) : a ∈ Λ.reach C :=
  mem_reached_of_mem ha h

theorem region_subset_zone (h : a ∈ Λ.reach C) : Λ.Ω a ⊆ Λ.zone C := subset_suppUnion h

theorem affectedZone_subset_zone (Λ : σ.Layout) (C : Finset ι) : Λ.affectedZone C ⊆ Λ.zone C :=
  suppUnion_subset_iff.mpr fun a ha => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
    exact region_subset_zone (mem_reach_of_affected h1 (by simpa using h2))

theorem sum_reach {M : Type*} [AddCommMonoid M] (Λ : σ.Layout) (C : Finset ι) (f : ι → M) :
    ((Λ.reach C).map f).sum = ∑ a ∈ (Λ.reach C).toFinset, f a :=
  (List.sum_toFinset f (Λ.nodup_reach C)).symm

/-- A cost of the reached anchors is at most that of all anchors with regions in a set that contains the
zone. -/
theorem sum_reach_le (Λ : σ.Layout) {C : Finset ι} {W : Finset V} (hW : Λ.zone C ⊆ W) {f : ι → ℝ}
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ (Λ.reach C).toFinset, f a ≤ ∑ a ∈ σ.anchors with Λ.Ω a ⊆ W, f a :=
  sum_le_sum_of_subset_of_nonneg (fun a ha => by
    have ha := List.mem_toFinset.mp ha
    exact mem_filter.mpr ⟨mem_anchors.mpr (mem_order_of_mem_reach ha),
      (region_subset_zone ha).trans hW⟩) fun _ _ _ => hf _

/-! #### Several cuts -/

theorem affected_union : Λ.Affected (C₁ ∪ C₂) a ↔ Λ.Affected C₁ a ∨ Λ.Affected C₂ a := by
  simp only [Affected, mem_union, or_and_right, exists_or]

/-- The anchors reached from a union of cuts are those reached from one of them. -/
theorem mem_reach_union : a ∈ Λ.reach (C₁ ∪ C₂) ↔ a ∈ Λ.reach C₁ ∨ a ∈ Λ.reach C₂ := by
  have h := mem_reached_or (S := Λ.Ω) (D₁ := Λ.Affected C₁) (D₂ := Λ.Affected C₂) σ.order ∅ ∅ a
  rw [union_self, ← reached_congr (D := Λ.Affected (C₁ ∪ C₂)) (fun _ _ => rfl)
    fun _ _ => affected_union] at h
  exact h

theorem zone_union : Λ.zone (C₁ ∪ C₂) = Λ.zone C₁ ∪ Λ.zone C₂ := by
  ext x
  simp only [zone, mem_union, mem_suppUnion, mem_reach_union, or_and_right, exists_or]

/-- If the regions are not empty, cuts with disjoint zones reach different anchors. -/
theorem notMem_reach_of_disjoint (hne : ∀ a ∈ σ.order, (Λ.Ω a).Nonempty)
    (h : Disjoint (Λ.zone C₁) (Λ.zone C₂)) : ∀ a ∈ Λ.reach C₁, a ∉ Λ.reach C₂ := fun a h1 h2 => by
  obtain ⟨x, hx⟩ := hne a (mem_order_of_mem_reach h1)
  exact Finset.disjoint_left.mp h (region_subset_zone h1 hx) (region_subset_zone h2 hx)

variable {τ : Type*} {Cs : τ → Finset ι} {vs : List τ}

theorem mem_reach_suppUnion : a ∈ Λ.reach (suppUnion Cs vs) ↔ ∃ v ∈ vs, a ∈ Λ.reach (Cs v) := by
  induction vs with
  | nil =>
    have h : Λ.reach ∅ = [] := reached_eq_nil fun a _ h => by simp [Affected] at h
    simp [h]
  | cons v vs ih => rw [suppUnion_cons, mem_reach_union, ih]; simp

theorem zone_suppUnion : Λ.zone (suppUnion Cs vs) = suppUnion (fun v => Λ.zone (Cs v)) vs := by
  ext x
  simp only [zone, mem_suppUnion, mem_reach_suppUnion]
  constructor
  · rintro ⟨a, ⟨v, hv, ha⟩, hx⟩; exact ⟨v, hv, a, ha, hx⟩
  · rintro ⟨v, hv, a, ha, hx⟩; exact ⟨a, ⟨v, hv, ha⟩, hx⟩

/-! #### Cones along the anchors -/

variable (Λ)

/-- The anchors reached from `Z`: those with regions that meet `Z` or the region of an earlier reached
anchor. -/
def reachFrom (Z : Finset V) : List ι := reached Λ.Ω (fun _ => False) σ.order Z

/-- The cone of `Z` along the list of the anchors: `Z` and the regions of the anchors reached from `Z`. -/
def coneOf (Z : Finset V) : Finset V := Z ∪ suppUnion Λ.Ω (Λ.reachFrom Z)

/-- A cost of the anchors reached from `Z` is at most that of all anchors with regions in a set that
contains the cone. -/
theorem sum_reachFrom_le {Z W : Finset V} (hW : Λ.coneOf Z ⊆ W) {f : ι → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ (Λ.reachFrom Z).toFinset, f a ≤ ∑ a ∈ σ.anchors with Λ.Ω a ⊆ W, f a :=
  sum_le_sum_of_subset_of_nonneg (fun a ha => by
    have ha := List.mem_toFinset.mp ha
    exact mem_filter.mpr ⟨mem_anchors.mpr ((reached_sublist _ _ _ _).subset ha),
      ((subset_suppUnion ha).trans subset_union_right).trans hW⟩) fun _ _ _ => hf _

/-- The zone of a cut lies in the cone of the affected regions. -/
theorem zone_subset_coneOf (C : Finset ι) : Λ.zone C ⊆ Λ.coneOf (Λ.affectedZone C) := by
  have h := suppUnion_reached_subset_cone (S := Λ.Ω) (D := Λ.Affected C) σ.order
    (Z := ∅) (W := Λ.affectedZone C) (empty_subset _) fun a ha h =>
      subset_suppUnion (List.mem_filter.mpr ⟨ha, by simpa using h⟩)
  rwa [empty_union] at h

/-- The cone of a list of gates with supports in the regions. -/
theorem cone_subset_coneOf [Fintype V] {q : ℕ} {G : ι → Gate V q}
    (hG : ∀ a ∈ σ.order, (G a).supp ⊆ Λ.Ω a) {l : List ι} (hl : l.Sublist σ.order) (Z : Finset V) :
    cone (l.map G) Z ⊆ Λ.coneOf Z := by
  refine (cone_map_subset (S := Λ.Ω) (fun a ha => hG a (hl.subset ha)) Z).trans ?_
  exact suppUnion_reached_subset hl Subset.rfl (fun _ _ => Subset.rfl) fun _ _ => id

/-- The regions of a part of the schedule. -/
def sub (A : ι → Prop) [DecidablePred A] : (σ.sub A).Layout where
  Ω := Λ.Ω
  data a := (Λ.data a).filter A
  self_mem a ha := mem_filter.mpr ⟨Λ.self_mem a (mem_sub_order.mp ha).1, (mem_sub_order.mp ha).2⟩
  data_atoms a ha c hc := by
    rw [sub_atoms, mem_filter]
    exact ⟨Λ.data_atoms a (mem_sub_order.mp ha).1 c (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩
  data_subset a ha c hc := Λ.data_subset a (mem_sub_order.mp ha).1 c (mem_filter.mp hc).1

/-- Zones and cones in a part are smaller than those in the whole schedule. -/
theorem sub_subset (A : ι → Prop) [DecidablePred A] :
    (∀ C, (Λ.sub A).zone C ⊆ Λ.zone C) ∧ ∀ Z, (Λ.sub A).coneOf Z ⊆ Λ.coneOf Z := by
  constructor
  · intro C
    refine suppUnion_mono (reached_sublist_reached List.filter_sublist Subset.rfl
      (fun _ _ => Subset.rfl) fun a _ h => ?_).subset
    obtain ⟨c, hc, h1⟩ := h
    exact ⟨c, hc, (mem_filter.mp h1).1⟩
  · exact fun Z => suppUnion_reached_subset List.filter_sublist Subset.rfl (fun _ _ => Subset.rfl)
      fun _ _ => id

end Layout

/-! ### Geometry on the torus -/

namespace Layout
section Torus
variable {L : ℕ} [NeZero L] {σ : Schedule (Site L) ι} (Λ : σ.Layout)

/-- Cones along the anchors have radius at most `R`. -/
def ConeLE (R : ℕ) : Prop := ∀ Z, Λ.coneOf Z ⊆ nbhd Z R

variable {Λ} {C : Finset ι} {R : ℕ}

/-- **Layers.** If the anchors are sorted into layers with disjoint regions, and the diameters of the
layers sum to at most `R`, then cones have radius at most `R`. For `m` layers of diameter `r` take
`TotalDiamLE.of_le`. -/
theorem coneLE_of_layers {ls : List (List ι)} (hls : ls.flatten = σ.order)
    (h : TotalDiamLE Λ.Ω ls R) : Λ.ConeLE R := fun Z => by
  have h1 := h.reached_subset (D := fun _ => False) (Z := Z) (W := ∅) fun _ _ h => h.elim
  rwa [hls, union_empty] at h1

/-- **Blocks.** Group the anchors into blocks, such that the regions of the block `b` lie in one set `W b`
of diameter at most `D`. If the sets of two anchors meet, the anchors belong to one block, or the block of
the later anchor is higher. If all heights are below `N`, cones have radius at most `N D`. -/
theorem coneLE_of_blocks {κ : Type*} {β : ι → κ} {W : κ → Finset (Site L)} {f : κ → ℕ} {N D : ℕ}
    (hf : ∀ b, f b < N) (hD : ∀ b, DiamLE (W b) D) (hW : ∀ a ∈ σ.order, Λ.Ω a ⊆ W (β a))
    (h : σ.order.Pairwise fun a c => ¬ Disjoint (W (β a)) (W (β c)) →
      β a = β c ∨ f (β a) < f (β c)) : Λ.ConeLE (N * D) := fun Z => by
  have h1 := Restoration.cone_subset (q := 0) (g := fun a => Gate.idle (Λ.Ω a)) hf hD hW h Z
  rw [cone_map] at h1
  refine Subset.trans h1 fun x hx => ?_
  obtain ⟨z, hz, hxz⟩ := mem_thicken.mp hx
  exact mem_nbhd.mpr ⟨z, hz, by rwa [EvoAux.site_dist_comm]⟩

theorem ConeLE.sub (h : Λ.ConeLE R) (A : ι → Prop) [DecidablePred A] : (Λ.sub A).ConeLE R := fun Z =>
  ((Λ.sub_subset A).2 Z).trans (h Z)

theorem ConeLE.mono (h : Λ.ConeLE R) {R' : ℕ} (hR : R ≤ R') : Λ.ConeLE R' := fun Z =>
  (h Z).trans (nbhd_mono Subset.rfl hR)

/-- **The radius of the zone.** The zone of a cut lies in the `R`-neighborhood of the affected regions. -/
theorem ConeLE.zone_subset (h : Λ.ConeLE R) (C : Finset ι) : Λ.zone C ⊆ nbhd (Λ.affectedZone C) R :=
  (Λ.zone_subset_coneOf C).trans (h _)

/-- The case of `m` layers of regions with diameter at most `r`. -/
theorem zone_subset_nbhd_layers (C : Finset ι) {ls : List (List ι)} {m r : ℕ}
    (hls : ls.flatten = σ.order) (hm : ls.length ≤ m) (h : ∀ l ∈ ls, LayerDiam Λ.Ω l r) :
    Λ.zone C ⊆ nbhd (Λ.affectedZone C) (m * r) :=
  (coneLE_of_layers hls (TotalDiamLE.of_le hm h)).zone_subset C

/-- **Local form.** The radius of cones is needed only for some of the anchors, for instance for a segment
of the list. The other anchors are not affected, and their regions miss the `R`-neighborhood of the
affected regions. If `p` selects the anchors with `A a`, the hypothesis `h` is `(Λ.sub A).ConeLE R`. -/
theorem zone_subset_of_filter (C : Finset ι) (p : ι → Bool)
    (h : ∀ Z, Z ∪ suppUnion Λ.Ω (reached Λ.Ω (fun _ => False) (σ.order.filter p) Z) ⊆ nbhd Z R)
    (hp : ∀ a ∈ σ.order, p a = false → ¬ Λ.Affected C a ∧ Disjoint (Λ.Ω a) (nbhd (Λ.affectedZone C) R)) :
    Λ.zone C ⊆ nbhd (Λ.affectedZone C) R := by
  have h1 := suppUnion_reached_subset_cone (S := Λ.Ω) (D := Λ.Affected C)
    (σ.order.filter p) (Z := ∅) (W := Λ.affectedZone C) (empty_subset _) fun a ha h =>
      subset_suppUnion (List.mem_filter.mpr ⟨(List.mem_filter.mp ha).1, by simpa using h⟩)
  have h2 := h1.trans (h (Λ.affectedZone C))
  rw [zone, reach, reached_filter p σ.order ∅ hp h2]
  exact subset_union_right.trans h2

/-- The local form for layers of regions. -/
theorem zone_subset_nbhd_layers_of_filter (C : Finset ι) (p : ι → Bool) {ls : List (List ι)} {m r : ℕ}
    (hls : ls.flatten = σ.order.filter p) (hm : ls.length ≤ m) (h : ∀ l ∈ ls, LayerDiam Λ.Ω l r)
    (hp : ∀ a ∈ σ.order, p a = false →
      ¬ Λ.Affected C a ∧ Disjoint (Λ.Ω a) (nbhd (Λ.affectedZone C) (m * r))) :
    Λ.zone C ⊆ nbhd (Λ.affectedZone C) (m * r) := by
  refine zone_subset_of_filter C p (fun Z => ?_) hp
  have h1 := (TotalDiamLE.of_le hm h).reached_subset (D := fun _ => False) (Z := Z) (W := ∅)
    fun _ _ h => h.elim
  rwa [hls, union_empty] at h1

/-- **A segment of the list.** Let the anchors in a segment of the list be sorted into `m` layers of regions
with diameter at most `r`. If the anchors before and after the segment are not affected, and their regions
miss the `m r`-neighborhood of the affected regions, the zone lies in this neighborhood. -/
theorem zone_subset_nbhd_of_segment (C : Finset ι) {l₁ l₂ : List ι} {ls : List (List ι)} {m r : ℕ}
    (hσ : σ.order = l₁ ++ ls.flatten ++ l₂) (hm : ls.length ≤ m) (h : ∀ l ∈ ls, LayerDiam Λ.Ω l r)
    (hl : ∀ a, a ∈ l₁ ∨ a ∈ l₂ →
      ¬ Λ.Affected C a ∧ Disjoint (Λ.Ω a) (nbhd (Λ.affectedZone C) (m * r))) :
    Λ.zone C ⊆ nbhd (Λ.affectedZone C) (m * r) := by
  have hnd := σ.nodup
  rw [hσ, List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨-, -, h1⟩, -, h2⟩ := hnd
  refine zone_subset_nbhd_layers_of_filter C (fun a => decide (a ∈ ls.flatten)) ?_ hm h fun a ha hp => ?_
  · have e1 : l₁.filter (fun a => decide (a ∈ ls.flatten)) = [] := List.filter_eq_nil_iff.mpr
      fun a ha h3 => h1 a ha a (of_decide_eq_true h3) rfl
    have e2 : l₂.filter (fun a => decide (a ∈ ls.flatten)) = [] := List.filter_eq_nil_iff.mpr
      fun a ha h3 => h2 a (List.mem_append_right _ (of_decide_eq_true h3)) a ha rfl
    have e3 : ls.flatten.filter (fun a => decide (a ∈ ls.flatten)) = ls.flatten :=
      List.filter_eq_self.mpr fun a ha => decide_eq_true ha
    rw [hσ, List.filter_append, List.filter_append, e1, e2, e3, List.nil_append, List.append_nil]
  · rw [hσ, List.mem_append, List.mem_append] at ha
    have hp : a ∉ ls.flatten := of_decide_eq_false hp
    exact hl a (ha.imp_left fun h3 => h3.resolve_right hp)

/-- The affected regions are near the supports of the changed atoms. -/
theorem affectedZone_subset_nbhd (C : Finset ι) {r : ℕ} (hS : ∀ c ∈ C, (σ.S c).Nonempty)
    (hr : ∀ a ∈ σ.order, Λ.Affected C a → DiamLE (Λ.Ω a) r) :
    Λ.affectedZone C ⊆ nbhd (C.biUnion σ.S) r := by
  refine suppUnion_subset_iff.mpr fun a ha => ?_
  obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
  have h2 : Λ.Affected C a := by simpa using h2
  obtain ⟨c, hc, hca⟩ := h2
  obtain ⟨x, hx⟩ := hS c hc
  exact (hr a h1 ⟨c, hc, hca⟩).subset_nbhd (Finset.not_disjoint_iff.mpr
    ⟨x, Λ.data_subset a h1 c hca hx, mem_biUnion.mpr ⟨c, hc, hx⟩⟩)

/-- The zone lies in the neighborhood of radius `r + R` of the supports of the changed atoms, where `r`
bounds the diameters of the affected regions and `R` the radius of cones. -/
theorem ConeLE.zone_subset_cut (h : Λ.ConeLE R) (C : Finset ι) {r : ℕ}
    (hS : ∀ c ∈ C, (σ.S c).Nonempty) (hr : ∀ a ∈ σ.order, Λ.Affected C a → DiamLE (Λ.Ω a) r) :
    Λ.zone C ⊆ nbhd (C.biUnion σ.S) (r + R) := by
  rw [← nbhd_nbhd]
  exact (h.zone_subset C).trans (nbhd_mono (affectedZone_subset_nbhd C hS hr) le_rfl)

/-- Cuts whose affected regions are farther apart than twice the radius of cones have disjoint zones. -/
theorem ConeLE.disjoint_zone (h : Λ.ConeLE R) {C₁ C₂ : Finset ι}
    (hd : Disjoint (Λ.affectedZone C₁) (nbhd (Λ.affectedZone C₂) (R + R))) :
    Disjoint (Λ.zone C₁) (Λ.zone C₂) :=
  disjoint_of_subset_left (h.zone_subset C₁) (disjoint_of_subset_right (h.zone_subset C₂)
    (disjoint_nbhd_nbhd.mpr hd))

end Torus
end Layout

end Schedule

open Schedule

/-! ### Agreement of two layouts in a set -/

namespace Schedule.Layout
variable {V ι : Type*} [DecidableEq ι] [DecidableEq V] {σ σ' : Schedule V ι} {C : Finset ι}
  {W : Finset V}

/-- The region of `a` meets `W`, or `a` is supported in `W`. -/
def Near (Λ : σ.Layout) (W : Finset V) (a : ι) : Prop := ¬ Disjoint (Λ.Ω a) W ∨ σ.S a ⊆ W

instance (Λ : σ.Layout) (W : Finset V) : DecidablePred (Λ.Near W) := fun a => by
  unfold Near; infer_instance

/-- `Λ'` agrees with `Λ` in `W`: the anchors near `W` are the same, in the same order and with the same
regions, and their gates depend on the same atoms with supports in `W`. Away from `W` the two schedules can
have different atoms, orders and regions. -/
structure SameIn (Λ : σ.Layout) (Λ' : σ'.Layout) (W : Finset V) : Prop where
  order : (σ'.order.filter fun a => Λ'.Near W a) = σ.order.filter fun a => Λ.Near W a
  region : ∀ a ∈ σ.order, Λ.Near W a → Λ'.Ω a = Λ.Ω a
  data : ∀ a ∈ σ.order, Λ.Near W a → ∀ c,
    c ∈ Λ'.data a ∧ σ'.S c ⊆ W ↔ c ∈ Λ.data a ∧ σ.S c ⊆ W

variable {Λ : σ.Layout} {Λ' : σ'.Layout}

theorem near_of_subset {a : ι} (ha : a ∈ σ.order) (h : Λ.Ω a ⊆ W) : Λ.Near W a :=
  Or.inr ((Λ.subset ha).trans h)

theorem SameIn.near (h : Λ.SameIn Λ' W) {a : ι} :
    a ∈ σ'.order ∧ Λ'.Near W a ↔ a ∈ σ.order ∧ Λ.Near W a := by
  have h1 : a ∈ (σ'.order.filter fun a => Λ'.Near W a) ↔ a ∈ σ.order.filter fun a => Λ.Near W a := by
    rw [h.order]
  simpa [List.mem_filter] using h1

theorem SameIn.mem_data (h : Λ.SameIn Λ' W) {a : ι} (ha : a ∈ σ.order) (hW : Λ.Ω a ⊆ W) {c : ι} :
    c ∈ Λ'.data a ↔ c ∈ Λ.data a := by
  have hN := near_of_subset ha hW
  have h1 := h.data a ha hN c
  constructor
  · intro hc
    refine (h1.mp ⟨hc, (Λ'.data_subset a (h.near.mpr ⟨ha, hN⟩).1 c hc).trans ?_⟩).1
    rw [h.region a ha hN]; exact hW
  · exact fun hc => (h1.mpr ⟨hc, (Λ.data_subset a ha c hc).trans hW⟩).1

/-- The reached anchors are the same, if `W` contains the zone in the first schedule and the regions of the
affected anchors in the second schedule. -/
theorem SameIn.reach_eq (h : Λ.SameIn Λ' W) (hz : Λ.zone C ⊆ W)
    (hz' : ∀ a ∈ σ'.order, Λ'.Affected C a → Λ'.Ω a ⊆ W) : Λ'.reach C = Λ.reach C := by
  have hP' : ∀ a ∈ σ.order, Λ.Affected C a → Λ.Ω a ⊆ W := fun a ha hD =>
    (region_subset_zone (mem_reach_of_affected ha hD)).trans hz
  have hD : ∀ a ∈ σ.order, Λ.Near W a → (Λ'.Affected C a ↔ Λ.Affected C a) := fun a ha hN => by
    have key : Λ.Ω a ⊆ W → (Λ'.Affected C a ↔ Λ.Affected C a) := fun hW => by
      simp only [Affected, h.mem_data ha hW]
    exact ⟨fun h1 => (key (h.region a ha hN ▸ hz' a (h.near.mpr ⟨ha, hN⟩).1 h1)).mp h1,
      fun h1 => (key (hP' a ha h1)).mpr h1⟩
  -- both lists of reached anchors can be computed from the common list
  have e1 : Λ.reach C = reached Λ.Ω (Λ.Affected C) (σ.order.filter fun a => Λ.Near W a) ∅ := by
    refine reached_filter (W := W) _ _ _ (fun a ha hN => ?_) ?_
    · have hN : ¬ Λ.Near W a := by simpa using hN
      exact ⟨fun h1 => hN (near_of_subset ha (hP' a ha h1)), not_not.mp fun h1 => hN (Or.inl h1)⟩
    · rw [empty_union]
      refine Subset.trans (suppUnion_mono ?_) hz
      exact (reached_sublist_reached List.filter_sublist Subset.rfl (fun _ _ => Subset.rfl)
        fun _ _ => id).subset
  have e2 : reached Λ'.Ω (Λ'.Affected C) (σ'.order.filter fun a => Λ'.Near W a) ∅ =
      reached Λ.Ω (Λ.Affected C) (σ.order.filter fun a => Λ.Near W a) ∅ := by
    rw [h.order]
    refine reached_congr (fun a ha => ?_) fun a ha => ?_
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
      exact h.region a h1 (by simpa using h2)
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
      exact hD a h1 (by simpa using h2)
  have e3 : Λ'.reach C = reached Λ'.Ω (Λ'.Affected C) (σ'.order.filter fun a => Λ'.Near W a) ∅ := by
    refine reached_filter (W := W) _ _ _ (fun a ha hN => ?_) ?_
    · have hN : ¬ Λ'.Near W a := by simpa using hN
      exact ⟨fun h1 => hN (near_of_subset ha (hz' a ha h1)), not_not.mp fun h1 => hN (Or.inl h1)⟩
    · rw [empty_union, e2, ← e1]
      refine suppUnion_subset_iff.mpr fun a ha => ?_
      have h1 := mem_order_of_mem_reach ha
      have h2 := (region_subset_zone ha).trans hz
      rw [h.region a h1 (near_of_subset h1 h2)]
      exact h2
  rw [e3, e2, e1]

/-- The condition on the second schedule holds if all changed atoms there have a nonempty support in `W`. -/
theorem SameIn.affected_subset (h : Λ.SameIn Λ' W) (hz : Λ.zone C ⊆ W)
    (hC : ∀ c ∈ C, c ∈ σ'.atoms → (σ'.S c).Nonempty ∧ σ'.S c ⊆ W) :
    ∀ a ∈ σ'.order, Λ'.Affected C a → Λ'.Ω a ⊆ W := by
  rintro a ha ⟨c, hc, hca⟩
  obtain ⟨⟨x, hx⟩, h3⟩ := hC c hc (Λ'.data_atoms a ha c hca)
  have hN : Λ'.Near W a :=
    Or.inl (Finset.not_disjoint_iff.mpr ⟨x, Λ'.data_subset a ha c hca hx, h3 hx⟩)
  obtain ⟨h4, h5⟩ := h.near.mp ⟨ha, hN⟩
  have h6 := ((h.data a h4 h5 c).mp ⟨hca, h3⟩).1
  rw [h.region a h4 h5]
  exact (region_subset_zone (mem_reach_of_affected h4 ⟨c, hc, h6⟩)).trans hz

end Schedule.Layout

/-! ### Local gate rules -/

/-- **A local gate rule.** Given operators `k` for the atoms of the schedule, it assigns an invertible gate to
every anchor `a`, with the following properties.

* `gate_supp`: the gate acts in the region `Ω a`.
* `gate_congr`: the gate depends only on the operators of the atoms in `data a`.
* `gate_idle`: if `k a = 0`, the gate is the identity.
* `gate_inside`: if the nonzero atoms in `data a` lie in `X`, the gate acts in `X`.
* `gate_split`: if the nonzero atoms in `data a` fall into two groups with disjoint supports, then the group
  that does not contain `a` can be deleted.

The restorations with the generators (87) are the example `flowRule`. The properties are chosen such that
corrected right gates as in Lemma 13, which depend on the data in a somewhat larger neighborhood, can be
used in the same way. -/
structure GateRule {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] (σ : Schedule V ι) (q : ℕ)
    extends σ.Layout where
  gate : σ.Ops q → ι → Gate V q
  gate_supp : ∀ k, ∀ a ∈ σ.order, (gate k a).supp ⊆ Ω a
  gate_congr : ∀ k k' : σ.Ops q, ∀ a ∈ σ.order, (∀ c ∈ data a, k' c = k c) →
    (gate k' a).op = (gate k a).op
  gate_idle : ∀ k : σ.Ops q, ∀ a ∈ σ.order, k a = 0 → (gate k a).op = 1
  gate_inside : ∀ k : σ.Ops q, ∀ a ∈ σ.order, ∀ X : Finset V,
    (∀ c ∈ data a, k c ≠ 0 → σ.S c ⊆ X) → SupportedOn X (gate k a).op
  gate_split : ∀ k : σ.Ops q, ∀ a ∈ σ.order, ∀ (A : ι → Prop) [DecidablePred A] (X Y : Finset V),
    Disjoint X Y → A a → (∀ c ∈ data a, k c ≠ 0 → A c ∧ σ.S c ⊆ X ∨ ¬ A c ∧ σ.S c ⊆ Y) →
    (gate (k.keep A) a).op = (gate k a).op

namespace GateRule

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
  {σ σ' : Schedule V ι} (L R : GateRule σ q) (k k' : σ.Ops q)

open Schedule.Layout

/-- The product of the gates in the order of the schedule. -/
def prod : Op V q := gprod (σ.order.map (R.gate k))

/-- Its inverse. -/
def prodInv : Op V q := ginv (σ.order.map (R.gate k))

/-- All gates are unitary, as for a rule on the left. -/
def IsUnitary : Prop := ∀ k : σ.Ops q, ∀ a ∈ σ.order, (R.gate k a).IsUnitary

/-- **The amplitude** `L = (∏ U_a)† S(0) ∏ V_a` with the gates `U_a` of a left rule and the gates `V_a` of a
right rule. -/
def amp : Op V q := (L.prod k)ᴴ * k.S₀ * R.prod k

/-- The ratio `(∏ G'_a)⁻¹ ∏ G_a` of the products for the operators `k'` and `k`. -/
def ratio (R : GateRule σ q) (k' k : σ.Ops q) : Op V q := R.prodInv k' * R.prod k

theorem prod_mul_prodInv : R.prod k * R.prodInv k = 1 := gprod_mul_ginv _

theorem prodInv_mul_prod : R.prodInv k * R.prod k = 1 := ginv_mul_gprod _

theorem ratio_self : R.ratio k k = 1 := ginv_mul_gprod _

theorem ratio_mul_ratio (k₁ k₂ k₃ : σ.Ops q) : R.ratio k₁ k₂ * R.ratio k₂ k₃ = R.ratio k₁ k₃ := by
  rw [ratio, ratio, ratio, Matrix.mul_assoc, ← Matrix.mul_assoc (R.prod k₂), prod_mul_prodInv,
    Matrix.one_mul]

theorem ratio_mul_symm : R.ratio k' k * R.ratio k k' = 1 := by rw [ratio_mul_ratio, ratio_self]

variable {L R k k'}

theorem IsUnitary.prod_conjTranspose (hL : L.IsUnitary) (k : σ.Ops q) : (L.prod k)ᴴ = L.prodInv k :=
  (ginv_eq_conjTranspose fun g hg => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg; exact hL k a ha).symm

theorem IsUnitary.prod_mem (hL : L.IsUnitary) (k : σ.Ops q) : L.prod k ∈ unitary (Op V q) :=
  gprod_mem_unitary fun g hg => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg; exact hL k a ha

theorem IsUnitary.ratio_eq (hL : L.IsUnitary) (k' k : σ.Ops q) :
    L.ratio k' k = (L.prod k')ᴴ * L.prod k := by rw [hL.prod_conjTranspose]; rfl

/-- The ratio of a left rule is unitary. -/
theorem IsUnitary.ratio_mem (hL : L.IsUnitary) (k' k : σ.Ops q) : L.ratio k' k ∈ unitary (Op V q) := by
  rw [hL.ratio_eq]
  exact mul_mem (Unitary.star_mem (hL.prod_mem k')) (hL.prod_mem k)

/-! #### The exact cut identity, Eq. (251) -/

/-- **The exact identity** for two families of operators with the same root. No estimate is needed. -/
theorem ratio_identity (hL : L.IsUnitary) (R : GateRule σ q) (h : k'.K₀ = k.K₀) :
    L.ratio k' k * L.amp R k = L.amp R k' * R.ratio k' k := by
  have hS : k'.S₀ = k.S₀ := congrArg gibbsRoot h
  rw [amp, amp, hL.prod_conjTranspose, hL.prod_conjTranspose, hS]
  simp only [ratio, prod, prodInv, Matrix.mul_assoc, gprod_mul_ginv_mul]

variable {C C₁ C₂ : Finset ι}

/-- **Eq. (251).** `U_∂ L = L' G_∂` exactly, where `L'` is the amplitude without the atoms in `C`. The
unitary `U_∂` is the ratio of the left rule and `G_∂` is the ratio of the right rule. The root atoms must
be kept. -/
theorem exact_cut (hL : L.IsUnitary) (R : GateRule σ q) (k : σ.Ops q) (hC : Disjoint C σ.root) :
    L.ratio (k.cut C) k * L.amp R k = L.amp R (k.cut C) * R.ratio (k.cut C) k :=
  ratio_identity hL R (k.K₀_cut hC)

/-! #### The ratios are local -/

theorem gate_op_of_not_affected (hk : ∀ c, c ∉ C → k' c = k c) {a : ι} (ha : a ∈ σ.order)
    (h : ¬ R.Affected C a) : (R.gate k' a).op = (R.gate k a).op :=
  R.gate_congr k k' a ha fun c hc => hk c fun hcC => h ⟨c, hcC, hc⟩

/-- Only the reached anchors enter a ratio, if the operators differ only for the atoms in `C`. -/
theorem ratio_eq_reach (hk : ∀ c, c ∉ C → k' c = k c) : R.ratio k' k =
    ginv ((R.reach C).map (R.gate k')) * gprod ((R.reach C).map (R.gate k)) :=
  ratio_eq_right (S := R.Ω) (D := R.Affected C) (R.gate_supp k') (R.gate_supp k)
    fun _ ha h => gate_op_of_not_affected hk ha h

/-- **The support of a ratio** is the union of the regions of the reached anchors. -/
theorem supportedOn_ratio (hk : ∀ c, c ∉ C → k' c = k c) : SupportedOn (R.zone C) (R.ratio k' k) :=
  supportedOn_ratio_right (S := R.Ω) (D := R.Affected C) (R.gate_supp k') (R.gate_supp k)
    fun _ ha h => gate_op_of_not_affected hk ha h

/-- The ratio for the deletion of `C`. -/
theorem supportedOn_ratio_cut (R : GateRule σ q) (k : σ.Ops q) (C : Finset ι) :
    SupportedOn (R.zone C) (R.ratio (k.cut C) k) ∧ SupportedOn (R.zone C) (R.ratio k (k.cut C)) :=
  ⟨supportedOn_ratio fun _ h => Ops.cut_of_notMem h,
    supportedOn_ratio fun _ h => (Ops.cut_of_notMem h).symm⟩

/-- On the torus the ratio for the deletion of `C` acts within the radius of cones of the affected
regions. -/
theorem supportedOn_ratio_cut_nbhd {L₀ : ℕ} [NeZero L₀] {σ : Schedule (Site L₀) ι} (R : GateRule σ q)
    (k : σ.Ops q) (C : Finset ι) {ρ : ℕ} (h : R.ConeLE ρ) :
    SupportedOn (nbhd (R.affectedZone C) ρ) (R.ratio (k.cut C) k) ∧
      SupportedOn (nbhd (R.affectedZone C) ρ) (R.ratio k (k.cut C)) :=
  ⟨(R.supportedOn_ratio_cut k C).1.mono (h.zone_subset C),
    (R.supportedOn_ratio_cut k C).2.mono (h.zone_subset C)⟩

/-- The ratio as a gate on the zone. -/
def ratioGate (R : GateRule σ q) (k' k : σ.Ops q) (C : Finset ι) (hk : ∀ c, c ∉ C → k' c = k c) :
    Gate V q where
  supp := R.zone C
  op := R.ratio k' k
  inv := R.ratio k k'
  supp_op := supportedOn_ratio hk
  supp_inv := supportedOn_ratio fun c h => (hk c h).symm
  op_inv := R.ratio_mul_symm k k'
  inv_op := R.ratio_mul_symm k' k

/-- **The cost of a ratio** in any norm is the cost of the reached gates in the two products. -/
theorem matNorm_ratio_le (p : MatNorm (Word V q)) (hk : ∀ c, c ∉ C → k' c = k c) {c c' : ι → ℝ}
    (hc' : ∀ a ∈ R.reach C, p (R.gate k' a).inv ≤ Real.exp (c' a))
    (hc : ∀ a ∈ R.reach C, p (R.gate k a).op ≤ Real.exp (c a)) :
    p (R.ratio k' k) ≤ Real.exp (∑ a ∈ (R.reach C).toFinset, (c' a + c a)) := by
  have h1 := Restoration.gprod_map_le p hc
  have h2 := Restoration.ginv_map_le p hc'
  rw [ratio_eq_reach hk, ← R.sum_reach C, List.sum_map_add, Real.exp_add]
  exact (p.mul_le _ _).trans (mul_le_mul h2 h1 (p.nonneg _) (Real.exp_pos _).le)

/-- **The cost of a ratio and of its inverse** in the operator norm. -/
theorem ratioGate_costLE (hk : ∀ c, c ∉ C → k' c = k c) {c c' : ι → ℝ}
    (hc' : ∀ a ∈ R.reach C, (R.gate k' a).CostLE (c' a))
    (hc : ∀ a ∈ R.reach C, (R.gate k a).CostLE (c a)) :
    (R.ratioGate k' k C hk).CostLE (∑ a ∈ (R.reach C).toFinset, (c' a + c a)) := by
  refine ⟨matNorm_ratio_le (MatNorm.op _) hk (fun a ha => (hc' a ha).2) fun a ha => (hc a ha).1, ?_⟩
  have h := matNorm_ratio_le (R := R) (MatNorm.op _) (fun c h => (hk c h).symm)
    (fun a ha => (hc a ha).2) fun a ha => (hc' a ha).1
  simp only [add_comm (c _)] at h
  exact h

/-! #### Locality of the data -/

/-- Operators that agree at the atoms in `C` and elsewhere agree after the cut. -/
theorem _root_.GibbsDepth.Schedule.Ops.cut_apply_congr {m : σ'.Ops q} {c : ι} (h : m c = k c)
    (C : Finset ι) : m.cut C c = k.cut C c := by
  by_cases h1 : c ∈ C
  · rw [Ops.cut_of_mem h1, Ops.cut_of_mem h1]
  · rw [Ops.cut_of_notMem h1, Ops.cut_of_notMem h1, h]

/-- **Only the data at the reached anchors enter a ratio.** -/
theorem ratio_congr {m m' : σ.Ops q} (hk : ∀ c, c ∉ C → k' c = k c) (hm : ∀ c, c ∉ C → m' c = m c)
    (h : ∀ a ∈ R.reach C, ∀ c ∈ R.data a, m c = k c ∧ m' c = k' c) : R.ratio m' m = R.ratio k' k := by
  rw [ratio_eq_reach hm, ratio_eq_reach hk,
    gprod_map_congr fun a ha => R.gate_congr k m a (mem_order_of_mem_reach ha) fun c hc =>
      (h a ha c hc).1,
    ginv_map_congr fun a ha => R.gate_congr k' m' a (mem_order_of_mem_reach ha) fun c hc =>
      (h a ha c hc).2]

/-- **Locality of the data for a cut.** The ratio does not change if the operators of atoms are changed
that do not enter the gates at the reached anchors. -/
theorem ratio_cut_congr {m : σ.Ops q} (h : ∀ a ∈ R.reach C, ∀ c ∈ R.data a, m c = k c) :
    R.ratio (m.cut C) m = R.ratio (k.cut C) k := by
  exact ratio_congr (C := C) (fun _ h => Ops.cut_of_notMem h) (fun _ h => Ops.cut_of_notMem h)
    fun a ha c hc => ⟨h a ha c hc, Ops.cut_apply_congr (h a ha c hc) C⟩

/-- **Two rules that agree in `W` have the same ratio.** The rules can belong to different schedules, for
instance before and after a replacement in a disk. The set `W` contains the zone of the cut in the first
schedule and the regions of the affected anchors in the second one, see `Layout.SameIn.affected_subset`. The
last two hypotheses say that the gates of the two rules agree at the reached anchors, before and after the
cut. -/
theorem ratio_eq_of_sameIn {R' : GateRule σ' q} {W : Finset V} {m : σ'.Ops q}
    (h : R.toLayout.SameIn R'.toLayout W) (hz : R.zone C ⊆ W)
    (hz' : ∀ a ∈ σ'.order, R'.Affected C a → R'.Ω a ⊆ W)
    (hg : ∀ a ∈ R.reach C, (R'.gate m a).op = (R.gate k a).op)
    (hg' : ∀ a ∈ R.reach C, (R'.gate (m.cut C) a).op = (R.gate (k.cut C) a).op) :
    R'.reach C = R.reach C ∧ R'.ratio (m.cut C) m = R.ratio (k.cut C) k := by
  have hR := h.reach_eq hz hz'
  refine ⟨hR, ?_⟩
  rw [ratio_eq_reach (C := C) fun _ h => Ops.cut_of_notMem h,
    ratio_eq_reach (C := C) fun _ h => Ops.cut_of_notMem h, hR, gprod_map_congr hg, ginv_map_congr hg']

/-! #### Several cuts -/

/-- **Separated cuts have separate ratios.** If no anchor is reached from both cuts, the ratio for the
union is the product of the two ratios. -/
theorem ratio_cut_union (h : ∀ a ∈ R.reach C₁, a ∉ R.reach C₂) : R.ratio (k.cut (C₁ ∪ C₂)) k =
    R.ratio (k.cut C₁) k * R.ratio (k.cut C₂) k := by
  rw [← R.ratio_mul_ratio _ (k.cut C₂) k, ← Ops.cut_cut]
  congr 1
  exact ratio_cut_congr fun a ha c hc => Ops.cut_of_notMem fun hc2 =>
    h a ha (mem_reach_of_affected (mem_order_of_mem_reach ha) ⟨c, hc2, hc⟩)

variable {τ : Type*} {Cs : τ → Finset ι} {vs : List τ}

/-- Finitely many separated cuts. -/
theorem ratio_cut_suppUnion (h : vs.Pairwise fun u v => ∀ a ∈ R.reach (Cs u), a ∉ R.reach (Cs v)) :
    R.ratio (k.cut (suppUnion Cs vs)) k = (vs.map fun v => R.ratio (k.cut (Cs v)) k).prod := by
  induction vs with
  | nil => rw [suppUnion_nil, Ops.cut_empty, ratio_self]; rfl
  | cons v vs ih =>
    rw [List.pairwise_cons] at h
    rw [suppUnion_cons, ratio_cut_union, ih h.2, List.map_cons, List.prod_cons]
    intro a ha ha'
    obtain ⟨u, hu, hau⟩ := mem_reach_suppUnion.mp ha'
    exact h.1 u hu a ha hau

/-- The same for cuts with disjoint zones, if no region is empty. -/
theorem ratio_cut_suppUnion_of_disjoint (hne : ∀ a ∈ σ.order, (R.Ω a).Nonempty)
    (h : vs.Pairwise fun u v => Disjoint (R.zone (Cs u)) (R.zone (Cs v))) :
    R.ratio (k.cut (suppUnion Cs vs)) k = (vs.map fun v => R.ratio (k.cut (Cs v)) k).prod :=
  ratio_cut_suppUnion (h.imp fun h => notMem_reach_of_disjoint hne h)

/-! #### Factorization -/

section Pieces

/-- If the nonzero atoms lie in `X`, the product of the gates acts in `X`. -/
theorem supportedOn_prod {X : Finset V} (h : ∀ c ∈ σ.atoms, k c ≠ 0 → σ.S c ⊆ X) :
    SupportedOn X (R.prod k) := SupportedOn.list_prod fun M hM => by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hM
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact R.gate_inside k a ha X fun c hc => h c (R.data_atoms a ha c hc)

theorem supportedOn_S₀ {X : Finset V} (h : ∀ c ∈ σ.atoms, k c ≠ 0 → σ.S c ⊆ X) :
    SupportedOn X k.S₀ :=
  ((Ops.supportedOn_sum fun c hc => h c (mem_atoms_of_mem_root hc)).smul _).exp

/-- If the nonzero atoms lie in `X`, the amplitude is supported on `X`. -/
theorem supportedOn_amp {X : Finset V} (h : ∀ c ∈ σ.atoms, k c ≠ 0 → σ.S c ⊆ X) :
    SupportedOn X (L.amp R k) :=
  ((supportedOn_prod h).conjTranspose.mul (supportedOn_S₀ h)).mul (supportedOn_prod h)

variable {κ : Type*} [DecidableEq κ] {X : κ → Finset V} {β : ι → κ} {js : List κ}

theorem disjoint_of_ne (hX : js.Pairwise fun i j => Disjoint (X i) (X j)) {i j : κ} (hi : i ∈ js)
    (hj : j ∈ js) (h : i ≠ j) : Disjoint (X i) (X j) :=
  List.Pairwise.forall (fun _ _ h => Disjoint.symm h) hX hi hj h

/-- The nonzero atoms of the piece `j` lie in `X j`. -/
theorem keep_supp (h : ∀ c ∈ σ.atoms, k c ≠ 0 → β c ∈ js ∧ σ.S c ⊆ X (β c)) (j : κ) :
    ∀ c ∈ σ.atoms, (k.keep fun c => β c = j) c ≠ 0 → σ.S c ⊆ X j := fun c hc h0 => by
  by_cases h1 : β c = j
  · rw [Ops.keep_of_pos (A := fun c => β c = j) h1] at h0
    exact h1 ▸ (h c hc h0).2
  · exact absurd (Ops.keep_of_neg (A := fun c => β c = j) h1) h0

variable (hjs : js.Nodup) (hX : js.Pairwise fun i j => Disjoint (X i) (X j))
  (h : ∀ c ∈ σ.atoms, k c ≠ 0 → β c ∈ js ∧ σ.S c ⊆ X (β c))

include hX h in
/-- The gate at `a` only sees the piece of `a`. -/
theorem gate_op_keep {a : ι} (ha : a ∈ σ.order) (h0 : k a ≠ 0) :
    (R.gate (k.keep fun c => β c = β a) a).op = (R.gate k a).op := by
  have h1 := (h a (mem_atoms_of_mem_order ha) h0).1
  refine R.gate_split k a ha (fun c => β c = β a) (X (β a)) (suppUnion X (js.filter fun j => j ≠ β a))
    (disjoint_suppUnion_right.mpr fun j hj => ?_) rfl fun c hc hc0 => ?_
  · obtain ⟨h2, h3⟩ := List.mem_filter.mp hj
    exact disjoint_of_ne hX h1 h2 (Ne.symm (by simpa using h3))
  · obtain ⟨h2, h3⟩ := h c (R.data_atoms a ha c hc) hc0
    by_cases e : β c = β a
    · exact Or.inl ⟨e, e ▸ h3⟩
    · exact Or.inr ⟨e, h3.trans (subset_suppUnion (List.mem_filter.mpr ⟨h2, by simpa using e⟩))⟩

include hjs hX h in
/-- The product of the gates is the product over the pieces. -/
theorem prod_eq_prod_keep : R.prod k = (js.map fun j => R.prod (k.keep fun c => β c = j)).prod := by
  classical
  have hsupp : ∀ a ∈ σ.order, k a ≠ 0 → SupportedOn (X (β a)) (R.gate k a).op := fun a ha h0 => by
    rw [← gate_op_keep hX h ha h0]
    exact R.gate_inside _ a ha _ fun c hc => keep_supp h (β a) c (R.data_atoms a ha c hc)
  -- leave out the zero atoms, and collect the pieces
  rw [prod, ← gprod_map_filter (fun a => decide (k a ≠ 0)) (R.gate k) σ.order fun a ha h0 =>
      R.gate_idle k a ha (by simpa using h0),
    gprod_eq_flatMap_blocks β js hjs (R.gate k) _ (fun a ha => ?_)
      (List.pairwise_of_forall_mem_list fun a ha c hc hac => ?_), List.flatMap, gprod_flatten, List.map_map]
  · refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp]
    rw [prod, ← gprod_map_filter (fun a => decide (β a = j) && decide (k a ≠ 0)) (R.gate _) σ.order
      fun a ha h0 => R.gate_idle _ a ha ?_, List.filter_filter]
    · refine gprod_map_congr fun a ha => ?_
      obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
      obtain ⟨h3, h4⟩ : β a = j ∧ k a ≠ 0 := by simpa using h2
      subst h3
      exact (gate_op_keep hX h h1 h4).symm
    · by_cases h1 : β a = j
      · rw [Ops.keep_of_pos (A := fun c => β c = j) h1]
        simpa [h1] using h0
      · exact Ops.keep_of_neg (A := fun c => β c = j) h1
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
    exact (h a (mem_atoms_of_mem_order h1) (by simpa using h2)).1
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
    obtain ⟨h3, h4⟩ := List.mem_filter.mp hc
    have h2 : k a ≠ 0 := by simpa using h2
    have h4 : k c ≠ 0 := by simpa using h4
    exact (hsupp a h1 h2).commute (hsupp c h3 h4)
      (disjoint_of_ne hX (h a (mem_atoms_of_mem_order h1) h2).1 (h c (mem_atoms_of_mem_order h3) h4).1 hac)

include hjs h in
/-- The total Hamiltonian splits. -/
theorem K_eq_sum_keep : k.K = (js.map fun j => (k.keep fun c => β c = j).K).sum :=
  Ops.sum_eq_sum_keep hjs fun c hc h0 => (h c hc h0).1

include hjs hX h in
/-- The initial root splits. -/
theorem S₀_eq_prod_keep : k.S₀ = (js.map fun j => (k.keep fun c => β c = j).S₀).prod := by
  have e : k.K₀ = (js.map fun j => (k.keep fun c => β c = j).K₀).sum :=
    Ops.sum_eq_sum_keep hjs fun c hc h0 => (h c (mem_atoms_of_mem_root hc) h0).1
  rw [Ops.S₀, e, Restoration.gibbsRoot_list_sum]
  · rfl
  · exact hX.imp fun {i j} hd =>
      (Ops.supportedOn_sum fun c hc => keep_supp h i c (mem_atoms_of_mem_root hc)).commute
        (Ops.supportedOn_sum fun c hc => keep_supp h j c (mem_atoms_of_mem_root hc)) hd

include hjs hX h in
/-- The Gibbs root of the total Hamiltonian splits. -/
theorem gibbsRoot_K_eq_prod_keep :
    gibbsRoot k.K = (js.map fun j => gibbsRoot (k.keep fun c => β c = j).K).prod := by
  rw [K_eq_sum_keep hjs h, Restoration.gibbsRoot_list_sum]
  exact hX.imp fun {i j} hd => (Ops.supportedOn_sum (keep_supp h i)).commute
    (Ops.supportedOn_sum (keep_supp h j)) hd

include hjs hX h in
/-- **Factorization.** Let the sets `X j` be disjoint, and let every atom `c` with `k c ≠ 0` lie in
`X (β c)`. Then the amplitude is the product of the amplitudes of the pieces. The piece `j` keeps the
operators of the atoms with `β c = j` only. It is supported on `X j`, see `supportedOn_amp_keep`. -/
theorem amp_eq_prod_keep (L R : GateRule σ q) :
    L.amp R k = (js.map fun j => L.amp R (k.keep fun c => β c = j)).prod := by
  rw [amp, prod_eq_prod_keep hjs hX h, S₀_eq_prod_keep hjs hX h, prod_eq_prod_keep (R := R) hjs hX h]
  exact prod_triple hX (fun j _ => supportedOn_prod (keep_supp h j))
    (fun j _ => supportedOn_S₀ (keep_supp h j)) fun j _ => supportedOn_prod (keep_supp h j)

include h in
theorem supportedOn_amp_keep (L R : GateRule σ q) (j : κ) :
    SupportedOn (X j) (L.amp R (k.keep fun c => β c = j)) := supportedOn_amp (keep_supp h j)

end Pieces

/-! #### The amplitude after a cut -/

section CutPieces
variable {κ : Type*} [DecidableEq κ] {X : κ → Finset V} {β : ι → κ} {js : List κ}

theorem cut_supp (h : ∀ c ∈ σ.atoms, c ∉ C → β c ∈ js ∧ σ.S c ⊆ X (β c)) :
    ∀ c ∈ σ.atoms, k.cut C c ≠ 0 → β c ∈ js ∧ σ.S c ⊆ X (β c) := fun c hc h0 =>
  h c hc fun h1 => h0 (Ops.cut_of_mem h1)

/-- **Factorization after a cut.** Let the sets `X j` be disjoint, and let every atom `c` that is not
deleted lie in `X (β c)`. Then the amplitude without the atoms in `C` is the product of the amplitudes of
the pieces. The Hamiltonian and the initial root split in the same way. -/
theorem cut_eq_prod_keep (L R : GateRule σ q) (k : σ.Ops q) (hjs : js.Nodup)
    (hX : js.Pairwise fun i j => Disjoint (X i) (X j))
    (h : ∀ c ∈ σ.atoms, c ∉ C → β c ∈ js ∧ σ.S c ⊆ X (β c)) :
    L.amp R (k.cut C) = (js.map fun j => L.amp R (k.keep fun c => c ∉ C ∧ β c = j)).prod ∧
      (k.cut C).K = (js.map fun j => (k.keep fun c => c ∉ C ∧ β c = j).K).sum ∧
      (k.cut C).S₀ = (js.map fun j => (k.keep fun c => c ∉ C ∧ β c = j).S₀).prod ∧
      gibbsRoot (k.cut C).K =
        (js.map fun j => gibbsRoot (k.keep fun c => c ∉ C ∧ β c = j).K).prod := by
  have h' := cut_supp (k := k) h
  have e : ∀ j, ((k.cut C).keep fun c => β c = j) = k.keep fun c => c ∉ C ∧ β c = j := fun j =>
    Ops.keep_keep
  have h1 := amp_eq_prod_keep hjs hX h' L R
  have h2 := K_eq_sum_keep hjs h'
  have h3 := S₀_eq_prod_keep hjs hX h'
  have h4 := gibbsRoot_K_eq_prod_keep hjs hX h'
  simp only [e] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The piece `j` after a cut is supported on `X j`. -/
theorem supportedOn_amp_piece (L R : GateRule σ q) (k : σ.Ops q)
    (h : ∀ c ∈ σ.atoms, c ∉ C → β c ∈ js ∧ σ.S c ⊆ X (β c)) (j : κ) :
    SupportedOn (X j) (L.amp R (k.keep fun c => c ∉ C ∧ β c = j)) := by
  have h1 := supportedOn_amp_keep (cut_supp (k := k) h) L R j
  rwa [Ops.cut, Ops.keep_keep] at h1

/-- **Eq. (251) for finitely many separated cuts and finitely many pieces.** The zones of the cuts are
disjoint for the left rule and for the right rule, the root atoms are kept, and every atom that is not
deleted lies in one of the disjoint sets `X j`. Then
`(∏ U_v) L = (∏ L_j) ∏ G_v`, with one unitary `U_v` and one matrix `G_v` for every cut. -/
theorem exact_cuts {τ : Type*} {Cs : τ → Finset ι} {vs : List τ} (hL : L.IsUnitary) (R : GateRule σ q)
    (k : σ.Ops q) (hneL : ∀ a ∈ σ.order, (L.Ω a).Nonempty) (hneR : ∀ a ∈ σ.order, (R.Ω a).Nonempty)
    (hzL : vs.Pairwise fun u v => Disjoint (L.zone (Cs u)) (L.zone (Cs v)))
    (hzR : vs.Pairwise fun u v => Disjoint (R.zone (Cs u)) (R.zone (Cs v)))
    (hC : ∀ v ∈ vs, Disjoint (Cs v) σ.root) (hjs : js.Nodup)
    (hX : js.Pairwise fun i j => Disjoint (X i) (X j))
    (h : ∀ c ∈ σ.atoms, (∀ v ∈ vs, c ∉ Cs v) → β c ∈ js ∧ σ.S c ⊆ X (β c)) :
    (vs.map fun v => L.ratio (k.cut (Cs v)) k).prod * L.amp R k =
      (js.map fun j => L.amp R (k.keep fun c => c ∉ suppUnion Cs vs ∧ β c = j)).prod *
        (vs.map fun v => R.ratio (k.cut (Cs v)) k).prod := by
  rw [← ratio_cut_suppUnion_of_disjoint hneL hzL, ← ratio_cut_suppUnion_of_disjoint hneR hzR,
    exact_cut hL R k (disjoint_suppUnion_left.mpr hC), (cut_eq_prod_keep L R k hjs hX fun c hc h1 =>
      h c hc fun v hv h' => h1 (mem_suppUnion.mpr ⟨v, hv, h'⟩)).1]

/-! #### Two sides -/

/-- **A piece is the same in two schedules** if the atoms of the piece, their order and their gates are the
same. The atoms with `A a` form the piece in the first schedule, and those with `B a` in the second. -/
theorem amp_keep_congr {L R : GateRule σ q} {L' R' : GateRule σ' q} {k : σ.Ops q} {m : σ'.Ops q}
    {A B : ι → Prop} [DecidablePred A] [DecidablePred B] (hr : σ'.root.filter B = σ.root.filter A)
    (ho : (σ'.order.filter fun a => B a) = σ.order.filter fun a => A a)
    (hk : ∀ a ∈ σ.root, A a → m a = k a)
    (hL : ∀ a ∈ σ.order, A a → (L'.gate (m.keep B) a).op = (L.gate (k.keep A) a).op)
    (hR : ∀ a ∈ σ.order, A a → (R'.gate (m.keep B) a).op = (R.gate (k.keep A) a).op) :
    L'.amp R' (m.keep B) = L.amp R (k.keep A) := by
  have key : ∀ {H : GateRule σ q} {H' : GateRule σ' q},
      (∀ a ∈ σ.order, A a → (H'.gate (m.keep B) a).op = (H.gate (k.keep A) a).op) →
        H'.prod (m.keep B) = H.prod (k.keep A) := fun {H H'} h => by
    rw [prod, prod, ← gprod_map_filter (fun a => decide (B a)) (H'.gate _) σ'.order fun a ha h0 =>
        H'.gate_idle _ a ha (Ops.keep_of_neg (by simpa using h0)),
      ← gprod_map_filter (fun a => decide (A a)) (H.gate _) σ.order fun a ha h0 =>
        H.gate_idle _ a ha (Ops.keep_of_neg (by simpa using h0)), ho]
    refine gprod_map_congr fun a ha => ?_
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
    exact h a h1 (by simpa using h2)
  have hS : (m.keep B).S₀ = (k.keep A).S₀ := by
    refine congrArg gibbsRoot ?_
    change ∑ a ∈ σ'.root, (if B a then m a else 0) = ∑ a ∈ σ.root, if A a then k a else 0
    rw [← sum_filter, ← sum_filter, hr]
    exact sum_congr rfl fun a ha => hk a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  rw [amp, amp, key hL, key hR, hS]

/-- **Two sides of a cut.** Let `X` and `Y` be disjoint, and let every atom that is not deleted lie in `X`
or in `Y`. Then the amplitude without the atoms in `C` is `L_X L_Y`, with commuting factors `L_X` supported
on `X` and `L_Y` supported on `Y`. The Hamiltonian and the initial root split in the same way. -/
theorem cut_eq_inside_mul_outside (L R : GateRule σ q) (k : σ.Ops q) {X Y : Finset V}
    (hXY : Disjoint X Y) (h : ∀ c ∈ σ.atoms, c ∉ C → σ.S c ⊆ X ∨ σ.S c ⊆ Y) :
    L.amp R (k.cut C) = L.amp R (k.inside C X) * L.amp R (k.outside C X) ∧
      (k.cut C).K = (k.inside C X).K + (k.outside C X).K ∧
      (k.cut C).S₀ = (k.inside C X).S₀ * (k.outside C X).S₀ ∧
      gibbsRoot (k.cut C).K = gibbsRoot (k.inside C X).K * gibbsRoot (k.outside C X).K ∧
      SupportedOn X (L.amp R (k.inside C X)) ∧ SupportedOn Y (L.amp R (k.outside C X)) := by
  have hβ : ∀ c ∈ σ.atoms, c ∉ C → decide (σ.S c ⊆ X) ∈ [true, false] ∧
      σ.S c ⊆ (fun b : Bool => cond b X Y) (decide (σ.S c ⊆ X)) := fun c hc hcC => by
    by_cases h1 : σ.S c ⊆ X
    · rw [decide_eq_true h1]; exact ⟨by decide, h1⟩
    · rw [decide_eq_false h1]; exact ⟨by decide, (h c hc hcC).resolve_left h1⟩
  have hX : [true, false].Pairwise fun i j => Disjoint ((fun b : Bool => cond b X Y) i)
      ((fun b : Bool => cond b X Y) j) :=
    List.pairwise_cons.mpr ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact hXY,
      List.pairwise_singleton _ _⟩
  have e1 : (k.keep fun c => c ∉ C ∧ decide (σ.S c ⊆ X) = true) = k.inside C X :=
    Ops.keep_congr fun c => by rw [decide_eq_true_eq]
  have e2 : (k.keep fun c => c ∉ C ∧ decide (σ.S c ⊆ X) = false) = k.outside C X :=
    Ops.keep_congr fun c => by rw [decide_eq_false_iff_not]
  obtain ⟨h1, h2, h3, h4⟩ := cut_eq_prod_keep L R k (C := C) (X := fun b => cond b X Y)
    (β := fun c => decide (σ.S c ⊆ X)) (by decide) hX hβ
  have h5 := supportedOn_amp_piece L R k (C := C) (X := fun b => cond b X Y)
    (β := fun c => decide (σ.S c ⊆ X)) hβ true
  have h6 := supportedOn_amp_piece L R k (C := C) (X := fun b => cond b X Y)
    (β := fun c => decide (σ.S c ⊆ X)) hβ false
  rw [List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton, e1, e2] at h1 h3 h4
  rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton, e1, e2] at h2
  rw [e1] at h5
  rw [e2] at h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Eq. (251)**: `U_∂ L = (L_out ⊗ L_in) G_∂`. -/
theorem exact_cut_two_sides (hL : L.IsUnitary) (R : GateRule σ q) (k : σ.Ops q) {X Y : Finset V}
    (hC : Disjoint C σ.root) (hXY : Disjoint X Y)
    (h : ∀ c ∈ σ.atoms, c ∉ C → σ.S c ⊆ X ∨ σ.S c ⊆ Y) :
    L.ratio (k.cut C) k * L.amp R k =
      L.amp R (k.inside C X) * L.amp R (k.outside C X) * R.ratio (k.cut C) k := by
  rw [exact_cut hL R k hC, (cut_eq_inside_mul_outside L R k hXY h).1]

/-- If all nonzero atoms lie in `X`, the ratios for a cut are supported on `X` as well. -/
theorem supportedOn_ratio_cut_inter {X : Finset V} (h : ∀ c ∈ σ.atoms, k c ≠ 0 → σ.S c ⊆ X)
    (C : Finset ι) : SupportedOn (R.zone C ∩ X) (R.ratio (k.cut C) k) := by
  have h1 : ∀ c ∈ σ.atoms, k.cut C c ≠ 0 → σ.S c ⊆ X := fun c hc h0 => by
    by_cases h2 : c ∈ C
    · exact absurd (Ops.cut_of_mem h2) h0
    · rw [Ops.cut_of_notMem h2] at h0; exact h c hc h0
  refine (R.supportedOn_ratio_cut k C).1.inter (SupportedOn.mul ?_ (supportedOn_prod h))
  exact (supportedOn_prod h1).of_mul_eq_one (R.prod_mul_prodInv _)

end CutPieces

/-! #### The amplitude as a gate -/

/-- The cost of a product is at most the sum of the costs. -/
theorem norm_prod_le {c : ι → ℝ} (hc : ∀ a ∈ σ.order, (R.gate k a).CostLE (c a)) :
    ‖R.prod k‖ ≤ Real.exp (∑ a ∈ σ.anchors, c a) ∧ ‖R.prodInv k‖ ≤ Real.exp (∑ a ∈ σ.anchors, c a) := by
  rw [← σ.sum_order]
  exact ⟨norm_gprod_map_le_exp hc, norm_ginv_map_le_exp hc⟩

/-- An amplitude is invertible. If the nonzero atoms lie in `X`, it is a gate on `X`. -/
def ampGate (hL : L.IsUnitary) (R : GateRule σ q) (k : σ.Ops q) (X : Finset V)
    (h : ∀ c ∈ σ.atoms, k c ≠ 0 → σ.S c ⊆ X) : Gate V q :=
  Gate.ofMulEqOne X (L.amp R k) (R.prodInv k * NormedSpace.exp ((1 / 2 : ℂ) • k.K₀) * L.prod k)
    (supportedOn_amp h) (by
      have h1 : k.S₀ * NormedSpace.exp ((1 / 2 : ℂ) • k.K₀) = 1 := EvoAux.exp_neg_mul_exp k.K₀ (1 / 2)
      rw [amp, hL.prod_conjTranspose]
      calc L.prodInv k * k.S₀ * R.prod k *
            (R.prodInv k * NormedSpace.exp ((1 / 2 : ℂ) • k.K₀) * L.prod k)
          = L.prodInv k * (k.S₀ * (R.prod k * R.prodInv k) * NormedSpace.exp ((1 / 2 : ℂ) • k.K₀)) *
              L.prod k := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [prod_mul_prodInv, Matrix.mul_one, h1, Matrix.mul_one, prodInv_mul_prod])

/-- The cost of an amplitude: the norm of the root Hamiltonian and the costs of the right gates. -/
theorem ampGate_costLE (hL : L.IsUnitary) (R : GateRule σ q) (k : σ.Ops q) (X : Finset V)
    (h : ∀ c ∈ σ.atoms, k c ≠ 0 → σ.S c ⊆ X) {c : ι → ℝ}
    (hc : ∀ a ∈ σ.order, (R.gate k a).CostLE (c a)) :
    (ampGate hL R k X h).CostLE (‖k.K₀‖ + ∑ a ∈ σ.anchors, c a) := by
  obtain ⟨h1, h2⟩ := norm_prod_le hc
  obtain ⟨h3, h4⟩ := norm_prod_le (R := L) (k := k) (c := fun _ => 0) fun a ha => (hL k a ha).costLE le_rfl
  obtain ⟨h5, h6⟩ := Restoration.rootGate_costLE univ k.K₀ (SupportedOn.univ _)
  rw [sum_const_zero, Real.exp_zero] at h3 h4
  rw [Gate.CostLE, Real.exp_add]
  constructor
  · change ‖(L.prod k)ᴴ * k.S₀ * R.prod k‖ ≤ _
    rw [hL.prod_conjTranspose]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ h1 (norm_nonneg _) (Real.exp_pos _).le)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h4).trans h5)
  · change ‖R.prodInv k * NormedSpace.exp ((1 / 2 : ℂ) • k.K₀) * L.prod k‖ ≤ _
    rw [mul_comm (Real.exp _)]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h3).trans ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul h2 h6 (norm_nonneg _) (Real.exp_pos _).le)

/-! #### New rules from old ones -/

/-- The same gates with larger regions and more data. -/
def relax (R : GateRule σ q) (Λ : σ.Layout) (hΩ : ∀ a ∈ σ.order, R.Ω a ⊆ Λ.Ω a)
    (hd : ∀ a ∈ σ.order, R.data a ⊆ Λ.data a) : GateRule σ q where
  toLayout := Λ
  gate := R.gate
  gate_supp k a ha := (R.gate_supp k a ha).trans (hΩ a ha)
  gate_congr k k' a ha h := R.gate_congr k k' a ha fun c hc => h c (hd a ha hc)
  gate_idle := R.gate_idle
  gate_inside k a ha X h := R.gate_inside k a ha X fun c hc => h c (hd a ha hc)
  gate_split k a ha A _ X Y hXY hA h := R.gate_split k a ha A X Y hXY hA fun c hc => h c (hd a ha hc)

/-- The products of the gates of two rules. With small gates `1 + h a` on the right this gives corrected
gates `V a (1 + h a)`. -/
def mul (R H : GateRule σ q) : GateRule σ q where
  Ω a := R.Ω a ∪ H.Ω a
  data a := R.data a ∪ H.data a
  self_mem a ha := mem_union_left _ (R.self_mem a ha)
  data_atoms a ha c hc := (mem_union.mp hc).elim (R.data_atoms a ha c) (H.data_atoms a ha c)
  data_subset a ha c hc := (mem_union.mp hc).elim
    (fun h => (R.data_subset a ha c h).trans subset_union_left)
    fun h => (H.data_subset a ha c h).trans subset_union_right
  gate k a := (R.gate k a).mul (H.gate k a)
  gate_supp k a ha := union_subset_union (R.gate_supp k a ha) (H.gate_supp k a ha)
  gate_congr k k' a ha h := congrArg₂ (· * ·)
    (R.gate_congr k k' a ha fun c hc => h c (mem_union_left _ hc))
    (H.gate_congr k k' a ha fun c hc => h c (mem_union_right _ hc))
  gate_idle k a ha h := by
    change (R.gate k a).op * (H.gate k a).op = 1
    rw [R.gate_idle k a ha h, H.gate_idle k a ha h, Matrix.one_mul]
  gate_inside k a ha X h := (R.gate_inside k a ha X fun c hc => h c (mem_union_left _ hc)).mul
    (H.gate_inside k a ha X fun c hc => h c (mem_union_right _ hc))
  gate_split k a ha A _ X Y hXY hA h := congrArg₂ (· * ·)
    (R.gate_split k a ha A X Y hXY hA fun c hc => h c (mem_union_left _ hc))
    (H.gate_split k a ha A X Y hXY hA fun c hc => h c (mem_union_right _ hc))

/-- The rule for a part of the schedule. The operators of the other atoms are set to zero. -/
def sub (R : GateRule σ q) (A : ι → Prop) [DecidablePred A] : GateRule (σ.sub A) q where
  toLayout := R.toLayout.sub A
  gate k a := R.gate k.extend a
  gate_supp k a ha := R.gate_supp _ a (mem_sub_order.mp ha).1
  gate_congr k k' a ha h := R.gate_congr _ _ a (mem_sub_order.mp ha).1 fun c hc => by
    by_cases h1 : A c
    · exact (Ops.keep_of_pos h1).trans ((h c (mem_filter.mpr ⟨hc, h1⟩)).trans (Ops.keep_of_pos h1).symm)
    · exact (Ops.keep_of_neg h1).trans (Ops.keep_of_neg h1).symm
  gate_idle k a ha h := R.gate_idle _ a (mem_sub_order.mp ha).1
    ((Ops.keep_of_pos (mem_sub_order.mp ha).2).trans h)
  gate_inside k a ha X h := R.gate_inside _ a (mem_sub_order.mp ha).1 X fun c hc h0 => by
    by_cases h1 : A c
    · exact h c (mem_filter.mpr ⟨hc, h1⟩) ((Ops.keep_of_pos h1).symm.trans_ne h0)
    · exact absurd (Ops.keep_of_neg h1) h0
  gate_split k a ha B _ X Y hXY hB h := by
    have e : (k.keep B).extend = k.extend.keep B := by
      rw [Ops.extend, Ops.extend, Ops.keep_keep]
      ext1 c
      by_cases h1 : A c <;> by_cases h2 : B c <;> simp [Ops.keep, h1, h2]
    rw [e]
    refine R.gate_split _ a (mem_sub_order.mp ha).1 B X Y hXY hB fun c hc h0 => ?_
    by_cases h1 : A c
    · exact h c (mem_filter.mpr ⟨hc, h1⟩) ((Ops.keep_of_pos h1).symm.trans_ne h0)
    · exact absurd (Ops.keep_of_neg h1) h0

/-- **Zero entries can be removed.** The amplitude for a part of the schedule is the amplitude in which the
operators of the other atoms are zero, and their positions are kept. -/
theorem amp_sub (L R : GateRule σ q) (k : σ.Ops q) (A : ι → Prop) [DecidablePred A] :
    (L.sub A).amp (R.sub A) (k.sub A) = L.amp R (k.keep A) := by
  have key : ∀ H : GateRule σ q, (H.sub A).prod (k.sub A) = H.prod (k.keep A) := fun H =>
    gprod_map_filter (fun a => decide (A a)) (H.gate (k.keep A)) σ.order fun a ha h0 =>
      H.gate_idle _ a ha (Ops.keep_of_neg (by simpa using h0))
  have hS : (k.sub A).S₀ = (k.keep A).S₀ := congrArg gibbsRoot (sum_filter _ _)
  rw [amp, amp, key, key, hS]

/-- Use the rule `R` at the anchors with `m a` and the rule `H` at the others, for instance corrected gates
where the data are unchanged and plain gates elsewhere. -/
def mix (m : ι → Prop) [DecidablePred m] (R H : GateRule σ q) : GateRule σ q where
  Ω a := if m a then R.Ω a else H.Ω a
  data a := if m a then R.data a else H.data a
  self_mem a ha := by split_ifs; exacts [R.self_mem a ha, H.self_mem a ha]
  data_atoms a ha := by split_ifs; exacts [R.data_atoms a ha, H.data_atoms a ha]
  data_subset a ha := by split_ifs; exacts [R.data_subset a ha, H.data_subset a ha]
  gate k a := if m a then R.gate k a else H.gate k a
  gate_supp k a ha := by split_ifs; exacts [R.gate_supp k a ha, H.gate_supp k a ha]
  gate_congr k k' a ha := by split_ifs; exacts [R.gate_congr k k' a ha, H.gate_congr k k' a ha]
  gate_idle k a ha := by split_ifs; exacts [R.gate_idle k a ha, H.gate_idle k a ha]
  gate_inside k a ha := by split_ifs; exacts [R.gate_inside k a ha, H.gate_inside k a ha]
  gate_split k a ha A _ := by split_ifs; exacts [R.gate_split k a ha A, H.gate_split k a ha A]

end GateRule

/-! ### Regular amplitudes of the flow, Eq. (249) -/

/-- The data of a regular amplitude: a schedule, operators `k a` for the atoms, and a region `Ω a` for every
anchor `a`. In the step that restores `a` the real-time evolution uses only the terms in the region. -/
structure Patchwork (V : Type*) (q : ℕ) (ι : Type*) extends Schedule V ι where
  k : toSchedule.Ops q
  Ω : ι → Finset V
  subset : ∀ a ∈ order, S a ⊆ Ω a

namespace Patchwork

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
  (P : Patchwork V q ι)

/-- The Hamiltonian of the root atoms. -/
def K₀ : Op V q := P.k.K₀

/-- The total Hamiltonian. -/
def K : Op V q := P.k.K

/-- The square root of the initial Gibbs operator, `S(0)` in Eq. (249). -/
def S₀ : Op V q := P.k.S₀

/-- The exact real-time Hamiltonian at the step `a`: all terms that are present. -/
def Hex (a : ι) : Op V q := ∑ c ∈ P.before a, P.k c

/-- The restricted real-time Hamiltonian at the step `a`: the terms that are present and lie in `Ω a`. -/
def Hres (a : ι) : Op V q := ∑ c ∈ P.before a with P.S c ⊆ P.Ω a, P.k c

/-- The steps with restricted real-time evolution. -/
def steps : List (Op V q × Op V q) := P.order.map fun a => (P.Hres a, P.k a)

/-- The steps with exact real-time evolution. -/
def exSteps : List (Op V q × Op V q) := P.order.map fun a => (P.Hex a, P.k a)

/-- The unitary factor `U₀` of Eq. (249). -/
def Uamp : Op V q := flowU P.steps

/-- The right factor `V₀` of Eq. (249). -/
def Vamp : Op V q := flowV P.steps

/-- The inverse of `Vamp`. -/
def Vinv : Op V q := flowVi P.steps

/-- The exact unitary factor `U` of Eq. (89). -/
def Uex : Op V q := flowU P.exSteps

/-- The exact right factor `V` of Eq. (89). -/
def Vex : Op V q := flowV P.exSteps

/-- The inverse of `Vex`. -/
def VexInv : Op V q := flowVi P.exSteps

/-- **The regular amplitude** `L = U₀† S(0) V₀` of Eq. (249). -/
def amp : Op V q := P.Uampᴴ * P.S₀ * P.Vamp

/-- The left error `Z = U₀† U` of Eq. (249). -/
def Z : Op V q := P.Uampᴴ * P.Uex

/-- The right error `E = V⁻¹ V₀` of Eq. (249). -/
def E : Op V q := P.VexInv * P.Vamp

/-- The inverse of the right error. -/
def Einv : Op V q := P.Vinv * P.Vex

/-! #### Hermitian operators and supports -/

theorem Hex_eq_add (a : ι) :
    P.Hex a = P.Hres a + ∑ c ∈ P.before a with ¬ P.S c ⊆ P.Ω a, P.k c :=
  (sum_filter_add_sum_filter_not _ _ _).symm

theorem K_eq_add : P.K = P.K₀ + (P.order.map P.k).sum := by
  rw [K, Ops.K, atoms, sum_union P.disjoint_root_anchors, P.sum_order]; rfl

theorem Hres_isHermitian (a : ι) : (P.Hres a).IsHermitian := P.k.sum_isHermitian _
theorem Hex_isHermitian (a : ι) : (P.Hex a).IsHermitian := P.k.sum_isHermitian _
theorem K₀_isHermitian : P.K₀.IsHermitian := P.k.sum_isHermitian _
theorem K_isHermitian : P.K.IsHermitian := P.k.sum_isHermitian _

theorem steps_hermitian : HermitianSteps P.steps := fun s hs => by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨P.Hres_isHermitian a, P.k.herm a⟩

theorem exSteps_hermitian : HermitianSteps P.exSteps := fun s hs => by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨P.Hex_isHermitian a, P.k.herm a⟩

theorem supportedOn_Hres (a : ι) : SupportedOn (P.Ω a) (P.Hres a) :=
  SupportedOn.sum fun c hc => (P.k.supp c).mono (mem_filter.mp hc).2

theorem S₀_isHermitian : P.S₀ᴴ = P.S₀ := Restoration.gibbsRoot_isHermitian P.K₀_isHermitian

/-! #### Exactness -/

theorem Uamp_mem_unitary : P.Uamp ∈ unitary (Op V q) := flowU_mem_unitary P.steps_hermitian
theorem Uex_mem_unitary : P.Uex ∈ unitary (Op V q) := flowU_mem_unitary P.exSteps_hermitian
theorem Vamp_mul_Vinv : P.Vamp * P.Vinv = 1 := flowV_mul_flowVi P.steps_hermitian
theorem Vinv_mul_Vamp : P.Vinv * P.Vamp = 1 := flowVi_mul_flowV P.steps_hermitian
theorem Vex_mul_VexInv : P.Vex * P.VexInv = 1 := flowV_mul_flowVi P.exSteps_hermitian
theorem VexInv_mul_Vex : P.VexInv * P.Vex = 1 := flowVi_mul_flowV P.exSteps_hermitian

theorem exSteps_eq : P.exSteps = exactSteps P.K₀ (P.order.map P.k) := by
  rw [Restoration.exactSteps_eq_map _ _ P.nodup]
  refine List.map_congr_left fun a _ => ?_
  rw [Hex, before, sum_union (P.disjoint_root_takeWhile a)]; rfl

/-- **Eq. (89) for the whole schedule**: `U e^{-K/2} = S(0) V` for the exact factors. -/
theorem exact_relation : P.Uex * gibbsRoot P.K = P.S₀ * P.Vex := by
  rw [Uex, Vex, exSteps_eq, K_eq_add]
  exact exact_product P.K₀_isHermitian fun A hA => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hA
    exact P.k.herm a

/-- The left error is unitary. -/
theorem Z_mem_unitary : P.Z ∈ unitary (Op V q) :=
  mul_mem (Unitary.star_mem P.Uamp_mem_unitary) P.Uex_mem_unitary

theorem E_mul_Einv : P.E * P.Einv = 1 := by
  calc P.VexInv * P.Vamp * (P.Vinv * P.Vex) = P.VexInv * (P.Vamp * P.Vinv) * P.Vex := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Vamp_mul_Vinv, Matrix.mul_one, VexInv_mul_Vex]

theorem Einv_mul_E : P.Einv * P.E = 1 := mul_eq_one_comm.mp P.E_mul_Einv

/-- **Eq. (249) for an arbitrary right factor `W`**: `U₀† S(0) W = Z e^{-K/2} (V⁻¹ W)`. -/
theorem amp_eq_of_right (W : Op V q) :
    P.Uampᴴ * P.S₀ * W = P.Z * gibbsRoot P.K * (P.VexInv * W) := by
  calc P.Uampᴴ * P.S₀ * W = P.Uampᴴ * (P.S₀ * (P.Vex * P.VexInv)) * W := by
        rw [Vex_mul_VexInv, Matrix.mul_one]
    _ = P.Uampᴴ * ((P.S₀ * P.Vex) * P.VexInv) * W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← exact_relation, Z]; simp only [Matrix.mul_assoc]

/-- **Eq. (249).** The restricted amplitude is `L = Z e^{-K/2} E` with `Z` unitary. -/
theorem amp_eq : P.amp = P.Z * gibbsRoot P.K * P.E := P.amp_eq_of_right P.Vamp

theorem gibbsRoot_K_isHermitian : (gibbsRoot P.K)ᴴ = gibbsRoot P.K :=
  Restoration.gibbsRoot_isHermitian P.K_isHermitian

/-- The two densities of an amplitude `Z e^{-K/2} E` with `Z` unitary. The unitary disappears on the
right. -/
theorem density_of_eq {A F : Op V q} (h : A = P.Z * gibbsRoot P.K * F) :
    A * Aᴴ = P.Z * (gibbsRoot P.K * (F * Fᴴ) * gibbsRoot P.K) * P.Zᴴ ∧
      Aᴴ * A = Fᴴ * NormedSpace.exp (-P.K) * F := by
  have hZ : P.Zᴴ * P.Z = 1 := P.Z_mem_unitary.1
  constructor
  · rw [h, conjTranspose_mul, conjTranspose_mul, gibbsRoot_K_isHermitian]
    simp only [Matrix.mul_assoc]
  · rw [h, conjTranspose_mul, conjTranspose_mul, gibbsRoot_K_isHermitian,
      ← Restoration.gibbsRoot_mul_self]
    calc Fᴴ * (gibbsRoot P.K * P.Zᴴ) * (P.Z * gibbsRoot P.K * F)
        = Fᴴ * (gibbsRoot P.K * (P.Zᴴ * P.Z) * gibbsRoot P.K) * F := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hZ, Matrix.mul_one]

/-- The density on the left: `L L† = Z e^{-K/2} E E† e^{-K/2} Z†`. -/
theorem amp_mul_conjTranspose :
    P.amp * P.ampᴴ = P.Z * (gibbsRoot P.K * (P.E * P.Eᴴ) * gibbsRoot P.K) * P.Zᴴ :=
  (P.density_of_eq P.amp_eq).1

/-- The density on the right: `L† L = E† e^{-K} E`. -/
theorem conjTranspose_mul_amp : P.ampᴴ * P.amp = P.Eᴴ * NormedSpace.exp (-P.K) * P.E :=
  (P.density_of_eq P.amp_eq).2

/-! #### The steps as gates -/

section Gates
variable {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- The generator of the restricted step at `a`, for one of the two kernels. -/
def gen (ν : ℝ → ℂ) (a : ι) : ℝ → Op V q := stepGen ν (P.Hres a) (P.k a)

/-- The generator of the exact step at `a`. -/
def genEx (ν : ℝ → ℂ) (a : ι) : ℝ → Op V q := stepGen ν (P.Hex a) (P.k a)

include hν in
theorem continuous_gen (a : ι) : Continuous (P.gen ν a) :=
  continuous_stepGen hν (P.Hres_isHermitian a) (P.k.herm a)

include hν in
theorem continuous_genEx (a : ι) : Continuous (P.genEx ν a) :=
  continuous_stepGen hν (P.Hex_isHermitian a) (P.k.herm a)

include hν in
theorem supportedOn_prop_gen (a : ι) (t : ℝ) :
    SupportedOn (P.Ω a ∪ P.S a) (prop (P.gen ν a) t) :=
  supportedOn_step hν (P.Hres_isHermitian a) (P.k.herm a)
    ((P.supportedOn_Hres a).mono subset_union_left) ((P.k.supp a).mono subset_union_right) t

/-- The restricted step at `a` as a gate, for one of the two kernels. For an anchor its support is
`Ω a`, see `gate_supp`. -/
def gate (a : ι) : Gate V q where
  supp := P.Ω a ∪ P.S a
  op := prop (P.gen ν a) 1
  inv := propInv (P.gen ν a) 1
  supp_op := P.supportedOn_prop_gen hν a 1
  supp_inv := (P.supportedOn_prop_gen hν a 1).of_mul_eq_one
    (prop_mul_propInv (P.continuous_gen hν a) 1)
  op_inv := prop_mul_propInv (P.continuous_gen hν a) 1
  inv_op := propInv_mul_prop (P.continuous_gen hν a) 1

theorem gate_op (a : ι) : (P.gate hν a).op = prop (P.gen ν a) 1 := rfl

theorem gate_inv (a : ι) : (P.gate hν a).inv = propInv (P.gen ν a) 1 := rfl

theorem gate_supp {a : ι} (ha : a ∈ P.order) : (P.gate hν a).supp = P.Ω a :=
  union_eq_left.mpr (P.subset a ha)

/-- **The support of a step** lies in its region. -/
theorem gate_supp_subset {a : ι} (ha : a ∈ P.order) : (P.gate hν a).supp ⊆ P.Ω a :=
  (P.gate_supp hν ha).subset

theorem gate_isUnitary (a : ι) : (P.gate rapid_A a).IsUnitary :=
  stepU_mem_unitary (P.Hres_isHermitian a) (P.k.herm a)

/-- The restricted factors are ordered products of gates. -/
theorem Uamp_eq : P.Uamp = gprod (P.order.map (P.gate rapid_A)) := by
  rw [Uamp, steps, flowU, gprod, List.map_map, List.map_map]; rfl

theorem Vamp_eq : P.Vamp = gprod (P.order.map (P.gate rapid_F)) := by
  rw [Vamp, steps, flowV, gprod, List.map_map, List.map_map]; rfl

theorem Vinv_eq : P.Vinv = ginv (P.order.map (P.gate rapid_F)) := by
  rw [Vinv, steps, flowVi, ginv, ← List.map_reverse, ← List.map_reverse, List.map_map,
    List.map_map]; rfl

theorem Uamp_conjTranspose : P.Uampᴴ = ginv (P.order.map (P.gate rapid_A)) := by
  rw [Uamp_eq, ginv_eq_conjTranspose]
  intro g hg
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hg
  exact P.gate_isUnitary a

/-! #### Costs -/

/-- **The cost of a step** and of its inverse is at most `flowConst * ‖k a‖`. -/
theorem gate_costLE (a : ι) : (P.gate hν a).CostLE (flowConst * ‖P.k a‖) := by
  have hM : 0 ≤ flowConst * ‖P.k a‖ := mul_nonneg flowConst_nonneg (norm_nonneg _)
  have h : ∀ s, |s| ≤ 1 → ‖P.gen ν a s‖ ≤ flowConst * ‖P.k a‖ := fun s _ =>
    norm_flowGen_le_const hν (isHermitian_path (P.Hres_isHermitian a) (P.k.herm a) s) (P.k a)
  have h1 := norm_prop_le (P.continuous_gen hν a) hM h (t := 1) (by simp)
  have h2 := norm_propInv_le (P.continuous_gen hν a) hM h (t := 1) (by simp)
  rw [abs_one, mul_one] at h1 h2
  exact ⟨h1, h2⟩

/-- The product of the steps over any list of anchors, in particular over a sublist of the order. -/
theorem norm_gprod_gate_le (l : List ι) : ‖gprod (l.map (P.gate hν))‖ ≤
    Real.exp (flowConst * (l.map fun a => ‖P.k a‖).sum) := by
  have h := norm_gprod_map_le_exp (m := l) (G := P.gate hν) (c := fun a => flowConst * ‖P.k a‖)
    fun a _ => P.gate_costLE hν a
  rwa [List.sum_map_mul_left] at h

theorem norm_ginv_gate_le (l : List ι) : ‖ginv (l.map (P.gate hν))‖ ≤
    Real.exp (flowConst * (l.map fun a => ‖P.k a‖).sum) := by
  have h := norm_ginv_map_le_exp (m := l) (G := P.gate hν) (c := fun a => flowConst * ‖P.k a‖)
    fun a _ => P.gate_costLE hν a
  rwa [List.sum_map_mul_left] at h

end Gates

/-- **The cost of the right factor** is at most `flowConst` times the total slope. -/
theorem norm_Vamp_le : ‖P.Vamp‖ ≤ Real.exp (flowConst * ∑ a ∈ P.anchors, ‖P.k a‖) := by
  rw [Vamp_eq, ← sum_order]; exact P.norm_gprod_gate_le rapid_F P.order

theorem norm_Vinv_le : ‖P.Vinv‖ ≤ Real.exp (flowConst * ∑ a ∈ P.anchors, ‖P.k a‖) := by
  rw [Vinv_eq, ← sum_order]; exact P.norm_ginv_gate_le rapid_F P.order

end Patchwork

/-! ### The flow as a gate rule -/

section FlowRule
variable {V : Type*} {ι : Type*} [DecidableEq ι]

/-- The regions of the flow. The step at `a` depends on `a` and on the present atoms with supports in the
region `Ω a`. -/
def Schedule.flowLayout [DecidableEq V] (σ : Schedule V ι) (Ω : ι → Finset V)
    (hΩ : ∀ a ∈ σ.order, σ.S a ⊆ Ω a) : σ.Layout where
  Ω := Ω
  data a := {c ∈ insert a (σ.before a) | σ.S c ⊆ Ω a}
  self_mem a ha := mem_filter.mpr ⟨mem_insert_self _ _, hΩ a ha⟩
  data_atoms a ha c hc := by
    rcases mem_insert.mp (mem_filter.mp hc).1 with rfl | h
    exacts [mem_atoms_of_mem_order ha, mem_atoms_of_mem_before h]
  data_subset _ _ _ hc := (mem_filter.mp hc).2

variable [Fintype V] [DecidableEq V] {q : ℕ} {ν : ℝ → ℂ}

/-- **The restorations (87) form a local gate rule**, for either kernel and any choice of the regions. The
kernel `nuA` gives the unitary gates `stepU` on the left, and `nuF` gives the gates `stepV` on the right. -/
def flowRule (σ : Schedule V ι) (Ω : ι → Finset V) (hΩ : ∀ a ∈ σ.order, σ.S a ⊆ Ω a)
    (hν : RapidKernel ν) : GateRule σ q where
  toLayout := σ.flowLayout Ω hΩ
  gate k a := (⟨σ, k, Ω, hΩ⟩ : Patchwork V q ι).gate hν a
  gate_supp k a ha := (⟨σ, k, Ω, hΩ⟩ : Patchwork V q ι).gate_supp_subset hν ha
  gate_congr k k' a ha h := by
    have h1 : k' a = k a := h a ((σ.flowLayout Ω hΩ).self_mem a ha)
    have h2 : (⟨σ, k', Ω, hΩ⟩ : Patchwork V q ι).Hres a = (⟨σ, k, Ω, hΩ⟩ : Patchwork V q ι).Hres a :=
      sum_congr rfl fun c hc => h c (mem_filter.mpr
        ⟨mem_insert_of_mem (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩)
    rw [Patchwork.gate_op, Patchwork.gate_op, Patchwork.gen, Patchwork.gen, h2]
    exact congrArg (fun A => prop (stepGen ν _ A) 1) h1
  gate_idle k a _ h := by
    have h1 : (⟨σ, k, Ω, hΩ⟩ : Patchwork V q ι).gen ν a = fun _ => 0 := by
      rw [Patchwork.gen]
      exact (congrArg (stepGen ν _) h).trans (stepGen_zero ν _)
    rw [Patchwork.gate_op, h1, prop_zero_gen]
  gate_inside k a ha X h := by
    refine supportedOn_step hν ((⟨σ, k, Ω, hΩ⟩ : Patchwork V q ι).Hres_isHermitian a) (k.herm a)
      (Ops.supportedOn_sum fun c hc => h c (mem_filter.mpr
        ⟨mem_insert_of_mem (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩)) ?_ 1
    by_cases h0 : k a = 0
    · rw [h0]; exact supportedOn_zero _
    · exact (k.supp a).mono (h a ((σ.flowLayout Ω hΩ).self_mem a ha) h0)
  gate_split k a ha A _ X Y hXY hA h := by
    have hd : ∀ c ∈ σ.before a, σ.S c ⊆ Ω a → c ∈ (σ.flowLayout Ω hΩ).data a := fun c hc hcΩ =>
      mem_filter.mpr ⟨mem_insert_of_mem hc, hcΩ⟩
    -- the terms of the other group
    set B : Op V q := ∑ c ∈ σ.before a with σ.S c ⊆ Ω a, (k.keep fun c => ¬ A c) c with hB
    have e : (⟨σ, k, Ω, hΩ⟩ : Patchwork V q ι).Hres a =
        (⟨σ, k.keep A, Ω, hΩ⟩ : Patchwork V q ι).Hres a + B := by
      rw [hB, Patchwork.Hres, Patchwork.Hres, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      change k c = (if A c then k c else 0) + if ¬ A c then k c else 0
      by_cases h1 : A c <;> simp [h1]
    have hBY : SupportedOn Y B := Ops.supportedOn_sum fun c hc h0 => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hc
      by_cases h3 : A c
      · exact absurd (Ops.keep_of_neg (A := fun c => ¬ A c) (not_not.mpr h3)) h0
      · rw [Ops.keep_of_pos (A := fun c => ¬ A c) h3] at h0
        exact ((h c (hd c h1 h2) h0).resolve_left fun h => h3 h.1).2
    have hHX : SupportedOn X ((⟨σ, k.keep A, Ω, hΩ⟩ : Patchwork V q ι).Hres a) :=
      Ops.supportedOn_sum fun c hc h0 => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hc
        by_cases h3 : A c
        · rw [Ops.keep_of_pos h3] at h0
          exact ((h c (hd c h1 h2) h0).resolve_right fun h => h.1 h3).2
        · exact absurd (Ops.keep_of_neg h3) h0
    have hkX : SupportedOn X (k a) := by
      by_cases h0 : k a = 0
      · rw [h0]; exact supportedOn_zero _
      · exact (k.supp a).mono ((h a ((σ.flowLayout Ω hΩ).self_mem a ha) h0).resolve_right
          fun h => h.1 hA).2
    have h1 := Restoration.stepGen_add_eq ν (hBY.commute hHX hXY.symm) (hBY.commute hkX hXY.symm)
    rw [Patchwork.gate_op, Patchwork.gate_op, Patchwork.gen, Patchwork.gen, e]
    refine congrArg (fun F => prop F 1) (Eq.trans ?_ h1.symm)
    exact congrArg (stepGen ν _) (Ops.keep_of_pos hA)

/-- The left rule consists of unitary gates. -/
theorem flowRule_isUnitary (σ : Schedule V ι) (Ω : ι → Finset V) (hΩ : ∀ a ∈ σ.order, σ.S a ⊆ Ω a) :
    (flowRule (q := q) σ Ω hΩ rapid_A).IsUnitary := fun k a _ =>
  (⟨σ, k, Ω, hΩ⟩ : Patchwork V q ι).gate_isUnitary a

/-- The gates of the flow cost at most `flowConst * ‖k a‖`. -/
theorem flowRule_costLE (σ : Schedule V ι) (Ω : ι → Finset V) (hΩ : ∀ a ∈ σ.order, σ.S a ⊆ Ω a)
    (hν : RapidKernel ν) (k : σ.Ops q) (a : ι) :
    ((flowRule σ Ω hΩ hν).gate k a).CostLE (flowConst * ‖k a‖) :=
  (⟨σ, k, Ω, hΩ⟩ : Patchwork V q ι).gate_costLE hν a

end FlowRule

namespace Patchwork

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
  (P : Patchwork V q ι)

/-- The regions of a patchwork, and the atoms on which its steps depend. -/
def layout : P.toSchedule.Layout := P.toSchedule.flowLayout P.Ω P.subset

/-- The steps of a patchwork as a gate rule. The operators vary, and the regions are fixed. -/
def rule {ν : ℝ → ℂ} (hν : RapidKernel ν) : GateRule P.toSchedule q :=
  flowRule P.toSchedule P.Ω P.subset hν

theorem Uamp_eq_rule : P.Uamp = (P.rule rapid_A).prod P.k := P.Uamp_eq

theorem Vamp_eq_rule : P.Vamp = (P.rule rapid_F).prod P.k := P.Vamp_eq

theorem Vinv_eq_rule : P.Vinv = (P.rule rapid_F).prodInv P.k := P.Vinv_eq

/-- **The regular amplitude is the amplitude of the two flow rules.** -/
theorem amp_eq_rule : P.amp = (P.rule rapid_A).amp (P.rule rapid_F) P.k := by
  rw [amp, Uamp_eq_rule, Vamp_eq_rule]; rfl

/-- An anchor is affected by the deletion of `C` if it is deleted itself, or if a deleted atom is one of the
terms of its restricted Hamiltonian. -/
theorem affected_iff {C : Finset ι} {a : ι} (ha : a ∈ P.order) :
    P.layout.Affected C a ↔ a ∈ C ∨ ∃ c ∈ C, c ∈ P.before a ∧ P.S c ⊆ P.Ω a := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    rcases mem_insert.mp h1 with rfl | h1
    exacts [Or.inl hc, Or.inr ⟨c, hc, h1, h2⟩]
  · rintro (h | ⟨c, hc, h1, h2⟩)
    · exact ⟨a, h, P.layout.self_mem a ha⟩
    · exact ⟨c, hc, mem_filter.mpr ⟨mem_insert_of_mem h1, h2⟩⟩

end Patchwork

namespace Patchwork

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
  (P : Patchwork V q ι)

/-! ### The relative errors, Eqs. (249) and (250) -/

section Errors
variable {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- The rest of the restricted step at `a`, from the parameter `w` to `1`, as a gate. -/
def restGate (a : ι) (w : ℝ) : Gate V q where
  supp := P.Ω a ∪ P.S a
  op := propInv (P.gen ν a) w * prop (P.gen ν a) 1
  inv := propInv (P.gen ν a) 1 * prop (P.gen ν a) w
  supp_op := ((P.supportedOn_prop_gen hν a w).of_mul_eq_one
    (prop_mul_propInv (P.continuous_gen hν a) w)).mul (P.supportedOn_prop_gen hν a 1)
  supp_inv := ((P.supportedOn_prop_gen hν a 1).of_mul_eq_one
    (prop_mul_propInv (P.continuous_gen hν a) 1)).mul (P.supportedOn_prop_gen hν a w)
  op_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (prop _ 1), prop_mul_propInv (P.continuous_gen hν a),
      Matrix.one_mul, propInv_mul_prop (P.continuous_gen hν a)]
  inv_op := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (prop _ w), prop_mul_propInv (P.continuous_gen hν a),
      Matrix.one_mul, propInv_mul_prop (P.continuous_gen hν a)]

/-- The restricted suffix `R(w)` of Eq. (250), for a junction at the parameter `w` of the step `a`. It
consists of the rest of this step and of the later steps. -/
def tail (a : ι) (w : ℝ) : List (Gate V q) := P.restGate hν a w :: (P.after a).map (P.gate hν)

/-- The operator `D` after the similarity by the restricted suffix `R(w)` at the step `a` and by `X`,
where `Xi` is the inverse of `X`. -/
def pull (X Xi : Op V q) (a : ι) (w : ℝ) (D : Op V q) : Op V q :=
  Xi * (ginv (P.tail hν a w) * D * gprod (P.tail hν a w)) * X

/-- The difference of the exact and the restricted evolution of the slope `k a` during the step `a`. -/
def evoDiff (a : ι) (w t : ℝ) : Op V q :=
  evo (P.Hex a + (w : ℂ) • P.k a) t (P.k a) - evo (P.Hres a + (w : ℂ) • P.k a) t (P.k a)

variable {P} in
theorem pull_eq {X Xi : Op V q} {a : ι} {w : ℝ} {D : Op V q} :
    P.pull hν X Xi a w D = (Xi * ginv (P.tail hν a w)) * D * (gprod (P.tail hν a w) * X) := by
  rw [pull]; simp only [Matrix.mul_assoc]

/-- If `X` is an ordered product of gates, the similarity is by one list of gates. -/
theorem pull_gprod (m : List (Gate V q)) (a : ι) (w : ℝ) (D : Op V q) :
    P.pull hν (gprod m) (ginv m) a w D =
      ginv (P.tail hν a w ++ m) * D * gprod (P.tail hν a w ++ m) := by
  rw [pull, ginv_append, gprod_append]; simp only [Matrix.mul_assoc]

/-! #### From the generators to the products -/

theorem propList_gen (l : List ι) : propList (l.map (P.gen ν)) = gprod (l.map (P.gate hν)) := by
  rw [propList, gprod, List.map_map, List.map_map]; rfl

theorem propListInv_gen (l : List ι) : propListInv (l.map (P.gen ν)) = ginv (l.map (P.gate hν)) := by
  rw [propListInv, ginv, ← List.map_reverse, ← List.map_reverse, List.map_map, List.map_map]; rfl

/-- **Eq. (250), integrated over the schedule**, for either kernel. If at each anchor the difference of
the exact and the restricted generator is at most `ε a` after the similarity by the restricted suffix and
by `X`, then the two products agree up to a relative change `exp (∑ ε a) - 1`, after the similarity by
`X`. -/
theorem relative_error_gen (p : MatNorm (Word V q)) {X Xi : Op V q} (hX : X * Xi = 1) {ε : ι → ℝ}
    (h : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      p (P.pull hν X Xi a w (P.genEx ν a w - P.gen ν a w)) ≤ ε a) :
    p (Xi * (propListInv (P.order.map (P.genEx ν)) * gprod (P.order.map (P.gate hν)) - 1) * X) ≤
        Real.exp (∑ a ∈ P.anchors, ε a) - 1 ∧
      p (Xi * (ginv (P.order.map (P.gate hν)) * propList (P.order.map (P.genEx ν)) - 1) * X) ≤
        Real.exp (∑ a ∈ P.anchors, ε a) - 1 := by
  have h1 := propagator_sum_le p P.order (P.continuous_genEx hν) (P.continuous_gen hν) hX (ε := ε)
    fun l₁ a l₂ e w hw => by
      have h2 := h a (by rw [e]; simp) w hw
      rw [pull_eq, tail, after_eq e, ginv_cons, gprod_cons] at h2
      rw [P.propList_gen hν l₂, P.propListInv_gen hν l₂]
      have e1 : (Xi * (ginv (l₂.map (P.gate hν)) * (P.restGate hν a w).inv) *
          (P.genEx ν a w - P.gen ν a w) * ((P.restGate hν a w).op * gprod (l₂.map (P.gate hν)) * X)) =
          Xi * ginv (l₂.map (P.gate hν)) * (propInv (P.gen ν a) 1 * prop (P.gen ν a) w) *
            (P.genEx ν a w - P.gen ν a w) * (propInv (P.gen ν a) w * prop (P.gen ν a) 1) *
            (gprod (l₂.map (P.gate hν)) * X) := by
        simp only [restGate, Matrix.mul_assoc]
      rwa [e1] at h2
  rw [P.sum_order, propList_gen P hν, propListInv_gen P hν] at h1
  have e : ∀ M : Op V q, Xi * (M - 1) * X = Xi * M * X - 1 := fun M => by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_eq_one_comm.mp hX]
  rw [e, e]
  exact h1

theorem Uex_eq : P.Uex = propList (P.order.map (P.genEx Kernel.nuA)) := by
  rw [Uex, exSteps, flowU, propList, List.map_map, List.map_map]; rfl

theorem Vex_eq : P.Vex = propList (P.order.map (P.genEx Kernel.nuF)) := by
  rw [Vex, exSteps, flowV, propList, List.map_map, List.map_map]; rfl

theorem VexInv_eq : P.VexInv = propListInv (P.order.map (P.genEx Kernel.nuF)) := by
  rw [VexInv, exSteps, flowVi, propListInv, ← List.map_reverse, ← List.map_reverse, List.map_map,
    List.map_map]; rfl

theorem Uex_conjTranspose : P.Uexᴴ = propListInv (P.order.map (P.genEx Kernel.nuA)) := by
  have h1 : P.Uexᴴ * P.Uex = 1 := P.Uex_mem_unitary.1
  have h2 : P.Uex * propListInv (P.order.map (P.genEx Kernel.nuA)) = 1 := by
    rw [Uex_eq]
    exact propList_mul_inv fun A hA => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hA
      exact P.continuous_genEx rapid_A a
  calc P.Uexᴴ = P.Uexᴴ * (P.Uex * propListInv (P.order.map (P.genEx Kernel.nuA))) := by
        rw [h2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **The right error**, Eq. (249), from bounds on the generators. -/
theorem right_error_of_gen (p : MatNorm (Word V q)) {X Xi : Op V q} (hX : X * Xi = 1) {ε : ι → ℝ}
    (h : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, p (P.pull rapid_F X Xi a w
      (P.genEx Kernel.nuF a w - P.gen Kernel.nuF a w)) ≤ ε a) :
    p (Xi * (P.E - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, ε a) - 1 ∧
      p (Xi * (P.Einv - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, ε a) - 1 := by
  have h1 := P.relative_error_gen rapid_F p hX h
  rwa [← Vamp_eq, ← Vinv_eq, ← Vex_eq, ← VexInv_eq] at h1

/-- **The left error**, Eq. (249), from bounds on the generators. -/
theorem left_error_of_gen (p : MatNorm (Word V q)) {X Xi : Op V q} (hX : X * Xi = 1) {ε : ι → ℝ}
    (h : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, p (P.pull rapid_A X Xi a w
      (P.genEx Kernel.nuA a w - P.gen Kernel.nuA a w)) ≤ ε a) :
    p (Xi * (P.Z - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, ε a) - 1 ∧
      p (Xi * (P.Zᴴ - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, ε a) - 1 := by
  have h1 := P.relative_error_gen rapid_A p hX h
  rw [← Uamp_eq, ← Uamp_conjTranspose, ← Uex_eq, ← Uex_conjTranspose] at h1
  have e : P.Zᴴ = P.Uexᴴ * P.Uamp := by
    rw [Z, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [e]
  exact ⟨h1.2, h1.1⟩

/-! #### From the evolutions to the generators -/

/-- **The hypothesis on the evolutions.** In the norm `p`, after the similarity by the restricted suffix
and by `X`, the exact and the restricted evolution of the slope `k a` differ by at most `η a * ‖k a‖` up
to the real time `T a`, and by at most `M a * ‖k a‖` at all times. -/
structure EvoClose (p : MatNorm (Word V q)) (X Xi : Op V q) (T η M : ι → ℝ) : Prop where
  time : ∀ a ∈ P.order, 0 ≤ T a
  near : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ t, |t| ≤ T a →
    p (P.pull hν X Xi a w (P.evoDiff a w t)) ≤ η a * ‖P.k a‖
  crude : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ t,
    p (P.pull hν X Xi a w (P.evoDiff a w t)) ≤ M a * ‖P.k a‖

variable {P hν} {p : MatNorm (Word V q)} {X Xi : Op V q} {T η M : ι → ℝ}

/-- The difference of the generators. The crude bound is multiplied by the kernel tail. -/
theorem EvoClose.gen_le (h : P.EvoClose hν p X Xi T η M) {a : ι} (ha : a ∈ P.order) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    p (P.pull hν X Xi a w (P.genEx ν a w - P.gen ν a w)) ≤
      flowConst * (η a + M a * Real.exp (-(1 / 5) * Real.exp (T a))) * ‖P.k a‖ := by
  have hT := h.time a ha
  have h1 := h.near a ha w hw
  have h2 := h.crude a ha w hw
  have h3 := p.flowGen_sub_le hν (isHermitian_path (P.Hex_isHermitian a) (P.k.herm a) w)
    (isHermitian_path (P.Hres_isHermitian a) (P.k.herm a) w) (P.k a) hT
    ((p.nonneg _).trans (h1 0 (by rwa [abs_zero]))) ((p.nonneg _).trans (h2 0))
    (gprod (P.tail hν a w) * X) (Xi * ginv (P.tail hν a w))
    (fun t ht => by rw [← pull_eq]; exact h1 t ht) (fun t => by rw [← pull_eq]; exact h2 t)
  rw [← pull_eq] at h3
  exact h3.trans_eq (by ring)

/-- **The right error**, Eq. (249), from bounds on the evolutions. -/
theorem EvoClose.right_error (h : P.EvoClose rapid_F p X Xi T η M) (hX : X * Xi = 1) :
    p (Xi * (P.E - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, flowConst *
        (η a + M a * Real.exp (-(1 / 5) * Real.exp (T a))) * ‖P.k a‖) - 1 ∧
      p (Xi * (P.Einv - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, flowConst *
        (η a + M a * Real.exp (-(1 / 5) * Real.exp (T a))) * ‖P.k a‖) - 1 :=
  P.right_error_of_gen p hX fun _ ha _ hw => h.gen_le ha hw

/-- **The left error**, Eq. (249), from bounds on the evolutions. -/
theorem EvoClose.left_error (h : P.EvoClose rapid_A p X Xi T η M) (hX : X * Xi = 1) :
    p (Xi * (P.Z - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, flowConst *
        (η a + M a * Real.exp (-(1 / 5) * Real.exp (T a))) * ‖P.k a‖) - 1 ∧
      p (Xi * (P.Zᴴ - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, flowConst *
        (η a + M a * Real.exp (-(1 / 5) * Real.exp (T a))) * ‖P.k a‖) - 1 :=
  P.left_error_of_gen p hX fun _ ha _ hw => h.gen_le ha hw

/-- **The adjoints of the right errors.** The hypothesis is needed for the adjoint norm and for
`(X⁻¹)†` in place of `X`. For the operator norm the adjoint norm is the same norm, see `starNorm_op`. -/
theorem EvoClose.right_error_adjoint
    (h : P.EvoClose rapid_F (Restoration.starNorm p) Xiᴴ Xᴴ T η M) (hX : X * Xi = 1) :
    p (Xi * (P.Eᴴ - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, flowConst *
        (η a + M a * Real.exp (-(1 / 5) * Real.exp (T a))) * ‖P.k a‖) - 1 ∧
      p (Xi * (P.Einvᴴ - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, flowConst *
        (η a + M a * Real.exp (-(1 / 5) * Real.exp (T a))) * ‖P.k a‖) - 1 := by
  have h1 := h.right_error (by rw [← conjTranspose_mul, hX, conjTranspose_one])
  rwa [← conj_adjoint_sub_one, ← conj_adjoint_sub_one] at h1

end Errors

section Crude
variable {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-! #### The operator norm -/

/-- The rest of a step costs at most as much as the step. -/
theorem restGate_costLE (a : ι) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (P.restGate hν a w).CostLE (flowConst * ‖P.k a‖) := by
  have hc := P.continuous_gen hν a
  have hM : 0 ≤ flowConst * ‖P.k a‖ := mul_nonneg flowConst_nonneg (norm_nonneg _)
  have hc' : Continuous fun s : ℝ => ((1 - w : ℝ) : ℂ) • P.gen ν a (w + (1 - w) * s) :=
    (hc.comp (by fun_prop)).const_smul _
  have h : ∀ s : ℝ, |s| ≤ 1 → ‖((1 - w : ℝ) : ℂ) • P.gen ν a (w + (1 - w) * s)‖ ≤
      flowConst * ‖P.k a‖ := fun s _ => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw.2)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hw.1])).trans ?_
    exact norm_flowGen_le_const hν (isHermitian_path (P.Hres_isHermitian a) (P.k.herm a) _) (P.k a)
  have h1 := norm_prop_le hc' hM h (t := 1) (by simp)
  have h2 := norm_propInv_le hc' hM h (t := 1) (by simp)
  rw [abs_one, mul_one] at h1 h2
  rw [← rest_eq_prop hc] at h1
  rw [← rest_inv_eq_propInv hc] at h2
  exact ⟨h1, h2⟩

theorem sum_after_le {a : ι} (ha : a ∈ P.order) :
    ((a :: P.after a).map fun c => flowConst * ‖P.k c‖).sum ≤
      flowConst * ∑ c ∈ P.anchors, ‖P.k c‖ := by
  rw [← P.sum_order, ← List.sum_map_mul_left]
  refine ((P.cons_after_sublist ha).map _).sum_le_sum fun x hx => ?_
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg flowConst_nonneg (norm_nonneg _)

/-- The restricted suffix costs at most `flowConst` times the total slope. -/
theorem norm_tail_le {a : ι} (ha : a ∈ P.order) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ‖gprod (P.tail hν a w)‖ ≤ Real.exp (flowConst * ∑ c ∈ P.anchors, ‖P.k c‖) ∧
      ‖ginv (P.tail hν a w)‖ ≤ Real.exp (flowConst * ∑ c ∈ P.anchors, ‖P.k c‖) := by
  have h1 := P.restGate_costLE hν a hw
  have h2 := norm_gprod_map_le_exp (m := P.after a) (G := P.gate hν)
    (c := fun c => flowConst * ‖P.k c‖) fun c _ => P.gate_costLE hν c
  have h3 := norm_ginv_map_le_exp (m := P.after a) (G := P.gate hν)
    (c := fun c => flowConst * ‖P.k c‖) fun c _ => P.gate_costLE hν c
  have h4 := Real.exp_le_exp.mpr (P.sum_after_le ha)
  rw [List.map_cons, List.sum_cons] at h4
  constructor
  · refine le_trans ?_ h4
    rw [tail, gprod_cons, Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul h1.1 h2 (norm_nonneg _) (Real.exp_pos _).le)
  · refine le_trans ?_ h4
    rw [tail, ginv_cons, add_comm, Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul h3 h1.2 (norm_nonneg _) (Real.exp_pos _).le)

theorem norm_evoDiff_le (a : ι) (w t : ℝ) : ‖P.evoDiff a w t‖ ≤ 2 * ‖P.k a‖ := by
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_evo (isHermitian_path (P.Hex_isHermitian a) (P.k.herm a) w),
    norm_evo (isHermitian_path (P.Hres_isHermitian a) (P.k.herm a) w)]
  ring

/-- **The crude bound at all times**, for the operator norm. -/
theorem norm_pull_evoDiff_le (X Xi : Op V q) {a : ι} (ha : a ∈ P.order) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) : ‖P.pull hν X Xi a w (P.evoDiff a w t)‖ ≤
      2 * (‖X‖ * ‖Xi‖) * Real.exp (2 * flowConst * ∑ c ∈ P.anchors, ‖P.k c‖) * ‖P.k a‖ := by
  obtain ⟨h1, h2⟩ := P.norm_tail_le hν ha hw
  have h3 := P.norm_evoDiff_le a w t
  have hE := Real.exp_pos (flowConst * ∑ c ∈ P.anchors, ‖P.k c‖)
  have e : Real.exp (2 * flowConst * ∑ c ∈ P.anchors, ‖P.k c‖) =
      Real.exp (flowConst * ∑ c ∈ P.anchors, ‖P.k c‖) *
        Real.exp (flowConst * ∑ c ∈ P.anchors, ‖P.k c‖) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, pull]
  calc _ ≤ ‖Xi‖ * (‖ginv (P.tail hν a w)‖ * ‖P.evoDiff a w t‖ * ‖gprod (P.tail hν a w)‖) * ‖X‖ := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖Xi‖ * (Real.exp (flowConst * ∑ c ∈ P.anchors, ‖P.k c‖) * (2 * ‖P.k a‖) *
          Real.exp (flowConst * ∑ c ∈ P.anchors, ‖P.k c‖)) * ‖X‖ := by gcongr
    _ = _ := by ring

variable {P} in
/-- For the operator norm only the bound up to the time `T` has to be checked. -/
theorem EvoClose.of_near {X Xi : Op V q} {T η : ι → ℝ} (hT : ∀ a ∈ P.order, 0 ≤ T a)
    (h : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ t, |t| ≤ T a →
      ‖P.pull hν X Xi a w (P.evoDiff a w t)‖ ≤ η a * ‖P.k a‖) :
    P.EvoClose hν (MatNorm.op (Word V q)) X Xi T η fun _ =>
      2 * (‖X‖ * ‖Xi‖) * Real.exp (2 * flowConst * ∑ c ∈ P.anchors, ‖P.k c‖) where
  time := hT
  near := h
  crude _ ha _ hw t := P.norm_pull_evoDiff_le hν X Xi ha hw t

/-- The bound for the relative errors in the operator norm: `s` is the total slope, `η` bounds the
relative change of the evolutions up to the real time `T`, and `c` is the condition number of `X`. -/
def errBound (s η T c : ℝ) : ℝ :=
  Real.exp (flowConst * (η + 2 * c * Real.exp (2 * flowConst * s - 1 / 5 * Real.exp T)) * s) - 1

theorem errBound_mono {s η T c c' : ℝ} (hs : 0 ≤ s) (hc : c ≤ c') :
    errBound s η T c ≤ errBound s η T c' := by
  refine sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ flowConst_nonneg) hs)) 1
  have := Real.exp_pos (2 * flowConst * s - 1 / 5 * Real.exp T)
  gcongr

theorem sum_errBound (X Xi : Op V q) (T η : ℝ) :
    Real.exp (∑ a ∈ P.anchors, flowConst * (η + 2 * (‖X‖ * ‖Xi‖) *
      Real.exp (2 * flowConst * ∑ c ∈ P.anchors, ‖P.k c‖) *
        Real.exp (-(1 / 5) * Real.exp T)) * ‖P.k a‖) - 1 =
      errBound (∑ a ∈ P.anchors, ‖P.k a‖) η T (‖X‖ * ‖Xi‖) := by
  rw [← mul_sum, errBound, mul_assoc (2 * (‖X‖ * ‖Xi‖)), ← Real.exp_add]
  congr 5
  ring_nf

/-- **Eq. (249), the right error in the operator norm.** Suppose that after the similarity by the
restricted suffix and by `X` the exact and the restricted evolutions of every slope differ by at most
`η ‖k a‖` up to the real time `T`. Then `X⁻¹ (E - 1) X` and `X⁻¹ (E⁻¹ - 1) X` are small. -/
theorem norm_right_error_le {X Xi : Op V q} (hX : X * Xi = 1) {T η : ℝ} (hT : 0 ≤ T)
    (h : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ t, |t| ≤ T →
      ‖P.pull rapid_F X Xi a w (P.evoDiff a w t)‖ ≤ η * ‖P.k a‖) :
    ‖Xi * (P.E - 1) * X‖ ≤ errBound (∑ a ∈ P.anchors, ‖P.k a‖) η T (‖X‖ * ‖Xi‖) ∧
      ‖Xi * (P.Einv - 1) * X‖ ≤ errBound (∑ a ∈ P.anchors, ‖P.k a‖) η T (‖X‖ * ‖Xi‖) := by
  have h1 := (EvoClose.of_near rapid_F (T := fun _ => T) (η := fun _ => η) (fun _ _ => hT) h).right_error hX
  rwa [P.sum_errBound] at h1

/-- **Eq. (249), the left error in the operator norm.** The suffix consists of unitary steps. -/
theorem norm_left_error_le {X Xi : Op V q} (hX : X * Xi = 1) {T η : ℝ} (hT : 0 ≤ T)
    (h : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ t, |t| ≤ T →
      ‖P.pull rapid_A X Xi a w (P.evoDiff a w t)‖ ≤ η * ‖P.k a‖) :
    ‖Xi * (P.Z - 1) * X‖ ≤ errBound (∑ a ∈ P.anchors, ‖P.k a‖) η T (‖X‖ * ‖Xi‖) ∧
      ‖Xi * (P.Zᴴ - 1) * X‖ ≤ errBound (∑ a ∈ P.anchors, ‖P.k a‖) η T (‖X‖ * ‖Xi‖) := by
  have h1 := (EvoClose.of_near rapid_A (T := fun _ => T) (η := fun _ => η) (fun _ _ => hT) h).left_error hX
  rwa [P.sum_errBound] at h1

/-- **Eq. (249), the adjoints of the right errors.** The hypothesis is needed for `(X⁻¹)†` in place of
`X`. -/
theorem norm_right_error_adjoint_le {X Xi : Op V q} (hX : X * Xi = 1) {T η : ℝ} (hT : 0 ≤ T)
    (h : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ t, |t| ≤ T →
      ‖P.pull rapid_F Xiᴴ Xᴴ a w (P.evoDiff a w t)‖ ≤ η * ‖P.k a‖) :
    ‖Xi * (P.Eᴴ - 1) * X‖ ≤ errBound (∑ a ∈ P.anchors, ‖P.k a‖) η T (‖X‖ * ‖Xi‖) ∧
      ‖Xi * (P.Einvᴴ - 1) * X‖ ≤ errBound (∑ a ∈ P.anchors, ‖P.k a‖) η T (‖X‖ * ‖Xi‖) := by
  have h1 := P.norm_right_error_le (X := Xiᴴ) (Xi := Xᴴ)
    (by rw [← conjTranspose_mul, hX, conjTranspose_one]) hT h
  have e : ∀ A : Op V q, ‖Xᴴ * (A - 1) * Xiᴴ‖ = ‖Xi * (Aᴴ - 1) * X‖ := fun A => by
    have h2 := conj_adjoint_sub_one (MatNorm.op _) X Xi A
    rw [starNorm_op] at h2; exact h2.symm
  rwa [e, e, l2_opNorm_conjTranspose, l2_opNorm_conjTranspose, mul_comm ‖Xi‖] at h1

/-! #### Unitary suffixes, and exact steps -/

theorem tail_isUnitary (a : ι) (w : ℝ) : ∀ g ∈ P.tail rapid_A a w, g.IsUnitary := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · have h : ∀ t, prop (P.gen Kernel.nuA a) t ∈ unitary (Op V q) := fun t =>
      prop_mem_unitary (P.continuous_gen rapid_A a) (fun s => flowGen_A_skew
        (isHermitian_path (P.Hres_isHermitian a) (P.k.herm a) s) (P.k.herm a)) t
    have h1 : propInv (P.gen Kernel.nuA a) w = (prop (P.gen Kernel.nuA a) w)ᴴ :=
      (eq_propInv (P.continuous_gen rapid_A a) (h w).2).symm
    change propInv (P.gen Kernel.nuA a) w * prop (P.gen Kernel.nuA a) 1 ∈ unitary (Op V q)
    rw [h1]
    exact mul_mem (Unitary.star_mem (h w)) (h 1)
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hg
    exact P.gate_isUnitary c

/-- For the left error and `X = 1` no similarity is left in the operator norm. -/
theorem norm_pull_A (a : ι) (w : ℝ) (D : Op V q) : ‖P.pull rapid_A 1 1 a w D‖ = ‖D‖ := by
  rw [pull, Matrix.one_mul, Matrix.mul_one]
  exact norm_conj_of_isUnitary (P.tail_isUnitary a w) D

/-- Anchors with the operator zero do not contribute to the errors. -/
theorem evoDiff_of_zero {a : ι} (h : P.k a = 0) (w t : ℝ) : P.evoDiff a w t = 0 := by
  rw [evoDiff, h, evo_map_zero, evo_map_zero, sub_zero]

variable {P} in
/-- A step is exact if the present terms outside its region miss the region. -/
theorem genEx_eq_gen {a : ι} (ha : a ∈ P.order)
    (h : ∀ c ∈ P.before a, ¬ P.S c ⊆ P.Ω a → Disjoint (P.S c) (P.Ω a)) (ν : ℝ → ℂ) :
    P.genEx ν a = P.gen ν a := by
  have h1 : SupportedOn (P.Ω a)ᶜ (∑ c ∈ P.before a with ¬ P.S c ⊆ P.Ω a, P.k c) :=
    SupportedOn.sum fun c hc => (P.k.supp c).compl_of_disjoint
      (h c (mem_filter.mp hc).1 (mem_filter.mp hc).2)
  rw [genEx, gen, Hex_eq_add]
  exact Restoration.stepGen_add_eq ν (h1.commute (P.supportedOn_Hres a) disjoint_compl_left)
    (h1.commute ((P.k.supp a).mono (P.subset a ha)) disjoint_compl_left)

variable {P} in
/-- In this case the two evolutions agree. -/
theorem evoDiff_of_disjoint {a : ι} (ha : a ∈ P.order)
    (h : ∀ c ∈ P.before a, ¬ P.S c ⊆ P.Ω a → Disjoint (P.S c) (P.Ω a)) (w t : ℝ) :
    P.evoDiff a w t = 0 := by
  have h1 : SupportedOn (P.Ω a)ᶜ (∑ c ∈ P.before a with ¬ P.S c ⊆ P.Ω a, P.k c) :=
    SupportedOn.sum fun c hc => (P.k.supp c).compl_of_disjoint
      (h c (mem_filter.mp hc).1 (mem_filter.mp hc).2)
  have h2 : SupportedOn (P.Ω a) (P.k a) := (P.k.supp a).mono (P.subset a ha)
  rw [evoDiff, Hex_eq_add, add_right_comm, evo_add_eq_left t
    (h1.commute ((P.supportedOn_Hres a).add (h2.smul _)) disjoint_compl_left)
    (h1.commute h2 disjoint_compl_left), sub_self]

/-! #### The similarity by the later steps only -/

/-- The operator `D` after the similarity by the restricted steps after `a` and by `X`. -/
def pullAfter (X Xi : Op V q) (a : ι) (D : Op V q) : Op V q :=
  Xi * (ginv ((P.after a).map (P.gate hν)) * D * gprod ((P.after a).map (P.gate hν))) * X

/-- The rest of the step `a` can be left out of the similarity at the cost of a factor `e^{2m}`, where
`m` bounds the restricted generator after the similarity by the later steps and by `X`. -/
theorem pull_le_exp_mul_pullAfter (p : MatNorm (Word V q)) {X Xi : Op V q} (hX : X * Xi = 1) {a : ι}
    {m : ℝ} (hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, p (P.pullAfter hν X Xi a (P.gen ν a s)) ≤ m) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (D : Op V q) :
    p (P.pull hν X Xi a w D) ≤ Real.exp (2 * m) * p (P.pullAfter hν X Xi a D) := by
  have hc := P.continuous_gen hν a
  set l := (P.after a).map (P.gate hν) with hl
  set N := gprod l * X with hN
  set Ni := Xi * ginv l with hNi
  have e0 : ∀ D, P.pullAfter hν X Xi a D = Ni * D * N := fun D => by
    rw [pullAfter, hN, hNi]; simp only [Matrix.mul_assoc]; rfl
  have hNN : N * Ni = 1 := by
    calc gprod l * X * (Xi * ginv l) = gprod l * (X * Xi) * ginv l := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hX, Matrix.mul_one, gprod_mul_ginv]
  have hm0 : 0 ≤ m := (p.nonneg _).trans (hm 0 ⟨le_rfl, zero_le_one⟩)
  set A : ℝ → Op V q := fun s => ((1 - w : ℝ) : ℂ) • P.gen ν a (w + (1 - w) * s) with hA
  have hAc : Continuous A := (hc.comp (by fun_prop)).const_smul _
  have hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, p (Ni * A s * N) ≤ m := fun s hs => by
    have h1 : Ni * A s * N = ((1 - w : ℝ) : ℂ) • (Ni * P.gen ν a (w + (1 - w) * s) * N) := by
      simp only [hA, Matrix.mul_smul, Matrix.smul_mul]
    have h2 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
    have h3 := hm (w + (1 - w) * s) ⟨by nlinarith [hw.1, hs.1], by nlinarith [hs.2]⟩
    rw [e0] at h3
    rw [h1, p.csmul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2]
    exact (mul_le_of_le_one_left (p.nonneg _) (by linarith [hw.1])).trans h3
  have hAc' : Continuous fun s => Ni * A s * N := (continuous_const.mul hAc).mul continuous_const
  have h1 := p.prop_le hAc' hm0 hb
  have h2 := p.propInv_le hAc' hm0 hb
  rw [← conj_prop hAc hNN, hA, ← rest_eq_prop hc] at h1
  rw [← conj_propInv hAc hNN, hA, ← rest_inv_eq_propInv hc] at h2
  have e1 : P.pull hν X Xi a w D = (Ni * (propInv (P.gen ν a) 1 * prop (P.gen ν a) w) * N) *
      (Ni * D * N) * (Ni * (propInv (P.gen ν a) w * prop (P.gen ν a) 1) * N) := by
    have e2 : P.pull hν X Xi a w D = Ni * (propInv (P.gen ν a) 1 * prop (P.gen ν a) w) * D *
        (propInv (P.gen ν a) w * prop (P.gen ν a) 1) * N := by
      rw [pull, tail, ginv_cons, gprod_cons, hN, hNi, hl]
      simp only [restGate, Matrix.mul_assoc]
    rw [e2]
    symm
    calc _ = Ni * (propInv (P.gen ν a) 1 * prop (P.gen ν a) w) * (N * Ni) * D * (N * Ni) *
          (propInv (P.gen ν a) w * prop (P.gen ν a) 1) * N := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hNN, Matrix.mul_one, Matrix.mul_one]
  rw [e1, e0, two_mul, Real.exp_add]
  calc _ ≤ _ := p.mul_three_le _ _ _
    _ ≤ Real.exp m * p (Ni * D * N) * Real.exp m := mul_le_mul
        (mul_le_mul_of_nonneg_right h2 (p.nonneg _)) h1 (p.nonneg _)
        (mul_nonneg (Real.exp_pos _).le (p.nonneg _))
    _ = _ := by ring

/-- **The right error, with the similarity by the later steps only.** The suffix in Eq. (250) contains the
rest of the step `a` itself. If `m a` bounds the restricted generator and `ε a` the difference of the
generators, both after the similarity by the steps after `a` and by `X`, then the errors are at most
`exp (∑ e^{2 m a} ε a) - 1`. -/
theorem right_error_of_gen_after (p : MatNorm (Word V q)) {X Xi : Op V q} (hX : X * Xi = 1)
    {m ε : ι → ℝ} (hm : ∀ a ∈ P.order, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      p (P.pullAfter rapid_F X Xi a (P.gen Kernel.nuF a s)) ≤ m a)
    (h : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, p (P.pullAfter rapid_F X Xi a
      (P.genEx Kernel.nuF a w - P.gen Kernel.nuF a w)) ≤ ε a) :
    p (Xi * (P.E - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, Real.exp (2 * m a) * ε a) - 1 ∧
      p (Xi * (P.Einv - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, Real.exp (2 * m a) * ε a) - 1 :=
  P.right_error_of_gen p hX fun a ha w hw =>
    (P.pull_le_exp_mul_pullAfter rapid_F p hX (hm a ha) hw _).trans
      (mul_le_mul_of_nonneg_left (h a ha w hw) (Real.exp_pos _).le)

/-- **The left error, with the similarity by the later steps only.** -/
theorem left_error_of_gen_after (p : MatNorm (Word V q)) {X Xi : Op V q} (hX : X * Xi = 1)
    {m ε : ι → ℝ} (hm : ∀ a ∈ P.order, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      p (P.pullAfter rapid_A X Xi a (P.gen Kernel.nuA a s)) ≤ m a)
    (h : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, p (P.pullAfter rapid_A X Xi a
      (P.genEx Kernel.nuA a w - P.gen Kernel.nuA a w)) ≤ ε a) :
    p (Xi * (P.Z - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, Real.exp (2 * m a) * ε a) - 1 ∧
      p (Xi * (P.Zᴴ - 1) * X) ≤ Real.exp (∑ a ∈ P.anchors, Real.exp (2 * m a) * ε a) - 1 :=
  P.left_error_of_gen p hX fun a ha w hw =>
    (P.pull_le_exp_mul_pullAfter rapid_A p hX (hm a ha) hw _).trans
      (mul_le_mul_of_nonneg_left (h a ha w hw) (Real.exp_pos _).le)

end Crude

/-! #### Modified right gates -/

section Modified

/-- The right error `V⁻¹ ∏ W a` for arbitrary right gates `W a` in place of the steps. -/
def errorOf (W : ι → Gate V q) : Op V q := P.VexInv * gprod (P.order.map W)

/-- The inverse of this right error. -/
def errorOfInv (W : ι → Gate V q) : Op V q := ginv (P.order.map W) * P.Vex

theorem errorOf_mul_errorOfInv (W : ι → Gate V q) : P.errorOf W * P.errorOfInv W = 1 := by
  calc P.VexInv * gprod (P.order.map W) * (ginv (P.order.map W) * P.Vex)
      = P.VexInv * (gprod (P.order.map W) * ginv (P.order.map W)) * P.Vex := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [gprod_mul_ginv, Matrix.mul_one, VexInv_mul_Vex]

/-- **Exactness for modified right gates**: `U₀† S(0) ∏ W a = Z e^{-K/2} E'` with `E' = V⁻¹ ∏ W a`. -/
theorem amp_modified (W : ι → Gate V q) : P.Uampᴴ * P.S₀ * gprod (P.order.map W) =
    P.Z * gibbsRoot P.K * P.errorOf W := P.amp_eq_of_right _

/-- **Eq. (249) for a modified right rule** `R`, for instance with corrected gates as in Lemma 13. -/
theorem amp_rule_eq (R : GateRule P.toSchedule q) :
    (P.rule rapid_A).amp R P.k = P.Z * gibbsRoot P.K * P.errorOf (R.gate P.k) := by
  rw [← amp_modified, GateRule.amp, ← Uamp_eq_rule]; rfl

/-- The relative corrections `(V a)⁻¹ (W a)` of the right gates, moved to the right end of the product. -/
def corrections (W : ι → Gate V q) (a : ι) : Gate V q :=
  Gate.conj ((P.after a).map (P.gate rapid_F)) ((P.gate rapid_F a).symm.mul (W a))

theorem errorOf_eq (W : ι → Gate V q) :
    P.errorOf W = P.E * gprod (P.order.map (P.corrections W)) := by
  have h1 : ginv (P.order.map (P.gate rapid_F)) * gprod (P.order.map W) =
      gprod (P.order.map (P.corrections W)) :=
    Restoration.ginv_mul_gprod_eq (P.gate rapid_F) W P.order P.nodup
  rw [← h1, errorOf, E, Vamp_eq, Matrix.mul_assoc, gprod_mul_ginv_mul]

theorem errorOfInv_eq (W : ι → Gate V q) :
    P.errorOfInv W = ginv (P.order.map (P.corrections W)) * P.Einv := by
  have h1 : P.errorOf W * (ginv (P.order.map (P.corrections W)) * P.Einv) = 1 := by
    rw [errorOf_eq, Matrix.mul_assoc, gprod_mul_ginv_mul, E_mul_Einv]
  have h2 := mul_eq_one_comm.mp (P.errorOf_mul_errorOfInv W)
  calc P.errorOfInv W = P.errorOfInv W * (P.errorOf W *
        (ginv (P.order.map (P.corrections W)) * P.Einv)) := by rw [h1, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

variable (p : MatNorm (Word V q)) {X Xi : Op V q} (hX : X * Xi = 1) {W : ι → Gate V q} {δ : ι → ℝ}
  {e : ℝ}
include hX

/-- **The right error for modified right gates.** Let the right gates be `W a = V a (1 + h a)`, where `V a`
is the restricted step, so that `h a = (V a)⁻¹ (W a) - 1`. If `h a` is at most `δ a` after the similarity by
the later restricted steps and by `X`, the bound for the right error is increased by `∑ δ a` in the
exponent. The bound `e` for the unmodified gates comes from `right_error_of_gen`, `EvoClose.right_error` or
`norm_right_error_le`. -/
theorem modified_right_error (hE : p (Xi * (P.E - 1) * X) ≤ Real.exp e - 1) (h : ∀ a ∈ P.order,
      p (P.pullAfter rapid_F X Xi a ((P.gate rapid_F a).inv * (W a).op - 1)) ≤ δ a) :
    p (Xi * (P.errorOf W - 1) * X) ≤ Real.exp (e + ∑ a ∈ P.anchors, δ a) - 1 := by
  have b := conj_gprod_sub_one_le p hX (g := P.corrections W) (δ := δ) (l := P.order) fun a ha => by
    rw [corrections, Gate.conj_op_sub_one]; exact h a ha
  rw [P.sum_order] at b
  rw [errorOf_eq]
  exact conj_mul_sub_one_le p hX hE b

/-- The inverse of the right error for modified right gates, with bounds on `(W a)⁻¹ (V a) - 1`. -/
theorem modified_right_error_inv (hE : p (Xi * (P.Einv - 1) * X) ≤ Real.exp e - 1)
    (h : ∀ a ∈ P.order,
      p (P.pullAfter rapid_F X Xi a ((W a).inv * (P.gate rapid_F a).op - 1)) ≤ δ a) :
    p (Xi * (P.errorOfInv W - 1) * X) ≤ Real.exp (e + ∑ a ∈ P.anchors, δ a) - 1 := by
  have b := conj_ginv_sub_one_le p hX (g := P.corrections W) (δ := δ) (l := P.order) fun a ha => by
    rw [corrections, Gate.conj_inv_sub_one]; exact h a ha
  rw [P.sum_order] at b
  rw [errorOfInv_eq, add_comm]
  exact conj_mul_sub_one_le p hX b hE

/-- The adjoint of the right error for modified right gates. The hypotheses are needed for the adjoint norm
and for `(X⁻¹)†` in place of `X`. -/
theorem modified_right_error_adjoint
    (hE : Restoration.starNorm p (Xᴴ * (P.E - 1) * Xiᴴ) ≤ Real.exp e - 1)
    (h : ∀ a ∈ P.order, Restoration.starNorm p (P.pullAfter rapid_F Xiᴴ Xᴴ a
      ((P.gate rapid_F a).inv * (W a).op - 1)) ≤ δ a) :
    p (Xi * ((P.errorOf W)ᴴ - 1) * X) ≤ Real.exp (e + ∑ a ∈ P.anchors, δ a) - 1 := by
  rw [conj_adjoint_sub_one]
  exact P.modified_right_error _ (by rw [← conjTranspose_mul, hX, conjTranspose_one]) hE h

omit hX in
/-- For right gates `W a = V a (H a)` the relative corrections are the gates `H a`. -/
theorem corrections_mul (H : ι → Gate V q) (a : ι) :
    (P.gate rapid_F a).inv * ((P.gate rapid_F a).mul (H a)).op - 1 = (H a).op - 1 ∧
      ((P.gate rapid_F a).mul (H a)).inv * (P.gate rapid_F a).op - 1 = (H a).inv - 1 := by
  constructor
  · rw [Gate.mul_op, ← Matrix.mul_assoc, Gate.inv_op, Matrix.one_mul]
  · rw [Gate.mul_inv, Matrix.mul_assoc, Gate.inv_op, Matrix.mul_one]

end Modified

/-! #### Verifying the hypothesis -/

section Tail
variable {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- The gates of the restricted suffix as a function of the anchor. -/
def tailGate (a : ι) (w : ℝ) (c : ι) : Gate V q := if c = a then P.restGate hν a w else P.gate hν c

theorem tail_eq_map {a : ι} (ha : a ∈ P.order) (w : ℝ) :
    P.tail hν a w = (a :: P.after a).map (P.tailGate hν a w) := by
  have hnd : (a :: P.after a).Nodup := P.nodup.sublist (P.cons_after_sublist ha)
  rw [tail, List.map_cons]
  congr 1
  · exact (if_pos rfl).symm
  · exact List.map_congr_left fun c hc =>
      (if_neg fun h : c = a => (List.nodup_cons.mp hnd).1 (h ▸ hc)).symm

theorem tailGate_supp {a c : ι} (hc : c ∈ P.order) (w : ℝ) : (P.tailGate hν a w c).supp ⊆ P.Ω c := by
  have h1 := union_subset Subset.rfl (P.subset c hc)
  by_cases h : c = a
  · subst h; rw [tailGate, if_pos rfl]; exact h1
  · rw [tailGate, if_neg h]; exact h1

theorem tailGate_costLE (a c : ι) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (P.tailGate hν a w c).CostLE (flowConst * ‖P.k c‖) := by
  by_cases h : c = a
  · subst h; rw [tailGate, if_pos rfl]; exact P.restGate_costLE hν c hw
  · rw [tailGate, if_neg h]; exact P.gate_costLE hν c

/-- **The cost of a similarity by restricted steps**, for any sublist `l` of the anchors and any gates `g c`
in the regions with the costs of the steps, followed by a list `m` of further gates. For an operator on `W`
only the anchors reached from `W` matter, and the gates of `m` that meet the cone of `W`. -/
theorem norm_conj_append_le {g : ι → Gate V q} (hS : ∀ c ∈ P.order, (g c).supp ⊆ P.Ω c)
    (hg : ∀ c, (g c).CostLE (flowConst * ‖P.k c‖)) {l : List ι} (hl : l.Sublist P.order)
    {m : List (Gate V q)} {c : Gate V q → ℝ} (hc : ∀ g ∈ m, g.CostLE (c g)) {W : Finset V}
    {D : Op V q} (hD : SupportedOn W D) : ‖ginv (l.map g ++ m) * D * gprod (l.map g ++ m)‖ ≤
      Real.exp (2 * flowConst * ∑ a ∈ (P.layout.reachFrom W).toFinset, ‖P.k a‖ +
        2 * ((hit m (P.layout.coneOf W)).map c).sum) * ‖D‖ := by
  -- the similarity by the steps
  have h1 : ‖ginv (l.map g) * D * gprod (l.map g)‖ ≤
      ‖D‖ * Real.exp (2 * flowConst * ∑ a ∈ (P.layout.reachFrom W).toFinset, ‖P.k a‖) := by
    refine (norm_conj_reached_le (S := P.Ω) (D := fun _ => False) hD (fun c hc => hS c (hl.subset hc))
      (fun c hc => hS c (hl.subset hc)) (fun _ _ _ => rfl) (fun c _ => hg c) fun c _ => hg c).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    set l' := reached P.Ω (fun _ => False) l W with hl'
    have hl1 : l'.Sublist (P.layout.reachFrom W) :=
      reached_sublist_reached hl Subset.rfl (fun _ _ => Subset.rfl) fun _ _ => id
    have hl2 : (P.layout.reachFrom W).Nodup := P.nodup.sublist (reached_sublist _ _ _ _)
    calc (l'.map fun c => flowConst * ‖P.k c‖ + flowConst * ‖P.k c‖).sum
        = 2 * flowConst * (l'.map fun c => ‖P.k c‖).sum := by
          rw [← List.sum_map_mul_left]
          exact congrArg List.sum (List.map_congr_left fun c _ => by ring)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two flowConst_nonneg)
          rw [← List.sum_toFinset _ (hl2.sublist hl1)]
          exact sum_le_sum_of_subset_of_nonneg (fun c hc => List.mem_toFinset.mpr
            (hl1.subset (List.mem_toFinset.mp hc))) fun _ _ _ => norm_nonneg _
  -- the similarity by the further gates
  have h2 : SupportedOn (P.layout.coneOf W) (ginv (l.map g) * D * gprod (l.map g)) :=
    (supportedOn_conj _ hD).mono (P.layout.cone_subset_coneOf hS hl W)
  have h3 := norm_conj_le (l := m) h2 fun g hg => hc g (mem_of_mem_hit hg)
  have e : ginv (l.map g ++ m) * D * gprod (l.map g ++ m) =
      ginv m * (ginv (l.map g) * D * gprod (l.map g)) * gprod m := by
    rw [ginv_append, gprod_append]; simp only [Matrix.mul_assoc]
  rw [e, Real.exp_add]
  calc _ ≤ _ := h3
    _ ≤ ‖D‖ * Real.exp (2 * flowConst * ∑ a ∈ (P.layout.reachFrom W).toFinset, ‖P.k a‖) *
          Real.exp (2 * ((hit m (P.layout.coneOf W)).map c).sum) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by ring

section List
variable {m : List (Gate V q)} {c : Gate V q → ℝ} (hc : ∀ g ∈ m, g.CostLE (c g))
include hc

/-- **The cost of the similarity by the restricted suffix** and by the product of a list `m` of gates. -/
theorem norm_pull_le {a : ι} (ha : a ∈ P.order) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) {W : Finset V}
    {D : Op V q} (hD : SupportedOn W D) : ‖P.pull hν (gprod m) (ginv m) a w D‖ ≤
      Real.exp (2 * flowConst * ∑ a ∈ (P.layout.reachFrom W).toFinset, ‖P.k a‖ +
        2 * ((hit m (P.layout.coneOf W)).map c).sum) * ‖D‖ := by
  rw [pull_gprod, P.tail_eq_map hν ha]
  exact P.norm_conj_append_le (fun c hc => P.tailGate_supp hν hc w)
    (fun c => P.tailGate_costLE hν a c hw) (P.cons_after_sublist ha) hc hD

/-- The cost of the similarity by the steps after `a` and by the product of a list `m` of gates. This bounds
the corrections in `modified_right_error`. -/
theorem norm_pullAfter_le {a : ι} (ha : a ∈ P.order) {W : Finset V} {D : Op V q}
    (hD : SupportedOn W D) : ‖P.pullAfter hν (gprod m) (ginv m) a D‖ ≤
      Real.exp (2 * flowConst * ∑ a ∈ (P.layout.reachFrom W).toFinset, ‖P.k a‖ +
        2 * ((hit m (P.layout.coneOf W)).map c).sum) * ‖D‖ := by
  have e : P.pullAfter hν (gprod m) (ginv m) a D = ginv ((P.after a).map (P.gate hν) ++ m) * D *
      gprod ((P.after a).map (P.gate hν) ++ m) := by
    rw [pullAfter, ginv_append, gprod_append]; simp only [Matrix.mul_assoc]
  rw [e]
  exact P.norm_conj_append_le (fun c hc => P.gate_supp_subset hν hc) (P.gate_costLE hν)
    ((List.sublist_cons_self _ _).trans (P.cons_after_sublist ha)) hc hD

/-- If the weight `ω W` pays for the anchors reached from `W` and for the gates of `m` that meet the cone of
`W`, then the similarity by the restricted suffix and by the product of `m` is bounded by the weighted
norm. -/
theorem norm_pull_le_wnorm (ω : SupportWeight V) (hω : ∀ W : Finset V, Real.exp (2 * flowConst *
      ∑ a ∈ (P.layout.reachFrom W).toFinset, ‖P.k a‖ +
        2 * ((hit m (P.layout.coneOf W)).map c).sum) ≤ ω.w W)
    {a : ι} (ha : a ∈ P.order) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (D : Op V q) :
    ‖P.pull hν (gprod m) (ginv m) a w D‖ ≤ ω.wnorm D := by
  rw [pull_gprod]
  refine norm_conj_le_wnorm ω (fun W D hD => ?_) D
  rw [← pull_gprod]
  exact (P.norm_pull_le hν hc ha hw hD).trans (mul_le_mul_of_nonneg_right (hω W) (norm_nonneg _))

end List

/-- **Eq. (249) from bounds in a weighted norm.** Let `G` be the product of a list `m` of gates. Suppose that
the weight `ω W` pays for the anchors reached from `W` and for the gates of `m` that meet the cone of `W`,
for every set `W`. If the difference of the two evolutions of every slope is small in the weighted norm up
to the time `T`, then `G⁻¹ (Y - 1) G` is small for `Y = E`, `E⁻¹`, `E†`, `(E⁻¹)†`, `Z` and `Z† = Z⁻¹`. -/
theorem norm_errors_le_of_wnorm (ω : SupportWeight V) {m : List (Gate V q)} {c : Gate V q → ℝ}
    (hc : ∀ g ∈ m, g.CostLE (c g)) (hω : ∀ W : Finset V, Real.exp (2 * flowConst *
      ∑ a ∈ (P.layout.reachFrom W).toFinset, ‖P.k a‖ +
        2 * ((hit m (P.layout.coneOf W)).map c).sum) ≤ ω.w W)
    {T η : ℝ} (hT : 0 ≤ T) (h : ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ t, |t| ≤ T →
      ω.wnorm (P.evoDiff a w t) ≤ η * ‖P.k a‖) :
    ∀ Y ∈ [P.E, P.Einv, P.Eᴴ, P.Einvᴴ, P.Z, P.Zᴴ], ‖ginv m * (Y - 1) * gprod m‖ ≤
      errBound (∑ a ∈ P.anchors, ‖P.k a‖) η T (‖gprod m‖ * ‖ginv m‖) := by
  have hX := gprod_mul_ginv m
  obtain ⟨h1, h2⟩ := P.norm_right_error_le hX hT fun a ha w hw t ht =>
    (P.norm_pull_le_wnorm rapid_F hc ω hω ha hw _).trans (h a ha w hw t ht)
  obtain ⟨h3, h4⟩ := P.norm_left_error_le hX hT fun a ha w hw t ht =>
    (P.norm_pull_le_wnorm rapid_A hc ω hω ha hw _).trans (h a ha w hw t ht)
  -- for the adjoints use the adjoints of the inverse gates, which have the same supports and costs
  let f : Gate V q → Gate V q := fun g => g.adj.symm
  have hff : ∀ g, f (f g) = g := fun g => by
    change (g.adj.symm.adj).symm = g
    exact g.adj_adj
  have e1 : gprod (m.map f) = (ginv m)ᴴ := by rw [conjTranspose_ginv, ← gprod_map_symm]
  have e2 : ginv (m.map f) = (gprod m)ᴴ := by rw [conjTranspose_gprod, ← ginv_map_symm]
  have hc' : ∀ g ∈ m.map f, g.CostLE (c (f g)) := fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    rw [hff]; exact (hc g' hg').adj.symm
  have hω' : ∀ W : Finset V, Real.exp (2 * flowConst * ∑ a ∈ (P.layout.reachFrom W).toFinset, ‖P.k a‖ +
      2 * ((hit (m.map f) (P.layout.coneOf W)).map fun g => c (f g)).sum) ≤ ω.w W := fun W => by
    have e3 : ((hit (m.map f) (P.layout.coneOf W)).map fun g => c (f g)) =
        (hit m (P.layout.coneOf W)).map c := by
      rw [hit_map_of_supp_eq f fun _ => rfl, List.map_map]
      exact List.map_congr_left fun g _ => congrArg c (hff g)
    rw [e3]; exact hω W
  obtain ⟨h5, h6⟩ := P.norm_right_error_adjoint_le hX hT fun a ha w hw t ht => by
    rw [← e1, ← e2]
    exact (P.norm_pull_le_wnorm rapid_F hc' ω hω' ha hw _).trans (h a ha w hw t ht)
  intro Y hY
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
  rcases hY with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h5, h6, h3, h4]

end Tail

end Patchwork

namespace Patchwork

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
  (P : Patchwork V q ι)

/-! ### Cuts of the regular amplitude -/

/-- The same schedule and the same regions with other operators. -/
def withOps (k' : P.toSchedule.Ops q) : Patchwork V q ι := { P with k := k' }

theorem amp_withOps (k' : P.toSchedule.Ops q) :
    (P.withOps k').amp = (P.rule rapid_A).amp (P.rule rapid_F) k' := (P.withOps k').amp_eq_rule

/-- The patchwork after deleting the atoms in `C`. They keep their positions, with the operator zero. -/
def cut (C : Finset ι) : Patchwork V q ι := P.withOps (P.k.cut C)

/-- The unitary `U_∂ = U'† U` of Eq. (251), where the prime means that the atoms in `C` are deleted. -/
def cutU (C : Finset ι) : Op V q := (P.cut C).Uampᴴ * P.Uamp

/-- The right ratio `G_∂ = V'⁻¹ V` of Eq. (251). -/
def cutG (C : Finset ι) : Op V q := (P.cut C).Vinv * P.Vamp

/-- The inverse of the right ratio. -/
def cutGinv (C : Finset ι) : Op V q := P.Vinv * (P.cut C).Vamp

theorem rule_isUnitary : (P.rule rapid_A).IsUnitary := flowRule_isUnitary P.toSchedule P.Ω P.subset

theorem cutU_eq (C : Finset ι) : P.cutU C = (P.rule rapid_A).ratio (P.k.cut C) P.k := by
  rw [P.rule_isUnitary.ratio_eq, ← Uamp_eq_rule]
  exact congrArg (fun A => Aᴴ * P.Uamp) (P.cut C).Uamp_eq_rule

theorem cutG_eq (C : Finset ι) : P.cutG C = (P.rule rapid_F).ratio (P.k.cut C) P.k := by
  rw [GateRule.ratio, ← Vamp_eq_rule]
  exact congrArg (· * P.Vamp) (P.cut C).Vinv_eq_rule

theorem cutGinv_eq (C : Finset ι) : P.cutGinv C = (P.rule rapid_F).ratio P.k (P.k.cut C) := by
  rw [GateRule.ratio, ← Vinv_eq_rule]
  exact congrArg (P.Vinv * ·) (P.cut C).Vamp_eq_rule

theorem amp_cut (C : Finset ι) :
    (P.cut C).amp = (P.rule rapid_A).amp (P.rule rapid_F) (P.k.cut C) := P.amp_withOps _

variable {C : Finset ι}

/-- **Eq. (251).** `U_∂ L = L' G_∂` exactly, where `L'` is the amplitude without the atoms in `C`. The
root atoms must be kept. -/
theorem cut_identity (hC : Disjoint C P.root) : P.cutU C * P.amp = (P.cut C).amp * P.cutG C := by
  rw [cutU_eq, cutG_eq, amp_cut, amp_eq_rule]
  exact GateRule.exact_cut P.rule_isUnitary _ _ hC

theorem cutU_mem_unitary (C : Finset ι) : P.cutU C ∈ unitary (Op V q) := by
  rw [cutU_eq]; exact P.rule_isUnitary.ratio_mem _ _

theorem cutG_mul_cutGinv (C : Finset ι) : P.cutG C * P.cutGinv C = 1 := by
  rw [cutG_eq, cutGinv_eq]; exact GateRule.ratio_mul_symm _ _ _

/-- **The ratios are local**: they act in the union of the regions of the reached anchors. -/
theorem supportedOn_cut (C : Finset ι) : SupportedOn (P.layout.zone C) (P.cutU C) ∧
    SupportedOn (P.layout.zone C) (P.cutG C) ∧ SupportedOn (P.layout.zone C) (P.cutGinv C) := by
  rw [cutU_eq, cutG_eq, cutGinv_eq]
  exact ⟨((P.rule rapid_A).supportedOn_ratio_cut _ C).1, ((P.rule rapid_F).supportedOn_ratio_cut _ C).1,
    ((P.rule rapid_F).supportedOn_ratio_cut _ C).2⟩

theorem norm_cut_le (C : Finset ι) (a : ι) : ‖P.k.cut C a‖ ≤ ‖P.k a‖ := by
  by_cases h : a ∈ C
  · rw [Ops.cut_of_mem h, norm_zero]; exact norm_nonneg _
  · rw [Ops.cut_of_notMem h]

/-- **The cost of the right ratio** and of its inverse is at most `2 flowConst` times the slope of the
reached anchors. -/
theorem norm_cutG_le (C : Finset ι) :
    ‖P.cutG C‖ ≤ Real.exp (2 * flowConst * ∑ a ∈ (P.layout.reach C).toFinset, ‖P.k a‖) ∧
      ‖P.cutGinv C‖ ≤ Real.exp (2 * flowConst * ∑ a ∈ (P.layout.reach C).toFinset, ‖P.k a‖) := by
  have h1 := GateRule.ratioGate_costLE (R := P.rule rapid_F) (k' := P.k.cut C) (k := P.k) (C := C)
    (c := fun a => flowConst * ‖P.k a‖) (c' := fun a => flowConst * ‖P.k a‖)
    (fun _ h => Ops.cut_of_notMem h)
    (fun a _ => (flowRule_costLE _ _ _ rapid_F _ a).mono
      (mul_le_mul_of_nonneg_left (P.norm_cut_le C a) flowConst_nonneg))
    fun a _ => flowRule_costLE _ _ _ rapid_F _ a
  have e : ∑ a ∈ (P.layout.reach C).toFinset, (flowConst * ‖P.k a‖ + flowConst * ‖P.k a‖) =
      2 * flowConst * ∑ a ∈ (P.layout.reach C).toFinset, ‖P.k a‖ := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [cutG_eq, cutGinv_eq, ← e]
  exact h1

/-- **Several cuts at once.** If no region is empty, cuts with disjoint zones have separate ratios. -/
theorem cut_suppUnion {τ : Type*} {Cs : τ → Finset ι} {vs : List τ}
    (hne : ∀ a ∈ P.order, (P.Ω a).Nonempty)
    (h : vs.Pairwise fun u v => Disjoint (P.layout.zone (Cs u)) (P.layout.zone (Cs v))) :
    P.cutU (suppUnion Cs vs) = (vs.map fun v => P.cutU (Cs v)).prod ∧
      P.cutG (suppUnion Cs vs) = (vs.map fun v => P.cutG (Cs v)).prod := by
  simp only [cutU_eq, cutG_eq]
  exact ⟨GateRule.ratio_cut_suppUnion_of_disjoint hne h,
    GateRule.ratio_cut_suppUnion_of_disjoint hne h⟩

/-- **Factorization after a cut.** Let the sets `X j` be disjoint, and let every atom `c` that is not
deleted lie in `X (β c)`. Then the amplitude without the atoms in `C` is the product of the amplitudes of
the pieces, which are supported on the sets `X j`. In the piece `j` the operators of the other atoms are
zero. -/
theorem amp_cut_eq_prod {κ : Type*} [DecidableEq κ] {X : κ → Finset V} {β : ι → κ} {js : List κ}
    (hjs : js.Nodup) (hX : js.Pairwise fun i j => Disjoint (X i) (X j))
    (h : ∀ c ∈ P.atoms, c ∉ C → β c ∈ js ∧ P.S c ⊆ X (β c)) :
    (P.cut C).amp = (js.map fun j => (P.withOps (P.k.keep fun c => c ∉ C ∧ β c = j)).amp).prod ∧
      ∀ j, SupportedOn (X j) (P.withOps (P.k.keep fun c => c ∉ C ∧ β c = j)).amp := by
  simp only [amp_cut, amp_withOps]
  exact ⟨(GateRule.cut_eq_prod_keep _ _ P.k hjs hX h).1,
    fun j => GateRule.supportedOn_amp_piece _ _ P.k h j⟩

/-- **Two sides of a cut**, Eq. (251). Let `X` and `Y` be disjoint, and let every atom that is not deleted
lie in `X` or in `Y`. Then `U_∂ L = L_X L_Y G_∂` with commuting factors `L_X` supported on `X` and `L_Y`
supported on `Y`. -/
theorem exact_cut_two_sides {X Y : Finset V} (hC : Disjoint C P.root) (hXY : Disjoint X Y)
    (h : ∀ c ∈ P.atoms, c ∉ C → P.S c ⊆ X ∨ P.S c ⊆ Y) :
    P.cutU C * P.amp = (P.withOps (P.k.inside C X)).amp * (P.withOps (P.k.outside C X)).amp *
        P.cutG C ∧ SupportedOn X (P.withOps (P.k.inside C X)).amp ∧
      SupportedOn Y (P.withOps (P.k.outside C X)).amp := by
  rw [cutU_eq, cutG_eq, amp_eq_rule, amp_withOps, amp_withOps]
  obtain ⟨-, -, -, -, h1, h2⟩ := GateRule.cut_eq_inside_mul_outside (P.rule rapid_A) (P.rule rapid_F)
    P.k hXY h
  exact ⟨GateRule.exact_cut_two_sides P.rule_isUnitary _ _ hC hXY h, h1, h2⟩

/-! #### Shorter lists and other regions -/

/-- **The amplitude depends on the operators and on the sets of terms in the regions only.** -/
theorem amp_congr {P Q : Patchwork V q ι} (hr : Q.root = P.root) (ho : Q.order = P.order)
    (hk : ∀ a ∈ P.atoms, Q.k a = P.k a)
    (hΩ : ∀ a ∈ P.order, ∀ c ∈ P.before a, (Q.S c ⊆ Q.Ω a ↔ P.S c ⊆ P.Ω a)) : Q.amp = P.amp := by
  have hb : ∀ a, Q.before a = P.before a := fun a => by rw [before, before, hr, ho]
  have hs : Q.steps = P.steps := by
    rw [steps, steps, ho]
    refine List.map_congr_left fun a ha => Prod.ext ?_ (hk a (mem_atoms_of_mem_order ha))
    change Q.Hres a = P.Hres a
    rw [Hres, Hres, hb, filter_congr (hΩ a ha)]
    exact sum_congr rfl fun c hc => hk c (mem_atoms_of_mem_before (mem_filter.mp hc).1)
  have h3 : Q.S₀ = P.S₀ := by
    refine congrArg gibbsRoot ?_
    rw [Ops.K₀, Ops.K₀, hr]
    exact sum_congr rfl fun a ha => hk a (mem_atoms_of_mem_root ha)
  rw [amp, amp, h3, Uamp, Uamp, Vamp, Vamp, hs]

/-- If all atoms lie in `X`, the regions `Ω a` and `Ω a ∩ X` define the same amplitude. -/
theorem amp_inter_region {X : Finset V} (hX : ∀ a ∈ P.atoms, P.S a ⊆ X) :
    (⟨P.toSchedule, P.k, fun a => P.Ω a ∩ X, fun a ha => subset_inter (P.subset a ha)
      (hX a (mem_atoms_of_mem_order ha))⟩ : Patchwork V q ι).amp = P.amp :=
  amp_congr (P := P) (Q := ⟨P.toSchedule, P.k, fun a => P.Ω a ∩ X, _⟩) rfl rfl (fun _ _ => rfl)
    fun _ _ c hc => ⟨fun h => h.trans inter_subset_left,
      fun h => subset_inter h (hX c (mem_atoms_of_mem_before hc))⟩

/-- **The part of a patchwork** formed by the atoms with `A a`, in their inherited order and with the same
regions. The other atoms are removed from the schedule. If the atoms of the part lie in `X`, the regions
`Ω a ∩ X` give the same amplitude by `amp_inter_region`. -/
def part (A : ι → Prop) [DecidablePred A] : Patchwork V q ι where
  toSchedule := P.toSchedule.sub A
  k := P.k.sub A
  Ω := P.Ω
  subset a ha := P.subset a (mem_sub_order.mp ha).1

/-- **Zero entries can be removed.** The amplitude of a part is the amplitude in which the operators of the
other atoms are zero, and their positions are kept. -/
theorem amp_part (A : ι → Prop) [DecidablePred A] :
    (P.part A).amp = (P.withOps (P.k.keep A)).amp := by
  have hH : ∀ a, A a → (P.part A).Hres a = (P.withOps (P.k.keep A)).Hres a := fun a ha => by
    change ∑ c ∈ (P.toSchedule.sub A).before a with P.S c ⊆ P.Ω a, P.k c = _
    rw [sub_before ha, filter_comm]
    exact sum_filter _ _
  have hg : ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν), gprod ((P.part A).order.map ((P.part A).gate hν)) =
      gprod (P.order.map ((P.withOps (P.k.keep A)).gate hν)) := fun {ν} hν => by
    rw [← gprod_map_filter (fun a => decide (A a)) ((P.withOps (P.k.keep A)).gate hν) P.order
      fun a ha hA => (P.rule hν).gate_idle (P.k.keep A) a ha (Ops.keep_of_neg (by simpa using hA))]
    refine gprod_map_congr fun a ha => ?_
    have ha : A a := by simpa using (List.mem_filter.mp ha).2
    rw [gate_op, gate_op, gen, gen, hH a ha]
    exact congrArg (fun M => prop (stepGen ν _ M) 1) (Ops.keep_of_pos ha).symm
  have hS : (P.part A).S₀ = (P.withOps (P.k.keep A)).S₀ := congrArg gibbsRoot (sum_filter _ _)
  rw [amp, amp, Uamp_eq, Vamp_eq, Uamp_eq, Vamp_eq, hg, hg, hS]
  rfl

/-! #### Patchworks that agree in a set -/

/-- `Q` agrees with `P` in `W`: the atoms supported in `W` are the same with the same operators, and the
anchors near `W` are the same, in the same order and with the same regions. Away from `W` the two patchworks
can have different atoms, orders and regions. -/
structure SameIn (P Q : Patchwork V q ι) (W : Finset V) : Prop where
  root : (Q.root.filter fun a => Q.S a ⊆ W) = P.root.filter fun a => P.S a ⊆ W
  order : (Q.order.filter fun a => Q.layout.Near W a) = P.order.filter fun a => P.layout.Near W a
  supp_root : ∀ a ∈ P.root, P.S a ⊆ W → Q.S a = P.S a
  supp_order : ∀ a ∈ P.order, P.layout.Near W a → Q.S a = P.S a
  region : ∀ a ∈ P.order, P.layout.Near W a → Q.Ω a = P.Ω a
  op : ∀ a ∈ P.atoms, P.S a ⊆ W → Q.k a = P.k a

section Same
variable {P} {Q : Patchwork V q ι} {W : Finset V}

theorem SameIn.near (h : P.SameIn Q W) {a : ι} :
    a ∈ Q.order ∧ Q.layout.Near W a ↔ a ∈ P.order ∧ P.layout.Near W a := by
  have h1 : a ∈ (Q.order.filter fun a => Q.layout.Near W a) ↔
      a ∈ P.order.filter fun a => P.layout.Near W a := by rw [h.order]
  simpa [List.mem_filter] using h1

/-- The present atoms supported in `W` agree. -/
theorem SameIn.mem_before (h : P.SameIn Q W) {a : ι} (ha : a ∈ P.order) (hW : P.layout.Near W a) {c : ι} :
    (c ∈ Q.before a ∧ Q.S c ⊆ W ↔ c ∈ P.before a ∧ P.S c ⊆ W) ∧
      (c ∈ P.before a → P.S c ⊆ W → Q.S c = P.S c) := by
  have hQ := (h.near.mpr ⟨ha, hW⟩).2
  have hr : ∀ c, c ∈ Q.root ∧ Q.S c ⊆ W ↔ c ∈ P.root ∧ P.S c ⊆ W := fun c => by
    rw [← mem_filter (p := fun a => Q.S a ⊆ W), h.root, mem_filter]
  have ho : ∀ c, c ∈ (Q.order.takeWhile fun c => decide (c ≠ a)) ∧ Q.layout.Near W c ↔
      c ∈ (P.order.takeWhile fun c => decide (c ≠ a)) ∧ P.layout.Near W c := fun c => by
    have h1 := takeWhile_filter (fun c => decide (Q.layout.Near W c)) (a := a) (by simpa using hQ) Q.order
    have h2 := takeWhile_filter (fun c => decide (P.layout.Near W c)) (a := a) (by simpa using hW) P.order
    have h3 : c ∈ ((Q.order.takeWhile fun c => decide (c ≠ a)).filter fun c => Q.layout.Near W c) ↔
        c ∈ (P.order.takeWhile fun c => decide (c ≠ a)).filter fun c => P.layout.Near W c := by
      rw [← h1, ← h2, h.order]
    simpa only [List.mem_filter, decide_eq_true_eq] using h3
  have hS : c ∈ P.before a → P.S c ⊆ W → Q.S c = P.S c := fun hc hcW => by
    rcases mem_union.mp hc with hc | hc
    · exact h.supp_root c hc hcW
    · exact h.supp_order c ((List.takeWhile_sublist _).subset (List.mem_toFinset.mp hc)) (Or.inr hcW)
  refine ⟨⟨fun ⟨hc, hcW⟩ => ?_, fun ⟨hc, hcW⟩ => ?_⟩, hS⟩
  · rcases mem_union.mp hc with hc | hc
    · obtain ⟨h1, h2⟩ := (hr c).mp ⟨hc, hcW⟩
      exact ⟨mem_union_left _ h1, h2⟩
    · obtain ⟨h1, h2⟩ := (ho c).mp ⟨List.mem_toFinset.mp hc, Or.inr hcW⟩
      have h3 := h.supp_order c ((List.takeWhile_sublist _).subset h1) h2
      exact ⟨mem_union_right _ (List.mem_toFinset.mpr h1), h3 ▸ hcW⟩
  · refine ⟨?_, (hS hc hcW).symm ▸ hcW⟩
    rcases mem_union.mp hc with hc | hc
    · exact mem_union_left _ ((hr c).mpr ⟨hc, hcW⟩).1
    · exact mem_union_right _ (List.mem_toFinset.mpr
        ((ho c).mpr ⟨List.mem_toFinset.mp hc, Or.inr hcW⟩).1)

/-- The atoms on which the steps depend agree. -/
theorem SameIn.layout (h : P.SameIn Q W) : P.layout.SameIn Q.layout W where
  order := h.order
  region := h.region
  data a ha hN c := by
    have hΩ : Q.Ω a = P.Ω a := h.region a ha hN
    have hS := h.supp_order a ha hN
    obtain ⟨h1, h2⟩ := h.mem_before ha hN (c := c)
    change c ∈ ({c ∈ insert a (Q.before a) | Q.S c ⊆ Q.Ω a} : Finset ι) ∧ _ ↔
      c ∈ ({c ∈ insert a (P.before a) | P.S c ⊆ P.Ω a} : Finset ι) ∧ _
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨⟨rfl | h3, h4⟩, h5⟩
      · exact ⟨⟨Or.inl rfl, by rw [← hS, ← hΩ]; exact h4⟩, by rw [← hS]; exact h5⟩
      · obtain ⟨h6, h7⟩ := h1.mp ⟨h3, h5⟩
        exact ⟨⟨Or.inr h6, by rw [← h2 h6 h7, ← hΩ]; exact h4⟩, h7⟩
    · rintro ⟨⟨rfl | h3, h4⟩, h5⟩
      · exact ⟨⟨Or.inl rfl, by rw [hS, hΩ]; exact h4⟩, by rw [hS]; exact h5⟩
      · obtain ⟨h6, h7⟩ := h1.mpr ⟨h3, h5⟩
        exact ⟨⟨Or.inr h6, by rw [h2 h3 h5, hΩ]; exact h4⟩, h7⟩

/-- The steps with regions in `W` agree if they get the same operators. -/
theorem SameIn.gate (h : P.SameIn Q W) {ν : ℝ → ℂ} (hν : RapidKernel ν) : ∀ a ∈ P.order, P.Ω a ⊆ W →
    ∀ (k : P.toSchedule.Ops q) (m : Q.toSchedule.Ops q), (∀ c ∈ P.layout.data a, m c = k c) →
      ((Q.rule hν).gate m a).op = ((P.rule hν).gate k a).op := fun a ha hW k m hk => by
  have hN := Layout.near_of_subset (Λ := P.layout) ha hW
  have hQ := (h.near.mpr ⟨ha, hN⟩).1
  have hs : ((Q.before a).filter fun c => Q.S c ⊆ Q.Ω a) = (P.before a).filter fun c => P.S c ⊆ P.Ω a := by
    have hΩ : Q.Ω a = P.Ω a := h.region a ha hN
    ext c
    obtain ⟨h1, h2⟩ := h.mem_before ha hN (c := c)
    rw [mem_filter, mem_filter, hΩ]
    constructor
    · rintro ⟨h3, h4⟩
      obtain ⟨h5, h6⟩ := h1.mp ⟨h3, h4.trans hW⟩
      exact ⟨h5, h2 h5 h6 ▸ h4⟩
    · rintro ⟨h3, h4⟩
      have h5 := h1.mpr ⟨h3, h4.trans hW⟩
      exact ⟨h5.1, (h2 h3 (h4.trans hW)).symm ▸ h4⟩
  have e1 : (Q.withOps m).Hres a = (P.withOps k).Hres a := by
    change ∑ c ∈ (Q.before a).filter fun c => Q.S c ⊆ Q.Ω a, m c =
      ∑ c ∈ (P.before a).filter fun c => P.S c ⊆ P.Ω a, k c
    rw [hs]
    exact sum_congr rfl fun c hc => hk c (mem_filter.mpr
      ⟨mem_insert_of_mem (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩)
  have e2 : m a = k a := hk a (P.layout.self_mem a ha)
  change prop (stepGen ν ((Q.withOps m).Hres a) (m a)) 1 = prop (stepGen ν ((P.withOps k).Hres a) (k a)) 1
  rw [e1, e2]

/-- **The ratios are determined by the part of the patchwork in `W`**, if `W` contains the zone of the cut in
`P` and the regions of the affected anchors of `Q`. The second condition holds if all deleted atoms of `Q`
have a nonempty support in `W`, see `Layout.SameIn.affected_subset`. -/
theorem SameIn.cut_eq (h : P.SameIn Q W) (hP : P.layout.zone C ⊆ W)
    (hQ : ∀ a ∈ Q.order, Q.layout.Affected C a → Q.Ω a ⊆ W) :
    Q.layout.reach C = P.layout.reach C ∧ Q.cutU C = P.cutU C ∧ Q.cutG C = P.cutG C := by
  have hk : ∀ a ∈ P.layout.reach C, ∀ c ∈ P.layout.data a, Q.k c = P.k c := fun a ha c hc => by
    have h1 := Layout.mem_order_of_mem_reach ha
    exact h.op c (P.layout.data_atoms a h1 c hc) ((P.layout.data_subset a h1 c hc).trans
      ((Layout.region_subset_zone ha).trans hP))
  have key : ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν), Q.layout.reach C = P.layout.reach C ∧
      (Q.rule hν).ratio (Q.k.cut C) Q.k = (P.rule hν).ratio (P.k.cut C) P.k := fun hν =>
    GateRule.ratio_eq_of_sameIn (R := P.rule hν) (R' := Q.rule hν) h.layout hP hQ
      (fun a ha => h.gate hν a (Layout.mem_order_of_mem_reach ha)
        ((Layout.region_subset_zone ha).trans hP) _ _ (hk a ha))
      fun a ha => h.gate hν a (Layout.mem_order_of_mem_reach ha)
        ((Layout.region_subset_zone ha).trans hP) _ _ fun c hc => Ops.cut_apply_congr (hk a ha c hc) C
  rw [cutU_eq, cutU_eq, cutG_eq, cutG_eq]
  exact ⟨(key rapid_A).1, (key rapid_A).2, (key rapid_F).2⟩

end Same

end Patchwork

end GibbsDepth
