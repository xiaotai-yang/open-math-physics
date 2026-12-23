import GibbsDepth.ExecCells
import GibbsDepth.GateBlocks

/-!
# The executor: algebra of products with separators

* `sepTail`: the product of the operations of a list, with the projection `P` between operations of different epochs.
* `rangeForm_eq_sepTail`, `rangeForm_parts`: the same product written over the epochs, and its splitting into cells.
* `sum_labelCoeff_extend`: an operation on a window as an average over Weyl operators, whose parts lie in the cells.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

namespace Exec

/-! ### Products with separators -/

section Steps
variable {V α M : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {P : Op V q} {ep : α → ℕ} {f f' : α → Op V q}
  {l l₁ l₂ : List α}

/-- The product of the operations `f x` of a list, with `P` behind an operation unless the next one has the same
epoch. -/
def sepTail (P : Op V q) (ep : α → ℕ) (f : α → Op V q) : List α → Op V q
  | [] => 1
  | x :: l => f x * (if l.head?.map ep = some (ep x) then 1 else P) * sepTail P ep f l

@[simp] theorem sepTail_nil : sepTail P ep f [] = 1 := rfl

theorem sepTail_cons (x : α) : sepTail P ep f (x :: l) =
    f x * (if l.head?.map ep = some (ep x) then 1 else P) * sepTail P ep f l := rfl

/-- The product of the steps, written with the positions in the list. -/
theorem ofFn_steps (P : Op V q) (ep : α → ℕ) (f : α → Op V q) : ∀ l : List α,
    (List.ofFn fun j : Fin l.length => f (l.get j) *
      if (l[(j : ℕ) + 1]?).map ep = some (ep (l.get j)) then 1 else P).prod = sepTail P ep f l
  | [] => by simp
  | x :: l => by
    have h := ofFn_steps P ep f l
    rw [sepTail_cons, ← h]
    change (List.ofFn (n := l.length + 1) _).prod = _
    rw [List.ofFn_succ, List.prod_cons]
    congr 1
    cases l <;> rfl

theorem sepTail_congr (h : ∀ x ∈ l, f x = f' x) : sepTail P ep f l = sepTail P ep f' l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [sepTail_cons, sepTail_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

/-- A first group of operations of one epoch. -/
theorem sepTail_append {a : ℕ} (h₁ : ∀ x ∈ l₁, ep x = a) (h₂ : ∀ x ∈ l₂.head?, ep x ≠ a) (hne : l₁ ≠ []) :
    sepTail P ep f (l₁ ++ l₂) = (l₁.map f).prod * P * sepTail P ep f l₂ := by
  induction l₁ with
  | nil => exact absurd rfl hne
  | cons x l ih =>
    have hx := h₁ x (by simp)
    rcases l with _ | ⟨y, l⟩
    · rw [List.cons_append, List.nil_append, sepTail_cons, if_neg, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, Matrix.mul_one]
      rcases l₂ with _ | ⟨z, l₂⟩
      · simp
      · have := h₂ z (by simp)
        rw [List.head?_cons, Option.map_some, hx]
        exact fun h => this (Option.some_injective _ h)
    · have hy := h₁ y (by simp)
      rw [List.cons_append, sepTail_cons, ih (fun z hz => h₁ z (by simp [hz])) (by simp), List.cons_append,
        List.head?_cons, Option.map_some, if_pos (by rw [hx, hy]), Matrix.mul_one]
      simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]

/-- A list that is sorted by the epochs, all at least `a₀`, starts with its elements of the epoch `a₀`. -/
theorem filter_split {a₀ : ℕ} : ∀ {l : List α}, l.Pairwise (fun x y => ep x ≤ ep y) → (∀ x ∈ l, a₀ ≤ ep x) →
    l.filter (fun x => decide (ep x = a₀)) ++ l.filter (fun x => decide (ep x ≠ a₀)) = l
  | [], _, _ => rfl
  | x :: l, hs, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    have ih := filter_split h2 fun y hy => h y (List.mem_cons_of_mem x hy)
    by_cases hx : ep x = a₀
    · rw [List.filter_cons_of_pos (by simpa using hx), List.filter_cons_of_neg (by simpa using hx),
        List.cons_append, ih]
    · have hlt : a₀ < ep x := lt_of_le_of_ne (h x (by simp)) (Ne.symm hx)
      have h3 : l.filter (fun y => decide (ep y = a₀)) = [] := List.filter_eq_nil_iff.mpr fun y hy => by
        have := h1 y hy; simp only [decide_eq_true_eq]; omega
      have h4 : l.filter (fun y => decide (ep y ≠ a₀)) = l := List.filter_eq_self.mpr fun y hy => by
        have := h1 y hy; simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not]; omega
      rw [List.filter_cons_of_neg (by simpa using hx), List.filter_cons_of_pos (by simpa using hx), h3, h4,
        List.nil_append]

/-- The list of factors of the product of the epochs: `P`, then for every epoch its operations and `P`. -/
def epochList (P : M) (ep : α → ℕ) (f : α → M) (l : List α) (as : List ℕ) : List M :=
  P :: (as.map fun a => (l.filter fun x => decide (ep x = a)).map f ++ [P]).flatten

theorem map_epochList {N : Type*} (φ : M → N) (P : M) (f : α → M) (as : List ℕ) :
    (epochList P ep f l as).map φ = epochList (φ P) ep (φ ∘ f) l as := by
  simp [epochList, List.map_flatten, List.map_map, Function.comp_def]

/-- The product of the epochs `as`, with `P` in front and behind every epoch. -/
def rangeForm (P : Op V q) (ep : α → ℕ) (f : α → Op V q) (l : List α) (as : List ℕ) : Op V q :=
  P * (as.map fun a => ((l.filter fun x => decide (ep x = a)).map f).prod * P).prod

theorem mem_epochList {P g : M} {F : α → M} {as : List ℕ} (h : g ∈ epochList P ep F l as) :
    g = P ∨ ∃ x ∈ l, F x = g := by
  simp only [epochList, List.mem_cons, List.mem_flatten, List.mem_map] at h
  rcases h with h | ⟨l', ⟨a, _, hl'⟩, h⟩
  · exact .inl h
  · subst hl'
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨x, (List.mem_filter.mp hx).1, rfl⟩
    · exact .inl (List.mem_singleton.mp h)

theorem rangeForm_eq_prod (as : List ℕ) : rangeForm P ep f l as = (epochList P ep f l as).prod := by
  rw [rangeForm, epochList, List.prod_cons, List.prod_flatten, List.map_map]
  congr 2
  exact List.map_congr_left fun a _ => by simp

theorem rangeForm_congr {as : List ℕ} (h : ∀ x ∈ l, f x = f' x) : rangeForm P ep f l as = rangeForm P ep f' l as := by
  unfold rangeForm
  congr 2
  refine List.map_congr_left fun a _ => ?_
  rw [List.map_congr_left fun x hx => h x (List.mem_filter.mp hx).1]

/-- Operations that are the identity can be left out. -/
theorem prod_map_filter {t : α → Bool} (h : ∀ x ∈ l, t x = false → f x = 1) :
    ((l.filter t).map f).prod = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih fun y hy => h y (by simp [hy])
    by_cases hx : t x
    · rw [List.filter_cons_of_pos hx, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih']
    · rw [List.filter_cons_of_neg hx, List.map_cons, List.prod_cons, h x (by simp) (by simpa using hx),
        Matrix.one_mul, ih']

theorem rangeForm_filter {t : α → Bool} {as : List ℕ} (h : ∀ x ∈ l, t x = false → f x = 1) :
    rangeForm P ep f (l.filter t) as = rangeForm P ep f l as := by
  unfold rangeForm
  congr 2
  refine List.map_congr_left fun a _ => ?_
  congr 1
  rw [List.filter_comm, prod_map_filter fun x hx => h x (List.mem_filter.mp hx).1]

/-- **Separators.** The product over all epochs, with `P` between them, is the product of the steps. -/
theorem rangeForm_eq_sepTail (hP : P * P = P) : ∀ (k a₀ : ℕ) (l : List α), l.Pairwise (fun x y => ep x ≤ ep y) →
    (∀ x ∈ l, a₀ ≤ ep x ∧ ep x < a₀ + k) → rangeForm P ep f l (List.range' a₀ k) = P * sepTail P ep f l
  | 0, a₀, l, _, h => by
    have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by have := h x hx; omega
    subst this
    simp [rangeForm]
  | k + 1, a₀, l, hs, h => by
    set l₁ := l.filter fun x => decide (ep x = a₀) with hl₁
    set l₂ := l.filter fun x => decide (ep x ≠ a₀) with hl₂
    have hsplit : l₁ ++ l₂ = l := filter_split hs fun x hx => (h x hx).1
    have h₂ : ∀ x ∈ l₂, a₀ + 1 ≤ ep x ∧ ep x < a₀ + 1 + k := fun x hx => by
      obtain ⟨hx, hx'⟩ := List.mem_filter.mp hx
      have := h x hx
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hx'
      omega
    have ih := rangeForm_eq_sepTail hP k (a₀ + 1) l₂ (hs.filter _) h₂
    have hrest : rangeForm P ep f l (List.range' (a₀ + 1) k) = rangeForm P ep f l₂ (List.range' (a₀ + 1) k) := by
      unfold rangeForm
      congr 2
      refine List.map_congr_left fun a ha => ?_
      have ha' : a₀ < a := by
        rw [List.mem_range'_1] at ha
        omega
      rw [hl₂, List.filter_filter]
      congr 3
      refine List.filter_congr fun x _ => ?_
      by_cases hx : ep x = a <;> simp [hx] <;> omega
    have e1 : rangeForm P ep f l (List.range' a₀ (k + 1)) =
        P * (l₁.map f).prod * rangeForm P ep f l (List.range' (a₀ + 1) k) := by
      simp only [rangeForm, List.range'_succ, List.map_cons, List.prod_cons, Matrix.mul_assoc]
      rfl
    rw [e1, hrest, ih]
    by_cases hne : l₁ = []
    · rw [hne, List.nil_append] at hsplit
      rw [hne, List.map_nil, List.prod_nil, Matrix.mul_one, ← Matrix.mul_assoc, hP, hsplit]
    · conv_rhs => rw [← hsplit]
      rw [sepTail_append (a := a₀) (fun x hx => by simpa using (List.mem_filter.mp hx).2) (fun x hx => ?_) hne]
      · simp only [Matrix.mul_assoc]
      · have := List.mem_of_mem_head? hx
        simpa using (List.mem_filter.mp this).2

/-- The separator behind the place `j` of a list with the epochs `g`: none if the next place has the same epoch. -/
def sepAfter (P : Op V q) {m : ℕ} (g : Fin m → ℕ) (j : Fin m) : Op V q :=
  if h : (j : ℕ) + 1 < m then (if g ⟨j + 1, h⟩ = g j then 1 else P) else P

/-- The steps of a list given by a function. -/
theorem sepTail_ofFn (P : Op V q) (ep : α → ℕ) (f : α → Op V q) :
    ∀ {m : ℕ} (F : Fin m → α),
      sepTail P ep f (List.ofFn F) = (List.ofFn fun j => f (F j) * sepAfter P (ep ∘ F) j).prod
  | 0, F => by simp
  | m + 1, F => by
    rw [List.ofFn_succ, sepTail_cons, sepTail_ofFn P ep f (fun j => F j.succ), List.ofFn_succ, List.prod_cons]
    have h0 : (if ((List.ofFn fun i => F i.succ).head?.map ep) = some (ep (F 0)) then (1 : Op V q) else P) =
        sepAfter P (ep ∘ F) 0 := by
      unfold sepAfter
      rcases m with _ | m
      · simp
      · rw [List.ofFn_succ, List.head?_cons, Option.map_some, dif_pos (by simp)]
        simp only [Option.some.injEq, Function.comp_apply]
        rfl
    have h1 : (List.ofFn fun j => f (F j.succ) * sepAfter P (ep ∘ fun j => F j.succ) j) =
        List.ofFn fun j => f (F j.succ) * sepAfter P (ep ∘ F) j.succ := by
      refine congrArg List.ofFn (funext fun j => ?_)
      congr 1
      unfold sepAfter
      by_cases h : (j : ℕ) + 1 < m
      · rw [dif_pos h, dif_pos (by simp only [Fin.val_succ]; omega)]
        rfl
      · rw [dif_neg h, dif_neg (by simp only [Fin.val_succ]; omega)]
    rw [h0, h1, mul_assoc]

end Steps

/-! ### Products over disjoint sets of spins -/

section Parts
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Z : ι → Finset V} {cs : List ι}

theorem supportedOn_suppUnion_prod {A : ι → Op V q} (h : ∀ c ∈ cs, SupportedOn (Z c) (A c)) :
    SupportedOn (suppUnion Z cs) (cs.map A).prod := by
  refine SupportedOn.list_prod fun B hB => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB
  exact (h c hc).mono (subset_suppUnion hc)

/-- The product of two operators that are products of parts on disjoint sets. -/
theorem prod_mul_prod_parts (hZ : cs.Pairwise fun c c' => Disjoint (Z c) (Z c')) {A B : ι → Op V q}
    (hA : ∀ c ∈ cs, SupportedOn (Z c) (A c)) (hB : ∀ c ∈ cs, SupportedOn (Z c) (B c)) :
    (cs.map A).prod * (cs.map B).prod = (cs.map fun c => A c * B c).prod := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hZ
    have ih := ih h2 (fun c' hc' => hA c' (by simp [hc'])) fun c' hc' => hB c' (by simp [hc'])
    have hcomm : (cs.map A).prod * B c = B c * (cs.map A).prod :=
      (supportedOn_suppUnion_prod fun c' hc' => hA c' (by simp [hc'])).mul_comm (hB c (by simp))
        (disjoint_suppUnion_left.mpr fun c' hc' => (h1 c' hc').symm)
    simp only [List.map_cons, List.prod_cons]
    rw [← ih, Matrix.mul_assoc, ← Matrix.mul_assoc (cs.map A).prod, hcomm]
    simp only [Matrix.mul_assoc]

/-- **Products of operators that are products of parts on disjoint sets** are the products of the products of the
parts. -/
theorem list_prod_parts (hZ : cs.Pairwise fun c c' => Disjoint (Z c) (Z c')) (l : List (ι → Op V q))
    (hl : ∀ g ∈ l, ∀ c ∈ cs, SupportedOn (Z c) (g c)) :
    (l.map fun g => (cs.map g).prod).prod = (cs.map fun c => (l.map fun g => g c).prod).prod := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, ih fun g' hg' => hl g' (by simp [hg'])]
    rw [prod_mul_prod_parts hZ (hl g (by simp)) fun c hc => SupportedOn.list_prod fun B hB => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hB
      exact hl g' (by simp [hg']) c hc]
    simp

/-- The product of the epochs factorizes over disjoint sets of spins. -/
theorem rangeForm_parts {α : Type*} (hZ : cs.Pairwise fun c c' => Disjoint (Z c) (Z c')) {ep : α → ℕ}
    (Pc : ι → Op V q) (O : α → ι → Op V q) (l : List α) (as : List ℕ)
    (hP : ∀ c ∈ cs, SupportedOn (Z c) (Pc c)) (hO : ∀ x ∈ l, ∀ c ∈ cs, SupportedOn (Z c) (O x c)) :
    rangeForm (cs.map Pc).prod ep (fun x => (cs.map (O x)).prod) l as =
      (cs.map fun c => rangeForm (Pc c) ep (fun x => O x c) l as).prod := by
  have e1 : rangeForm (cs.map Pc).prod ep (fun x => (cs.map (O x)).prod) l as =
      ((epochList Pc ep O l as).map fun g => (cs.map g).prod).prod := by
    rw [rangeForm_eq_prod, map_epochList]
    rfl
  rw [e1, list_prod_parts hZ]
  · refine congrArg List.prod (List.map_congr_left fun c _ => ?_)
    rw [map_epochList, rangeForm_eq_prod]
    rfl
  · intro g hg c hc
    rcases mem_epochList hg with rfl | ⟨x, hx, rfl⟩
    · exact hP c hc
    · exact hO x hx c hc

end Parts

/-! ### Sums over choices in products -/

section Multilinear
variable {α M : Type*} [Fintype α] [Ring M] [Algebra ℂ M]

/-- **Multilinearity.** A sum over independent choices for the factors of an ordered product, with product
weights, is the product of the weighted sums. The factors are taken in the order `σ`. -/
theorem sum_ofFn_prod_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n → α → ℂ) (g : Fin n → α → M)
    (B : Fin n → M) :
    ∑ l : Fin n → α, (∏ i, c i (l i)) • (List.ofFn fun j => g (σ j) (l (σ j)) * B j).prod =
      (List.ofFn fun j => (∑ a, c (σ j) a • g (σ j) a) * B j).prod := by
  have e1 : (List.ofFn fun j => (∑ a, c (σ j) a • g (σ j) a) * B j).prod =
      (List.ofFn fun j => ∑ a, c (σ j) a • (g (σ j) a * B j)).prod := by
    congr 1
    refine List.ofFn_inj.mpr (funext fun j => ?_)
    rw [Finset.sum_mul]
    exact sum_congr rfl fun a _ => smul_mul_assoc _ _ _
  rw [e1, LabelCut.list_ofFn_prod_sum, ← (Equiv.arrowCongr σ (Equiv.refl α)).sum_comp]
  refine sum_congr rfl fun l _ => ?_
  rw [LabelCut.list_ofFn_prod_smul]
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id, Equiv.symm_apply_apply]
  congr 1
  rw [← Equiv.prod_comp σ]
  simp only [Equiv.symm_apply_apply]

end Multilinear

/-! ### Weyl operators on a part of the spins -/

section Weyl
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

/-- A Weyl operator on the spins `e v` is the Weyl operator of the label extended by zero. -/
theorem extendOp_weylAll (e : V ↪ W) (w : Label V q) :
    extendOp e (weylAll w) = weylAll (Function.extend e w 0) := by
  ext i j
  have h1 : ∀ v, Function.extend e w 0 (e v) = w v := fun v => e.injective.extend_apply w 0 v
  have h2 : ∀ x ∈ (univ.map e)ᶜ, Function.extend e w 0 x = 0 := fun x hx => by
    refine Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => ?_
    exact (mem_compl.mp hx) (hv ▸ mem_map_of_mem e (mem_univ v))
  rw [extendOp_apply, weylAll, weylAll, productOp_apply, productOp_apply,
    ← prod_mul_prod_compl (univ.map e), prod_map]
  have e3 : ∏ x ∈ (univ.map e)ᶜ, siteWeyl (Function.extend e w 0 x) (i x) (j x) =
      if AgreeOff (univ.map e) i j then 1 else 0 := by
    rw [prod_congr rfl fun x hx => by rw [h2 x hx, siteWeyl_zero]]
    simp only [one_apply]
    rw [prod_boole]
    by_cases h : AgreeOff (univ.map e) i j
    · rw [if_pos fun x hx => h x (mem_compl.mp hx), if_pos h]
    · rw [if_neg fun h' => h fun x hx => h' x (mem_compl.mpr hx), if_neg h]
  rw [e3]
  simp only [h1]
  split_ifs <;> simp

omit [NeZero q] in
theorem trace_productOp' (M : V → Matrix (Fin q) (Fin q) ℂ) : trace (productOp M) = ∏ x, trace (M x) := by
  simp only [trace, diag_apply, productOp_apply]
  exact (Fintype.prod_sum fun x z => M x z z).symm

/-- The one-site Weyl operators are orthogonal. -/
theorem trace_siteWeyl_mul (p p' : Fin q × Fin q) :
    trace ((siteWeyl p)ᴴ * siteWeyl p') = if p = p' then (q : ℂ) else 0 := by
  have h : trace ((siteWeyl p)ᴴ * siteWeyl p') = if p.1 = p'.1 then
      ∑ k : Fin q, clockRoot q ^ (k * p'.2 : ℕ) * star (clockRoot q ^ (k * p.2 : ℕ)) else 0 := by
    simp only [trace, diag_apply, mul_apply, conjTranspose_apply, siteWeyl_apply]
    split_ifs with h1
    · refine sum_congr rfl fun k _ => ?_
      rw [sum_eq_single (k + p.1)]
      · rw [if_pos rfl, if_pos (by rw [h1]), mul_comm, mul_comm (p'.2 : ℕ), mul_comm (p.2 : ℕ)]
      · intro l _ hl
        rw [if_neg hl, star_zero, zero_mul]
      · simp
    · refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
      split_ifs with h2 h3
      · exact absurd (add_left_cancel (h2.symm.trans h3)) h1
      · simp
      · simp
      · simp
  rw [h, sum_clockRoot]
  by_cases h1 : p.1 = p'.1
  · rw [if_pos h1]
    by_cases h2 : p'.2 = p.2
    · rw [if_pos h2, if_pos (Prod.ext h1 h2.symm)]
    · rw [if_neg h2, if_neg fun h3 => h2 (by rw [h3])]
  · rw [if_neg h1, if_neg fun h3 => h1 (by rw [h3])]

/-- **The Weyl operators are orthonormal** for the normalized trace. -/
theorem labelCoeff_weylAll (w w' : Label V q) : labelCoeff (weylAll w) w' = if w' = w then 1 else 0 := by
  have hq : ((q : ℂ) ^ Fintype.card V) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [labelCoeff, weylAll, weylAll, productOp_conjTranspose, productOp_mul, trace_productOp']
  simp only [trace_siteWeyl_mul]
  split_ifs with h
  · subst h
    simp only [if_true, prod_const, card_univ]
    exact inv_mul_cancel₀ hq
  · obtain ⟨x, hx⟩ : ∃ x, w' x ≠ w x := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    rw [prod_eq_zero (mem_univ x) (if_neg hx), mul_zero]

omit [NeZero q] in
theorem labelCoeff_add (A B : Op V q) (w : Label V q) :
    labelCoeff (A + B) w = labelCoeff A w + labelCoeff B w := by
  rw [labelCoeff, labelCoeff, labelCoeff, Matrix.mul_add, trace_add, mul_add]

omit [NeZero q] in
theorem labelCoeff_smul (c : ℂ) (A : Op V q) (w : Label V q) :
    labelCoeff (c • A) w = c * labelCoeff A w := by
  rw [labelCoeff, labelCoeff, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

omit [NeZero q] in
theorem labelCoeff_sum {ι : Type*} (s : Finset ι) (A : ι → Op V q) (w : Label V q) :
    labelCoeff (∑ i ∈ s, A i) w = ∑ i ∈ s, labelCoeff (A i) w := by
  rw [labelCoeff, Matrix.mul_sum, trace_sum, mul_sum]
  rfl

/-- **Labels off the support.** The coefficient of a label that does not vanish off the support is zero. -/
theorem labelCoeff_eq_zero {Z : Finset V} {A : Op V q} (hA : SupportedOn Z A) {w : Label V q} {x : V}
    (hx : x ∉ Z) (hw : w x ≠ 0) : labelCoeff A w = 0 := by
  rw [← hA.sum_weyl, labelCoeff_sum]
  refine sum_eq_zero fun u _ => ?_
  rw [labelCoeff_smul, weyl, ← GateBlocks.extendOp_subtype, extendOp_weylAll, labelCoeff_weylAll, if_neg, mul_zero]
  intro h
  refine hw ?_
  rw [h]
  refine Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hx ?_
  rw [← hv]
  exact v.2

/-- An operator on the spins `e v` is the extension of its matrix on these spins. -/
theorem extendOp_submatrix (e : V ↪ W) {A : Op W q} (hA : SupportedOn (univ.map e) A) :
    extendOp e (A.submatrix (fun v => Function.extend e v 0) fun v => Function.extend e v 0) = A := by
  ext i j
  rw [extendOp_apply, submatrix_apply]
  split_ifs with h
  · refine (hA.same _ _ _ _ h (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)).symm
    · have hx' : ¬ ∃ v, e v = x := fun ⟨v, hv⟩ => hx (hv ▸ mem_map_of_mem e (mem_univ v))
      rw [Function.extend_apply' _ _ _ hx', Function.extend_apply' _ _ _ hx']
    · obtain ⟨v, -, rfl⟩ := mem_map.mp hx
      exact (e.injective.extend_apply (fun v => i (e v)) 0 v).symm
    · obtain ⟨v, -, rfl⟩ := mem_map.mp hx
      exact (e.injective.extend_apply (fun v => j (e v)) 0 v).symm
  · exact (hA.zero i j h).symm

/-- **The Weyl expansion on a part of the spins.** -/
theorem sum_labelCoeff_extend (e : V ↪ W) {A : Op W q} (hA : SupportedOn (univ.map e) A) :
    ∑ w : Label V q, labelCoeff (A.submatrix (fun v => Function.extend e v 0) fun v => Function.extend e v 0) w •
      weylAll (Function.extend e w 0) = A := by
  conv_rhs => rw [← extendOp_submatrix e hA, ← sum_labelCoeff_smul (A.submatrix _ _)]
  rw [map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_smul, extendOp_weylAll]

/-- The coefficients on the part are the coefficients of the extended labels. -/
theorem labelCoeff_extend (e : V ↪ W) {A : Op W q} (hA : SupportedOn (univ.map e) A) (w : Label V q) :
    labelCoeff (A.submatrix (fun v => Function.extend e v 0) fun v => Function.extend e v 0) w =
      labelCoeff A (Function.extend e w 0) := by
  conv_rhs => rw [← sum_labelCoeff_extend e hA]
  rw [labelCoeff_sum, sum_eq_single w]
  · rw [labelCoeff_smul, labelCoeff_weylAll, if_pos rfl, mul_one]
  · intro w' _ hw'
    rw [labelCoeff_smul, labelCoeff_weylAll, if_neg, mul_zero]
    intro h
    exact hw' (funext fun v => by
      have := congrFun h (e v)
      rw [e.injective.extend_apply, e.injective.extend_apply] at this
      exact this.symm)
  · simp

end Weyl

end Exec
end GibbsDepth
