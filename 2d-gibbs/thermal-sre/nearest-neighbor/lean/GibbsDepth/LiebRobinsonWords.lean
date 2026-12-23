import GibbsDepth.BlockRegisters

/-!
# Lieb-Robinson words as blocks

The evolutions of a local term `h Z` under two Hamiltonians that agree up to the distance `k` from `Z`
differ by at most `2 b (2 κ b |t|)^k / k!` (`Words.norm_diff_le` in `EvolutionWords.lean`). This file proves
the statement with circuits, `exists_diff_block`: the difference has a block at the scale of this bound, with
polynomial cost.

The difference is a nested average over paths of terms (`Words.scaled_step`). The labels of the terms and the
gaps between the times are stored on registers.
* `Words.level_succ`: the recursion for labels on a register. The sum over the neighbors is a sum over all
  words, with coefficients that vanish off the neighborhood.
* `Words.evoAt`: the unitaries `e^{i τ H_b}` at the time `τ = t e^{-s}`, as a family over the clock `s` and
  the label `b`. `Words.pathU_family`, `Words.evo_family`: the factors of one step.
* `Words.exists_diff_block_of_families`: `HasFamily.nested_comm` applied to the recursion, with explicit
  costs. Every level is called once by the next one, so the cost is additive in `k`.
* `Words.label_poly`, `Words.evoAt_poly`, `Words.ham_poly`: polynomial costs of these families.
-/

noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

universe u v

namespace GibbsDepth
open WordPhase (synthDepth one_ne_zero_letter)
open BlockRegisters
open Blocks (PolyBound indexSize indexSize_spec)

namespace Words

/-! ### Lipschitz constants -/

section Lip
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_evo_sub_time_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (X : Matrix n n ℂ) (t t' : ℝ) :
    ‖evo H t X - evo H t' X‖ ≤ 2 * ‖H‖ * ‖X‖ * |t - t'| := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ)
    (fun s _ => (hasDerivAt_evo' H X s).hasDerivWithinAt) (fun s _ => ?_) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  rw [norm_smul, Complex.norm_I, one_mul, norm_evo hH]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans (le_of_eq ?_))
  ring

theorem norm_pathU_sub_le {K V : Matrix n n ℂ} (hK : K.IsHermitian) (hV : V.IsHermitian) (t t' : ℝ) :
    ‖pathU K V t - pathU K V t'‖ ≤ ‖V‖ * |t - t'| := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ)
    (fun s _ => (hasDerivAt_pathU K V s).hasDerivWithinAt) (fun s _ => ?_) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  rw [norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (pathU_mem_unitary hK hV s),
    norm_evo hK]

theorem norm_pathUi_sub_le {K V : Matrix n n ℂ} (hK : K.IsHermitian) (hV : V.IsHermitian) (t t' : ℝ) :
    ‖pathUi K V t - pathUi K V t'‖ ≤ ‖V‖ * |t - t'| := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ)
    (fun s _ => (hasDerivAt_pathUi K V s).hasDerivWithinAt) (fun s _ => ?_) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  rw [norm_neg, norm_smul, Complex.norm_I, one_mul,
    CStarRing.norm_mem_unitary_mul _ (pathUi_mem_unitary hK hV s), norm_evo hK]

/-- A bounded Lipschitz function of the time, at the times `t e^{-s}`. -/
theorem lipBound_time {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {M L l t : ℝ} (hM : ∀ τ, ‖f τ‖ ≤ M)
    (hL : ∀ τ τ', ‖f τ - f τ'‖ ≤ L * |τ - τ'|) (hL0 : 0 ≤ L) (hl : L * |t| ≤ M * l) :
    LipBound M l fun s => f (t * Real.exp (-s)) := by
  refine ⟨fun s _ => hM _, fun s s' hs hs' => (hL _ _).trans ?_⟩
  rw [← mul_sub, abs_mul]
  calc L * (|t| * |Real.exp (-s) - Real.exp (-s')|) ≤ L * (|t| * |s - s'|) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_exp_neg_sub_le hs hs')
          (abs_nonneg t)) hL0
    _ = L * |t| * |s - s'| := by ring
    _ ≤ M * l * |s - s'| := by gcongr

theorem _root_.GibbsDepth.LipBound.sub {E : Type*} [NormedAddCommGroup E] {f f' : ℝ → E} {M M' l : ℝ}
    (h : LipBound M l f) (h' : LipBound M' l f') : LipBound (M + M') l fun s => f s - f' s := by
  refine ⟨fun s hs => (norm_sub_le _ _).trans (add_le_add (h.bound s hs) (h'.bound s hs)),
    fun s s' hs hs' => ?_⟩
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (h.lip s s' hs hs') (h'.lip s s' hs hs')).trans (le_of_eq ?_))
  ring

end Lip

/-! ### Labels -/

section Labels
variable {n : Type*} [Fintype n] [DecidableEq n] {ι β : Type*} [DecidableEq ι]
  {h : ι → Matrix n n ℂ} {nb : ι → Finset ι} {F₁ F₂ : Finset ι}

/-- A term that is given by an optional label. -/
def term (h : ι → Matrix n n ℂ) : Option ι → Matrix n n ℂ
  | some Z => h Z
  | none => 0

/-- The neighborhood of an optional label. -/
def around (h : ι → Matrix n n ℂ) (nb : ι → Finset ι) (F₁ : Finset ι) : Option ι → Matrix n n ℂ
  | some Z => ham h (nbrs nb F₁ Z)
  | none => 0

open Classical in
/-- The scaled difference at an optional label, if the Hamiltonians agree up to the distance `k`. -/
def level (h : ι → Matrix n n ℂ) (nb : ι → Finset ι) (F₁ F₂ : Finset ι) (k : ℕ) (t : ℝ) :
    Option ι → Matrix n n ℂ
  | some Z => if Agree nb F₁ F₂ k Z then sdiff h F₁ F₂ k Z t else 0
  | none => 0

open Classical in
/-- The coefficient of the step from the label `o` to the label `o'`. -/
def stepCoeff (nb : ι → Finset ι) (F₁ F₂ : Finset ι) (k : ℕ) : Option ι → Option ι → ℂ
  | some Z, some Z' => if Agree nb F₁ F₂ (k + 1) Z ∧ Z' ∈ nbrs nb F₁ Z then Complex.I else 0
  | _, _ => 0

omit [DecidableEq ι] in
theorem Agree.one {k : ℕ} {Z : ι} (hZ : Agree nb F₁ F₂ (k + 1) Z) : Agree nb F₁ F₂ 1 Z :=
  fun Z' hZ' => ⟨(hZ Z' hZ').1, fun _ => trivial⟩

omit [DecidableEq ι] in
theorem level_of_agree {k : ℕ} {Z : ι} (hZ : Agree nb F₁ F₂ k Z) (t : ℝ) :
    level h nb F₁ F₂ k t (some Z) = sdiff h F₁ F₂ k Z t := by rw [level, if_pos hZ]

/-- **The recursion for labels on a register.** The terms are encoded by words `y`, and the sum over the
neighbors is a sum over all words. -/
theorem level_succ [Fintype β] (enc : ι ↪ β) (hnb : ∀ Z Z', Z' ∉ nb Z → Commute (h Z') (h Z)) (k : ℕ) {t : ℝ}
    (ht : t ≠ 0) (o : Option ι) :
    level h nb F₁ F₂ (k + 1) t o = ∫ g in Set.Ioi (0 : ℝ), ((Real.exp (-((k + 1) * g)) : ℝ) : ℂ) •
      ∑ y : β, stepCoeff nb F₁ F₂ k o (Function.partialInv enc y) •
        (pathU (ham h F₁) (around h nb F₁ o) t * pathUi (ham h F₁) (around h nb F₁ o) (t * Real.exp (-g)) *
          (level h nb F₁ F₂ k (t * Real.exp (-g)) (Function.partialInv enc y) *
              evo (ham h F₂) (t * Real.exp (-g)) (term h o) -
            evo (ham h F₂) (t * Real.exp (-g)) (term h o) *
              level h nb F₁ F₂ k (t * Real.exp (-g)) (Function.partialInv enc y)) *
          (pathU (ham h F₁) (around h nb F₁ o) (t * Real.exp (-g)) *
            pathUi (ham h F₁) (around h nb F₁ o) t)) := by
  classical
  rcases o with _ | Z
  · simp [level, stepCoeff]
  by_cases hZ : Agree nb F₁ F₂ (k + 1) Z
  · have h1 := scaled_step hnb hZ.one k ht
    rw [level_of_agree hZ, h1, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun g _ => ?_
    dsimp only
    rw [smul_comm]
    congr 1
    rw [Finset.smul_sum, ← sum_subset (subset_univ ((nbrs nb F₁ Z).map enc)), sum_map]
    · refine sum_congr rfl fun Z' hZ' => ?_
      obtain ⟨m1, m2⟩ := Finset.mem_filter.mp hZ'
      rw [Function.partialInv_left enc.injective, level_of_agree ((hZ Z' m1).2 m2), stepCoeff,
        if_pos ⟨hZ, hZ'⟩]
      rfl
    · intro y _ hy
      have h2 : stepCoeff nb F₁ F₂ k (some Z) (Function.partialInv enc y) = 0 := by
        rcases h3 : Function.partialInv enc y with _ | Z'
        · rfl
        · rw [stepCoeff, if_neg fun h4 => hy (mem_map.mpr ⟨Z', h4.2, ?_⟩)]
          exact (enc.injective.isPartialInv _ _).mp h3
      rw [h2, zero_smul]
  · have h2 (o : Option ι) : stepCoeff nb F₁ F₂ k (some Z) o = 0 := by
      rcases o with _ | Z'
      · rfl
      · rw [stepCoeff, if_neg fun h4 => hZ h4.1]
    simp only [h2, zero_smul, sum_const_zero, smul_zero, integral_zero]
    rw [level, if_neg hZ]

omit [DecidableEq ι] in
theorem norm_ham_le [Fintype ι] {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ Z, ‖h Z‖ ≤ b) (F : Finset ι) :
    ‖ham h F‖ ≤ Fintype.card ι * b := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun Z _ => hb Z).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ F) hb0

theorem around_isHermitian (hh : ∀ Z, (h Z).IsHermitian) (o : Option ι) : (around h nb F₁ o).IsHermitian := by
  rcases o with _ | Z
  · exact isHermitian_zero
  · exact ham_isHermitian hh _

theorem norm_around_le [Fintype ι] {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ Z, ‖h Z‖ ≤ b) (o : Option ι) :
    ‖around h nb F₁ o‖ ≤ Fintype.card ι * b := by
  rcases o with _ | Z
  · rw [around, norm_zero]; positivity
  · exact norm_ham_le hb0 hb _

omit [DecidableEq ι] in
theorem norm_term_le {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ Z, ‖h Z‖ ≤ b) (o : Option ι) : ‖term h o‖ ≤ b := by
  rcases o with _ | Z
  · rw [term, norm_zero]; exact hb0
  · exact hb Z

theorem sum_norm_stepCoeff_le [Fintype β] (enc : ι ↪ β) {κ₀ : ℕ} (hcard : ∀ Y, (nb Y).card ≤ κ₀) (k : ℕ)
    (o : Option ι) : ∑ y : β, ‖stepCoeff nb F₁ F₂ k o (Function.partialInv enc y)‖ ≤ κ₀ := by
  classical
  rcases o with _ | Z
  · simp [stepCoeff]
  · rw [← sum_subset (subset_univ ((nbrs nb F₁ Z).map enc)), sum_map]
    · refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun Z' _ => ?_).trans ?_
      · rw [Function.partialInv_left enc.injective, stepCoeff]
        split_ifs
        · rw [Complex.norm_I]
        · rw [norm_zero]; exact zero_le_one
      · rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (card_filter_le _ _).trans (hcard Z)
    · intro y _ hy
      rcases h3 : Function.partialInv enc y with _ | Z'
      · exact norm_zero
      · rw [stepCoeff, if_neg fun h4 => hy (mem_map.mpr ⟨Z', h4.2, ?_⟩), norm_zero]
        exact (enc.injective.isPartialInv _ _).mp h3

omit [DecidableEq ι] in
theorem level_zero (k : Option ι) (τ : ℝ) : level h nb F₁ F₂ 0 τ k =
    evo (ham h F₂) τ (term h k) - evo (ham h F₁) τ (term h k) := by
  rcases k with _ | Z
  · rw [level, term, evo_map_zero, evo_map_zero, sub_zero]
  · rw [level_of_agree (show Agree nb F₁ F₂ 0 Z from trivial), sdiff, pow_zero, inv_one, one_smul, diff, term]

end Labels

/-! ### Families of evolutions at the times of a clock -/

section Families
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {j K m : ℕ}

/-- The unitary `e^{i τ H_b}` at the time `τ = t e^{-s}`, where `s` is the clock of the gaps and `b` is the
label on the register. -/
def evoAt (t κ : ℝ) (H : Word (Fin m) q → Op V q) (x : Word ((Fin j × Fin K) ⊕ Fin m) q) : Op V q :=
  NormedSpace.exp ((Complex.I * ((t * Real.exp (-clock κ fun p => x (Sum.inl p)) : ℝ) : ℂ)) •
    H fun i => x (Sum.inr i))

/-- The registers of the later clock together with the old label. -/
def laterLabel (j K m : ℕ) :
    (Fin (j + 1) × Fin K) ⊕ Fin m ↪ ((Fin j × Fin K) ⊕ Fin m) ⊕ (Fin K ⊕ Fin m) :=
  ⟨Sum.elim (laterGaps j K (Fin m) (Fin m)) fun i => Sum.inl (Sum.inr i), by
    have h5 (z : (Fin j × Fin K) ⊕ Fin K) (i : Fin m) :
        (Function.Embedding.inl.sumMap Function.Embedding.inl z :
          ((Fin j × Fin K) ⊕ Fin m) ⊕ (Fin K ⊕ Fin m)) ≠ Sum.inl (Sum.inr i) := by
      rcases z with z | z <;> simp
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl ((laterGaps j K (Fin m) (Fin m)).injective h)
    · exact absurd h (h5 _ _)
    · exact absurd h.symm (h5 _ _)
    · simpa using h⟩

theorem evoAt_laterLabel (t κ : ℝ) (H : Word (Fin m) q → Op V q)
    (x : Word (((Fin j × Fin K) ⊕ Fin m) ⊕ (Fin K ⊕ Fin m)) q) :
    evoAt t κ H (fun z => x (laterLabel j K m z)) =
      NormedSpace.exp ((Complex.I * ((t * Real.exp (-(clock κ (fun p => x (Sum.inl (Sum.inl p))) +
        regVal κ fun i => x (Sum.inr (Sum.inl i)))) : ℝ) : ℂ)) • H fun i => x (Sum.inl (Sum.inr i))) := by
  rw [evoAt, ← clock_laterGaps]
  rfl

variable {E : ℕ} {t κ δ b ε : ℝ} {K₁ K₂ : Op V q} {A P : Word (Fin m) q → Op V q}

/-- The interaction picture between two times, as a family. -/
theorem pathU_family (hK₁ : K₁.IsHermitian) (hA : ∀ c, (A c).IsHermitian)
    (h₁ : ∀ i ≤ j + 1, HasFamily E E 1 δ (evoAt (j := i) (K := K) (m := m) t κ fun _ => K₁))
    (h₂ : ∀ i ≤ j + 1, HasFamily E E 1 δ (evoAt (j := i) (K := K) (m := m) t κ fun c => K₁ - A c)) :
    HasFamily (4 * E) (4 * E) 1 (4 * δ) (fun x : Word (((Fin j × Fin K) ⊕ Fin m) ⊕ (Fin K ⊕ Fin m)) q =>
      pathU K₁ (A fun i => x (Sum.inl (Sum.inr i)))
          (t * Real.exp (-clock κ fun p => x (Sum.inl (Sum.inl p)))) *
        pathUi K₁ (A fun i => x (Sum.inl (Sum.inr i)))
          (t * Real.exp (-(clock κ (fun p => x (Sum.inl (Sum.inl p))) +
            regVal κ fun i => x (Sum.inr (Sum.inl i)))))) ∧
    HasFamily (4 * E) (4 * E) 1 (4 * δ) (fun x : Word (((Fin j × Fin K) ⊕ Fin m) ⊕ (Fin K ⊕ Fin m)) q =>
      pathU K₁ (A fun i => x (Sum.inl (Sum.inr i)))
          (t * Real.exp (-(clock κ (fun p => x (Sum.inl (Sum.inl p))) +
            regVal κ fun i => x (Sum.inr (Sum.inl i))))) *
        pathUi K₁ (A fun i => x (Sum.inl (Sum.inr i)))
          (t * Real.exp (-clock κ fun p => x (Sum.inl (Sum.inl p))))) := by
  -- the four unitaries
  have a1 := (h₁ j (Nat.le_succ j)).reindex (Function.Embedding.inl :
    (Fin j × Fin K) ⊕ Fin m ↪ ((Fin j × Fin K) ⊕ Fin m) ⊕ (Fin K ⊕ Fin m))
  have a2 := (h₂ j (Nat.le_succ j)).reindex (Function.Embedding.inl :
    (Fin j × Fin K) ⊕ Fin m ↪ ((Fin j × Fin K) ⊕ Fin m) ⊕ (Fin K ⊕ Fin m))
  have a3 := ((h₁ (j + 1) le_rfl).reindex (laterLabel j K m)).congr (evoAt_laterLabel t κ _)
  have a4 := ((h₂ (j + 1) le_rfl).reindex (laterLabel j K m)).congr (evoAt_laterLabel t κ _)
  constructor
  · refine ((a1.mul a2.conjTranspose).mul (a4.mul a3.conjTranspose)).of_eq (by omega) (by omega) (by norm_num)
      (by linarith) fun x => ?_
    rw [pathU, pathUi, evoAt, evoAt, EvoAux.conjTranspose_exp_I (hK₁.sub (hA _)),
      EvoAux.conjTranspose_exp_I hK₁]
    rfl
  · refine ((a3.mul a4.conjTranspose).mul (a2.mul a1.conjTranspose)).of_eq (by omega) (by omega) (by norm_num)
      (by linarith) fun x => ?_
    rw [pathU, pathUi, evoAt, evoAt, EvoAux.conjTranspose_exp_I (hK₁.sub (hA _)),
      EvoAux.conjTranspose_exp_I hK₁]
    rfl

/-- The evolution of a labelled term at the time of a clock. -/
theorem evo_family (hK₂ : K₂.IsHermitian) (hP : HasFamily E E b 0 P)
    (h₁ : HasFamily E E 1 δ (evoAt (j := j) (K := K) (m := m) t κ fun _ => K₂)) :
    HasFamily (3 * E) (3 * E) b (2 * δ) fun x : Word ((Fin j × Fin K) ⊕ Fin m) q =>
      evo K₂ (t * Real.exp (-clock κ fun p => x (Sum.inl p))) (P fun i => x (Sum.inr i)) := by
  refine ((h₁.mul (hP.reindex Function.Embedding.inr)).mul h₁.conjTranspose).of_eq (by omega) (by omega)
    (by ring) (by linarith) fun x => ?_
  rw [evoAt, EvoAux.conjTranspose_exp_I hK₂]
  rfl

/-- The evolution of a labelled term at the time of the later clock. -/
theorem evo_family_later (hK₂ : K₂.IsHermitian) (hP : HasFamily E E b 0 P)
    (h₁ : HasFamily E E 1 δ (evoAt (j := j + 1) (K := K) (m := m) t κ fun _ => K₂)) :
    HasFamily (3 * E) (3 * E) b (2 * δ) fun x : Word (((Fin j × Fin K) ⊕ Fin m) ⊕ (Fin K ⊕ Fin m)) q =>
      evo K₂ (t * Real.exp (-(clock κ (fun p => x (Sum.inl (Sum.inl p))) +
        regVal κ fun i => x (Sum.inr (Sum.inl i))))) (P fun i => x (Sum.inl (Sum.inr i))) :=
  ((evo_family hK₂ hP h₁).reindex (laterLabel j K m)).congr fun x => by
    have e := clock_laterGaps κ x
    rw [← e]
    rfl

end Families

section Assembly
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {h : ι → Op V q} {nb : ι → Finset ι} {F₁ F₂ : Finset ι} {b : ℝ}

/-- The depth of the block of a difference of two evolutions, in terms of the cost `E` of the unitaries. -/
def wordDepth (q m k N E : ℕ) : ℕ :=
  sumDepth q 2 N (6 * E) + k * (8 * E + 2 * switchDepth q N (3 * E) + stepDepth q m (m + 1)) + 3

/-- The work of the block of a difference of two evolutions. -/
def wordWork (m k K E : ℕ) : ℕ := m + (3 * E + 2 + k * (14 * E + (K + m + 3)))

/-- **Lieb-Robinson words with explicit costs.** The labels of the terms are stored on `m` spins, and each of
the `k` gaps on `K` spins with the step `κ`. If the unitaries at the times of the clock have blocks of cost
`E`, then the difference of the two evolutions of the term `Z` has a block at the scale of its Lieb-Robinson
bound. -/
theorem exists_diff_block_of_families (hq : 2 ≤ q) {κ₀ m k K E N : ℕ} {κ δ t : ℝ} (hκ₀ : 1 ≤ κ₀) (hκ : 0 < κ)
    (hb0 : 0 < b) (ht : t ≠ 0) (enc : ι ↪ Word (Fin m) q) (hh : ∀ Y, (h Y).IsHermitian) (hb : ∀ Y, ‖h Y‖ ≤ b)
    (hnb : ∀ Y Y', Y' ∉ nb Y → Commute (h Y') (h Y)) (hcard : ∀ Y, (nb Y).card ≤ κ₀) {Z : ι}
    (hZ : Agree nb F₁ F₂ k Z)
    (hT : HasFamily E E b 0 fun c : Word (Fin m) q => term h (Function.partialInv enc c))
    (h₁ : ∀ i ≤ k, HasFamily E E 1 δ (evoAt (j := i) (K := K) (m := m) t κ fun _ => ham h F₁))
    (h₂ : ∀ i ≤ k, HasFamily E E 1 δ (evoAt (j := i) (K := K) (m := m) t κ fun _ => ham h F₂))
    (h₃ : ∀ i ≤ k, HasFamily E E 1 δ (evoAt (j := i) (K := K) (m := m) t κ fun c =>
      ham h F₁ - around h nb F₁ (Function.partialInv enc c)))
    (hN : Fintype.card V + (k * K + m + m) + 3 * E ≤ N) :
    ∃ S : Op V q, HasBlock (wordDepth q m k N E) (wordWork m k K E)
      (2 * b * (2 * κ₀ * b * |t|) ^ k / k.factorial) S ∧
      ‖S - diff h F₁ F₂ Z t‖ ≤ 2 * b * (2 * κ₀ * b * |t|) ^ k / k.factorial *
        (2 * δ + k * (12 * δ + ((1 + 8 * k) * (2 * Fintype.card ι * b * |t|) * κ +
          2 * Real.exp (-(κ * 2 ^ K))))) := by
  classical
  set l : ℝ := 2 * Fintype.card ι * b * |t| with hl
  have hl0 : 0 ≤ l := by positivity
  have hH₁ := ham_isHermitian hh F₁
  have hH₂ := ham_isHermitian hh F₂
  let dec : Word (Fin m) q → Option ι := Function.partialInv enc
  have hA (c : Word (Fin m) q) : (around h nb F₁ (dec c)).IsHermitian := around_isHermitian hh _
  have hts (s : ℝ) : t * Real.exp (-s) ≠ 0 := mul_ne_zero ht (Real.exp_pos _).ne'
  -- Lipschitz bounds of the three factors
  have hU (c : Word (Fin m) q) : LipBound 1 (Fintype.card ι * b * |t|) fun s =>
      pathU (ham h F₁) (around h nb F₁ (dec c)) (t * Real.exp (-s)) :=
    lipBound_time (fun τ => norm_le_one_of_unitary (pathU_mem_unitary hH₁ (hA c) τ))
      (norm_pathU_sub_le hH₁ (hA c)) (norm_nonneg _) (by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (norm_around_le hb0.le hb _) (abs_nonneg t))
  have hUi (c : Word (Fin m) q) : LipBound 1 (Fintype.card ι * b * |t|) fun s =>
      pathUi (ham h F₁) (around h nb F₁ (dec c)) (t * Real.exp (-s)) :=
    lipBound_time (fun τ => norm_le_one_of_unitary (pathUi_mem_unitary hH₁ (hA c) τ))
      (norm_pathUi_sub_le hH₁ (hA c)) (norm_nonneg _) (by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (norm_around_le hb0.le hb _) (abs_nonneg t))
  have hEv {H : Op V q} (hH : H.IsHermitian) (hHn : ‖H‖ ≤ Fintype.card ι * b) (o : Option ι) :
      LipBound b l fun s => evo H (t * Real.exp (-s)) (term h o) :=
    lipBound_time (fun τ => (norm_evo hH τ _).trans_le (norm_term_le hb0.le hb o))
      (norm_evo_sub_time_le hH _) (by positivity) (by
        rw [hl]
        calc 2 * ‖H‖ * ‖term h o‖ * |t| ≤ 2 * (Fintype.card ι * b) * b * |t| := by
              gcongr
              exact norm_term_le hb0.le hb o
          _ = _ := by ring)
  have hW (c : Word (Fin m) q) : LipBound₂ 1 l fun s u =>
      pathU (ham h F₁) (around h nb F₁ (dec c)) (t * Real.exp (-s)) *
        pathUi (ham h F₁) (around h nb F₁ (dec c)) (t * Real.exp (-u)) := by
    have := (LipBound₂.fst (hU c)).mul (LipBound₂.snd (hUi c))
    rw [one_mul] at this
    exact this.mono (le_of_eq (by rw [hl]; ring))
  have hW' (c : Word (Fin m) q) : LipBound₂ 1 l fun s u =>
      pathU (ham h F₁) (around h nb F₁ (dec c)) (t * Real.exp (-u)) *
        pathUi (ham h F₁) (around h nb F₁ (dec c)) (t * Real.exp (-s)) := by
    have := (LipBound₂.snd (hU c)).mul (LipBound₂.fst (hUi c))
    rw [one_mul] at this
    exact this.mono (le_of_eq (by rw [hl]; ring))
  have hWf (j : ℕ) (hj : j < k) := pathU_family (j := j) (K := K) (m := m) (E := E) (t := t) (κ := κ) (δ := δ)
    (K₁ := ham h F₁) (A := fun c => around h nb F₁ (dec c)) hH₁ hA (fun i hi => h₁ i (by omega))
    fun i hi => h₃ i (by omega)
  have hYf (j : ℕ) (hj : j < k) := evo_family_later (j := j) (K := K) (m := m) (E := E) (t := t) (κ := κ)
    (δ := δ) (K₂ := ham h F₂) (P := fun c => term h (dec c)) hH₂ hT (h₂ (j + 1) (by omega))
  have key := HasFamily.nested_comm (V := V) (R := Fin m) (R' := Fin m) (K := K) (n := k) (N := N) hq hκ
    (Function.Embedding.refl _) (X := fun i s c => level h nb F₁ F₂ i (t * Real.exp (-s)) (dec c))
    (W := fun _ s u c _ => pathU (ham h F₁) (around h nb F₁ (dec c)) (t * Real.exp (-s)) *
      pathUi (ham h F₁) (around h nb F₁ (dec c)) (t * Real.exp (-u)))
    (W' := fun _ s u c _ => pathU (ham h F₁) (around h nb F₁ (dec c)) (t * Real.exp (-u)) *
      pathUi (ham h F₁) (around h nb F₁ (dec c)) (t * Real.exp (-s)))
    (Y := fun _ _ u c _ => evo (ham h F₂) (t * Real.exp (-u)) (term h (dec c)))
    (c := fun i c y => stepCoeff nb F₁ F₂ i (dec c) (dec y)) (α₀ := 2 * b) (β₁ := 1) (β₂ := 1) (η := b)
    (γ := κ₀) (ε₀ := 2 * δ) (ε₁ := 4 * δ) (ε₂ := 4 * δ) (ε₃ := 2 * δ) (l₀ := l) (l₁ := l) (l₂ := l) (l₃ := l)
    (d₀ := sumDepth q 2 N (6 * E)) (w₀ := 3 * E + 2) (d₁ := 4 * E) (w₁ := 4 * E) (d₂ := 4 * E) (w₂ := 4 * E)
    (d₃ := 3 * E) (w₃ := 3 * E) (by exact_mod_cast hκ₀) hb0
    (fun i _ s _ c => by
      have h5 := level_succ (h := h) (nb := nb) (F₁ := F₁) (F₂ := F₂) enc hnb i (hts s) (dec c)
      have e (g : ℝ) : t * Real.exp (-s) * Real.exp (-g) = t * Real.exp (-(s + g)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simp only [e] at h5
      exact h5)
    (fun i _ c => sum_norm_stepCoeff_le enc hcard i (dec c)) hl0 hl0 hl0 hl0
    (fun c => by
      have h5 := (hEv hH₂ (norm_ham_le hb0.le hb F₂) (dec c)).sub (hEv hH₁ (norm_ham_le hb0.le hb F₁) (dec c))
      rw [← two_mul] at h5
      exact h5.congr fun s _ => (level_zero _ _).symm)
    (fun _ _ c _ => hW c) (fun _ _ c _ => hW' c)
    (fun _ _ c _ => LipBound₂.snd (hEv hH₂ (norm_ham_le hb0.le hb F₂) (dec c)))
    (fun i hi => by
      refine ((evo_family hH₂ hT (h₂ i hi)).sub hq (evo_family hH₁ hT (h₁ i hi))).of_eq ?_ ?_ (two_mul b).symm
        le_rfl fun x => (level_zero _ _).symm
      · have h6 : Fintype.card V + Fintype.card ((Fin i × Fin K) ⊕ Fin m) + max (3 * E) (3 * E) ≤ N := by
          refine le_trans ?_ hN
          rw [max_self, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_fin]
          have := Nat.mul_le_mul_right K hi
          omega
        rw [sumDepth, sumDepth, show 3 * E + 3 * E = 6 * E by ring]
        gcongr
      · rw [max_self])
    (fun i j hij => (hWf j (by omega)).1) (fun i j hij => (hWf j (by omega)).2)
    (fun i j hij => hYf j (by omega))
    (by rw [Fintype.card_fin]; exact hN)
  -- the member for the label `Z`
  obtain ⟨S, hS, h6⟩ := (key k 0 (by omega)).member (Sum.elim (fun p => p.1.elim0) (enc Z))
  have e1 : level h nb F₁ F₂ k (t * Real.exp (-clock κ fun p : Fin 0 × Fin K => (p.1.elim0 : Fin q)))
      (dec (enc Z)) = sdiff h F₁ F₂ k Z t := by
    rw [clock, digitSum, univ_eq_empty, sum_empty, neg_zero, Real.exp_zero, mul_one,
      show dec (enc Z) = some Z from Function.partialInv_left enc.injective Z, level_of_agree hZ]
  have h7 : ‖S - sdiff h F₁ F₂ k Z t‖ ≤ 2 * b * (2 * κ₀ * (1 * 1 * b)) ^ k / k.factorial *
      (2 * δ + k * (4 * δ + 4 * δ + 2 * (2 * δ) + ((l + 2 * k * (l + l + 2 * l)) * κ +
        2 * Real.exp (-(κ * 2 ^ K))))) := by
    rw [← e1]; exact h6
  -- the power of the time
  have ht' : ((t : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht)
  have e2 : diff h F₁ F₂ Z t = ((t : ℂ) ^ k) • sdiff h F₁ F₂ k Z t := by
    rw [sdiff, smul_smul, mul_inv_cancel₀ ht', one_smul]
  have e3 : ‖((t : ℂ) ^ k)‖ = |t| ^ k := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have e4 : |t| ^ k * (2 * b * (2 * κ₀ * (1 * 1 * b)) ^ k / k.factorial) =
      2 * b * (2 * κ₀ * b * |t|) ^ k / k.factorial := by
    rw [mul_pow _ |t|, one_mul, one_mul]; ring
  have h8 := hS.smul ht'
  rw [e3, e4] at h8
  refine ⟨_, h8.mono ?_ ?_, ?_⟩
  · rw [wordDepth, Fintype.card_fin]
    have : k * (4 * E + 4 * E + 2 * switchDepth q N (3 * E) + stepDepth q m (m + 1)) =
        k * (8 * E + 2 * switchDepth q N (3 * E) + stepDepth q m (m + 1)) := by ring
    omega
  · simp only [wordWork, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, zero_mul, zero_add]
    have : k * (4 * E + 4 * E + 2 * (3 * E) + (K + m + 3)) = k * (14 * E + (K + m + 3)) := by ring
    omega
  · rw [e2, ← smul_sub, norm_smul, e3, ← e4, mul_assoc]
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)
    ring

end Assembly

/-! ### Polynomial costs -/

theorem polyBound_pow_indexSize {ι : Type*} {s f : ι → ℕ} (q : ℕ) [NeZero q] (hf : PolyBound s f) :
    PolyBound s fun i => q ^ indexSize (f i) :=
  (hf.synthDepth q 0).mono fun i => by
    rw [synthDepth, add_zero]
    refine Nat.pow_le_pow_left ?_ _
    have : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    nlinarith

/-- **Families over a label register** with polynomial cost: every member has a block of cost `S`, and the
number of labels is polynomial. -/
theorem label_poly (q : ℕ) [NeZero q] : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (P S : ℕ)
    (α : ℝ) (A : Word (Fin (indexSize P)) q → Op V q), Fintype.card V ≤ P → (∀ c, HasBlock S S α (A c)) →
    HasFamily (C * (P + S + 1) ^ K) (C * (P + S + 1) ^ K) α 0 A := by
  let s : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have key : PolyBound s fun p => q ^ indexSize p.1 * p.2 *
      ((p.1 + p.2 + 1) * synthDepth q (indexSize p.1 + 2)) + p.2 := by
    have h1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have h2 : PolyBound s fun p => p.2 := .of_le fun p => by simp only [s]; omega
    exact (((polyBound_pow_indexSize q h1).mul h2).mul (((h1.add h2).add (.const 1)).mul
      (h1.synthDepth q 2))).add h2
  obtain ⟨C, K, key⟩ := key
  refine ⟨C, K, fun V _ _ P S α A hV hA => ?_⟩
  have h1 := HasBlock.choice (hA 0).pos hA
  have h2 := key (P, S)
  simp only [s] at h2
  have h3 : (∑ _c : Word (Fin (indexSize P)) q, S) * ((Fintype.card V + S + 1) *
      synthDepth q (Fintype.card (Fin (indexSize P)) + 2)) ≤
      q ^ indexSize P * S * ((P + S + 1) * synthDepth q (indexSize P + 2)) := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    gcongr
  exact (h1.mono (h3.trans ((Nat.le_add_right _ _).trans h2)) ((Nat.le_add_left _ _).trans h2)).hasFamily

/-- **The unitaries at the times of a clock** with polynomial cost. The number `Q` bounds the scale times the
time and the logarithm of the error, and the registers of the gaps have `2 T` spins. -/
theorem evoAt_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (P S T Q i : ℕ) (α t δ κ : ℝ) (A : Word (Fin (indexSize P)) q → Op V q), Fintype.card V ≤ P → i ≤ P →
    0 ≤ κ → (∀ c, (A c).IsHermitian) → (∀ c, HasBlock S S α (A c)) → 0 < δ → δ ≤ 1 → 1 + α * |t| ≤ Q →
    1 + Real.log (1 / δ) ≤ Q →
    HasFamily (C * (P + S + T + Q + 1) ^ K) (C * (P + S + T + Q + 1) ^ K) 1 δ
      (evoAt (j := i) (K := 2 * T) t κ A) := by
  obtain ⟨C₁, K₁, h1⟩ := label_poly.{u} q
  obtain ⟨C₂, K₂, h2⟩ := HasFamily.evolution_poly.{u, 0} q hq
  let s : ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2
  let c : ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.1 * (2 * p.2.2.1) * synthDepth q 2 + p.1 * (2 * p.2.2.1) +
    C₁ * (p.1 + p.2.1 + 1) ^ K₁
  have key : PolyBound s fun p => C₂ * (p.2.2.2 * (c p + p.1 + (p.1 * (2 * p.2.2.1) + indexSize p.1) + 1) *
      p.2.2.2) ^ K₂ := by
    have p1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have p2 : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have p3 : PolyBound s fun p => p.2.2.1 := .of_le fun p => by simp only [s]; omega
    have p4 : PolyBound s fun p => p.2.2.2 := .of_le fun p => by simp only [s]; omega
    have p5 := p1.mul ((PolyBound.const 2).mul p3)
    have pc : PolyBound s c := ((p5.mul (.const _)).add p5).add
      ((PolyBound.const C₁).mul (((p1.add p2).add (.const 1)).pow K₁))
    exact (PolyBound.const C₂).mul (((p4.mul (((pc.add p1).add (p5.add p1.indexSize)).add (.const 1))).mul
      p4).pow K₂)
  obtain ⟨C, K, key⟩ := key
  refine ⟨C, K, fun V _ _ P S T Q i α t δ κ A hV hi hκ hA hS hδ hδ1 hQ hQ' => ?_⟩
  have hα := (hS 0).pos
  -- the family of the generators
  have h3 := ((HasFamily.exp_clock (V := V) hq hκ i (2 * T)).reindex (B := (Fin i × Fin (2 * T)) ⊕
    Fin (indexSize P)) Function.Embedding.inl).smul_family
      ((h1 V P S α A hV hS).reindex Function.Embedding.inr)
  have h4 : HasFamily (c (P, S, T, Q)) (c (P, S, T, Q)) α 0 fun x : Word ((Fin i × Fin (2 * T)) ⊕
      Fin (indexSize P)) q =>
        ((Real.exp (-clock κ fun p => x (Sum.inl p)) : ℝ) : ℂ) • A fun j => x (Sum.inr j) := by
    have h5 : i * (2 * T) ≤ P * (2 * T) := Nat.mul_le_mul_right _ hi
    refine h3.of_eq ?_ ?_ (one_mul α) (by simp) fun _ => rfl
    · have := Nat.mul_le_mul_right (synthDepth q 2) h5
      simp only [c]; omega
    · simp only [c]; omega
  have h5 := h2 V ((Fin i × Fin (2 * T)) ⊕ Fin (indexSize P)) (c (P, S, T, Q)) α 0 _ (fun x => by
    rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hA _).eq]) h4 t δ hδ hδ1
  have h6 := key (P, S, T, Q)
  simp only [s] at h6
  have hb : ⌈C₂ * ((1 + α * |t|) * ((c (P, S, T, Q) : ℕ) + Fintype.card V +
      Fintype.card ((Fin i × Fin (2 * T)) ⊕ Fin (indexSize P)) + 1) * (1 + Real.log (1 / δ))) ^ K₂⌉₊ ≤
        C * (P + S + T + Q + 1) ^ K := by
    refine le_trans (Nat.ceil_le.mpr ?_) h6
    push_cast
    have h7 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1)
    have h8 : (Fintype.card ((Fin i × Fin (2 * T)) ⊕ Fin (indexSize P)) : ℝ) ≤ P * (2 * T) + indexSize P := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _
    have h9 : (Fintype.card V : ℝ) ≤ P := by exact_mod_cast hV
    gcongr
  refine (h5.mono hb hb (by simp)).congr fun x => ?_
  rw [evoAt, smul_smul]
  congr 2
  push_cast
  ring

/-- **Sums of terms** with polynomial cost: the Hamiltonian of `F₁` without the neighborhood of a label. -/
theorem ham_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (ι : Type v) [Fintype ι] [DecidableEq ι] (h : ι → Op V q) (nb : ι → Finset ι) (F₁ : Finset ι) (b : ℝ)
    (P D : ℕ) (o : Option ι), 1 ≤ P → Fintype.card V ≤ P → Fintype.card ι ≤ P → D ≤ P → b ≤ P →
    (∀ Y, HasBlock D D b (h Y)) →
    HasBlock (C * (P + 1) ^ K) (C * (P + 1) ^ K) (2 * P ^ 2) (ham h F₁ - around h nb F₁ o) := by
  obtain ⟨C, K, hC⟩ := HasBlock.sum_poly.{u, v} q hq
  have key : PolyBound (id : ℕ → ℕ) fun P => C * (P + P + P * P + 1) ^ K := by
    have h1 : PolyBound (id : ℕ → ℕ) fun P => P := .of_le fun P => le_rfl
    exact (PolyBound.const C).mul ((((h1.add h1).add (h1.mul h1)).add (.const 1)).pow K)
  obtain ⟨C', K', key⟩ := key
  refine ⟨C', K', fun V _ _ ι _ _ h nb F₁ b P D o hP hV hι hD hb hh => ?_⟩
  classical
  let N : Finset ι := o.elim ∅ (nbrs nb F₁)
  have e1 : around h nb F₁ o = ∑ i ∈ N, h i := by
    rcases o with _ | Z
    · rfl
    · rfl
  let c : ι → ℂ := fun i => (if i ∈ F₁ then 1 else 0) - if i ∈ N then 1 else 0
  have e2 : ham h F₁ - around h nb F₁ o = ∑ i, c i • h i := by
    simp only [c, sub_smul, ite_smul, one_smul, zero_smul, sum_sub_distrib, sum_ite_mem, univ_inter]
    rw [e1, ham]
  have hc (i : ι) : ‖c i‖ ≤ 2 := by
    simp only [c]
    refine (norm_sub_le _ _).trans ?_
    have e (p : Prop) [Decidable p] : ‖(if p then 1 else 0 : ℂ)‖ ≤ 1 := by
      split_ifs
      · exact norm_one.le
      · rw [norm_zero]; exact zero_le_one
    linarith [e (i ∈ F₁), e (i ∈ N)]
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have h1 := hC V ι (fun _ => D) (fun _ => b) h c (2 * P ^ 2) hh (by positivity) (by
    calc ∑ i, ‖c i‖ * b ≤ ∑ _i : ι, 2 * (P : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          have := (hh i).pos
          exact mul_le_mul (hc i) hb this.le zero_le_two
      _ = Fintype.card ι * (2 * P) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ P * (2 * P) := by gcongr
      _ = 2 * P ^ 2 := by ring)
  rw [← e2, sum_const, card_univ, smul_eq_mul] at h1
  have h2 : C * (Fintype.card V + Fintype.card ι + Fintype.card ι * D + 1) ^ K ≤ C' * (P + 1) ^ K' := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)) (key P)
    gcongr
  exact h1.mono h2 h2

/-- A labelled term has a block at the scale of the terms. -/
theorem term_block {V : Type u} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι : Type v}
    {h : ι → Op V q} {b : ℝ} {D : ℕ} (hb : 0 < b) (hh : ∀ Y, HasBlock D D b (h Y)) (o : Option ι) :
    HasBlock (D + synthDepth q 1 + 1) (D + synthDepth q 1 + 1) b (term h o) := by
  rcases o with _ | Z
  · have h1 := HasBlock.of_norm_le (V := V) (A := 0) (Z := ∅) hq
      ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩ hb (by rw [norm_zero]; exact hb.le)
    rw [card_empty, zero_add] at h1
    exact h1.mono (by omega) (by omega)
  · exact (hh Z).mono (by omega) (by omega)

/-- The digits of the gaps. -/
theorem digits_bound {P k : ℕ} {l δ : ℝ} (hP : 1 ≤ P) (hk : k ≤ P) (hδ : 0 < δ) (hδP : Real.log (1 / δ) ≤ P)
    (hl0 : 0 ≤ l) (hl : l ≤ 2 * P ^ 3) :
    k * ((1 + 8 * k) * l * (1 / 2) ^ (7 * P + 6) +
      2 * Real.exp (-((1 / 2) ^ (7 * P + 6) * 2 ^ (2 * (7 * P + 6))))) ≤ δ / 2 := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hk' : (k : ℝ) ≤ P := by exact_mod_cast hk
  have h1 := gap_error_le ((1 + 8 * k) * l) (7 * P + 6)
  have h2 : (P : ℝ) ≤ 2 ^ P := by exact_mod_cast (Nat.lt_two_pow_self (n := P)).le
  -- the error in terms of the digits
  have h3 : 1 / δ ≤ 2 ^ (2 * P) := by
    calc 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp P := Real.exp_le_exp.mpr hδP
      _ = Real.exp 1 ^ P := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 4 ^ P := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
      _ = 2 ^ (2 * P) := by rw [pow_mul]; norm_num
  have h4 : (k : ℝ) * ((1 + 8 * k) * l + 2) ≤ 20 * P ^ 5 := by
    have e1 : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ hP'
    calc (k : ℝ) * ((1 + 8 * k) * l + 2) ≤ P * ((P + 8 * P) * (2 * P ^ 3) + 2 * P ^ 4) := by
          gcongr
          linarith
      _ = 20 * P ^ 5 := by ring
  have h5 : (20 : ℝ) * P ^ 5 * 2 * 2 ^ (2 * P) ≤ 2 ^ (7 * P + 6) := by
    calc (20 : ℝ) * P ^ 5 * 2 * 2 ^ (2 * P) ≤ 20 * (2 ^ P) ^ 5 * 2 * 2 ^ (2 * P) := by gcongr
      _ = 40 * 2 ^ (7 * P) := by rw [← pow_mul]; ring
      _ ≤ 64 * 2 ^ (7 * P) := by gcongr; norm_num
      _ = 2 ^ (7 * P + 6) := by rw [pow_add]; norm_num; ring
  have hp : (0 : ℝ) < 2 ^ (7 * P + 6) := by positivity
  have h6 : 20 * (P : ℝ) ^ 5 * (1 / 2) ^ (7 * P + 6) ≤ δ / 2 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hp]
    have h7 : 1 ≤ δ * 2 ^ (2 * P) := by
      rwa [div_le_iff₀ hδ, mul_comm] at h3
    calc 20 * (P : ℝ) ^ 5 = 20 * (P : ℝ) ^ 5 * 1 := (mul_one _).symm
      _ ≤ 20 * (P : ℝ) ^ 5 * (δ * 2 ^ (2 * P)) := by gcongr
      _ = δ / 2 * (20 * P ^ 5 * 2 * 2 ^ (2 * P)) := by ring
      _ ≤ δ / 2 * 2 ^ (7 * P + 6) := by gcongr
  calc _ ≤ (k : ℝ) * (((1 + 8 * k) * l + 2) * (1 / 2) ^ (7 * P + 6)) := by gcongr
    _ = (k : ℝ) * ((1 + 8 * k) * l + 2) * (1 / 2) ^ (7 * P + 6) := by ring
    _ ≤ 20 * P ^ 5 * (1 / 2) ^ (7 * P + 6) := by gcongr
    _ ≤ δ / 2 := h6

end Words

/-- The cost of a block for the difference of two evolutions: polynomial in the strength `b`, the time `t`,
the number `n` of spins, terms and levels, and the logarithm of the error. -/
def lrCost (C K : ℕ) (b t δ : ℝ) (n : ℕ) : ℕ :=
  ⌈C * ((1 + b) * (1 + |t|) * (n + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊

open Words in
/-- **Lieb-Robinson words as blocks.** The statement of `Words.norm_diff_le` with circuits. Let the terms
`h Y` have blocks of cost `D` at the scale `b`, and let every term commute with all but `κ` terms. If the two
Hamiltonians agree up to the distance `k` from `Z`, then the difference of the two evolutions of `h Z` has a
block at the scale `2 b (2 κ b |t|)^k / k!`, up to the relative error `δ`. The cost is polynomial, and the
constants depend only on `q`. -/
theorem exists_diff_block (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V]
    [DecidableEq V] (ι : Type v) [Fintype ι] [DecidableEq ι] (h : ι → Op V q) (nb : ι → Finset ι)
    (F₁ F₂ : Finset ι) (b : ℝ) (κ D k : ℕ) (Z : ι) (t δ : ℝ), 1 ≤ κ → (∀ Y, (h Y).IsHermitian) →
    (∀ Y, HasBlock D D b (h Y)) → (∀ Y Y', Y' ∉ nb Y → Commute (h Y') (h Y)) → (∀ Y, (nb Y).card ≤ κ) →
    Words.Agree nb F₁ F₂ k Z → t ≠ 0 → 0 < δ → δ ≤ 1 →
    ∃ S : Op V q, HasBlock (lrCost C K b t δ (Fintype.card V + Fintype.card ι + D + k))
      (lrCost C K b t δ (Fintype.card V + Fintype.card ι + D + k))
      (2 * b * (2 * κ * b * |t|) ^ k / k.factorial) S ∧
      ‖S - Words.diff h F₁ F₂ Z t‖ ≤ 2 * b * (2 * κ * b * |t|) ^ k / k.factorial * δ := by
  obtain ⟨Ca, Ka, ha⟩ := ham_poly.{u, v} q hq
  obtain ⟨Cl, Kl, hl⟩ := label_poly.{u} q
  obtain ⟨Ce, Ke, he⟩ := evoAt_poly.{u} q hq
  -- all costs as functions of one number `P`
  let fS : ℕ → ℕ := fun P => Ca * (P + 1) ^ Ka
  let fQ : ℕ → ℕ := fun P => 2 * P ^ 3 + 2 * P + 5
  let fT : ℕ → ℕ := fun P => 7 * P + 6
  let fE : ℕ → ℕ := fun P =>
    Ce * (P + fS P + fT P + fQ P + 1) ^ Ke + Cl * (P + (P + synthDepth q 1 + 1) + 1) ^ Kl
  let fN : ℕ → ℕ := fun P => P + (P * (2 * fT P) + indexSize P + indexSize P) + 3 * fE P
  have key : PolyBound (id : ℕ → ℕ) fun P =>
      wordDepth q (indexSize P) P (fN P) (fE P) + wordWork (indexSize P) P (2 * fT P) (fE P) := by
    have p1 : PolyBound (id : ℕ → ℕ) fun P => P := .of_le fun P => le_rfl
    have pS : PolyBound (id : ℕ → ℕ) fS := (PolyBound.const Ca).mul ((p1.add (.const 1)).pow Ka)
    have pQ : PolyBound (id : ℕ → ℕ) fQ :=
      (((PolyBound.const 2).mul (p1.pow 3)).add ((PolyBound.const 2).mul p1)).add (.const 5)
    have pT : PolyBound (id : ℕ → ℕ) fT := ((PolyBound.const 7).mul p1).add (.const 6)
    have pE : PolyBound (id : ℕ → ℕ) fE :=
      ((PolyBound.const Ce).mul (((((p1.add pS).add pT).add pQ).add (.const 1)).pow Ke)).add
        ((PolyBound.const Cl).mul (((p1.add ((p1.add (.const _)).add (.const 1))).add (.const 1)).pow Kl))
    have pm := p1.indexSize
    have pK := (PolyBound.const (s := (id : ℕ → ℕ)) 2).mul pT
    have pN : PolyBound (id : ℕ → ℕ) fN :=
      (p1.add (((p1.mul pK).add pm).add pm)).add ((PolyBound.const 3).mul pE)
    have p2 : PolyBound (id : ℕ → ℕ) fun P => stepDepth q (indexSize P) (indexSize P + 1) :=
      (((PolyBound.const 2).mul ((p1.synthDepth q 0).mul (p1.synthDepth q 3))).add
        (.const 2)).mono fun P => by
        rw [stepDepth, synthDepth, synthDepth, synthDepth, ← pow_add]
        exact le_rfl
    have p3 : PolyBound (id : ℕ → ℕ) fun P => sumDepth q 2 (fN P) (6 * fE P) :=
      (PolyBound.const _).add (((PolyBound.const 6).mul pE).mul ((pN.add (.const 1)).mul (.const _)))
    have p4 : PolyBound (id : ℕ → ℕ) fun P => switchDepth q (fN P) (3 * fE P) :=
      ((PolyBound.const q).mul ((PolyBound.const 3).mul pE)).mul ((pN.add (.const 1)).mul (.const _))
    exact ((p3.add (p1.mul ((((PolyBound.const 8).mul pE).add ((PolyBound.const 2).mul p4)).add p2))).add
      (.const 3)).add (pm.add ((((PolyBound.const 3).mul pE).add (.const 2)).add
        (p1.mul (((PolyBound.const 14).mul pE).add ((pK.add pm).add (.const 3))))))
  obtain ⟨C, K, key⟩ := key
  refine ⟨C * 3 ^ K, K, fun V _ _ ι _ _ h nb F₁ F₂ b κ D k Z t δ hκ hh hD hnb hcard hZ ht hδ hδ1 => ?_⟩
  have hb0 : 0 < b := (hD Z).pos
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1)
  set n := Fintype.card V + Fintype.card ι + D + k with hn
  set M : ℝ := (1 + b) * (1 + |t|) * (n + 1) * (1 + Real.log (1 / δ)) with hM
  have hb1 : 1 ≤ 1 + b := by linarith
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd1 : 1 ≤ 1 + Real.log (1 / δ) := by linarith
  -- one number that bounds all parameters
  set P := ⌈M⌉₊ with hP
  have hMP : M ≤ P := Nat.le_ceil M
  have hbt : 1 ≤ (1 + b) * (1 + |t|) := one_le_mul_of_one_le_of_one_le hb1 ht1
  have hbtn : 1 ≤ (1 + b) * (1 + |t|) * (n + 1) := one_le_mul_of_one_le_of_one_le hbt hn1
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hbtn hd1
  have hP1 : 1 ≤ P := by exact_mod_cast hM1.trans hMP
  have hP1' : (1 : ℝ) ≤ P := hM1.trans hMP
  have hbtnM : (1 + b) * (1 + |t|) * (n + 1) ≤ M := le_mul_of_one_le_right (by positivity) hd1
  have hbtM : (1 + b) * (1 + |t|) ≤ M := (le_mul_of_one_le_right (by positivity) hn1).trans hbtnM
  have hbP : b ≤ P := by linarith [(le_mul_of_one_le_right (by positivity) ht1).trans hbtM]
  have htP : |t| ≤ P := by linarith [(le_mul_of_one_le_left (by positivity) hb1).trans hbtM]
  have hnP' : (n : ℝ) ≤ P := by linarith [(le_mul_of_one_le_left (by positivity) hbt).trans hbtnM]
  have hnP : n ≤ P := by exact_mod_cast hnP'
  have hlogP : Real.log (1 / δ) ≤ P := by
    have := le_mul_of_one_le_left (b := 1 + Real.log (1 / δ)) (by linarith) hbtn
    linarith
  have hVP : Fintype.card V ≤ P := by omega
  have hιP : Fintype.card ι ≤ P := by omega
  have hDP : D ≤ P := by omega
  have hkP : k ≤ P := by omega
  have hkP' : (k : ℝ) ≤ P := by exact_mod_cast hkP
  -- the labels
  obtain ⟨enc⟩ : Nonempty (ι ↪ Word (Fin (indexSize P)) q) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have := indexSize_spec P
    exact (by omega : Fintype.card ι ≤ 2 ^ indexSize P).trans (Nat.pow_le_pow_left hq _))
  -- the errors
  set δ' : ℝ := δ / (28 * (k + 1)) with hδ'
  have hk1 : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 := (div_le_self hδ.le (by linarith)).trans hδ1
  have hQ1 : 1 + 2 * (P : ℝ) ^ 2 * |t| ≤ (fQ P : ℕ) := by
    simp only [fQ]; push_cast
    have : 2 * (P : ℝ) ^ 2 * |t| ≤ 2 * (P : ℝ) ^ 2 * P := by gcongr
    nlinarith
  have hQ2 : 1 + Real.log (1 / δ') ≤ (fQ P : ℕ) := by
    have e1 : 1 / δ' = 28 * (k + 1) * (1 / δ) := by rw [hδ']; field_simp
    have e2 : Real.log 28 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have e3 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e3]
      calc (28 : ℝ) ≤ 2.7 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := by gcongr; linarith [Real.exp_one_gt_d9]
    have e4 : Real.log (k + 1) ≤ k := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)
      linarith
    rw [e1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    simp only [fQ]; push_cast
    have : 0 ≤ 2 * (P : ℝ) ^ 3 := by positivity
    linarith
  -- the blocks
  have hκs : (0 : ℝ) < (1 / 2) ^ fT P := by positivity
  have hE1 : Ce * (P + fS P + fT P + fQ P + 1) ^ Ke ≤ fE P := Nat.le_add_right _ _
  have hE2 : Cl * (P + (P + synthDepth q 1 + 1) + 1) ^ Kl ≤ fE P := Nat.le_add_left _ _
  have hS₁ (o : Option ι) : HasBlock (fS P) (fS P) (2 * (P : ℝ) ^ 2) (ham h F₁ - around h nb F₁ o) :=
    ha V ι h nb F₁ b P D o hP1 hVP hιP hDP hbP hD
  have hS₁' : HasBlock (fS P) (fS P) (2 * (P : ℝ) ^ 2) (ham h F₁) := by
    have := hS₁ none; rwa [around, sub_zero] at this
  have hS₂ : HasBlock (fS P) (fS P) (2 * (P : ℝ) ^ 2) (ham h F₂) := by
    have := ha V ι h nb F₂ b P D none hP1 hVP hιP hDP hbP hD; rwa [around, sub_zero] at this
  have hev (A : Word (Fin (indexSize P)) q → Op V q) (hA : ∀ c, (A c).IsHermitian)
      (hS : ∀ c, HasBlock (fS P) (fS P) (2 * (P : ℝ) ^ 2) (A c)) (i : ℕ) (hi : i ≤ k) :
      HasFamily (fE P) (fE P) 1 δ' (evoAt (j := i) (K := 2 * fT P) t ((1 / 2) ^ fT P) A) :=
    (he V P (fS P) (fT P) (fQ P) i _ t δ' _ A hVP (hi.trans hkP) hκs.le hA hS hδ'0 hδ'1 hQ1 hQ2).mono hE1 hE1
      le_rfl
  have hT : HasFamily (fE P) (fE P) b 0 fun c : Word (Fin (indexSize P)) q =>
      Words.term h (Function.partialInv enc c) :=
    (hl V P (P + synthDepth q 1 + 1) b _ hVP fun c =>
      (term_block hq hb0 hD _).mono (by omega) (by omega)).mono hE2 hE2 le_rfl
  obtain ⟨S, hS, hSn⟩ := exists_diff_block_of_families (N := fN P) (E := fE P) (K := 2 * fT P)
    (κ := (1 / 2) ^ fT P) (δ := δ') (m := indexSize P) hq hκ hκs hb0 ht enc hh (fun Y => (hD Y).norm_le)
    hnb hcard hZ hT (hev _ (fun _ => ham_isHermitian hh F₁) fun _ => hS₁')
    (hev _ (fun _ => ham_isHermitian hh F₂) fun _ => hS₂)
    (hev _ (fun _ => (ham_isHermitian hh F₁).sub (around_isHermitian hh _)) fun _ => hS₁ _) (by
      have := Nat.mul_le_mul_right (2 * fT P) hkP
      simp only [fN]; omega)
  -- the costs
  have hcost : wordDepth q (indexSize P) k (fN P) (fE P) + wordWork (indexSize P) k (2 * fT P) (fE P) ≤
      lrCost (C * 3 ^ K) K b t δ n := by
    have h1 : wordDepth q (indexSize P) k (fN P) (fE P) + wordWork (indexSize P) k (2 * fT P) (fE P) ≤
        C * (P + 1) ^ K := by
      refine le_trans ?_ (key P)
      dsimp only
      unfold wordDepth wordWork
      gcongr
    have h2 : ((C * (P + 1) ^ K : ℕ) : ℝ) ≤ ((C * 3 ^ K : ℕ) : ℝ) * M ^ K := by
      push_cast
      rw [mul_assoc, ← mul_pow]
      have h3 : (P : ℝ) < M + 1 := Nat.ceil_lt_add_one (by linarith)
      gcongr
      linarith
    exact h1.trans (by exact_mod_cast h2.trans (Nat.le_ceil _))
  refine ⟨S, hS.mono ((Nat.le_add_right _ _).trans hcost) ((Nat.le_add_left _ _).trans hcost), hSn.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : 2 * (Fintype.card ι : ℝ) * b * |t| ≤ 2 * P ^ 3 := by
    have : (Fintype.card ι : ℝ) ≤ P := by exact_mod_cast hιP
    calc 2 * (Fintype.card ι : ℝ) * b * |t| ≤ 2 * P * P * P := by gcongr
      _ = _ := by ring
  have h2 := digits_bound hP1 hkP hδ hlogP (by positivity) h1
  have h3 : 2 * δ' + k * (12 * δ') ≤ δ / 2 := by
    have e : 2 * δ' + k * (12 * δ') = δ * ((2 + 12 * k) / (28 * (k + 1))) := by rw [hδ']; ring
    have e2 : (2 + 12 * (k : ℝ)) / (28 * (k + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [e]
    calc _ ≤ δ * (1 / 2) := by gcongr
      _ = _ := by ring
  calc _ = 2 * δ' + k * (12 * δ') + k * ((1 + 8 * k) * (2 * Fintype.card ι * b * |t|) *
        (1 / 2) ^ (7 * P + 6) + 2 * Real.exp (-((1 / 2) ^ (7 * P + 6) * 2 ^ (2 * (7 * P + 6))))) := by
        rw [mul_add, add_assoc]
    _ ≤ δ / 2 + δ / 2 := add_le_add h3 h2
    _ = δ := add_halves δ

end GibbsDepth
