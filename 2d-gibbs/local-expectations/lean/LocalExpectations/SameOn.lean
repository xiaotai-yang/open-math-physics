import GibbsDepth.MeshTransport

/-!
# Operators that act in the same way on a region

A gate of the branch vector may depend only on the data near its place, so that a program can read it from a
table. But the gates are defined with global operators, for instance as `X F X⁻¹` with the amplitude of the
whole torus. This file contains the calculus which shows that such expressions are local.

* `SameOn X X' W W'`: the operators `X` and `X'` have a common left factor in the set `W'`, up to operators
  off the set `W` on the right. Then `X F X⁻¹ = X' F X'⁻¹` for every operator `F` on `W`, `SameOn.conj`, and
  `X` and `X'` have the same factors on `W`, `SameOn.isFactor_iff`.
* `SameOn.mul`: products. The last factor acts first and enlarges the set.
* `SameOn.of_list`: ordered lists of gates. Only the gates in the region that is reached from `W` matter.
  `SameOn.of_cprod`, `sameOn_of_sets`, `sameOn_of_subtypes`: commuting operators on disjoint regions. Only the
  regions that meet `W` matter. `SameOn.of_root`: Gibbs roots.
* `sameOn_tiltAmp`: the oriented amplitudes of two Hamiltonians act in the same way on `W` if the Hamiltonians
  have the same terms in a neighborhood of `W`.
* `IsFactor S Z f`: the operator `S` is `f` on the set `Z` times an operator off `Z`. `IsFactor.eq_smul`: two
  such factors differ only by a number.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly GibbsDepth.LineLists GibbsDepth.OrientedBase
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

/-! ### Operators that act in the same way on a region -/

/-- **`X` and `X'` act in the same way on `W`**: they have a common left factor in `W'`, up to operators off
`W` on the right. Then the similarities by `X` and by `X'` agree for operators on `W`. -/
def SameOn {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (X X' : Op V q) (W W' : Finset V) : Prop :=
  ∃ Y R R' : Op V q, X = Y * R ∧ X' = Y * R' ∧ SupportedOn W' Y ∧ IsUnit Y ∧
    SupportedOn Wᶜ R ∧ IsUnit R ∧ SupportedOn Wᶜ R' ∧ IsUnit R'

/-- `f` is a factor of `S` on the set `Z`. -/
def IsFactor {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (S : Op V q) (Z : Finset V) (f : Op V q) :
    Prop :=
  SupportedOn Z f ∧ IsUnit f ∧ ∃ r, SupportedOn Zᶜ r ∧ IsUnit r ∧ S = f * r

namespace BranchLayers
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {A : Op V q}

theorem mul_inv_of_isUnit (h : IsUnit A) : A * A⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)

theorem inv_mul_of_isUnit (h : IsUnit A) : A⁻¹ * A = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h)

theorem isUnit_inv (h : IsUnit A) : IsUnit A⁻¹ :=
  ⟨⟨A⁻¹, A, inv_mul_of_isUnit h, mul_inv_of_isUnit h⟩, rfl⟩

omit [Fintype V] in
/-- A region that is reached is not empty. -/
theorem nonempty_of_mem_reached {ι : Type*} {S : ι → Finset V} {l : List ι} {Z : Finset V} {i : ι}
    (h : i ∈ reached S (fun _ => False) l Z) : (S i).Nonempty := by
  induction l generalizing Z with
  | nil => exact absurd h List.not_mem_nil
  | cons j l ih =>
    by_cases hj : False ∨ ¬ Disjoint (S j) Z
    · rw [reached_cons_of_pos hj] at h
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp (hj.resolve_left id)
        exact ⟨x, hx⟩
      · exact ih h
    · rw [reached_cons_of_neg hj] at h
      exact ih h

end BranchLayers
open BranchLayers

section SameOn
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {X X' X₁ X₁' X₂ X₂' F S S' f f' : Op V q}
  {W W' W₁ W₂ Z : Finset V}

theorem SameOn.mono (h : SameOn X X' W W') (hW : W₁ ⊆ W) (hW' : W' ⊆ W₂) : SameOn X X' W₁ W₂ := by
  obtain ⟨Y, R, R', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  exact ⟨Y, R, R', h₁, h₂, h₃.mono hW', h₄, h₅.mono (compl_subset_compl.mpr hW), h₆,
    h₇.mono (compl_subset_compl.mpr hW), h₈⟩

theorem SameOn.symm (h : SameOn X X' W W') : SameOn X' X W W' := by
  obtain ⟨Y, R, R', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  exact ⟨Y, R', R, h₂, h₁, h₃, h₄, h₇, h₈, h₅, h₆⟩

/-- **Products.** The last factor acts first. -/
theorem SameOn.mul (h₁ : SameOn X₁ X₁' W₁ W₂) (h₂ : SameOn X₂ X₂' W W₁) (hW : W ⊆ W₁) (hW₁ : W₁ ⊆ W₂) :
    SameOn (X₁ * X₂) (X₁' * X₂') W W₂ := by
  obtain ⟨Y₁, R₁, R₁', a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := h₁
  obtain ⟨Y₂, R₂, R₂', b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := h₂
  have key : ∀ {R T : Op V q}, SupportedOn W₁ᶜ R → Y₁ * R * (Y₂ * T) = Y₁ * Y₂ * (R * T) := fun {R T} hR => by
    calc Y₁ * R * (Y₂ * T) = Y₁ * (R * Y₂) * T := by simp only [Matrix.mul_assoc]
      _ = Y₁ * (Y₂ * R) * T := by rw [hR.mul_comm b₃ disjoint_compl_left]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hc : W₁ᶜ ⊆ Wᶜ := compl_subset_compl.mpr hW
  exact ⟨Y₁ * Y₂, R₁ * R₂, R₁' * R₂', by rw [a₁, b₁, key a₅], by rw [a₂, b₂, key a₇], a₃.mul (b₃.mono hW₁),
    a₄.mul b₄, (a₅.mono hc).mul b₅, a₆.mul b₆, (a₇.mono hc).mul b₇, a₈.mul b₈⟩

/-- The similarities agree for operators on `W`, and they lead to operators on `W'`. -/
theorem SameOn.conj (h : SameOn X X' W W') (hW : W ⊆ W') (hF : SupportedOn W F) :
    X * F * X⁻¹ = X' * F * X'⁻¹ ∧ SupportedOn W' (X * F * X⁻¹) := by
  obtain ⟨Y, R, R', h₁, h₂, h₃, -, h₅, h₆, h₇, h₈⟩ := h
  have key : ∀ {T : Op V q}, SupportedOn Wᶜ T → IsUnit T → Y * T * F * (Y * T)⁻¹ = Y * F * Y⁻¹ :=
    fun {T} hT hu => by
      rw [Matrix.mul_inv_rev]
      calc Y * T * F * (T⁻¹ * Y⁻¹) = Y * (T * F) * T⁻¹ * Y⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Y * (F * T) * T⁻¹ * Y⁻¹ := by rw [hT.mul_comm hF disjoint_compl_left]
        _ = Y * F * (T * T⁻¹) * Y⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [mul_inv_of_isUnit hu, Matrix.mul_one]
  rw [h₁, h₂, key h₅ h₆, key h₇ h₈]
  exact ⟨rfl, (h₃.mul (hF.mono hW)).mul h₃.inv⟩

theorem SameOn.isFactor_of (h : SameOn S S' Z W') (hf : IsFactor S Z f) : IsFactor S' Z f := by
  obtain ⟨Y, R, R', h₁, h₂, -, -, h₅, h₆, h₇, h₈⟩ := h
  obtain ⟨hf₁, hf₂, r, hr₁, hr₂, hr₃⟩ := hf
  refine ⟨hf₁, hf₂, r * R⁻¹ * R', (hr₁.mul h₅.inv).mul h₇, (hr₂.mul (isUnit_inv h₆)).mul h₈, ?_⟩
  have e : Y = f * (r * R⁻¹) := by
    calc Y = Y * (R * R⁻¹) := by rw [mul_inv_of_isUnit h₆, Matrix.mul_one]
      _ = Y * R * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h₁, hr₃]; simp only [Matrix.mul_assoc]
  rw [h₂, e]
  simp only [Matrix.mul_assoc]

/-- **The factors on `Z` agree.** -/
theorem SameOn.isFactor_iff (h : SameOn S S' Z W') : IsFactor S Z f ↔ IsFactor S' Z f :=
  ⟨h.isFactor_of, h.symm.isFactor_of⟩

/-- **Two factors on `Z` differ by a number.** -/
theorem IsFactor.eq_smul [NeZero q] (hf : IsFactor S Z f) (hf' : IsFactor S Z f') :
    ∃ c : ℂ, c ≠ 0 ∧ f = c • f' := by
  obtain ⟨hf₁, hf₂, r, hr₁, hr₂, hr₃⟩ := hf
  obtain ⟨hf₁', hf₂', r', hr₁', hr₂', hr₃'⟩ := hf'
  have e : f'⁻¹ * f = r' * r⁻¹ := by
    calc f'⁻¹ * f = f'⁻¹ * f * (r * r⁻¹) := by rw [mul_inv_of_isUnit hr₂, Matrix.mul_one]
      _ = f'⁻¹ * (f * r) * r⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (f'⁻¹ * f') * r' * r⁻¹ := by rw [← hr₃, hr₃']; simp only [Matrix.mul_assoc]
      _ = _ := by rw [inv_mul_of_isUnit hf₂', Matrix.one_mul]
  have h₁ : SupportedOn ∅ (f'⁻¹ * f) := by
    have h₂ : SupportedOn Zᶜ (f'⁻¹ * f) := e ▸ hr₁'.mul hr₁.inv
    have h₃ := (hf₁'.inv.mul hf₁).inter h₂
    rwa [inter_compl] at h₃
  obtain ⟨c, hc⟩ : ∃ c : ℂ, f'⁻¹ * f = c • 1 := ⟨_, h₁.eq_smul_one⟩
  have h₂ : f = c • f' := by
    calc f = f' * (f'⁻¹ * f) := by
          rw [← Matrix.mul_assoc, mul_inv_of_isUnit hf₂', Matrix.one_mul]
      _ = _ := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨c, fun h₀ => ?_, h₂⟩
  rw [h₀, zero_smul] at h₂
  rw [h₂] at hf₂
  exact not_isUnit_zero hf₂

/-- **Lists of gates.** Only the gates in the region reached from `W` matter. The list is read from its last
gate. -/
theorem SameOn.of_list {ι : Type*} {l : List ι} {g g' : ι → Gate V q} {S : ι → Finset V}
    (hS : ∀ i ∈ l, (g i).supp ⊆ S i) (hS' : ∀ i ∈ l, (g' i).supp ⊆ S i) (hW : reachOf S l.reverse W ⊆ W')
    (h : ∀ i ∈ l, S i ⊆ W' → (S i).Nonempty → (g i).op = (g' i).op) :
    SameOn (gprod (l.map g)) (gprod (l.map g')) W W' := by
  have h₁ : W ∪ suppUnion S (reachedRev S (fun _ => False) l W) ⊆ W' := by
    rw [reachedRev, suppUnion_reverse]; exact hW
  have h₂ : ∀ i ∈ reachedRev S (fun _ => False) l W, i ∈ l ∧ S i ⊆ W' ∧ (S i).Nonempty := fun i hi =>
    ⟨(reachedRev_sublist _ _ _ _).subset hi, (subset_suppUnion hi).trans (subset_union_right.trans h₁),
      nonempty_of_mem_reached (List.mem_reverse.mp hi)⟩
  have hoff : ∀ {k : ι → Gate V q}, (∀ i ∈ l, (k i).supp ⊆ S i) →
      SupportedOn Wᶜ (gprod ((unreachedRev S (fun _ => False) l W).map k)) := fun {k} hk =>
    supportedOn_gprod fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact (hk i ((unreachedRev_sublist _ _ _ _).subset hi)).trans
        (subset_compl_iff_disjoint_right.mpr (of_mem_unreachedRev hi).2)
  refine ⟨gprod ((reachedRev S (fun _ => False) l W).map g), _, _,
    gprod_eq_reachedRev_mul_unreachedRev (fun _ => False) hS W, ?_, supportedOn_gprod fun k hk => ?_,
    isUnit_gprod _, hoff hS, isUnit_gprod _, hoff hS', isUnit_gprod _⟩
  · rw [gprod_eq_reachedRev_mul_unreachedRev (fun _ => False) hS' W]
    exact congrArg (· * _) (gprod_map_congr fun i hi => (h i (h₂ i hi).1 (h₂ i hi).2.1 (h₂ i hi).2.2).symm)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    exact (hS i (h₂ i hi).1).trans (h₂ i hi).2.1

/-- **Commuting operators on disjoint regions.** Only the regions that meet `W` matter. The two families may
have different regions elsewhere. -/
theorem SameOn.of_cprod {I : Type*} [Fintype I] {Z Z' : I → Finset V}
    (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) (hZ' : ∀ i j, i ≠ j → Disjoint (Z' i) (Z' j))
    {f f' : I → Op V q} (hf : ∀ i, SupportedOn (Z i) (f i)) (hf' : ∀ i, SupportedOn (Z' i) (f' i))
    (hu : ∀ i, IsUnit (f i)) (hu' : ∀ i, IsUnit (f' i))
    (h : ∀ i, ¬ Disjoint (Z i) W ∨ ¬ Disjoint (Z' i) W → Z i = Z' i ∧ Z i ⊆ W' ∧ f i = f' i) :
    SameOn (cprod univ f) (cprod univ f') W W' := by
  classical
  set s : Finset I := {i | ¬ Disjoint (Z i) W} with hs
  have hs₁ : ∀ i ∈ s, Z i = Z' i ∧ Z i ⊆ W' ∧ f i = f' i := fun i hi => h i (.inl (mem_filter.mp hi).2)
  have hs₂ : ∀ i ∉ s, Disjoint (Z i) W ∧ Disjoint (Z' i) W := fun i hi => by
    have h₁ : Disjoint (Z i) W := not_not.mp fun h' => hi (mem_filter.mpr ⟨mem_univ i, h'⟩)
    exact ⟨h₁, not_not.mp fun h' => h' ((h i (.inr h')).1 ▸ h₁)⟩
  have key : ∀ {Y : I → Finset V} {k : I → Op V q}, (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) →
      (∀ i, SupportedOn (Y i) (k i)) → cprod univ k = cprod s k * cprod sᶜ k := fun {Y k} hY hk => by
    rw [cprod_univ_eq s (commute_of_supp hY hk hk)]
    exact (commute_cprod_cprod fun i hi j hj => commute_of_supp hY hk hk i j fun e =>
      mem_compl.mp hi (e ▸ hj)).eq
  have e : cprod s f = cprod s f' := cprod_congr fun i hi => (hs₁ i hi).2.2
  refine ⟨cprod s f, cprod sᶜ f, cprod sᶜ f', key hZ hf, by rw [e]; exact key hZ' hf',
    supportedOn_cprod fun i hi => (hf i).mono (hs₁ i hi).2.1, isUnit_cprod fun i _ => hu i,
    supportedOn_cprod fun i hi => (hf i).mono
      (subset_compl_iff_disjoint_right.mpr (hs₂ i (mem_compl.mp hi)).1),
    isUnit_cprod fun i _ => hu i,
    supportedOn_cprod fun i hi => (hf' i).mono
      (subset_compl_iff_disjoint_right.mpr (hs₂ i (mem_compl.mp hi)).2),
    isUnit_cprod fun i _ => hu' i⟩

end SameOn

namespace BranchLayers

/-! ### Ordered products over all places -/

section Places
variable {I J M : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Monoid M]

/-- A product over a larger index set, with the factor one at the new places. -/
theorem cprod_univ_of_injective {e : I → J} (he : Function.Injective e) {F : J → M}
    (hc : ∀ i j, i ≠ j → Commute (F i) (F j)) (h : ∀ j, (∀ i, e i ≠ j) → F j = 1) :
    cprod univ F = cprod univ fun i => F (e i) := by
  have h₁ : cprod (univ.image e)ᶜ F = 1 := by
    rw [cprod_congr (g := fun _ => 1) fun j hj => h j fun i hi =>
      mem_compl.mp hj (mem_image.mpr ⟨i, mem_univ i, hi⟩), cprod_one]
  rw [cprod_univ_eq (univ.image e) hc, h₁, one_mul,
    cprod_eq_prod (L := (univ : Finset I).toList.map e) ((nodup_toList _).map he) (fun j => by simp) hc,
    List.map_map]
  rfl

theorem cprod_univ_ite {s : Finset I} {f : I → M} (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) :
    cprod univ (fun i => if i ∈ s then f i else 1) = cprod s f := by
  have hc' : ∀ i j, i ≠ j → Commute (if i ∈ s then f i else 1) (if j ∈ s then f j else 1) := fun i j h => by
    split_ifs
    exacts [hc i j h, Commute.one_right _, Commute.one_left _, Commute.one_left _]
  rw [cprod_univ_eq s hc', cprod_congr (s := sᶜ) (g := fun _ => 1) fun i hi => if_neg (mem_compl.mp hi),
    cprod_one, one_mul]
  exact cprod_congr fun i hi => if_pos hi

end Places

/-! ### Rows of operators at the places of the mesh -/

section RowsOfPlaces
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  {W W' : Finset V}

/-- Two products over subsets of the same index set. -/
theorem sameOn_of_sets {Z : J → Finset V} (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) {s s' : Finset J}
    {f f' : J → Op V q} (hf : ∀ j, SupportedOn (Z j) (f j)) (hf' : ∀ j, SupportedOn (Z j) (f' j))
    (hu : ∀ j ∈ s, IsUnit (f j)) (hu' : ∀ j ∈ s', IsUnit (f' j))
    (h : ∀ j, ¬ Disjoint (Z j) W → Z j ⊆ W' ∧ (j ∈ s ↔ j ∈ s') ∧ f j = f' j) :
    SameOn (cprod s f) (cprod s' f') W W' := by
  rw [← cprod_univ_ite (commute_of_supp hZ hf hf), ← cprod_univ_ite (commute_of_supp hZ hf' hf')]
  refine SameOn.of_cprod hZ hZ (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) fun j hj => ?_
  · dsimp only; split_ifs
    exacts [hf j, SupportedOn.one _]
  · dsimp only; split_ifs
    exacts [hf' j, SupportedOn.one _]
  · dsimp only; split_ifs with h₁
    exacts [hu j h₁, isUnit_one]
  · dsimp only; split_ifs with h₁
    exacts [hu' j h₁, isUnit_one]
  · obtain ⟨h₁, h₂, h₃⟩ := h j (hj.elim id id)
    refine ⟨rfl, h₁, ?_⟩
    dsimp only
    rw [h₃]
    exact if_congr h₂ rfl rfl

/-- Two products over two parts of the same index set, for instance over the tested edges for two outcomes of
the first pass. -/
theorem sameOn_of_subtypes {p p' : J → Prop} [DecidablePred p] [DecidablePred p'] {Z : {j // p j} → Finset V}
    {Z' : {j // p' j} → Finset V} (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j))
    (hZ' : ∀ i j, i ≠ j → Disjoint (Z' i) (Z' j)) {s : Finset {j // p j}} {s' : Finset {j // p' j}}
    {f : {j // p j} → Op V q} {f' : {j // p' j} → Op V q} (hf : ∀ j, SupportedOn (Z j) (f j))
    (hf' : ∀ j, SupportedOn (Z' j) (f' j)) (hu : ∀ j ∈ s, IsUnit (f j)) (hu' : ∀ j ∈ s', IsUnit (f' j))
    (h : ∀ j, ((∃ hj, ¬ Disjoint (Z ⟨j, hj⟩) W) ∨ ∃ hj, ¬ Disjoint (Z' ⟨j, hj⟩) W) → (p j ↔ p' j) ∧
      ∀ hj hj', Z ⟨j, hj⟩ = Z' ⟨j, hj'⟩ ∧ Z ⟨j, hj⟩ ⊆ W' ∧ (⟨j, hj⟩ ∈ s ↔ ⟨j, hj'⟩ ∈ s') ∧
        f ⟨j, hj⟩ = f' ⟨j, hj'⟩) : SameOn (cprod s f) (cprod s' f') W W' := by
  -- the products over all indices
  have key : ∀ {r : J → Prop} [DecidablePred r] {Y : {j // r j} → Finset V} {t : Finset {j // r j}}
      {k : {j // r j} → Op V q}, (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) → (∀ j, SupportedOn (Y j) (k j)) →
      (∀ j ∈ t, IsUnit (k j)) → ∃ (F : J → Op V q) (R : J → Finset V),
        F = (fun j => if hj : r j then if ⟨j, hj⟩ ∈ t then k ⟨j, hj⟩ else 1 else 1) ∧
        R = (fun j => if hj : r j then Y ⟨j, hj⟩ else ∅) ∧ (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
        (∀ j, SupportedOn (R j) (F j)) ∧ (∀ j, IsUnit (F j)) ∧ cprod t k = cprod univ F := by
    intro r _ Y t k hY hk hku
    have h₁ : ∀ i j, i ≠ j →
        Disjoint (if hj : r i then Y ⟨i, hj⟩ else ∅) (if hj : r j then Y ⟨j, hj⟩ else ∅) :=
      fun i j hij => by
        split_ifs with hi hj
        · exact hY _ _ fun e => hij (congrArg Subtype.val e)
        · exact disjoint_empty_right _
        · exact disjoint_empty_left _
        · exact disjoint_empty_left _
    have h₂ : ∀ j, SupportedOn (if hj : r j then Y ⟨j, hj⟩ else ∅)
        (if hj : r j then if ⟨j, hj⟩ ∈ t then k ⟨j, hj⟩ else 1 else 1) := fun j => by
      split_ifs with hj hjt
      exacts [hk _, SupportedOn.one _, SupportedOn.one _]
    refine ⟨_, _, rfl, rfl, h₁, h₂, fun j => ?_, ?_⟩
    · split_ifs with hj hjt
      exacts [hku _ hjt, isUnit_one, isUnit_one]
    · rw [cprod_univ_of_injective (e := Subtype.val) Subtype.val_injective (commute_of_supp h₁ h₂ h₂)
        fun j hj => dif_neg fun h => hj ⟨j, h⟩ rfl, ← cprod_univ_ite (commute_of_supp hY hk hk)]
      exact cprod_congr fun j _ => by rw [dif_pos j.2]
  obtain ⟨F, R, hF, hR, a₁, a₂, a₃, a₄⟩ := key hZ hf hu
  obtain ⟨F', R', hF', hR', b₁, b₂, b₃, b₄⟩ := key hZ' hf' hu'
  rw [a₄, b₄]
  refine SameOn.of_cprod a₁ b₁ a₂ b₂ a₃ b₃ fun j hj => ?_
  have hj' : (∃ hj, ¬ Disjoint (Z ⟨j, hj⟩) W) ∨ ∃ hj, ¬ Disjoint (Z' ⟨j, hj⟩) W := by
    refine hj.imp (fun h₁ => ?_) fun h₁ => ?_
    · by_cases h₂ : p j
      · rw [hR] at h₁; dsimp only at h₁; rw [dif_pos h₂] at h₁; exact ⟨h₂, h₁⟩
      · rw [hR] at h₁; dsimp only at h₁; rw [dif_neg h₂] at h₁; exact absurd (disjoint_empty_left _) h₁
    · by_cases h₂ : p' j
      · rw [hR'] at h₁; dsimp only at h₁; rw [dif_pos h₂] at h₁; exact ⟨h₂, h₁⟩
      · rw [hR'] at h₁; dsimp only at h₁; rw [dif_neg h₂] at h₁; exact absurd (disjoint_empty_left _) h₁
  obtain ⟨h₁, h₂⟩ := h j hj'
  have hp : p j := by
    rcases hj' with ⟨h₃, -⟩ | ⟨h₃, -⟩
    exacts [h₃, h₁.mpr h₃]
  obtain ⟨h₃, h₄, h₅, h₆⟩ := h₂ hp (h₁.mp hp)
  rw [hF, hF', hR, hR']
  dsimp only
  rw [dif_pos hp, dif_pos (h₁.mp hp), dif_pos hp, dif_pos (h₁.mp hp), h₆]
  exact ⟨h₃, h₄, if_congr h₅ rfl rfl⟩

end RowsOfPlaces

/-! ### The union of a set with all regions that meet it -/

section Closure
variable {L : ℕ} [NeZero L] {J : Type*} [Fintype J] {Z : J → Finset (Site L)} {W : Finset (Site L)} {ρ : ℕ}

/-- The set `W` together with all regions `Z j` that meet it. -/
def withRegions (Z : J → Finset (Site L)) (W : Finset (Site L)) : Finset (Site L) :=
  W ∪ ({j | ¬ Disjoint (Z j) W} : Finset J).biUnion Z

theorem subset_withRegions : W ⊆ withRegions Z W := subset_union_left

theorem region_subset_withRegions {j : J} (h : ¬ Disjoint (Z j) W) : Z j ⊆ withRegions Z W :=
  (subset_biUnion_of_mem Z (mem_filter.mpr ⟨mem_univ j, h⟩)).trans subset_union_right

/-- For disjoint regions the new set contains all regions that meet it. -/
theorem region_subset_of_meets (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) {j : J}
    (h : ¬ Disjoint (Z j) (withRegions Z W)) : Z j ⊆ withRegions Z W := by
  refine region_subset_withRegions fun h₁ => h (disjoint_union_right.mpr ⟨h₁,
    (disjoint_biUnion_right _ _ _).mpr fun i hi => ?_⟩)
  exact hZ j i fun e => (mem_filter.mp hi).2 (e ▸ h₁)

/-- Regions of diameter at most `ρ` lie in the `ρ`-neighborhood. -/
theorem withRegions_subset (hZ : ∀ j, DiamLE (Z j) ρ) : withRegions Z W ⊆ thicken W ρ := by
  refine union_subset (subset_thicken W ρ) (biUnion_subset.mpr fun j hj x hx => ?_)
  obtain ⟨y, hy, hyW⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
  exact mem_thicken.mpr ⟨y, hyW, hZ j x hx y hy⟩

end Closure

end BranchLayers

/-! ### The oriented amplitude -/

section Amplitude

/-- **A Gibbs root.** If every term lies in `W` or does not meet it, only the terms that meet `W` matter. -/
theorem SameOn.of_root {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {W : Finset V} {s : Finset ι}
    {k k' : ι → Op V q} {S : ι → Finset V} (hk : ∀ i ∈ s, SupportedOn (S i) (k i))
    (hk' : ∀ i ∈ s, SupportedOn (S i) (k' i)) (h : ∀ i ∈ s, ¬ Disjoint (S i) W → S i ⊆ W ∧ k i = k' i) :
    SameOn (gibbsRoot (∑ i ∈ s, k i)) (gibbsRoot (∑ i ∈ s, k' i)) W W := by
  classical
  have hW : ∀ {m : ι → Op V q}, (∀ i ∈ s, SupportedOn (S i) (m i)) →
      SupportedOn W (∑ i ∈ s with ¬ Disjoint (S i) W, m i) := fun {m} hm =>
    SupportedOn.sum fun i hi => by
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
      exact (hm i h₁).mono (h i h₁ h₂).1
  have hW' : ∀ {m : ι → Op V q}, (∀ i ∈ s, SupportedOn (S i) (m i)) →
      SupportedOn Wᶜ (∑ i ∈ s with ¬ ¬ Disjoint (S i) W, m i) := fun {m} hm =>
    SupportedOn.sum fun i hi => by
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
      exact (hm i h₁).mono (subset_compl_iff_disjoint_right.mpr (not_not.mp h₂))
  have key : ∀ {m : ι → Op V q}, (∀ i ∈ s, SupportedOn (S i) (m i)) → gibbsRoot (∑ i ∈ s, m i) =
      gibbsRoot (∑ i ∈ s with ¬ Disjoint (S i) W, m i) *
        gibbsRoot (∑ i ∈ s with ¬ ¬ Disjoint (S i) W, m i) := fun {m} hm => by
    rw [← Restoration.gibbsRoot_add ((hW hm).commute (hW' hm) disjoint_compl_right),
      sum_filter_add_sum_filter_not]
  have e : ∑ i ∈ s with ¬ Disjoint (S i) W, k i = ∑ i ∈ s with ¬ Disjoint (S i) W, k' i :=
    sum_congr rfl fun i hi => (h i (mem_filter.mp hi).1 (mem_filter.mp hi).2).2
  have hs : ∀ {Z : Finset V} {A : Op V q}, SupportedOn Z A →
      SupportedOn Z (gibbsRoot A) ∧ IsUnit (gibbsRoot A) :=
    fun {Z A} hA => by
      let g := Restoration.rootGate Z A hA
      exact ⟨g.supp_op, ⟨⟨g.op, g.inv, g.op_inv, g.inv_op⟩, rfl⟩⟩
  exact ⟨_, _, _, key hk, by rw [e]; exact key hk', (hs (hW hk)).1, (hs (hW hk)).2, (hs (hW' hk)).1,
    (hs (hW' hk)).2, (hs (hW' hk')).1, (hs (hW' hk')).2⟩

/-- **The oriented amplitude acts on `W` through the terms near `W`.** -/
theorem sameOn_tiltAmp {L r₀ q : ℕ} [NeZero L] {b : ℝ} (G : Scales L r₀) (H H' : Interaction L q r₀ b)
    (W : Finset (Site L)) (h : ∀ Z ⊆ thicken W G.zw, H.term Z = H'.term Z) :
    SameOn (G.tiltAmp H) (G.tiltAmp H') W (thicken W G.zw) := by
  -- the lengths, as in `OrientedBase.exists_moves_tiltAmp`
  have l₁ : G.side 0 ≤ G.M * G.s := by have := G.side_zero_succ_le; omega
  have l₂ : 10000 * (G.M * G.s) ≤ G.M ^ 2 * G.s := by
    have h := Nat.mul_le_mul_right (G.M * G.s) G.hM
    calc _ ≤ G.M * (G.M * G.s) := h
      _ = _ := by ring
  have e₁ : 768 * G.M ^ 2 * G.s = 768 * (G.M ^ 2 * G.s) := by ring
  have e₂ : G.zw = 1600 * (G.M ^ 2 * G.s) := by rw [Scales.zw]; ring
  set W₁ := thicken W (768 * G.M ^ 2 * G.s) with hW₁
  set W₂ : Finset (Site L) := {x | ∃ y ∈ W₁, G.idx 0 x = G.idx 0 y} with hW₂
  set W' := thicken W G.zw with hW'
  have s₁ : thicken W₁ (782 * G.side 0) ⊆ W' := (thicken_thicken_subset _ _ _).trans
    (thicken_mono Subset.rfl (by omega))
  have s₂ : W₂ ⊆ thicken W₁ (2 * G.side 0) := fun x hx => by
    obtain ⟨y, hy, h⟩ := (mem_filter_univ x).mp hx
    exact mem_thicken.mpr ⟨y, hy, G.dist_le_of_idx_eq h⟩
  have s₃ : W₂ ⊆ W' := s₂.trans ((thicken_mono Subset.rfl (by omega)).trans s₁)
  have s₄ : W₁ ⊆ W₂ := fun x hx => (mem_filter_univ x).mpr ⟨x, hx, rfl⟩
  have s₅ : thicken W₂ (388 * G.side 0) ⊆ W' := (thicken_mono s₂ le_rfl).trans
    ((thicken_thicken_subset _ _ _).trans ((thicken_mono Subset.rfl (by omega)).trans s₁))
  -- the gates of a rule in the region `W'` agree
  have hgate : ∀ (R : GateRule G.schedule q), ∀ Z ∈ G.order, R.Ω Z ⊆ W' →
      (R.gate (G.ops H) Z).op = (R.gate (G.ops H') Z).op := fun R Z hZ hΩ =>
    R.gate_congr (G.ops H') (G.ops H) Z hZ fun Y hY => h Y ((R.data_subset Z hZ Y hY).trans hΩ)
  -- the right gates
  have m₁ : SameOn (G.tiltRule.prod (G.ops H)) (G.tiltRule.prod (G.ops H')) W W₁ := by
    refine SameOn.of_list (S := G.patch) (fun Z hZ => ?_) (fun Z hZ => ?_)
      (G.reached_patch_subset (List.Sublist.refl _) W).2 fun Z hZ hs _ => ?_
    · exact (G.tiltRule.gate_supp (G.ops H) Z hZ).trans (G.tiltRule_region hZ).subset
    · exact (G.tiltRule.gate_supp (G.ops H') Z hZ).trans (G.tiltRule_region hZ).subset
    · exact hgate _ Z hZ ((G.tiltRule_region hZ).subset.trans (hs.trans (s₄.trans s₃)))
  -- the roots of the cells
  have m₂ : SameOn (G.ops H).S₀ (G.ops H').S₀ W₂ W₂ := by
    refine SameOn.of_root (s := G.schedule.root) (k := G.ops H) (k' := G.ops H') (S := id)
      (fun Z _ => H.support Z) (fun Z _ => H'.support Z) fun Z hZ hd => ?_
    obtain ⟨x, hx, hxW⟩ := not_disjoint_iff.mp hd
    obtain ⟨y, hy, h₂⟩ := (mem_filter_univ x).mp hxW
    have h₃ : G.Inside 0 Z := G.lev_le_iff.mp (G.mem_internal.mp hZ).le
    have h₄ : Z ⊆ W₂ := fun x' hx' => (mem_filter_univ x').mpr ⟨y, hy, (h₃ x' hx' x hx).trans h₂⟩
    exact ⟨h₄, h Z (h₄.trans s₃)⟩
  -- the left gates
  have m₃ : SameOn (((G.stepRule rapid_A).prod (G.ops H))ᴴ) (((G.stepRule rapid_A).prod (G.ops H'))ᴴ)
      W₂ W' := by
    rw [(MeshAmplitude.stepRule_isUnitary G q).prod_conjTranspose,
      (MeshAmplitude.stepRule_isUnitary G q).prod_conjTranspose]
    have e : ∀ g : Finset (Site L) → Gate (Site L) q,
        ginv (G.order.map g) = gprod (G.order.reverse.map fun i => (g i).symm) := fun g => by
      rw [gprod_map_symm, List.reverse_reverse]
    change SameOn (ginv (G.order.map ((G.stepRule rapid_A).gate (G.ops H))))
      (ginv (G.order.map ((G.stepRule rapid_A).gate (G.ops H')))) W₂ W'
    rw [e, e]
    refine SameOn.of_list (S := G.region 0)
      (fun Z hZ => (G.stepRule rapid_A).gate_supp (G.ops H) Z (List.mem_reverse.mp hZ))
      (fun Z hZ => (G.stepRule rapid_A).gate_supp (G.ops H') Z (List.mem_reverse.mp hZ)) ?_
      fun Z hZ hs _ => ?_
    · rw [List.reverse_reverse]
      exact (G.reached_region_subset (List.Sublist.refl _) W₂).1.trans s₅
    · exact Gate.inv_eq_of_op_eq (hgate _ Z (List.mem_reverse.mp hZ) hs)
  have s₀ : W ⊆ W₁ := subset_thicken _ _
  exact (m₃.mul m₂ Subset.rfl s₃).mul (m₁.mono Subset.rfl s₄) (s₀.trans s₄) s₃

end Amplitude

end LocalExpectations
