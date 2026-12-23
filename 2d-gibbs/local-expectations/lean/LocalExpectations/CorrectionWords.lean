import LocalExpectations.StepWords

/-!
# The corrections of the thermal list as word sums

A correction `corr j Z` is `N⁻¹ V_old⁻¹ V_new N`, where `V_old` and `V_new` are the steps of the term `Z` at
two comparison levels, and `N` is the product of the later steps. Every step is `1 + W` times a base step
(`StepWords.lean`), and the two compared steps have the same base step (`baseGen_common`). So all base steps
cancel up to conjugations of the word sums, and these map letters to letters.

* `prod_steps`, `conj_steps_words`: products of steps along a list, and one correction, in a general form.
* `spread_subset`, `hits_length_le`, `hits_norm_le`: from a patch the base steps of the later terms reach
  only a distance proportional to the side of the level `j₀`. The number of the steps that act is bounded,
  and the product of their norms is exponential in this side only.
* `corr_words`: one correction and its inverse. `corrBlock_words`: the product of the corrections in one
  block.
* `lengthLayers_eq`: the gates of `lengthLayers` are the adjoints of the blocks, at positions that do not
  depend on the input. `exists_label₂` gives the block of a gate in a given family.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

section Products

/-! ### Products of steps along a list -/

section Steps
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {𝒳 : Bits L} {κ : Type*} {S : κ → Finset (Site L)} {β : ℝ}
  {v vi : κ → 𝒳.Cfg → Op (Site L) q} (hG : LocalGates 𝒳 S β v vi) (W Wi : κ → 𝒳.Cfg → Op (Site L) q)

/-- The factors that remain when all base steps of the product `∏ W k * v k` are moved to the left. -/
def tailFactors : List κ → List (𝒳.Cfg → Op (Site L) q)
  | [] => []
  | k :: l => (fun x => ginv ((k :: l).map (hG.gate x)) * (W k x - 1) * gprod ((k :: l).map (hG.gate x))) ::
      tailFactors l

theorem length_tailFactors (l : List κ) : (tailFactors hG W l).length = l.length := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [tailFactors, List.length_cons, ih, List.length_cons]

theorem mem_tailFactors {f : 𝒳.Cfg → Op (Site L) q} {l : List κ} (hf : f ∈ tailFactors hG W l) :
    ∃ k s, (k :: s) <:+ l ∧
      f = fun x => ginv ((k :: s).map (hG.gate x)) * (W k x - 1) * gprod ((k :: s).map (hG.gate x)) := by
  induction l with
  | nil => simp [tailFactors] at hf
  | cons k l ih =>
    rw [tailFactors, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨k, l, List.suffix_refl _, rfl⟩
    · obtain ⟨k', s, h1, h2⟩ := ih hf
      exact ⟨k', s, h1.trans (List.suffix_cons k l), h2⟩

theorem one_add_conj (x : 𝒳.Cfg) (s : List κ) (B : Op (Site L) q) :
    1 + ginv (s.map (hG.gate x)) * (B - 1) * gprod (s.map (hG.gate x)) =
      ginv (s.map (hG.gate x)) * B * gprod (s.map (hG.gate x)) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ginv_mul_gprod]
  abel

/-- **The product of the steps** `W k * v k` along a list. -/
theorem prod_steps (x : 𝒳.Cfg) (l : List κ) : (l.map fun k => W k x * v k x).prod =
    gprod (l.map (hG.gate x)) * ((tailFactors hG W l).map fun f => 1 + f x).prod := by
  induction l with
  | nil => simp [tailFactors]
  | cons k l ih =>
    have e0 : ((tailFactors hG W (k :: l)).map fun f => 1 + f x).prod = ginv ((k :: l).map (hG.gate x)) *
      W k x *
        gprod ((k :: l).map (hG.gate x)) * ((tailFactors hG W l).map fun f => 1 + f x).prod := by
      rw [tailFactors, List.map_cons, List.prod_cons, one_add_conj]
    rw [e0, List.map_cons, List.prod_cons, ih, List.map_cons, gprod_cons, ginv_cons]
    have e : (hG.gate x k).op = v k x := rfl
    have e' : (hG.gate x k).inv = vi k x := rfl
    rw [e, e']
    have h1 := hG.op_inv k x
    have h2 := gprod_mul_ginv (l.map (hG.gate x))
    generalize ((tailFactors hG W l).map fun f => 1 + f x).prod = X
    generalize gprod (l.map (hG.gate x)) = P at *
    generalize ginv (l.map (hG.gate x)) = P' at *
    calc W k x * v k x * (P * X) = 1 * (W k x * (v k x * (P * X))) := by
          rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = v k x * (P * P') * vi k x * (W k x * (v k x * (P * X))) := by rw [h2, Matrix.mul_one, h1]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- The inverse of the product of the steps. -/
theorem prod_steps_inv (x : 𝒳.Cfg) (l : List κ) : (l.reverse.map fun k => vi k x * Wi k x).prod =
    ((tailFactors hG Wi l).reverse.map fun f => 1 + f x).prod * ginv (l.map (hG.gate x)) := by
  induction l with
  | nil => simp [tailFactors]
  | cons k l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, tailFactors, List.reverse_cons,
      List.map_append,
      List.prod_append, List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton,
        one_add_conj,
      List.map_cons, gprod_cons, ginv_cons]
    have e : (hG.gate x k).op = v k x := rfl
    have e' : (hG.gate x k).inv = vi k x := rfl
    rw [e, e']
    have h1 := hG.op_inv k x
    have h2 := gprod_mul_ginv (l.map (hG.gate x))
    generalize ((tailFactors hG Wi l).reverse.map fun f => 1 + f x).prod = X
    generalize gprod (l.map (hG.gate x)) = P at *
    generalize ginv (l.map (hG.gate x)) = P' at *
    calc X * P' * (vi k x * Wi k x) = X * P' * (vi k x * Wi k x) * 1 := (Matrix.mul_one _).symm
      _ = X * P' * (vi k x * Wi k x) * (v k x * (P * P') * vi k x) := by
          rw [h2, Matrix.mul_one (v k x), h1]
      _ = _ := by simp only [Matrix.mul_assoc]

variable {W Wi} {ρ d m : ℕ} {Γ Γ' A Λ Λ' μ P M δ : ℝ}

/-- The hypotheses on the base steps in a list, for the conjugation of letters of diameter `ρ`. They hold for
the list and for its suffixes. -/
structure ListBounds (S : κ → Finset (Site L)) (v vi : κ → 𝒳.Cfg → Op (Site L) q) (l : List κ) (ρ d m : ℕ)
    (Γ Γ' : ℝ) : Prop where
  spread : ∀ s, s <:+ l → ∀ Z, DiamLE Z ρ → LocalGates.spread S s Z ⊆ thicken Z d
  count : ∀ s, s <:+ l → ∀ Z, DiamLE Z ρ → (LocalGates.hits S s Z).length ≤ m
  norm : ∀ s, s <:+ l → ∀ Z, DiamLE Z ρ → ∀ x,
    ((LocalGates.hits S s Z).map fun k => ‖vi k x‖ * ‖v k x‖).prod ≤ Γ
  total : ∀ s, s <:+ l → ∀ x, (s.map fun k => ‖vi k x‖ * ‖v k x‖).prod ≤ Γ'

theorem ListBounds.tail {k : κ} {l : List κ} (h : ListBounds S v vi (k :: l) ρ d m Γ Γ') :
    ListBounds S v vi l ρ d m Γ Γ' :=
  ⟨fun s hs => h.spread s (hs.trans (List.suffix_cons k l)), fun s hs =>
    h.count s (hs.trans (List.suffix_cons k l)),
    fun s hs => h.norm s (hs.trans (List.suffix_cons k l)), fun s hs =>
      h.total s (hs.trans (List.suffix_cons k l))⟩

include hG in
/-- **The remaining factors as word sums.** -/
theorem tail_words {l : List κ} (hl : ListBounds S v vi l ρ d m Γ Γ') (hβ : 1 ≤ β) (hΓ : 1 ≤ Γ) (hΓ' : 0 ≤ Γ')
    (hΛ' : 1 ≤ Λ') (hΛ : Γ * Λ' ≤ Λ) (hμ : 0 ≤ μ) (hP0 : 0 ≤ P) (hM0 : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : l.length * (P + Γ' * δ) ≤ 1 / 2) (hM : l.length * M ≤ 1 / 2)
    (hW : ∀ k ∈ l, NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ P M δ fun x => W k x - 1) :
    NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * d) (A * β ^ (2 * m)) Λ' μ 2 2 (4 * l.length * (Γ' * δ))
        (fun x => ((tailFactors hG W l).map fun f => 1 + f x).prod) ∧
      NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * d) (A * β ^ (2 * m)) Λ' μ 2 2 (4 * l.length * (Γ' * δ))
        (fun x => ((tailFactors hG W l).reverse.map fun f => 1 + f x).prod) := by
  have h1 : ∀ f ∈ tailFactors hG W l,
      NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * d) (A * β ^ (2 * m)) Λ' μ P M (Γ' * δ) f := fun f hf => by
    obtain ⟨k, s, hs, rfl⟩ := mem_tailFactors hG W hf
    exact NearWords.conj_gates hG (k :: s) hβ hΓ (hl.spread _ hs) (hl.count _ hs) (hl.norm _ hs)
      (hl.total _ hs) hδ
      (by linarith) hΛ (hW k (hs.subset List.mem_cons_self))
  have hlen := length_tailFactors hG W l
  constructor
  · have h2 := NearWords.factors (F := fun f : 𝒳.Cfg → Op (Site L) q => f) hΛ' hμ (mul_nonneg hΓ' hδ)
      (tailFactors hG W l) h1 hP0 hM0 (by rwa [hlen]) (by rwa [hlen])
    rwa [hlen] at h2
  · have h2 := NearWords.factors (F := fun f : 𝒳.Cfg → Op (Site L) q => f) hΛ' hμ (mul_nonneg hΓ' hδ)
      (tailFactors hG W l).reverse (fun f hf => h1 f (List.mem_reverse.mp hf)) hP0 hM0
      (by rwa [List.length_reverse, hlen]) (by rwa [List.length_reverse, hlen])
    rwa [List.length_reverse, hlen] at h2

include hG in
/-- **One correction as a word sum.** The operator `X = v z⁻¹ (U * U') v z` is conjugated with the product of
the steps `W k * v k` along the list. Here `U` and `U'` are close to one. -/
theorem conj_steps_words {z : κ} {l : List κ} (hl : ListBounds S v vi (z :: l) ρ d m Γ Γ') (hβ : 1 ≤ β)
    (hΓ : 1 ≤ Γ)
    (hΓ' : 0 ≤ Γ') (hΛ' : 1 ≤ Λ') (hΛ : Γ * Λ' ≤ Λ) (hμ : 0 ≤ μ) (hP0 : 0 ≤ P) (hM0 : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : (l.length + 1) * (P + Γ' * δ) ≤ 1 / 2) (hM : (l.length + 1) * M ≤ 1 / 2) (hδ1 : δ ≤ 1)
    (hW : ∀ k ∈ l, NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ P M δ fun x => W k x - 1)
    (hWi : ∀ k ∈ l, NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ P M δ fun x => Wi k x - 1)
    (hWW : ∀ k x, Wi k x * W k x = 1) {U U' : 𝒳.Cfg → Op (Site L) q}
    (hU : NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ P M δ fun x => U x - 1)
    (hU' : NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ P M δ fun x => U' x - 1) :
    NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * d) (A * β ^ (2 * m)) Λ' μ (12 * P) (12 * M)
      (100 * (l.length + 1) * (Γ' * δ)) fun x =>
        (l.reverse.map fun k => vi k x * Wi k x).prod * (vi z x * (U x * U' x) * v z x) *
          (l.map fun k => W k x * v k x).prod - 1 := by
  have hΛ1 : 1 ≤ Λ := (one_le_mul_of_one_le_of_one_le hΓ hΛ').trans hΛ
  have hlen0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hΓδ : 0 ≤ Γ' * δ := mul_nonneg hΓ' hδ
  have hPP : P + Γ' * δ ≤ 1 / 2 := by nlinarith [mul_nonneg hlen0 (add_nonneg hP0 hΓδ)]
  have hMM : M ≤ 1 / 2 := by nlinarith [mul_nonneg hlen0 hM0]
  -- the middle factor before the conjugation
  have hQ : NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ (3 * P) (3 * M) (5 * δ) fun x => U x * U' x - 1 := by
    have h1 := (hU.add hU').add (hU.mul_of_norm_le hΛ1 hμ hU' fun x => hU'.norm_le hΛ1 x)
    refine (h1.mono ?_ ?_ ?_).congr fun x => by noncomm_ring
    · nlinarith
    · nlinarith
    · nlinarith [mul_nonneg hP0 hδ, mul_nonneg hδ hδ]
  have hmid :=
    NearWords.conj_gates hG (z :: l) hβ hΓ (hl.spread _ (List.suffix_refl _))
      (hl.count _ (List.suffix_refl _))
    (hl.norm _ (List.suffix_refl _)) (hl.total _ (List.suffix_refl _)) (by positivity) (by linarith) hΛ hQ
  have hPl : l.length * (P + Γ' * δ) ≤ 1 / 2 := by nlinarith [add_nonneg hP0 hΓδ]
  have hMl : (l.length : ℝ) * M ≤ 1 / 2 := by nlinarith
  obtain ⟨t1, -⟩ := tail_words hG hl.tail hβ hΓ hΓ' hΛ' hΛ hμ hP0 hM0 hδ hPl hMl hW
  obtain ⟨-, t2⟩ := tail_words hG hl.tail hβ hΓ hΓ' hΛ' hΛ hμ hP0 hM0 hδ hPl hMl hWi
  set e := Γ' * δ with he
  have hl1 : (l.length : ℝ) * e ≤ 1 / 2 := by nlinarith [mul_nonneg hlen0 hP0]
  have he1 : e ≤ 1 / 2 := by linarith
  have t3 := hmid.mul_of_norm_le hΛ' hμ t1 (G := 4) fun x => (t1.norm_le hΛ' x).trans (by linarith)
  have t4 := t2.mul_of_norm_le hΛ' hμ t3 (G := 4 * (3 * P + 5 * e)) fun x => by
    refine (norm_mul_le _ _).trans ?_
    have h1 := hmid.norm_le hΛ' x
    have h2 := (t1.norm_le hΛ' x).trans (by linarith : 2 + 4 * (l.length : ℝ) * e ≤ 4)
    calc _ ≤ (3 * P + Γ' * (5 * δ)) * 4 := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = _ := by rw [he]; ring
  refine (t4.mono (le_of_eq (by ring)) (le_of_eq (by ring)) ?_).congr fun x => ?_
  · -- the error
    have h5 : Γ' * (5 * δ) = 5 * e := by rw [he]; ring
    rw [h5]
    have h6 : 0 ≤ (l.length : ℝ) * e := by positivity
    have h7 : (l.length : ℝ) * e * P ≤ (l.length : ℝ) * e * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) h6
    have h8 : (l.length : ℝ) * e * e ≤ (l.length : ℝ) * e * (1 / 2) := mul_le_mul_of_nonneg_left he1 h6
    nlinarith
  · -- the algebra
    rw [prod_steps hG W x l, prod_steps_inv hG Wi x l]
    have hone : ((tailFactors hG Wi l).reverse.map fun f => 1 + f x).prod *
        ((tailFactors hG W l).map fun f => 1 + f x).prod = 1 := by
      have h1 : (l.reverse.map fun k => vi k x * Wi k x).prod * (l.map fun k => W k x * v k x).prod = 1 := by
        clear hl hP hM hW hWi hmid hPl hMl t1 t2 hl1 t3 t4 hlen0
        induction l with
        | nil => simp
        | cons k l ih =>
          rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
            List.map_cons, List.prod_cons]
          calc _ = (l.reverse.map fun k => vi k x * Wi k x).prod * (vi k x * (Wi k x * W k x) * v k x) *
                (l.map fun k => W k x * v k x).prod := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hWW, Matrix.mul_one, hG.inv_op, Matrix.mul_one, ih]
      rw [prod_steps hG W x l, prod_steps_inv hG Wi x l] at h1
      calc _ = ((tailFactors hG Wi l).reverse.map fun f => 1 + f x).prod * (ginv (l.map (hG.gate x)) *
            gprod (l.map (hG.gate x))) * ((tailFactors hG W l).map fun f => 1 + f x).prod := by
            rw [ginv_mul_gprod, Matrix.mul_one]
        _ = 1 := by simpa only [Matrix.mul_assoc] using h1
    have e1 : ginv ((z :: l).map (hG.gate x)) * (U x * U' x - 1) * gprod ((z :: l).map (hG.gate x)) =
        ginv (l.map (hG.gate x)) * (vi z x * (U x * U' x) * v z x) * gprod (l.map (hG.gate x)) - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ginv_mul_gprod, List.map_cons, gprod_cons,
        ginv_cons]
      have e2 : (hG.gate x z).op = v z x := rfl
      have e3 : (hG.gate x z).inv = vi z x := rfl
      rw [e2, e3]
      simp only [Matrix.mul_assoc]
    rw [e1]
    generalize ((tailFactors hG Wi l).reverse.map fun f => 1 + f x).prod = X at *
    generalize ((tailFactors hG W l).map fun f => 1 + f x).prod = Y at *
    calc _ = X * (ginv (l.map (hG.gate x)) * (vi z x * (U x * U' x) * v z x) * gprod (l.map (hG.gate x))) *
      Y - X * Y := by
          rw [hone]; simp only [Matrix.mul_assoc]
      _ = _ := by noncomm_ring

end Steps

end Products

section Levels

open BlockFrame
open Restoration (after after_sublist)

/-! ### The steps of the thermal list -/

section Thermal
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε : ℝ} (H : InputHam 𝒳 q r₀ b ε)
  (G : Scales L r₀) {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- The terms of the Hamiltonian of the step that restores `Z` at the comparison level `i`. -/
def levelTerms (i : ℕ) (Z : Finset (Site L)) : Finset (Finset (Site L)) := by
  classical exact {Y ∈ G.present Z | Y ⊆ G.region i Z ∧ DiamLE Y r₀}

/-- The terms of the new step that are also in the region of the old step. -/
def commonLevelTerms (j : ℕ) (Z : Finset (Site L)) : Finset (Finset (Site L)) := by
  classical exact {Y ∈ levelTerms G (j + 1) Z | Y ⊆ G.region j Z}

variable {G}

theorem mem_levelTerms {i : ℕ} {Y Z : Finset (Site L)} :
    Y ∈ levelTerms G i Z ↔ Y ∈ G.present Z ∧ Y ⊆ G.region i Z ∧ DiamLE Y r₀ := by
  classical exact mem_filter

theorem mem_commonLevelTerms {j : ℕ} {Y Z : Finset (Site L)} :
    Y ∈ commonLevelTerms G j Z ↔ Y ∈ levelTerms G (j + 1) Z ∧ Y ⊆ G.region j Z := by
  classical exact mem_filter

theorem notMem_levelTerms {i : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.order) : Z ∉ levelTerms G i Z :=
  fun h => G.notMem_present hZ (mem_levelTerms.mp h).1

theorem notMem_commonLevelTerms {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.order) :
    Z ∉ commonLevelTerms G j Z :=
  fun h => notMem_levelTerms hZ (mem_commonLevelTerms.mp h).1

/-- The generator of a step in the terms of `exactGen`. -/
theorem gen_eq_exactGen (i : ℕ) (Z : Finset (Site L)) (x : 𝒳.Cfg) :
    G.gen (H.H x) ν i Z = fun θ => exactGen H (levelTerms G i Z) Z ν θ x := by
  classical
  have e : G.ham (H.H x) i Z = ∑ Y ∈ levelTerms G i Z, (H.H x).term Y := by
    rw [Scales.ham]
    refine (sum_subset (fun Y hY => ?_) fun Y hY hY' => ?_).symm
    · obtain ⟨h1, h2, -⟩ := mem_levelTerms.mp hY
      exact mem_filter.mpr ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := mem_filter.mp hY
      by_contra h0
      exact hY' (mem_levelTerms.mpr ⟨h1, h2, (H.H x).range Y h0⟩)
  funext θ
  rw [Scales.gen, e]; rfl

/-- The generator of the old step, with the terms that are common to both levels. -/
theorem gen_eq_exactGen_common {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (x : 𝒳.Cfg) :
    G.gen (H.H x) ν j Z = fun θ => exactGen H (commonLevelTerms G j Z) Z ν θ x := by
  classical
  have e : ∑ Y ∈ ThermalBlocks.stepTerms G (H.H x) (j + 1) Z with Y ⊆ G.region j Z, (H.H x).term Y =
      ∑ Y ∈ commonLevelTerms G j Z, (H.H x).term Y := by
    refine sum_subset (fun Y hY => ?_) fun Y hY hY' => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.mp hY
      obtain ⟨⟨h3, h4⟩, -, h5⟩ := ThermalBlocks.mem_stepTerms.mp h1
      exact mem_commonLevelTerms.mpr ⟨mem_levelTerms.mpr ⟨h3, h4, (H.H x).range Y h5⟩, h2⟩
    · obtain ⟨h1, h2⟩ := mem_commonLevelTerms.mp hY
      obtain ⟨h3, h4, -⟩ := mem_levelTerms.mp h1
      by_contra h0
      refine hY' (mem_filter.mpr ⟨ThermalBlocks.mem_stepTerms.mpr ⟨⟨h3, h4⟩, ?_, h0⟩, h2⟩)
      exact nonempty_iff_ne_empty.mpr fun h => h0 (by rw [h]; exact H.empty x)
  funext θ
  rw [ThermalBlocks.gen_eq_common ν hZ, e]; rfl

variable {n w : ℕ} (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n) {m : ℕ} {τ : Fin m → ℝ} {c : Fin m → ℂ}

/-- The base generator depends only on the terms near the slope. -/
theorem baseGen_congr {𝒯 𝒯' : Finset (Finset (Site L))} {Z : Finset (Site L)}
    (h : ∀ Y, termSupp r₀ Y ⊆ thicken (termSupp r₀ Z) (48 * (L / n)) → ∀ x : 𝒳.Cfg, (H.H x).term Y ≠ 0 →
      (Y ∈ 𝒯 ↔ Y ∈ 𝒯')) (hZ : Z ∉ 𝒯) (hZ' : Z ∉ 𝒯') (θ : ℝ) (x : 𝒳.Cfg) :
    baseGen H 𝒯 Z hn hw τ c θ x = baseGen H 𝒯' Z hn hw τ c θ x := by
  refine sum_congr rfl fun a _ => congrArg _ ?_
  refine push_congr _ (pathTerm_supp H 𝒯 Z θ x) (pathTerm_supp H 𝒯' Z θ x) 16 (τ a)
    (H.term_supp x Z) fun Y hY => ?_
  have hY' := hY.trans ((torus_coreach_subset 16 _).trans (thicken_mono Subset.rfl (le_of_eq (by ring :
    16 * (3 * (L / n)) = 48 * (L / n)))))
  by_cases h0 : (H.H x).term Y = 0
  · unfold pathTerm
    by_cases hYZ : Y = Z
    · subst hYZ; rw [if_neg hZ, if_neg hZ']
    · simp only [if_neg hYZ, h0, ite_self]
  · have h1 := h Y hY' x h0
    unfold pathTerm
    by_cases h2 : Y ∈ 𝒯
    · rw [if_pos h2, if_pos (h1.mp h2)]
    · rw [if_neg h2, if_neg fun h3 => h2 (h1.mpr h3)]

/-- The two steps that are compared in a correction have the same base step. -/
theorem baseGen_common {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j)
    (hfr : r₀ + 48 * (L / n) ≤ G.len j / 100) (θ : ℝ) (x : 𝒳.Cfg) :
    baseGen H (commonLevelTerms G j Z) Z hn hw τ c θ x = baseGen H (levelTerms G (j + 1) Z) Z hn hw τ c θ x :=
      by
  obtain ⟨hZo, hlev⟩ := G.mem_late.mp hZ
  have hZd := (G.mem_order.mp hZo).2
  refine baseGen_congr H hn hw (fun Y hY x h0 => ?_) (notMem_commonLevelTerms hZo) (notMem_levelTerms hZo) θ x
  refine ⟨fun h => (mem_commonLevelTerms.mp h).1, fun h => mem_commonLevelTerms.mpr ⟨h, fun y hy => ?_⟩⟩
  rw [termSupp_eq ((H.H x).range Y h0), termSupp_eq hZd] at hY
  obtain ⟨z, hz, hyz⟩ := mem_thicken.mp (hY hy)
  rw [G.region_of_lt hlev, Scales.mem_ball]
  have h1 := hZd z hz _ (Scales.anchor_mem ⟨z, hz⟩)
  have h2 := Site.dist_triangle y z (Scales.anchor Z)
  omega

end Thermal

end Levels

section Lists

open BlockFrame
open Restoration (after after_sublist)

section Thermal
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε : ℝ} (H : InputHam 𝒳 q r₀ b ε)
  (G : Scales L r₀) {n w : ℕ} (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n) {m : ℕ} {τ : Fin m → ℝ} {c : Fin m → ℂ}
  {T η g : ℝ}

/-! ### The base steps of a correction -/

/-- The slope of the step with a given index: `none` is the step of `Z` itself, and `some Y` is a later step.
-/
def corrSlope (Z : Finset (Site L)) : Option (Finset (Site L)) → Finset (Site L)
  | none => Z
  | some Y => Y

open scoped Classical in
/-- The terms of the step with a given index. -/
def corrTerms (j : ℕ) (Z : Finset (Site L)) : Option (Finset (Site L)) → Finset (Finset (Site L))
  | none => levelTerms G (j + 1) Z
  | some Y => if Y ∈ G.late j then levelTerms G j Y else ∅

variable {G}

theorem corrSlope_notMem {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (k : Option (Finset (Site L))) :
    corrSlope Z k ∉ corrTerms G j Z k := by
  match k with
  | none => exact notMem_levelTerms (G.mem_late.mp hZ).1
  | some Y =>
    rw [corrTerms, corrSlope]
    split_ifs with h
    · exact notMem_levelTerms (G.mem_late.mp h).1
    · exact notMem_empty _

variable (τ c G)

/-- The base step with a given index. -/
def corrV (j : ℕ) (Z : Finset (Site L)) (k : Option (Finset (Site L))) (x : 𝒳.Cfg) : Op (Site L) q :=
  prop (fun θ => baseGen H (corrTerms G j Z k) (corrSlope Z k) hn hw τ c θ x) 1

/-- The inverse of the base step with a given index. -/
def corrVi (j : ℕ) (Z : Finset (Site L)) (k : Option (Finset (Site L))) (x : 𝒳.Cfg) : Op (Site L) q :=
  propInv (fun θ => baseGen H (corrTerms G j Z k) (corrSlope Z k) hn hw τ c θ x) 1

variable {τ c G}

theorem corr_localGates {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (hτ : ∀ a, |τ a| ≤ T)
    (hc : ∑ a, ‖c a‖ ≤ g) (hgood : ∀ k θ (hθ : |θ| ≤ 1),
      (pathFam H (corrTerms G j Z k) (corrSlope Z k) hθ).Good hn hw T η) :
    LocalGates 𝒳 (fun k => baseSet (corrSlope Z k) n r₀) (baseSize b ε g) (corrV H G hn hw τ c j Z)
      (corrVi H G hn hw τ c j Z) := by
  have h := fun k => baseGates H hn hw (corrSlope_notMem hZ k) (hgood k) hτ hc (θ := 1) ⟨zero_le_one, le_rfl⟩
  exact
    ⟨fun k => (h k).inv (), fun k => (h k).op (), fun k x => (h k).inv_op () x, fun k x => (h k).op_inv () x⟩

/-- The norm of a base step is bounded by the norm of its slope. -/
theorem norm_corrV_le {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (hτ : ∀ a, |τ a| ≤ T)
    (hc : ∑ a, ‖c a‖ ≤ g) (k : Option (Finset (Site L))) (x : 𝒳.Cfg) :
    ‖corrVi H G hn hw τ c j Z k x‖ * ‖corrV H G hn hw τ c j Z k x‖ ≤
      Real.exp (2 * g * ‖(H.H x).term (corrSlope Z k)‖) := by
  have hg0 : 0 ≤ g := (sum_nonneg fun _ _ => norm_nonneg _).trans hc
  set M := g * ‖(H.H x).term (corrSlope Z k)‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hcont := continuous_baseGen H hn hw (corrSlope_notMem hZ k) hτ hc x
  have hb : ∀ s : ℝ, |s| ≤ 1 → ‖baseGen H (corrTerms G j Z k) (corrSlope Z k) hn hw τ c s x‖ ≤ M := fun s _ =>
    by
    refine (norm_sum_le_of_le _ fun a _ => (?_ : _ ≤ ‖c a‖ * ‖(H.H x).term (corrSlope Z k)‖)).trans ?_
    · rw [norm_smul, norm_push _ (pathTerm_isHermitian H _ _ s x)]
    · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have h1 := norm_prop_le hcont hM0 hb (t := 1) (by simp)
  have h2 := norm_propInv_le hcont hM0 hb (t := 1) (by simp)
  rw [abs_one, mul_one] at h1 h2
  calc _ ≤ Real.exp M * Real.exp M := mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, hM]; congr 1; ring

theorem prod_exp_le {ι : Type*} (l : List ι) (f e : ι → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ Real.exp (e i)) :
    (l.map f).prod ≤ Real.exp (l.map e).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, Real.exp_add]
    exact mul_le_mul (h i) ih (List.prod_nonneg fun y hy => by
      obtain ⟨i', -, rfl⟩ := List.mem_map.mp hy; exact h0 i') (Real.exp_pos _).le

/-! ### Reach, number and strength of the base steps -/

/-- The base step acts in the region of the step at the level `j₀`. -/
theorem baseSet_subset_region {j₀ : ℕ} (hfr : r₀ + 48 * (L / n) ≤ G.len j₀ / 100) {Y : Finset (Site L)}
    (hY : Y ∈ G.late j₀) : baseSet Y n r₀ ⊆ G.region j₀ Y := fun y hy => by
  obtain ⟨hYo, hlev⟩ := G.mem_late.mp hY
  obtain ⟨z, hz, hyz⟩ := mem_thicken.mp hy
  have hd := (G.mem_order.mp hYo).2
  rw [termSupp_eq hd] at hz
  rw [G.region_of_lt hlev, Scales.mem_ball]
  have h1 := hd z hz _ (Scales.anchor_mem ⟨z, hz⟩)
  have h2 := Site.dist_triangle y z (Scales.anchor Y)
  omega

include H in
theorem spread_subset {j₀ : ℕ} (hj₀ : j₀ ≤ G.p) (hfr : r₀ + 48 * (L / n) ≤ G.len j₀ / 100)
    {Z : Finset (Site L)}
    {s : List (Option (Finset (Site L)))} (hs : (s.map (corrSlope Z)).Sublist (G.late j₀))
      (W : Finset (Site L)) :
    LocalGates.spread (fun k => baseSet (corrSlope Z k) n r₀) s W ⊆ thicken W (600 * G.side j₀) := by
  have h1 : LocalGates.spread (fun k => baseSet (corrSlope Z k) n r₀) s W ⊆
      W ∪ suppUnion (fun k => G.region j₀ (corrSlope Z k))
        (reached (fun k => G.region j₀ (corrSlope Z k)) (fun _ => False) s W) :=
    suppUnion_reached_subset (List.Sublist.refl s) Subset.rfl
      (fun k hk => baseSet_subset_region hfr (hs.subset (List.mem_map_of_mem hk))) fun _ _ => id
  refine h1.trans ?_
  have h2 := (G.cone_late_subset (H.H (fun _ => false, fun _ => false)) rapid_F hj₀ hs W).1
  rw [List.map_map, cone_map] at h2
  exact h2

include H in
/-- The terms whose base steps are reached from `W`. -/
theorem hits_facts {j₀ : ℕ} (hj₀ : j₀ ≤ G.p) (hfr : r₀ + 48 * (L / n) ≤ G.len j₀ / 100) {Z : Finset (Site L)}
    {s : List (Option (Finset (Site L)))} (hs : (s.map (corrSlope Z)).Sublist (G.late j₀))
      (W : Finset (Site L)) :
    (((LocalGates.hits (fun k => baseSet (corrSlope Z k) n r₀) s W).map (corrSlope Z)).Nodup) ∧
      ∀ Y ∈ (LocalGates.hits (fun k => baseSet (corrSlope Z k) n r₀) s W).map (corrSlope Z),
        Y ∈ G.late j₀ ∧ Scales.anchor Y ∈ thicken W (600 * G.side j₀) := by
  have hsub : ((LocalGates.hits (fun k => baseSet (corrSlope Z k) n r₀) s W).map (corrSlope Z)).Sublist
      (G.late j₀) := ((reached_sublist _ _ _ _).map _).trans hs
  refine ⟨hsub.nodup (G.nodup_late j₀), fun Y hY => ⟨hsub.subset hY, ?_⟩⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hY
  refine spread_subset H hj₀ hfr hs W (mem_union_right _ (subset_suppUnion hk ?_))
  obtain ⟨h1, h2⟩ := G.mem_order.mp (G.mem_late.mp (hsub.subset hY)).1
  exact subset_thicken _ _ (by rw [termSupp_eq h2]; exact Scales.anchor_mem (G.nonempty_of_lev_pos h1))

include H in
theorem hits_length_le {j₀ : ℕ} (hj₀ : j₀ ≤ G.p) (hfr : r₀ + 48 * (L / n) ≤ G.len j₀ / 100)
    {Z : Finset (Site L)}
    {s : List (Option (Finset (Site L)))} (hs : (s.map (corrSlope Z)).Sublist (G.late j₀))
      {W : Finset (Site L)}
    {ρ : ℕ} (hW : DiamLE W ρ) : (LocalGates.hits (fun k => baseSet (corrSlope Z k) n r₀) s W).length ≤
      (2 * (ρ + 2 * (600 * G.side j₀)) + 1) ^ 2 * GateBlocks.setsAt r₀ := by
  classical
  obtain ⟨h1, h2⟩ := hits_facts H hj₀ hfr hs W
  rw [← List.length_map (corrSlope Z), ← List.toFinset_card_of_nodup h1]
  refine (GateBlocks.card_terms_le (W := thicken W (600 * G.side j₀)) fun Y hY => ?_).trans
    (Nat.mul_le_mul_right _ (GateBlocks.card_le_of_diamLE (hW.thicken _)))
  obtain ⟨h3, h4⟩ := h2 Y (List.mem_toFinset.mp hY)
  obtain ⟨h5, h6⟩ := G.mem_order.mp (G.mem_late.mp h3).1
  exact ⟨G.nonempty_of_lev_pos h5, h6, h4⟩

theorem hits_norm_le {j j₀ : ℕ} (hj₀ : j₀ ≤ G.p) (hfr : r₀ + 48 * (L / n) ≤ G.len j₀ / 100)
    {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (hτ : ∀ a, |τ a| ≤ T) (hc : ∑ a, ‖c a‖ ≤ g)
    {s : List (Option (Finset (Site L)))} (hs : (s.map (corrSlope Z)).Sublist (G.late j₀))
      {W : Finset (Site L)}
    {ρ : ℕ} (hW : DiamLE W ρ) (x : 𝒳.Cfg) :
    ((LocalGates.hits (fun k => baseSet (corrSlope Z k) n r₀) s W).map fun k =>
      ‖corrVi H G hn hw τ c j Z k x‖ * ‖corrV H G hn hw τ c j Z k x‖).prod ≤
      Real.exp (2 * g * (648 * r₀ * b * ((ρ + 2 * (600 * G.side j₀) : ℕ) : ℝ) ^ 2 / G.side j₀)) := by
  classical
  have hg0 : 0 ≤ g := (sum_nonneg fun _ _ => norm_nonneg _).trans hc
  obtain ⟨h1, h2⟩ := hits_facts H hj₀ hfr hs W
  refine (prod_exp_le _ _ (fun k => 2 * g * ‖(H.H x).term (corrSlope Z k)‖) (fun k => by positivity)
    fun k => norm_corrV_le H hn hw hZ hτ hc k x).trans (Real.exp_le_exp.mpr ?_)
  have e : ((LocalGates.hits (fun k => baseSet (corrSlope Z k) n r₀) s W).map fun k =>
      2 * g * ‖(H.H x).term (corrSlope Z k)‖).sum = 2 * g * (((LocalGates.hits (fun k =>
        baseSet (corrSlope Z k) n r₀) s W).map (corrSlope Z)).map fun Y => ‖(H.H x).term Y‖).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]; rfl
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Restoration.sum_map_le (H.H x) h1 (A := {Y ∈ G.crossing | j₀ < G.lev Y ∧
    ¬ Disjoint (G.region j₀ Y) (thicken W (600 * G.side j₀))}) fun Y hY => ?_).trans
    (G.sum_crossing_le (H.H x) hj₀ (hW.thicken _) (by omega))
  obtain ⟨h3, h4⟩ := h2 Y hY
  obtain ⟨h5, h6⟩ := G.mem_late.mp h3
  refine mem_filter.mpr ⟨G.mem_crossing.mpr (G.mem_order.mp h5), h6, not_disjoint_iff.mpr ⟨_, ?_, h4⟩⟩
  rw [G.region_of_lt h6, Scales.mem_ball, Site.dist_self]
  exact Nat.zero_le _

theorem total_norm_le {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (hτ : ∀ a, |τ a| ≤ T)
    (hc : ∑ a, ‖c a‖ ≤ g) (s : List (Option (Finset (Site L)))) {N : ℕ} (hs : s.length ≤ N) (x : 𝒳.Cfg) :
    (s.map fun k => ‖corrVi H G hn hw τ c j Z k x‖ * ‖corrV H G hn hw τ c j Z k x‖).prod ≤
      Real.exp (N * (2 * g * b)) := by
  have hg0 : 0 ≤ g := (sum_nonneg fun _ _ => norm_nonneg _).trans hc
  have hb := H.b_nonneg
  refine (prod_exp_le _ _ (fun _ => 2 * g * b) (fun k => by positivity) fun k =>
    (norm_corrV_le H hn hw hZ hτ hc k x).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (H.norm_term_le x _) (by positivity)))).trans (Real.exp_le_exp.mpr ?_)
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

end Thermal

end Lists

section Correction

open BlockFrame
open Restoration (after after_sublist)

section Thermal
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε : ℝ} (H : InputHam 𝒳 q r₀ b ε)
  (G : Scales L r₀) {n w : ℕ} (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n) {m : ℕ} (τ : Fin m → ℝ) (c : Fin m → ℂ)
  {T η g : ℝ} {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-! ### One correction -/

/-- The exact step divided by its base step. -/
def ratio (ν : ℝ → ℂ) (𝒯 : Finset (Finset (Site L))) (Z : Finset (Site L)) (x : 𝒳.Cfg) : Op (Site L) q :=
  prop (fun θ => exactGen H 𝒯 Z ν θ x) 1 * propInv (fun θ => baseGen H 𝒯 Z hn hw τ c θ x) 1

/-- The inverse of `ratio`. -/
def ratioInv (ν : ℝ → ℂ) (𝒯 : Finset (Finset (Site L))) (Z : Finset (Site L)) (x : 𝒳.Cfg) : Op (Site L) q :=
  prop (fun θ => baseGen H 𝒯 Z hn hw τ c θ x) 1 * propInv (fun θ => exactGen H 𝒯 Z ν θ x) 1

/-- The word sums of all steps with fewer than `X` terms. -/
structure StepWords (ν : ℝ → ℂ) (X ρ : ℕ) (A Λ μ P M δ T η g : ℝ) : Prop where
  time : ∀ a, |τ a| ≤ T
  weight : ∑ a, ‖c a‖ ≤ g
  good : ∀ 𝒯 Z, Z ∉ 𝒯 → #𝒯 + 1 ≤ X → ∀ θ (hθ : |θ| ≤ 1), (pathFam H 𝒯 Z hθ).Good hn hw T η
  ratio : ∀ 𝒯 Z, Z ∉ 𝒯 → #𝒯 + 1 ≤ X →
    NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ P M δ fun x => ratio H hn hw τ c ν 𝒯 Z x - 1
  ratioInv : ∀ 𝒯 Z, Z ∉ 𝒯 → #𝒯 + 1 ≤ X →
    NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ P M δ fun x => ratioInv H hn hw τ c ν 𝒯 Z x - 1

variable {G τ c}

theorem ratio_mul_base {𝒯 : Finset (Finset (Site L))} {Z : Finset (Site L)} (hZ : Z ∉ 𝒯) (hτ : ∀ a, |τ a| ≤ T)
    (hc : ∑ a, ‖c a‖ ≤ g) (x : 𝒳.Cfg) :
    ratio H hn hw τ c ν 𝒯 Z x * prop (fun θ => baseGen H 𝒯 Z hn hw τ c θ x) 1 =
      prop (fun θ => exactGen H 𝒯 Z ν θ x) 1 := by
  rw [ratio, Matrix.mul_assoc, propInv_mul_prop (continuous_baseGen H hn hw hZ hτ hc x), Matrix.mul_one]

theorem base_mul_ratioInv {𝒯 : Finset (Finset (Site L))} {Z : Finset (Site L)} (hZ : Z ∉ 𝒯)
    (hτ : ∀ a, |τ a| ≤ T)
    (hc : ∑ a, ‖c a‖ ≤ g) (x : 𝒳.Cfg) :
    propInv (fun θ => baseGen H 𝒯 Z hn hw τ c θ x) 1 * ratioInv H hn hw τ c ν 𝒯 Z x =
      propInv (fun θ => exactGen H 𝒯 Z ν θ x) 1 := by
  rw [ratioInv, ← Matrix.mul_assoc, propInv_mul_prop (continuous_baseGen H hn hw hZ hτ hc x), Matrix.one_mul]

include hν in
theorem ratioInv_mul_ratio {𝒯 : Finset (Finset (Site L))} {Z : Finset (Site L)} (hZ : Z ∉ 𝒯)
    (hτ : ∀ a, |τ a| ≤ T) (hc : ∑ a, ‖c a‖ ≤ g) (x : 𝒳.Cfg) :
    ratioInv H hn hw τ c ν 𝒯 Z x * ratio H hn hw τ c ν 𝒯 Z x = 1 := by
  rw [ratioInv, ratio]
  calc _ = prop (fun θ => baseGen H 𝒯 Z hn hw τ c θ x) 1 * (propInv (fun θ => exactGen H 𝒯 Z ν θ x) 1 *
        prop (fun θ => exactGen H 𝒯 Z ν θ x) 1) * propInv (fun θ => baseGen H 𝒯 Z hn hw τ c θ x) 1 := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [propInv_mul_prop (continuous_exactGen H hν x), Matrix.mul_one,
        prop_mul_propInv (continuous_baseGen H hn hw hZ hτ hc x)]

theorem cons_after_sublist {ι : Type*} [DecidableEq ι] {l : List ι} {Z : ι} (hZ : Z ∈ l) :
    (Z :: after l Z).Sublist l := by
  have h : l.dropWhile (fun Y => decide (Y ≠ Z)) = Z :: after l Z := by
    induction l with
    | nil => simp at hZ
    | cons Y l ih =>
      by_cases hY : Y = Z
      · subst hY; rw [Restoration.after_cons_self, List.dropWhile_cons_of_neg (by simp)]
      · rw [Restoration.after_cons_of_ne l hY, List.dropWhile_cons_of_pos (by simpa using hY)]
        exact ih ((List.mem_cons.mp hZ).resolve_left fun h => hY h.symm)
  rw [← h]; exact List.dropWhile_sublist _

theorem late_sublist_late {j₀ j : ℕ} (h : j₀ ≤ j) : (G.late j).Sublist (G.late j₀) := by
  refine List.monotone_filter_right _ fun Z hZ => ?_
  exact decide_eq_true (h.trans_lt (of_decide_eq_true hZ))

variable (G) in
/-- The later steps that act in the correction of `Z`. -/
def corrList (j : ℕ) (Z : Finset (Site L)) : List (Finset (Site L)) :=
  LocalGates.hits (G.region j) (after (G.late j) Z) (G.region j Z ∪ G.region (j + 1) Z)

/-- A correction in terms of the exact steps, with the later steps in its cone only. -/
theorem corr_eq (j : ℕ) (Z : Finset (Site L)) (x : 𝒳.Cfg) :
    (G.corr (H.H x) hν j Z).op =
      ((corrList G j Z).reverse.map fun Y => (G.stepGate (H.H x) hν j Y).inv).prod *
        ((G.stepGate (H.H x) hν j Z).inv * (G.stepGate (H.H x) hν (j + 1) Z).op) *
          ((corrList G j Z).map fun Y => (G.stepGate (H.H x) hν j Y).op).prod ∧
      (G.corr (H.H x) hν j Z).inv =
        ((corrList G j Z).reverse.map fun Y => (G.stepGate (H.H x) hν j Y).inv).prod *
        ((G.stepGate (H.H x) hν (j + 1) Z).inv * (G.stepGate (H.H x) hν j Z).op) *
          ((corrList G j Z).map fun Y => (G.stepGate (H.H x) hν j Y).op).prod := by
  set A := (G.stepGate (H.H x) hν j Z).symm.mul (G.stepGate (H.H x) hν (j + 1) Z) with hA
  have hl : hit ((after (G.late j) Z).map (G.stepGate (H.H x) hν j)) A.supp =
      (corrList G j Z).map (G.stepGate (H.H x) hν j) := hit_map _ _ _
  have h1 : ginv ((corrList G j Z).map (G.stepGate (H.H x) hν j)) =
      ((corrList G j Z).reverse.map fun Y => (G.stepGate (H.H x) hν j Y).inv).prod := by
    rw [ginv, ← List.map_reverse, List.map_map]; rfl
  have h2 : gprod ((corrList G j Z).map (G.stepGate (H.H x) hν j)) =
      ((corrList G j Z).map fun Y => (G.stepGate (H.H x) hν j Y).op).prod := by
    rw [gprod, List.map_map]; rfl
  constructor
  · rw [Scales.corr, Gate.conj_op, conj_eq_hit _ A.supp_op, hl, h1, h2]; rfl
  · rw [Scales.corr, Gate.conj_inv, conj_eq_hit _ A.supp_inv, hl, h1, h2]; rfl

/-- The two compared steps in terms of the common base step. -/
theorem compared_steps {j₀ j : ℕ} (hj₀ : j₀ ≤ j) (hfr : r₀ + 48 * (L / n) ≤ G.len j₀ / 100)
    {Z : Finset (Site L)}
    (hZ : Z ∈ G.late j) (hτ : ∀ a, |τ a| ≤ T) (hc : ∑ a, ‖c a‖ ≤ g) (x : 𝒳.Cfg) :
    (G.stepGate (H.H x) hν j Z).inv * (G.stepGate (H.H x) hν (j + 1) Z).op = corrVi H G hn hw τ c j Z none x *
        (ratioInv H hn hw τ c ν (commonLevelTerms G j Z) Z x *
          ratio H hn hw τ c ν (levelTerms G (j + 1) Z) Z x) *
          corrV H G hn hw τ c j Z none x ∧
      (G.stepGate (H.H x) hν (j + 1) Z).inv * (G.stepGate (H.H x) hν j Z).op =
        corrVi H G hn hw τ c j Z none x *
        (ratioInv H hn hw τ c ν (levelTerms G (j + 1) Z) Z x *
          ratio H hn hw τ c ν (commonLevelTerms G j Z) Z x) *
          corrV H G hn hw τ c j Z none x := by
  have hZo := (G.mem_late.mp hZ).1
  have n1 := notMem_commonLevelTerms (G := G) (j := j) hZo
  have n2 := notMem_levelTerms (G := G) (i := j + 1) hZo
  have hbase : (fun θ => baseGen H (commonLevelTerms G j Z) Z hn hw τ c θ x) =
      fun θ => baseGen H (levelTerms G (j + 1) Z) Z hn hw τ c θ x := funext fun θ =>
    baseGen_common H hn hw hZ (hfr.trans (Nat.div_le_div_right (G.len_mono hj₀))) θ x
  have a1 : (G.stepGate (H.H x) hν j Z).inv =
      corrVi H G hn hw τ c j Z none x * ratioInv H hn hw τ c ν (commonLevelTerms G j Z) Z x := by
    calc (G.stepGate (H.H x) hν j Z).inv = propInv (G.gen (H.H x) ν j Z) 1 := rfl
      _ = propInv (fun θ => exactGen H (commonLevelTerms G j Z) Z ν θ x) 1 :=
          congrArg (fun A => propInv A 1) (gen_eq_exactGen_common H hZ x)
      _ = propInv (fun θ => baseGen H (commonLevelTerms G j Z) Z hn hw τ c θ x) 1 *
          ratioInv H hn hw τ c ν (commonLevelTerms G j Z) Z x := (base_mul_ratioInv H hn hw n1 hτ hc x).symm
      _ = _ := congrArg (fun A => propInv A 1 * ratioInv H hn hw τ c ν (commonLevelTerms G j Z) Z x) hbase
  have a2 : (G.stepGate (H.H x) hν (j + 1) Z).op =
      ratio H hn hw τ c ν (levelTerms G (j + 1) Z) Z x * corrV H G hn hw τ c j Z none x := by
    calc (G.stepGate (H.H x) hν (j + 1) Z).op = prop (G.gen (H.H x) ν (j + 1) Z) 1 := rfl
      _ = prop (fun θ => exactGen H (levelTerms G (j + 1) Z) Z ν θ x) 1 :=
          congrArg (fun A => prop A 1) (gen_eq_exactGen H (j + 1) Z x)
      _ = _ := (ratio_mul_base H hn hw n2 hτ hc x).symm
  have a3 : (G.stepGate (H.H x) hν (j + 1) Z).inv =
      corrVi H G hn hw τ c j Z none x * ratioInv H hn hw τ c ν (levelTerms G (j + 1) Z) Z x := by
    calc (G.stepGate (H.H x) hν (j + 1) Z).inv = propInv (G.gen (H.H x) ν (j + 1) Z) 1 := rfl
      _ = propInv (fun θ => exactGen H (levelTerms G (j + 1) Z) Z ν θ x) 1 :=
          congrArg (fun A => propInv A 1) (gen_eq_exactGen H (j + 1) Z x)
      _ = _ := (base_mul_ratioInv H hn hw n2 hτ hc x).symm
  have a4 : (G.stepGate (H.H x) hν j Z).op =
      ratio H hn hw τ c ν (commonLevelTerms G j Z) Z x * corrV H G hn hw τ c j Z none x := by
    calc (G.stepGate (H.H x) hν j Z).op = prop (G.gen (H.H x) ν j Z) 1 := rfl
      _ = prop (fun θ => exactGen H (commonLevelTerms G j Z) Z ν θ x) 1 :=
          congrArg (fun A => prop A 1) (gen_eq_exactGen_common H hZ x)
      _ = ratio H hn hw τ c ν (commonLevelTerms G j Z) Z x *
          prop (fun θ => baseGen H (commonLevelTerms G j Z) Z hn hw τ c θ x) 1 :=
          (ratio_mul_base H hn hw n1 hτ hc x).symm
      _ = _ := congrArg (fun A => ratio H hn hw τ c ν (commonLevelTerms G j Z) Z x * prop A 1) hbase
  constructor
  · rw [a1, a2]; simp only [Matrix.mul_assoc]
  · rw [a3, a4]; simp only [Matrix.mul_assoc]

/-- **One correction as a word sum.** -/
theorem corr_words {j₀ j X Nℓ ρ : ℕ} {A Λ Λ' μ P M δ : ℝ} (hj₀ : j₀ ≤ j) (hj : j + 1 ≤ G.p)
    (hfr : r₀ + 48 * (L / n) ≤ G.len j₀ / 100) {Z : Finset (Site L)} (hZ : Z ∈ G.late j)
    (hs : StepWords H hn hw τ c ν X ρ A Λ μ P M δ T η g)
    (hcard : ∀ i Y, Y ∈ G.late j → i ≤ j + 1 → #(levelTerms G i Y) + 1 ≤ X) (hX : 1 ≤ X)
    (hlen : (corrList G j Z).length + 1 ≤ Nℓ) (hΛ' : 1 ≤ Λ')
    (hΛ : Real.exp (2 * g * (648 * r₀ * b * ((ρ + 2 * (600 * G.side j₀) : ℕ) : ℝ) ^ 2 / G.side j₀)) * Λ' ≤ Λ)
    (hμ : 0 ≤ μ) (hP0 : 0 ≤ P) (hM0 : 0 ≤ M) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hP : Nℓ * (P + Real.exp (Nℓ * (2 * g * b)) * δ) ≤ 1 / 2) (hM : Nℓ * M ≤ 1 / 2) :
    NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * (600 * G.side j₀))
        (A * baseSize b ε g ^ (2 * ((2 * (ρ + 2 * (600 * G.side j₀)) + 1) ^ 2 * GateBlocks.setsAt r₀))) Λ' μ
          (12 * P)
        (12 * M) (100 * Nℓ * (Real.exp (Nℓ * (2 * g * b)) * δ)) (fun x => (G.corr (H.H x) hν j Z).op - 1) ∧
      NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * (600 * G.side j₀))
        (A * baseSize b ε g ^ (2 * ((2 * (ρ + 2 * (600 * G.side j₀)) + 1) ^ 2 * GateBlocks.setsAt r₀))) Λ' μ
          (12 * P)
        (12 * M) (100 * Nℓ * (Real.exp (Nℓ * (2 * g * b)) * δ)) (fun x => (G.corr (H.H x) hν j Z).inv - 1) :=
          by
  classical
  have hb := H.b_nonneg
  obtain ⟨hτ, hc, hgood, hr, hri⟩ := hs
  have hg0 : 0 ≤ g := (sum_nonneg fun _ _ => norm_nonneg _).trans hc
  obtain ⟨hZo, hlev⟩ := G.mem_late.mp hZ
  have hj₀p : j₀ ≤ G.p := by omega
  -- the indices of the later steps
  set l : List (Option (Finset (Site L))) := (corrList G j Z).map some with hl
  have hsub : ∀ Y ∈ corrList G j Z, Y ∈ G.late j := fun Y hY =>
    (after_sublist _ Z).subset ((reached_sublist _ _ _ _).subset hY)
  have hlist : ((none :: l).map (corrSlope Z)).Sublist (G.late j₀) := by
    have e : (none :: l).map (corrSlope Z) = Z :: corrList G j Z := by
      rw [hl, List.map_cons, List.map_map]
      refine congrArg _ ?_
      conv_rhs => rw [← List.map_id (corrList G j Z)]
      exact List.map_congr_left fun Y _ => rfl
    rw [e]
    exact ((List.Sublist.cons_cons Z (reached_sublist _ _ _ _)).trans (cons_after_sublist hZ)).trans
      (late_sublist_late hj₀)
  have hsuff : ∀ s, s <:+ none :: l → (s.map (corrSlope Z)).Sublist (G.late j₀) := fun s hs =>
    (hs.sublist.map _).trans hlist
  have hlen' : (none :: l).length ≤ Nℓ := by rw [List.length_cons, hl, List.length_map]; exact hlen
  have hterms : ∀ k, #(corrTerms G j Z k) + 1 ≤ X := fun k => by
    match k with
    | none => exact hcard _ _ hZ le_rfl
    | some Y =>
      rw [corrTerms]
      split_ifs with h
      · exact hcard _ _ h (Nat.le_succ j)
      · simpa using hX
  have hbounds : ListBounds (fun k => baseSet (corrSlope Z k) n r₀) (corrV H G hn hw τ c j Z)
      (corrVi H G hn hw τ c j Z) (none :: l) ρ (600 * G.side j₀)
      ((2 * (ρ + 2 * (600 * G.side j₀)) + 1) ^ 2 * GateBlocks.setsAt r₀)
      (Real.exp (2 * g * (648 * r₀ * b * ((ρ + 2 * (600 * G.side j₀) : ℕ) : ℝ) ^ 2 / G.side j₀)))
      (Real.exp (Nℓ * (2 * g * b))) :=
    ⟨fun s hs W _ => spread_subset H hj₀p hfr (hsuff s hs) W,
      fun s hs W hW => hits_length_le H hj₀p hfr (hsuff s hs) hW,
      fun s hs W hW x => hits_norm_le H hn hw hj₀p hfr hZ hτ hc (hsuff s hs) hW x,
      fun s hs x => total_norm_le H hn hw hZ hτ hc s (hs.length_le.trans hlen') x⟩
  have hgates := corr_localGates H hn hw hZ hτ hc fun k => hgood _ _ (corrSlope_notMem hZ k) (hterms k)
  have hΓ : 1 ≤ Real.exp (2 * g * (648 * r₀ * b * ((ρ + 2 * (600 * G.side j₀) : ℕ) : ℝ) ^ 2 / G.side j₀)) :=
    Real.one_le_exp (by positivity)
  have hlenr : ((l.length : ℝ) + 1) ≤ Nℓ := by
    rw [hl, List.length_map]; exact_mod_cast hlen
  have hE : 0 ≤ P + Real.exp (Nℓ * (2 * g * b)) * δ := by positivity
  -- the ratios of all steps
  set W : Option (Finset (Site L)) → 𝒳.Cfg → Op (Site L) q := fun k =>
    ratio H hn hw τ c ν (corrTerms G j Z k) (corrSlope Z k) with hW
  set Wi : Option (Finset (Site L)) → 𝒳.Cfg → Op (Site L) q := fun k =>
    ratioInv H hn hw τ c ν (corrTerms G j Z k) (corrSlope Z k) with hWi
  have key : ∀ U U' : 𝒳.Cfg → Op (Site L) q, _ → _ → _ := fun U U' hU hU' =>
    conj_steps_words hgates (z := none) (l := l) (W := W) (Wi := Wi) (P := P) (M := M) (δ := δ) hbounds
      (one_le_baseSize H hg0) hΓ (Real.exp_pos _).le hΛ' hΛ hμ hP0 hM0 hδ
      ((mul_le_mul_of_nonneg_right hlenr hE).trans hP) ((mul_le_mul_of_nonneg_right hlenr hM0).trans hM) hδ1
      (fun k _ => hr _ _ (corrSlope_notMem hZ k) (hterms k))
        (fun k _ => hri _ _ (corrSlope_notMem hZ k) (hterms k))
      (fun k x => ratioInv_mul_ratio H hn hw hν (corrSlope_notMem hZ k) hτ hc x) (U := U) (U' := U') hU hU'
  -- the products along the list are the products of the exact steps
  have hstep : ∀ Y ∈ corrList G j Z, ∀ x, W (some Y) x * corrV H G hn hw τ c j Z (some Y) x =
      (G.stepGate (H.H x) hν j Y).op ∧ corrVi H G hn hw τ c j Z (some Y) x * Wi (some Y) x =
        (G.stepGate (H.H x) hν j Y).inv := fun Y hY x => by
    have h1 := ratio_mul_base H hn hw (ν := ν) (corrSlope_notMem hZ (some Y)) hτ hc x
    have h2 := base_mul_ratioInv H hn hw (ν := ν) (corrSlope_notMem hZ (some Y)) hτ hc x
    have e : corrTerms G j Z (some Y) = levelTerms G j Y := if_pos (hsub Y hY)
    have e1 : (G.stepGate (H.H x) hν j Y).op = prop (G.gen (H.H x) ν j Y) 1 := rfl
    have e2 : (G.stepGate (H.H x) hν j Y).inv = propInv (G.gen (H.H x) ν j Y) 1 := rfl
    rw [e1, e2, gen_eq_exactGen H j Y x]
    rw [e] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [hW]; beta_reduce; rw [corrV, e]; exact h1
    · rw [hWi]; beta_reduce; rw [corrVi, e]; exact h2
  have hprod : ∀ x, (l.map fun k => W k x * corrV H G hn hw τ c j Z k x).prod =
      ((corrList G j Z).map fun Y => (G.stepGate (H.H x) hν j Y).op).prod := fun x => by
    rw [hl, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun Y hY => (hstep Y hY x).1)
  have hprodi : ∀ x, (l.reverse.map fun k => corrVi H G hn hw τ c j Z k x * Wi k x).prod =
      ((corrList G j Z).reverse.map fun Y => (G.stepGate (H.H x) hν j Y).inv).prod := fun x => by
    rw [hl, ← List.map_reverse, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun Y hY => (hstep Y (List.mem_reverse.mp hY) x).2)
  -- the two compared steps
  have hc1 : #(commonLevelTerms G j Z) + 1 ≤ X :=
    (Nat.succ_le_succ (card_le_card fun Y hY => (mem_commonLevelTerms.mp hY).1)).trans (hcard _ _ hZ le_rfl)
  have hc2 := hcard _ _ hZ le_rfl
  have n1 := notMem_commonLevelTerms (G := G) (j := j) hZo
  have n2 := notMem_levelTerms (G := G) (i := j + 1) hZo
  have herr : 100 * ((l.length : ℝ) + 1) * (Real.exp (Nℓ * (2 * g * b)) * δ) ≤
      100 * Nℓ * (Real.exp (Nℓ * (2 * g * b)) * δ) := by gcongr
  have k1 :=
    key (ratioInv H hn hw τ c ν (commonLevelTerms G j Z) Z) (ratio H hn hw τ c ν (levelTerms G (j + 1) Z) Z)
    (hri _ _ n1 hc1) (hr _ _ n2 hc2)
  have k2 :=
    key (ratioInv H hn hw τ c ν (levelTerms G (j + 1) Z) Z) (ratio H hn hw τ c ν (commonLevelTerms G j Z) Z)
    (hri _ _ n2 hc2) (hr _ _ n1 hc1)
  clear key
  constructor
  · refine (k1.mono le_rfl le_rfl herr).congr fun x => ?_
    rw [hprod, hprodi, (corr_eq H hν j Z x).1, (compared_steps H hn hw hν hj₀ hfr hZ hτ hc x).1]
  · refine (k2.mono le_rfl le_rfl herr).congr fun x => ?_
    rw [hprod, hprodi, (corr_eq H hν j Z x).2, (compared_steps H hn hw hν hj₀ hfr hZ hτ hc x).2]

end Thermal

end Correction

section Blocks

open BlockFrame
open Restoration (after after_sublist blockGate blocksAt blockLayers adjLayers)

/-! ### Products of factors near one -/

section Prod
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q ρ : ℕ} [NeZero q]
  {A Λ μ P M δ : ℝ}

theorem one_add_pow_sub_one_le {t : ℝ} (ht : 0 ≤ t) {n k : ℕ} (hk : k ≤ n) (h : n * t ≤ 1 / 2) :
    (1 + t) ^ k - 1 ≤ 2 * (n * t) := by
  have hkn : (k : ℝ) * t ≤ n * t := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht
  have h1 : (1 + t) ^ k ≤ Real.exp (k * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) _
  have h0 : 0 ≤ (k : ℝ) * t := by positivity
  have h2 := Real.abs_exp_sub_one_le (x := k * t) (by rw [abs_of_nonneg h0]; linarith)
  rw [abs_of_nonneg h0] at h2
  have h3 := (abs_le.mp h2).2
  linarith

/-- **An ordered product of factors `1 + F i`, minus one.** -/
theorem NearWords.prod_sub_one (hΛ : 1 ≤ Λ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) {ι : Type*} (F : ι → 𝒳.Cfg → Op W q)
    (l : List ι) (h : ∀ i ∈ l, NearWords 𝒳 pos ρ A Λ μ P M δ (F i)) (hP0 : 0 ≤ P) (hM0 : 0 ≤ M) {n : ℕ}
    (hn : l.length ≤ n) (hP : n * (P + δ) ≤ 1 / 2) (hM : n * M ≤ 1 / 2) :
    NearWords 𝒳 pos ρ A Λ μ (2 * (n * P)) (2 * (n * M)) (4 * n * δ)
      fun x => (l.map fun i => 1 + F i x).prod - 1 := by
  have hnP : (n : ℝ) * P ≤ 1 / 2 := le_trans (by gcongr; linarith) hP
  have key : ∀ l' : List ι, (∀ i ∈ l', i ∈ l) → l'.length ≤ n →
      (∀ x, ‖(l'.map fun i => 1 + F i x).prod - 1‖ ≤ (1 + (P + δ)) ^ l'.length - 1) ∧
      NearWords 𝒳 pos ρ A Λ μ ((1 + P) ^ l'.length - 1) ((1 + M) ^ l'.length - 1)
        (2 * l'.length * (1 + P) ^ l'.length * δ) (fun x => (l'.map fun i => 1 + F i x).prod - 1) := by
    intro l'
    induction l' with
    | nil => exact fun _ _ => ⟨fun x => by simp, by simpa using NearWords.zero⟩
    | cons i l' ih =>
      intro h1 h2
      rw [List.length_cons] at h2
      obtain ⟨h3, h4⟩ := ih (fun j hj => h1 j (List.mem_cons_of_mem i hj)) (by omega)
      have h5 := h i (h1 i List.mem_cons_self)
      have hsmall : (1 + (P + δ)) ^ l'.length - 1 ≤ 1 :=
        (one_add_pow_sub_one_le (by linarith) (by omega) hP).trans (by linarith)
      have e : ∀ x, ((i :: l').map fun i => 1 + F i x).prod - 1 =
          F i x + F i x * ((l'.map fun i => 1 + F i x).prod - 1) + ((l'.map fun i => 1 + F i x).prod - 1) :=
            fun x => by
        rw [List.map_cons, List.prod_cons]; noncomm_ring
      have hp1 : (1 : ℝ) ≤ (1 + P) ^ l'.length := one_le_pow₀ (by linarith)
      refine ⟨fun x => ?_, ?_⟩
      · rw [e, List.length_cons, pow_succ']
        have h6 := h5.norm_le hΛ x
        have h7 := h3 x
        calc _ ≤ (P + δ) + (P + δ) * ((1 + (P + δ)) ^ l'.length - 1) + ((1 + (P + δ)) ^ l'.length - 1) :=
              norm_add₃_le.trans (add_le_add (add_le_add h6 ((norm_mul_le _ _).trans
                (mul_le_mul h6 h7 (norm_nonneg _) (by linarith)))) h7)
          _ = _ := by ring
      · have h6 := (h5.add (h5.mul_of_norm_le hΛ hμ h4 fun x => (h3 x).trans hsmall)).add h4
        refine (h6.mono (le_of_eq ?_) (le_of_eq ?_) ?_).congr e
        · rw [List.length_cons, pow_succ']; ring
        · rw [List.length_cons, pow_succ']; ring
        · rw [List.length_cons, pow_succ']
          push_cast
          have h8 : (1 : ℝ) ≤ (1 + P) * (1 + P) ^ l'.length :=
            one_le_mul_of_one_le_of_one_le (by linarith) hp1
          nlinarith [mul_nonneg hδ (sub_nonneg.mpr h8)]
  refine (key l (fun _ h => h) hn).2.mono (one_add_pow_sub_one_le hP0 hn hnP)
    (one_add_pow_sub_one_le hM0 hn hM) ?_
  have h1 := one_add_pow_sub_one_le hP0 hn hnP
  have h2 : (1 + P) ^ l.length ≤ 2 := by linarith
  have h3 : (l.length : ℝ) ≤ n := by exact_mod_cast hn
  calc _ ≤ 2 * (n : ℝ) * 2 * δ := by gcongr
    _ = _ := by ring

end Prod

/-! ### Labels for families of gates -/

theorem exists_label {α γ ι : Type*} [Nonempty ι] (F : ι → α → γ) : ∀ (gs : List (ι → γ)) (ks : List α),
    (∀ x, (gs.map fun g => g x) = ks.map (F x)) → ∀ g ∈ gs, ∃ k ∈ ks, ∀ x, g x = F x k := by
  intro gs
  induction gs with
  | nil => intro ks _ g hg; simp at hg
  | cons g gs ih =>
    intro ks h
    match ks with
    | [] => exact absurd (h (Classical.arbitrary ι)) (by simp)
    | k :: ks =>
      have h1 : ∀ x, g x = F x k ∧ (gs.map fun g => g x) = ks.map (F x) := fun x => by
        have := h x
        simpa using this
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact ⟨k, List.mem_cons_self, fun x => (h1 x).1⟩
      · obtain ⟨k', hk', h2⟩ := ih ks (fun x => (h1 x).2) g' hg'
        exact ⟨k', List.mem_cons_of_mem k hk', h2⟩

theorem exists_label₂ {α γ ι : Type*} [Nonempty ι] (F : ι → α → γ) (Gs : List (List (ι → γ)))
    (Ks : List (List α)) (h : ∀ x, (Gs.map fun l => l.map fun g => g x) = Ks.map fun l => l.map (F x)) :
    ∀ l ∈ Gs, ∀ g ∈ l, ∃ k, ∀ x, g x = F x k := by
  intro l hl g hg
  obtain ⟨l', -, h1⟩ :=
    exists_label (fun x (l : List α) => l.map (F x)) (Gs.map fun l x => l.map fun g => g x) Ks
    (fun x => by rw [List.map_map]; exact h x) _ (List.mem_map_of_mem hl)
  obtain ⟨k, -, h2⟩ := exists_label F l l' h1 g hg
  exact ⟨k, h2⟩

section Thermal
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε : ℝ} (H : InputHam 𝒳 q r₀ b ε)
  {G : Scales L r₀} {n w : ℕ} (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n) {m : ℕ} {τ : Fin m → ℝ} {c : Fin m → ℂ}
  {T η g : ℝ} {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-! ### Counting -/

/-- A bound for all numbers of terms that occur up to the level `j + 1`. -/
def countBound (r₀ σ : ℕ) : ℕ := (6 * σ + 1) ^ 2 * GateBlocks.setsAt r₀ + 2

theorem card_levelTerms_le {i j : ℕ} (hj : j + 1 ≤ G.p) (hi : i ≤ j + 1) {Z : Finset (Site L)}
    (hZ : Z ∈ G.late j) :
    #(levelTerms G i Z) + 1 ≤ countBound r₀ (G.side (j + 1)) := by
  classical
  obtain ⟨hZo, hlev⟩ := G.mem_late.mp hZ
  -- the region has at most the size of a tile
  have hreg : DiamLE (G.region i Z) (2 * G.side (j + 1)) := by
    rcases Nat.lt_or_ge i (G.lev Z) with h | h
    · rw [G.region_of_lt h]
      have h1 := G.len_le_side hj
      have h2 := G.len_mono hi
      intro x hx y hy
      rw [Scales.mem_ball] at hx hy
      have h3 := Site.dist_triangle x (Scales.anchor Z) y
      rw [Site.dist_comm (Scales.anchor Z) y] at h3
      omega
    · rw [G.region_of_le h]
      have h1 : G.lev Z = j + 1 := by omega
      rw [h1]
      exact tile_diamLE (G.num_pos _) _
  have h1 : #((levelTerms G i Z).erase ∅) ≤ (6 * G.side (j + 1) + 1) ^ 2 * GateBlocks.setsAt r₀ := by
    refine (GateBlocks.card_terms_le (W := G.region i Z) fun Y hY => ?_).trans (Nat.mul_le_mul_right _
      ((GateBlocks.card_le_of_diamLE hreg).trans (Nat.pow_le_pow_left (by omega) 2)))
    obtain ⟨h2, h3⟩ := mem_erase.mp hY
    obtain ⟨-, h4, h5⟩ := mem_levelTerms.mp h3
    have h6 := nonempty_iff_ne_empty.mpr h2
    exact ⟨h6, h5, h4 (Scales.anchor_mem h6)⟩
  have h2 := pred_card_le_card_erase (s := levelTerms G i Z) (a := (∅ : Finset (Site L)))
  unfold countBound; omega

theorem length_le_countBound {j : ℕ} {l : List (Finset (Site L))} (hl : l.Sublist (G.late j))
    {k : ℕ × ℕ} (h : ∀ Y ∈ l, Scales.anchor Y ∈ G.zone (j + 1) k) :
    l.length + 1 ≤ countBound r₀ (G.side (j + 1)) := by
  classical
  rw [← List.toFinset_card_of_nodup (hl.nodup (G.nodup_late j))]
  have h1 : #l.toFinset ≤ (6 * G.side (j + 1) + 1) ^ 2 * GateBlocks.setsAt r₀ := by
    refine (GateBlocks.card_terms_le (W := G.zone (j + 1) k) fun Y hY => ?_).trans (Nat.mul_le_mul_right _
      ((GateBlocks.card_le_of_diamLE (G.zone_diamLE (j + 1) k)).trans (Nat.pow_le_pow_left (by omega) 2)))
    have hY := List.mem_toFinset.mp hY
    obtain ⟨h2, h3⟩ := G.mem_order.mp (G.mem_late.mp (hl.subset hY)).1
    exact ⟨G.nonempty_of_lev_pos h2, h3, h Y hY⟩
  unfold countBound; omega

include H in
theorem corrList_length_le {j : ℕ} (hj : j + 1 ≤ G.p) {Z : Finset (Site L)} (hZ : Z ∈ G.late j) :
    (corrList G j Z).length + 1 ≤ countBound r₀ (G.side (j + 1)) := by
  set x₀ : 𝒳.Cfg := (fun _ => false, fun _ => false)
  have hsub : (corrList G j Z).Sublist (G.late j) := (reached_sublist _ _ _ _).trans (after_sublist _ Z)
  refine length_le_countBound hsub (k := (G.block (j + 1) Z).2) fun Y hY => ?_
  refine G.corr_supp_subset (H.H x₀) rapid_F hj hZ ?_
  have h1 : (G.corr (H.H x₀) rapid_F j Z).supp = (G.region j Z ∪ G.region (j + 1) Z) ∪
      suppUnion (G.region j) (corrList G j Z) := cone_map _ _ _
  rw [h1]
  refine mem_union_right _ (subset_suppUnion hY ?_)
  rw [G.region_of_lt (G.mem_late.mp (hsub.subset hY)).2, Scales.mem_ball, Site.dist_self]
  exact Nat.zero_le _

/-! ### The gates of the length layers -/

/-- The gate of one block of corrections. -/
def corrBlock (ν : ℝ → ℂ) (hν : RapidKernel ν) {j : ℕ} (hj : j + 1 ≤ G.p) (x : 𝒳.Cfg) (k : ℕ × (ℕ × ℕ)) :
    Gate (Site L) q :=
  blockGate (G.late j) (G.corr (H.H x) hν j) (G.block (j + 1)) (fun b => G.zone (j + 1) b.2)
    (fun _ hZ => G.corr_supp_subset (H.H x) hν hj hZ) k

/-- **One block of corrections as a word sum.** -/
theorem corrBlock_words {j₀ j ρ : ℕ} {A Λ Λ' μ P M δ : ℝ} (hj₀ : j₀ ≤ j) (hj : j + 1 ≤ G.p)
    (hfr : r₀ + 48 * (L / n) ≤ G.len j₀ / 100)
    (hs : StepWords H hn hw τ c ν (countBound r₀ (G.side (j + 1))) ρ A Λ μ P M δ T η g) (hΛ' : 1 ≤ Λ')
    (hΛ : Real.exp (2 * g * (648 * r₀ * b * ((ρ + 2 * (600 * G.side j₀) : ℕ) : ℝ) ^ 2 / G.side j₀)) * Λ' ≤ Λ)
    (hμ : 0 ≤ μ) (hP0 : 0 ≤ P) (hM0 : 0 ≤ M) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {X : ℕ}
    (hX : countBound r₀ (G.side (j + 1)) = X)
    (hP : X * (12 * P + 100 * X * (Real.exp (X * (2 * g * b)) * δ)) ≤ 1 / 2) (hM : X * (12 * M) ≤ 1 / 2)
    (k : ℕ × (ℕ × ℕ)) :
    NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * (600 * G.side j₀))
        (A * baseSize b ε g ^ (2 * ((2 * (ρ + 2 * (600 * G.side j₀)) + 1) ^ 2 * GateBlocks.setsAt r₀))) Λ' μ
        (2 * (X * (12 * P))) (2 * (X * (12 * M))) (4 * X * (100 * X * (Real.exp (X * (2 * g * b)) * δ)))
        (fun x => (corrBlock H ν hν hj x k).op - 1) ∧
      NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * (600 * G.side j₀))
        (A * baseSize b ε g ^ (2 * ((2 * (ρ + 2 * (600 * G.side j₀)) + 1) ^ 2 * GateBlocks.setsAt r₀))) Λ' μ
        (2 * (X * (12 * P))) (2 * (X * (12 * M))) (4 * X * (100 * X * (Real.exp (X * (2 * g * b)) * δ)))
        (fun x => (corrBlock H ν hν hj x k).inv - 1) := by
  classical
  rw [hX] at hs
  have hX1 : 1 ≤ X := by rw [← hX]; unfold countBound; omega
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  set e : ℝ := Real.exp (X * (2 * g * b)) * δ with he
  have he0 : 0 ≤ e := by positivity
  set l := (G.late j).filter fun Z => decide (G.block (j + 1) Z = k) with hl
  have hlsub : l.Sublist (G.late j) := List.filter_sublist
  have hlen : l.length ≤ X := by
    have h1 := length_le_countBound hlsub (k := k.2) fun Y hY => by
      have h2 := of_decide_eq_true (List.mem_filter.mp hY).2
      rw [← h2]
      exact G.mem_zone_self (j + 1) _
    rw [hX] at h1; omega
  have hcorr : ∀ Z ∈ l, _ := fun Z hZ => corr_words H hn hw hν (Nℓ := X) hj₀ hj hfr (hlsub.subset hZ) hs
    (fun i Y hY hi => (card_levelTerms_le hj hi hY).trans hX.le) hX1
    ((corrList_length_le H hj (hlsub.subset hZ)).trans hX.le) hΛ' hΛ hμ hP0 hM0 hδ hδ1 (by
      rw [← he]
      have h1 : (X : ℝ) * (P + e) ≤ X * (12 * P + 100 * X * e) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : e ≤ X * e := le_mul_of_one_le_left he0 hX1'
        nlinarith
      exact h1.trans hP) (by nlinarith)
  rw [← he] at hcorr
  have hop : ∀ x, (corrBlock H ν hν hj x k).op =
      (l.map fun Z => 1 + ((G.corr (H.H x) hν j Z).op - 1)).prod := fun x => by
    simp only [add_sub_cancel]
    change gprod (l.map (G.corr (H.H x) hν j)) = _
    rw [gprod, List.map_map]; rfl
  have hinv : ∀ x, (corrBlock H ν hν hj x k).inv =
      (l.reverse.map fun Z => 1 + ((G.corr (H.H x) hν j Z).inv - 1)).prod := fun x => by
    simp only [add_sub_cancel]
    change ginv (l.map (G.corr (H.H x) hν j)) = _
    rw [ginv, ← List.map_reverse, List.map_map]; rfl
  constructor
  · refine (NearWords.prod_sub_one hΛ' hμ (by positivity) (fun Z x => (G.corr (H.H x) hν j Z).op - 1) l
      (fun Z hZ => (hcorr Z hZ).1) (by positivity) (by positivity) hlen hP hM).congr fun x => ?_
    rw [hop]
  · refine
      (NearWords.prod_sub_one hΛ' hμ (by positivity) (fun Z x => (G.corr (H.H x) hν j Z).inv - 1) l.reverse
      (fun Z hZ => (hcorr Z (List.mem_reverse.mp hZ)).2) (by positivity) (by positivity)
      (by rwa [List.length_reverse]) hP hM).congr fun x => ?_
    rw [hinv]

/-- The gates of `lengthLayers` are the adjoints of the blocks, in positions that do not depend on the input.
-/
theorem lengthLayers_eq {j : ℕ} (hj : j + 1 ≤ G.p) (x : 𝒳.Cfg) : G.lengthLayers (H.H x) j =
    (((List.range 256).map fun a =>
      (blocksAt (G.late j) (G.block (j + 1)) (G.height (j + 1) (j + 1)) a).reverse).reverse).map
      fun l => l.map fun k => (corrBlock H Kernel.nuF rapid_F hj x k).adj := by
  rw [Scales.lengthLayers, dif_pos hj, adjLayers, Scales.corrLayers, blockLayers, List.map_reverse,
    List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp, List.map_reverse, List.map_map]
  rfl

end Thermal

end Blocks

end LocalExpectations
