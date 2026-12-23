import GibbsDepth.ExecGeometry

/-!
# Tools for the global update in `ParallelUpdate.lean`

* `ParallelUpdate.exec_fixed`: the executor in a box, as `ExecGeometry.exec_block`, with a fixed circuit
  between two groups of rounds and with the data of the regions at any places off the work sites. The key,
  its copies and the blank spins are present during the whole circuit. `exec_block` is the case of one group
  and no fixed circuit. `ParallelUpdate.select_twice` is the part about the key.
* `ParallelUpdate.exists_small_rounds`, `ParallelUpdate.regions_le`: rounds with too many regions are
  divided.
* `ParallelUpdate.prod_filter_mul_prod_filter`: a product of commuting factors with some of them first.
* `ParallelUpdate.letterProj_permOp_star`, `ParallelUpdate.permOp_star_mulVec_blank`: permutations of blank
  sites.
* `ParallelUpdate.far_boxes`: two squares of side `L / 4` at a distance larger than `L / 4`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open WordPhase Blocks LocalUpdates

namespace ParallelUpdate
open ExecGeometry

/-! ### The selection by the key, with a fixed operator between the regions -/

section Selection
variable {Y V K ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  {D : ι → Type*} [∀ ρ, Fintype (D ρ)] [∀ ρ, DecidableEq (D ρ)] {q : ℕ} [NeZero q] {m w' : ℕ}

/-- **The average over the key**, as in `select_regions`, with a fixed operator `B` between two lists of
regions. The key and its copies are present during all operations. -/
theorem select_twice (ε : V ⊕ KeySpins K m w' ↪ Y) (r : ∀ ρ, D ρ ↪ V) (t : ι → Fin (m + 1) × Fin (m + 1))
    (G : ∀ ρ, Word K q → Op (D ρ) q) (l₂ l₁ : List ι) (B : Op V q) {P : Op (K ⊕ Fin w') q}
    {R : Op (KeySpins K m w') q} (hR : ∀ b, R b 0 = ∑ x, if fullWord m x = b then P x 0 else 0)
    {p : Word K q → ℝ} (hp : ∀ κ, p κ = ∑ g : Word (Fin w') q, ‖P (Sum.elim κ g) 0‖ ^ 2) :
    letterProj (univ.map (Function.Embedding.inr.trans ε)) 0 *
        ((extendOp (Function.Embedding.inr.trans ε) R)ᴴ *
          ((l₂.map fun ρ => extendOp (((r ρ).sumMap (copyAt K w' (t ρ))).trans ε) (choice (G ρ))).prod *
            extendOp (Function.Embedding.inl.trans ε) B *
            (l₁.map fun ρ => extendOp (((r ρ).sumMap (copyAt K w' (t ρ))).trans ε) (choice (G ρ))).prod) *
          extendOp (Function.Embedding.inr.trans ε) R) *
        letterProj (univ.map (Function.Embedding.inr.trans ε)) 0 =
      (∑ κ, (p κ : ℂ) •
        ((l₂.map fun ρ => extendOp ((r ρ).trans (Function.Embedding.inl.trans ε)) (G ρ κ)).prod *
          extendOp (Function.Embedding.inl.trans ε) B *
          (l₁.map fun ρ => extendOp ((r ρ).trans (Function.Embedding.inl.trans ε)) (G ρ κ)).prod)) *
        letterProj (univ.map (Function.Embedding.inr.trans ε)) 0 := by
  let S (ρ : ι) : Op (V ⊕ KeySpins K m w') q := extendOp ((r ρ).sumMap (copyAt K w' (t ρ))) (choice (G ρ))
  let U (ρ : ι) (x : Word (KeySpins K m w') q) : Op V q :=
    extendOp (r ρ) (G ρ fun i => x (copyAt K w' (t ρ) i))
  have h1 (ρ : ι) (x : Word (KeySpins K m w') q) : S ρ * addWord Function.Embedding.inl (Sum.elim 0 x) =
      addWord Function.Embedding.inl (Sum.elim 0 x) * U ρ x := by
    have h3 := extendOp_choice_mul_addWord (copyAt K w' (t ρ)) (fun κ => extendOp (r ρ) (G ρ κ)) x
    rw [choice_extendOp, ← extendOp_trans] at h3
    have h4 : ((r ρ).sumMap (Function.Embedding.refl K)).trans ((Function.Embedding.refl V).sumMap
        (copyAt K w' (t ρ))) = (r ρ).sumMap (copyAt K w' (t ρ)) := by
      ext y; rcases y with y | y <;> rfl
    rwa [h4] at h3
  have h2 (l : List ι) : (l.map fun ρ => extendOp (((r ρ).sumMap (copyAt K w' (t ρ))).trans ε)
      (choice (G ρ))).prod = extendOp ε (l.map S).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun ρ _ => extendOp_trans _ _ _)
  have h3 := select_element ε (S := (l₂.map S).prod * extendOp Function.Embedding.inl B * (l₁.map S).prod)
    (U := fun x => (l₂.map fun ρ => U ρ x).prod * B * (l₁.map fun ρ => U ρ x).prod) (fun x => by
      rw [Matrix.mul_assoc, list_prod_intertwine fun ρ _ => h1 ρ x, Matrix.mul_assoc _ (extendOp _ B),
        ← Matrix.mul_assoc (extendOp _ B), extendOp_mul_addWord, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ _ (_ * _), list_prod_intertwine fun ρ _ => h1 ρ x]
      simp only [Matrix.mul_assoc]) R
  have h5 : extendOp (Function.Embedding.inl.trans ε) B = extendOp ε (extendOp Function.Embedding.inl B) :=
    extendOp_trans _ _ _
  rw [map_mul, map_mul, ← h5, ← h2, ← h2] at h3
  rw [h3, sum_copies hR hp _ (fun κ => (l₂.map fun ρ => extendOp (r ρ) (G ρ κ)).prod * B *
      (l₁.map fun ρ => extendOp (r ρ) (G ρ κ)).prod) fun x => rfl, map_sum]
  congr 1
  refine sum_congr rfl fun κ _ => ?_
  have h4 (l : List ι) : extendOp (Function.Embedding.inl.trans ε)
      (l.map fun ρ => extendOp (r ρ) (G ρ κ)).prod =
        (l.map fun ρ => extendOp ((r ρ).trans (Function.Embedding.inl.trans ε)) (G ρ κ)).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun ρ _ => (extendOp_trans _ _ _).symm)
  rw [map_smul, map_mul, map_mul, h4, h4]

end Selection

/-! ### Rounds of regions with a fixed circuit between them -/

section Exec
variable {L q : ℕ} [NeZero L] [NeZero q] {A : Finset (Site L)} {c R s d n : ℕ} {a b : ZMod L}

/-- **Rounds of regions with a fixed circuit between them.** This is `exec_block` with two changes. The data
of a region are moved to the places `r ρ`, and a fixed circuit `V` of depth `D₀` that does not act on `A` is
applied between the rounds `rs₁` and the rounds `rs₂`. The key, its copies and the blank spins of all regions
stay in `A`. -/
theorem exec_fixed (hn : n ≤ L) (hs : 0 < s) (hsn : s ≤ n) (hR : R ≤ (n / s) ^ 2) (hA : A ⊆ box a b n n)
    {K ι : Type} [Fintype K] [DecidableEq K] {w w' : ℕ} {p : Word K q → ℝ} {D : ι → Type}
    [∀ ρ, Fintype (D ρ)] [∀ ρ, DecidableEq (D ρ)] {G : ∀ ρ, Word K q → Op (D ρ) q} (r : ∀ ρ, D ρ ↪ Site L)
    {rs₂ rs₁ : List (List ι)} (hlaw : KeyLaw d w' p) (hblock : ∀ ρ, HasBlock d w 1 (choice (G ρ)))
    (hnd : (rs₂ ++ rs₁).flatten.Nodup) (hc : (rs₂ ++ rs₁).length ≤ c)
    (hdis : ∀ l ∈ rs₂ ++ rs₁, l.length ≤ R ∧ l.Pairwise fun ρ ρ' => ∀ x y, r ρ x ≠ r ρ' y)
    (hr : ∀ ρ ∈ (rs₂ ++ rs₁).flatten, ∀ x, r ρ x ∈ box a b n n ∧ r ρ x ∉ A)
    (harea : ∀ ρ, Fintype.card (D ρ) + Fintype.card K + w ≤ s ^ 2) (hkey : Fintype.card K + w' ≤ s ^ 2)
    (hwork : (4 * (rs₂ ++ rs₁).flatten.length + 1) * Fintype.card K + (rs₂ ++ rs₁).flatten.length * w + w' ≤
      #A) {V : Op (Site L) q} {D₀ : ℕ} (hV : DepthOn (box a b n n) D₀ V) (hVs : SupportedOn Aᶜ V) :
    ∃ W : Op (Site L) q, DepthOn (box a b n n) (execDepth c n s d d + D₀) W ∧
      letterProj A 0 * W * letterProj A 0 = (∑ κ, (p κ : ℂ) •
        ((rs₂.flatten.map fun ρ => extendOp (r ρ) (G ρ κ)).prod * V *
          (rs₁.flatten.map fun ρ => extendOp (r ρ) (G ρ κ)).prod)) * letterProj A 0 := by
  classical
  obtain ⟨P₀, hP₀, hp⟩ := hlaw
  choose _ F hF hFG using hblock
  -- the number of regions is less than `(m + 1) ^ 2`
  have hN : (rs₂ ++ rs₁).flatten.length ≤ c * R := length_flatten_le hc fun l hl => (hdis l hl).1
  have hlist : (rs₂ ++ rs₁).flatten = rs₂.flatten ++ rs₁.flatten := List.flatten_append
  generalize hl : (rs₂ ++ rs₁).flatten = l at *
  obtain ⟨m, hm1, hm2⟩ : ∃ m, m * m ≤ l.length ∧ l.length < (m + 1) * (m + 1) :=
    ⟨Nat.sqrt l.length, Nat.sqrt_le _, Nat.lt_succ_sqrt _⟩
  have hmn : m ≤ c * n := by
    have h1 : R ≤ n * n := hR.trans (by
      rw [sq]; exact Nat.mul_le_mul (Nat.div_le_self n s) (Nat.div_le_self n s))
    have h2 : m * m ≤ (c * n) * (c * n) := by
      calc m * m ≤ c * R := hm1.trans hN
        _ ≤ (c * c) * (n * n) := Nat.mul_le_mul (Nat.le_mul_self c) h1
        _ = _ := by ring
    exact Nat.mul_self_le_mul_self_iff.mp h2
  -- the blank sites
  obtain ⟨ψ₀⟩ : Nonempty (KeySpins K m w' ⊕ (Fin l.length × Fin w) ↪ A) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have h1 : (m + 1) * (m + 1) ≤ 4 * l.length + 1 := by nlinarith [Nat.le_mul_self m]
    have h2 := Nat.mul_le_mul_right (Fintype.card K) h1
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    omega
  let ψ : KeySpins K m w' ⊕ (Fin l.length × Fin w) ↪ Site L := ψ₀.trans (Function.Embedding.subtype _)
  have hψ (x) : ψ x ∈ A := (ψ₀ x).2
  have hrA {ρ : ι} (h : ρ ∈ l) (y : D ρ) (x) : r ρ y ≠ ψ x := fun e => (hr ρ h y).2 (e ▸ hψ x)
  have hidx {ρ : ι} (h : ρ ∈ l) : l.idxOf ρ < l.length := List.idxOf_lt_length_iff.mpr h
  have hidx' {ρ ρ' : ι} (h : ρ ∈ l) (h' : ρ' ∈ l) (hne : ρ ≠ ρ') : l.idxOf ρ ≠ l.idxOf ρ' := fun e =>
    hne ((List.idxOf_inj h).mp e)
  let t (ρ : ι) : Fin (m + 1) × Fin (m + 1) :=
    (⟨l.idxOf ρ / (m + 1), Nat.div_lt_of_lt_mul (List.idxOf_le_length.trans_lt hm2)⟩,
      ⟨l.idxOf ρ % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
  have ht {ρ ρ' : ι} (h : ρ ∈ l) (h' : ρ' ∈ l) (hne : ρ ≠ ρ') : t ρ ≠ t ρ' := fun e => by
    refine hidx' h h' hne ?_
    rw [← Nat.div_add_mod (l.idxOf ρ) (m + 1), ← Nat.div_add_mod (l.idxOf ρ') (m + 1)]
    have e1 : l.idxOf ρ / (m + 1) = l.idxOf ρ' / (m + 1) := congrArg (fun z => (z.1 : ℕ)) e
    have e2 : l.idxOf ρ % (m + 1) = l.idxOf ρ' % (m + 1) := congrArg (fun z => (z.2 : ℕ)) e
    rw [e1, e2]
  -- the places of the spins of a region
  let f (ρ : ι) (h : ρ ∈ l) : (D ρ ⊕ K) ⊕ Fin w ↪ Site L :=
    ⟨Sum.elim (Sum.elim (r ρ) fun i => ψ (Sum.inl (copyAt K w' (t ρ) i))) fun u =>
        ψ (Sum.inr (⟨l.idxOf ρ, hidx h⟩, u)), by
      refine Function.Injective.sumElim (Function.Injective.sumElim (r ρ).injective (fun i i' e => ?_)
        fun y i => hrA h y _) (fun u u' e => ?_) fun x u e => ?_
      · exact (copyAt K w' (t ρ)).injective (Sum.inl_injective (ψ.injective e))
      · exact congrArg Prod.snd (Sum.inr_injective (ψ.injective e))
      · rcases x with y | i
        · exact hrA h y _ e
        · cases ψ.injective e⟩
  have hfbox (ρ h) (x) : f ρ h x ∈ box a b n n := by
    rcases x with (y | i) | u
    · exact (hr ρ h y).1
    · exact hA (hψ _)
    · exact hA (hψ _)
  -- the spins of the key, and all other sites
  let ψB : KeySpins K m w' ↪ Site L := Function.Embedding.inl.trans ψ
  let SB : Finset (Site L) := univ.map ψB
  have hSB (x) : ψ (Sum.inl x) ∈ SB := mem_map.mpr ⟨x, mem_univ _, rfl⟩
  have hSBA : SB ⊆ A := fun y hy => by
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy
    exact hψ _
  let V₀ := {y : Site L // y ∉ SB}
  let ε : V₀ ⊕ KeySpins K m w' ↪ Site L := ⟨Sum.elim Subtype.val ψB,
    Function.Injective.sumElim Subtype.val_injective ψB.injective fun y x e =>
      y.2 (e ▸ mem_map_of_mem _ (mem_univ x))⟩
  have hεB : Function.Embedding.inr.trans ε = ψB := rfl
  -- the work sites of a region
  let Q (ρ : ι) : Finset (Site L) := univ.map (r ρ)
  have hQA {ρ : ι} (h : ρ ∈ l) : Disjoint (Q ρ) A := disjoint_left.mpr fun y hy => by
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy
    exact (hr ρ h x).2
  let W (ρ : ι) : Finset (Site L) :=
    ({x | (x.1 : ℕ) = l.idxOf ρ} : Finset (Fin l.length × Fin w)).map (Function.Embedding.inr.trans ψ)
  have hW (ρ : ι) (y : Site L) : y ∈ W ρ ↔
      ∃ x : Fin l.length × Fin w, (x.1 : ℕ) = l.idxOf ρ ∧ ψ (Sum.inr x) = y := by
    simp only [W, mem_map, mem_filter, mem_univ, true_and]
    rfl
  have hWA (ρ : ι) : W ρ ⊆ A := fun y hy => by
    obtain ⟨x, -, rfl⟩ := (hW ρ y).mp hy
    exact hψ _
  have hWB (ρ : ι) : Disjoint SB (W ρ) := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy
    obtain ⟨x', -, e⟩ := (hW ρ _).mp hy'
    cases ψ.injective e
  have hWW {ρ ρ' : ι} (h : ρ ∈ l) (h' : ρ' ∈ l) (hne : ρ ≠ ρ') : Disjoint (W ρ) (W ρ') := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := (hW ρ _).mp hy
    obtain ⟨x', hx', e⟩ := (hW ρ' _).mp hy'
    have := Sum.inr_injective (ψ.injective e)
    exact hidx' h h' hne (by rw [← hx, ← hx', this])
  have hQW {ρ : ι} (h : ρ ∈ l) (ρ' : ι) : Disjoint (Q ρ ∪ SB) (W ρ') :=
    disjoint_union_left.mpr ⟨disjoint_of_subset_right (hWA ρ') (hQA h), hWB ρ'⟩
  have hWf (ρ : ι) (h : ρ ∈ l) : W ρ = univ.map (Function.Embedding.inr.trans (f ρ h)) := by
    ext y
    rw [hW, mem_map]
    constructor
    · rintro ⟨⟨j, u⟩, hx, rfl⟩
      exact ⟨u, mem_univ _, congrArg ψ (congrArg Sum.inr (Prod.ext (Fin.ext hx.symm) rfl))⟩
    · rintro ⟨u, -, rfl⟩
      exact ⟨(⟨l.idxOf ρ, hidx h⟩, u), rfl, rfl⟩
  -- the data of a region and its copy of the key
  let r' (ρ : {ρ // ρ ∈ l}) : D ρ ↪ V₀ := ⟨fun y => ⟨r ρ y, fun h => (hr ρ ρ.2 y).2 (hSBA h)⟩, fun y y' e =>
    (r ρ).injective (congrArg (fun z : V₀ => (z : Site L)) e)⟩
  let g (ρ : {ρ // ρ ∈ l}) : D ρ ⊕ K ↪ Site L := ((r' ρ).sumMap (copyAt K w' (t ρ))).trans ε
  have hfg (ρ h) : Function.Embedding.inl.trans (f ρ h) = g ⟨ρ, h⟩ :=
    Function.Embedding.ext fun y => by rcases y with y | y <;> rfl
  -- the circuits of the regions, and their matrix elements between blank work sites
  let T (ρ : ι) : Op (Site L) q := if h : ρ ∈ l then extendOp (f ρ h) (F ρ) else 1
  let C (ρ : ι) : Op (Site L) q := if h : ρ ∈ l then extendOp (g ⟨ρ, h⟩) (choice (G ρ)) else 1
  have hT (ρ : ι) (h : ρ ∈ l) : T ρ = extendOp (f ρ h) (F ρ) := dif_pos h
  have hC (ρ : ι) (h : ρ ∈ l) : C ρ = extendOp (g ⟨ρ, h⟩) (choice (G ρ)) := dif_pos h
  have hTC : ∀ ρ ∈ l, letterProj (W ρ) 0 * T ρ * letterProj (W ρ) 0 =
      C ρ * letterProj (W ρ) 0 := fun ρ h => by
    rw [hT ρ h, hC ρ h, hWf ρ h, blank_element, hfg ρ h]
    have h1 : (addWord Function.Embedding.inl 0)ᴴ * F ρ * addWord Function.Embedding.inl 0 =
        choice (G ρ) := by
      have := hFG ρ
      rwa [Complex.ofReal_one, inv_one, one_smul] at this
    rw [h1]
  have hTs : ∀ ρ ∈ l, SupportedOn ((Q ρ ∪ SB) ∪ W ρ) (T ρ) := fun ρ h => by
    rw [hT ρ h]
    refine (supportedOn_extendOp (f ρ h) (SupportedOn.univ _)).mono fun y hy => ?_
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy
    rcases x with (y | i) | u
    · exact mem_union_left _ (mem_union_left _ (mem_map_of_mem _ (mem_univ y)))
    · exact mem_union_left _ (mem_union_right _ (hSB _))
    · exact mem_union_right _ ((hW ρ _).mpr ⟨(⟨l.idxOf ρ, hidx h⟩, u), rfl, rfl⟩)
  have hCs : ∀ ρ ∈ l, SupportedOn (Q ρ ∪ SB) (C ρ) := fun ρ h => by
    rw [hC ρ h]
    refine (supportedOn_extendOp _ (SupportedOn.univ _)).mono fun y hy => ?_
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy
    rcases x with y | i
    · exact mem_union_left _ (mem_map_of_mem _ (mem_univ y))
    · exact mem_union_right _ (hSB _)
  -- the list of all regions, with the fixed circuit in the middle
  let l' : List (Option ι) := rs₂.flatten.map some ++ none :: rs₁.flatten.map some
  have hl' {ρ : ι} (h : some ρ ∈ l') : ρ ∈ l := by
    rw [hlist]
    simpa [l'] using h
  have hnd' : l'.Nodup := by
    refine List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp, ?_⟩)
    rw [← List.map_append, ← hlist]
    exact hnd.map (Option.some_injective _)
  have hsplit (X : ι → Op (Site L) q) : (l'.map fun o => o.elim V X).prod =
      (rs₂.flatten.map X).prod * V * (rs₁.flatten.map X).prod := by
    simp only [l', List.map_append, List.map_cons, List.map_map, List.prod_append, List.prod_cons,
      Matrix.mul_assoc]
    rfl
  have hdisj : ∀ {o o' : Option ι}, o ∈ l' → o' ∈ l' → o ≠ o' →
      Disjoint (o.elim Aᶜ fun ρ => (Q ρ ∪ SB) ∪ W ρ) (o'.elim ∅ W) := by
    rintro (_ | ρ) (_ | ρ') h h' hne
    · exact disjoint_empty_right _
    · exact disjoint_of_subset_right (hWA ρ') disjoint_compl_left
    · exact disjoint_empty_right _
    · exact disjoint_union_left.mpr ⟨hQW (hl' h) ρ', hWW (hl' h) (hl' h') fun e => hne (congrArg some e)⟩
  have e1 := blank_list_prod (l := l') (W := fun o => o.elim ∅ W)
    (S := fun o => o.elim Aᶜ fun ρ => (Q ρ ∪ SB) ∪ W ρ) (S' := fun o => o.elim Aᶜ fun ρ => Q ρ ∪ SB)
    (T := fun o => o.elim V T) (C := fun o => o.elim V C)
    (hnd'.imp_of_mem fun h h' hne => ⟨hdisj h h' hne, hdisj h' h hne.symm⟩)
    (by
      rintro (_ | ρ) h
      · exact hVs
      · exact hTs ρ (hl' h))
    (by
      rintro (_ | ρ) h
      · exact hVs
      · exact hCs ρ (hl' h))
    (by
      rintro (_ | ρ) h (_ | ρ') h'
      · exact disjoint_empty_right _
      · exact disjoint_of_subset_right (hWA ρ') disjoint_compl_left
      · exact disjoint_empty_right _
      · exact hQW (hl' h) ρ')
    (by
      rintro (_ | ρ) h
      · change letterProj ∅ 0 * V * letterProj ∅ 0 = V * letterProj ∅ 0
        rw [← hVs.mul_comm (FreeCircuits.supportedOn_letterProj ∅ 0) (disjoint_empty_right _),
          Matrix.mul_assoc, (letterProj_isProj _ _).sq]
      · exact hTC ρ (hl' h))
  rw [hsplit T, hsplit C] at e1
  have hWl : suppUnion (fun o : Option ι => o.elim ∅ W) l' ⊆ A := suppUnion_subset_iff.mpr fun o _ => by
    rcases o with _ | ρ
    · exact empty_subset A
    · exact hWA ρ
  have hBW : Disjoint SB (suppUnion (fun o : Option ι => o.elim ∅ W) l') := disjoint_suppUnion_right.mpr
    fun o _ => by
      rcases o with _ | ρ
      · exact disjoint_empty_right _
      · exact hWB ρ
  generalize suppUnion (fun o : Option ι => o.elim ∅ W) l' = Wl at e1 hWl hBW
  -- the preparation of the key and its copies
  have hψBbox (x) : ψB x ∈ box a b n n := hA (hψ _)
  obtain ⟨σ₁, hσ₁, h₁⟩ := exists_fanout (q := q) hn ((firstColumn K m w').trans ψB) fun x => hψBbox _
  obtain ⟨σ₂, hσ₂, h₂⟩ := exists_fanout (q := q) hn ((allCopies K m w').trans ψB) fun x => hψBbox _
  have hcol := copies_column (P := P₀) h₁ h₂
  set R' : Op (KeySpins K m w') q := extendOp (allCopies K m w') (wordOp σ₂) *
    (extendOp (firstColumn K m w') (wordOp σ₁) * extendOp (firstCopy K m w') P₀) with hR'
  set Pr : Op (Site L) q := extendOp ψB R' with hPr
  have hPrs : SupportedOn SB Pr := supportedOn_extendOp ψB (SupportedOn.univ _)
  have hns : 1 ≤ (n / s) ^ 2 := Nat.one_le_pow _ _ (Nat.div_pos hsn hs)
  have hPrd : DepthOn (box a b n n) (24 * n + 2 * m + d * (8 * s + 2)) Pr := by
    have h3 := depthOn_regions (q := q) (r := 1) (Y := fun _ => K ⊕ Fin w') (d := d) hn hs hns
      (fun _ => (firstCopy K m w').trans ψB) (fun _ y => hψBbox _)
      (fun i j x y hij => absurd (Subsingleton.elim i j) hij)
      (fun _ => by rwa [Fintype.card_sum, Fintype.card_fin]) (U := fun _ => P₀) fun _ => hP₀
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton] at h3
    rw [hPr, hR', map_mul, map_mul, ← extendOp_trans, ← extendOp_trans, ← extendOp_trans]
    exact (hσ₂.mul (hσ₁.mul h3)).mono_depth (by omega)
  -- the selection of the operators by the key
  obtain ⟨B, -, hB⟩ := exists_extendOp (Function.Embedding.inl.trans ε) (Z := univ) (hVs.mono fun y hy =>
    mem_map.mpr ⟨⟨y, fun h => mem_compl.mp hy (hSBA h)⟩, mem_univ _, rfl⟩)
  have hl₂ : ∀ ρ ∈ rs₂.flatten, ρ ∈ l := fun ρ h => by rw [hlist]; exact List.mem_append_left _ h
  have hl₁ : ∀ ρ ∈ rs₁.flatten, ρ ∈ l := fun ρ h => by rw [hlist]; exact List.mem_append_right _ h
  have e2 := select_twice ε r' (fun ρ => t ρ) (fun ρ => G ρ) (rs₂.flatten.attachWith (· ∈ l) hl₂)
    (rs₁.flatten.attachWith (· ∈ l) hl₁) B hcol hp
  have hC' (l₀ : List ι) (H : ∀ ρ ∈ l₀, ρ ∈ l) : ((l₀.attachWith (· ∈ l) H).map fun ρ =>
      extendOp (((r' ρ).sumMap (copyAt K w' (t ρ))).trans ε) (choice (G ρ))) = l₀.map C := by
    rw [← List.attachWith_map_val (f := C) H]
    exact List.map_congr_left fun ρ _ => (hC ρ ρ.2).symm
  have hG' (κ : Word K q) (l₀ : List ι) (H : ∀ ρ ∈ l₀, ρ ∈ l) : ((l₀.attachWith (· ∈ l) H).map fun ρ =>
      extendOp ((r' ρ).trans (Function.Embedding.inl.trans ε)) (G ρ κ)) =
        l₀.map fun ρ => extendOp (r ρ) (G ρ κ) :=
    List.attachWith_map_val (f := fun ρ => extendOp (r ρ) (G ρ κ)) H
  rw [hεB, hB, hC', hC'] at e2
  simp only [hG'] at e2
  -- the rounds
  have hTd (rs : List (List ι)) (hrs : ∀ l₁ ∈ rs, l₁ ∈ rs₂ ++ rs₁) :
      DepthOn (box a b n n) (rs.length * (8 * n + d * (8 * s + 2))) (rs.flatten.map T).prod := by
    have h3 : (rs.flatten.map T).prod = (rs.map fun l' => (l'.map T).prod).prod := by
      rw [List.map_flatten, List.prod_flatten, List.map_map]
      rfl
    rw [h3, ← List.length_map (f := fun l' : List ι => (l'.map T).prod)]
    refine DepthOn.list_prod fun U hU => ?_
    obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hU
    obtain ⟨h4, h5⟩ := hdis l₁ (hrs l₁ hl₁)
    have hmem (i : Fin l₁.length) : l₁.get i ∈ l := by
      rw [← hl]; exact List.mem_flatten.mpr ⟨l₁, hrs l₁ hl₁, List.get_mem l₁ i⟩
    have hnd₁ : l₁.Nodup := by
      rw [← hl] at hnd
      exact (List.nodup_flatten.mp hnd).1 l₁ (hrs l₁ hl₁)
    have h6 := depthOn_regions (q := q) (Y := fun i => (D (l₁.get i) ⊕ K) ⊕ Fin w) (d := d) hn hs
      (h4.trans hR) (fun i => f (l₁.get i) (hmem i)) (fun i => hfbox _ (hmem i)) (fun i j x y hij => ?_)
      (fun i => by
        simp only [Fintype.card_sum, Fintype.card_fin]
        exact harea _) (U := fun i => F (l₁.get i)) fun i => hF _
    · have h7 : l₁.map T = List.ofFn fun i => extendOp (f (l₁.get i) (hmem i)) (F (l₁.get i)) := by
        conv_lhs => rw [← List.ofFn_get l₁, List.map_ofFn]
        congr 1
        funext i
        exact hT _ (hmem i)
      rw [h7]
      exact h6
    · -- the places of different regions are different
      have hne : l₁.get i ≠ l₁.get j := fun e => hij (hnd₁.injective_get e)
      intro e
      rcases x with (x | x) | x <;> rcases y with (y | y) | y
      · rcases lt_or_gt_of_ne hij with h | h
        · exact List.pairwise_iff_get.mp h5 i j h x y e
        · exact List.pairwise_iff_get.mp h5 j i h y x e.symm
      · exact hrA (hmem i) x _ e
      · exact hrA (hmem i) x _ e
      · exact hrA (hmem j) y _ e.symm
      · have := Sum.inl_injective (Sum.inl_injective (ψ.injective e))
        exact ht (hmem i) (hmem j) hne (congrArg Prod.fst this)
      · cases ψ.injective e
      · exact hrA (hmem j) y _ e.symm
      · cases ψ.injective e
      · have := Sum.inr_injective (ψ.injective e)
        exact hidx' (hmem i) (hmem j) hne (congrArg (fun z => (z.1 : ℕ)) this)
  -- the whole circuit
  set M : Op (Site L) q := ∑ κ, (p κ : ℂ) • ((rs₂.flatten.map fun ρ => extendOp (r ρ) (G ρ κ)).prod * V *
    (rs₁.flatten.map fun ρ => extendOp (r ρ) (G ρ κ)).prod) with hM
  have hGs (κ : Word K q) (l₀ : List ι) (H : ∀ ρ ∈ l₀, ρ ∈ l) :
      SupportedOn Aᶜ (l₀.map fun ρ => extendOp (r ρ) (G ρ κ)).prod := SupportedOn.list_prod fun X hX => by
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hX
    exact (supportedOn_extendOp (r ρ) (SupportedOn.univ _)).mono fun y hy =>
      mem_compl.mpr (disjoint_left.mp (hQA (H ρ hρ)) hy)
  have hMs : SupportedOn Aᶜ M := SupportedOn.sum fun κ _ =>
    (((hGs κ _ hl₂).mul hVs).mul (hGs κ _ hl₁)).smul _
  refine ⟨Prᴴ * ((rs₂.flatten.map T).prod * V * (rs₁.flatten.map T).prod) * Pr, ?_, ?_⟩
  · refine ((hPrd.conjTranspose.mul (((hTd rs₂ fun l₁ h => List.mem_append_left _ h).mul hV).mul
      (hTd rs₁ fun l₁ h => List.mem_append_right _ h))).mul hPrd).mono_depth ?_
    rw [List.length_append] at hc
    rw [execDepth]
    have h3 : 4 * m ≤ 4 * (c * n) := Nat.mul_le_mul_left 4 hmn
    have h4 : rs₂.length * (8 * n + d * (8 * s + 2)) + rs₁.length * (8 * n + d * (8 * s + 2)) ≤
        c * (8 * n + d * (8 * s + 2)) := by
      rw [← add_mul]; exact Nat.mul_le_mul_right _ hc
    calc _ = (rs₂.length * (8 * n + d * (8 * s + 2)) + rs₁.length * (8 * n + d * (8 * s + 2))) + D₀ +
          2 * (24 * n + 2 * m + d * (8 * s + 2)) := by ring
      _ ≤ c * (8 * n + d * (8 * s + 2)) + D₀ + (48 * n + 4 * (c * n) + 2 * (d * (8 * s + 2))) := by omega
      _ = _ := by ring
  · have hP (S : Finset (Site L)) : SupportedOn S (letterProj S (0 : Word (Site L) q)) :=
      FreeCircuits.supportedOn_letterProj S 0
    have hA' : letterProj A (0 : Word (Site L) q) = letterProj A 0 * (letterProj SB 0 * letterProj Wl 0) := by
      rw [← letterProj_union, ← letterProj_union, union_eq_left.mpr (union_subset hSBA hWl)]
    have c1 : letterProj Wl 0 * Pr = Pr * letterProj Wl 0 := (hP _).mul_comm hPrs hBW.symm
    have c2 : letterProj Wl 0 * Prᴴ = Prᴴ * letterProj Wl 0 := (hP _).mul_comm hPrs.conjTranspose hBW.symm
    have c3 (S S' : Finset (Site L)) : letterProj S (0 : Word (Site L) q) * letterProj S' 0 =
        letterProj S' 0 * letterProj S 0 := by
      rw [← letterProj_union, ← letterProj_union, union_comm]
    have c4 : letterProj A 0 * M = M * letterProj A 0 := (hP _).mul_comm hMs disjoint_compl_right
    have c5 := (letterProj_isProj A (0 : Word (Site L) q)).sq
    have c8 : letterProj SB (0 : Word (Site L) q) * letterProj Wl 0 = letterProj Wl 0 * letterProj SB 0 :=
      c3 _ _
    have c9 : letterProj A (0 : Word (Site L) q) = letterProj Wl 0 * letterProj SB 0 * letterProj A 0 := by
      rw [← c8, ← letterProj_union, ← letterProj_union, union_eq_right.mpr (union_subset hSBA hWl)]
    generalize (rs₂.flatten.map T).prod * V * (rs₁.flatten.map T).prod = Tl at e1 ⊢
    generalize (rs₂.flatten.map C).prod * V * (rs₁.flatten.map C).prod = Cl at e1 e2
    generalize letterProj A (0 : Word (Site L) q) = X at *
    generalize letterProj SB (0 : Word (Site L) q) = B' at *
    generalize letterProj Wl (0 : Word (Site L) q) = Y at *
    calc X * (Prᴴ * Tl * Pr) * X = X * (B' * Y) * (Prᴴ * Tl * Pr) * (Y * B' * X) := by rw [← hA', ← c9]
      _ = X * B' * (Y * Prᴴ) * Tl * (Pr * Y) * B' * X := by simp only [Matrix.mul_assoc]
      _ = X * B' * Prᴴ * (Y * Tl * Y) * Pr * B' * X := by rw [c2, ← c1]; simp only [Matrix.mul_assoc]
      _ = X * B' * Prᴴ * Cl * (Y * Pr) * B' * X := by rw [e1]; simp only [Matrix.mul_assoc]
      _ = X * (B' * (Prᴴ * Cl * Pr) * B') * Y * X := by
          rw [c1, Matrix.mul_assoc _ (Pr * Y), Matrix.mul_assoc Pr, ← c8]; simp only [Matrix.mul_assoc]
      _ = X * M * (B' * Y) * X := by rw [e2]; simp only [Matrix.mul_assoc]
      _ = M * (X * (B' * Y)) * X := by rw [c4]; simp only [Matrix.mul_assoc]
      _ = M * X := by rw [← hA', Matrix.mul_assoc, c5]

end Exec

/-! ### Lists of regions -/

section Lists
variable {ι : Type*}

/-- A list is cut into `k` pieces of length at most `n`. -/
theorem exists_chunks (l : List ι) {n k : ℕ} (h : l.length ≤ k * n) : ∃ ls : List (List ι),
    ls.flatten = l ∧ ls.length ≤ k ∧ ∀ l' ∈ ls, l'.length ≤ n ∧ l'.Sublist l := by
  induction k generalizing l with
  | zero =>
    refine ⟨[], ?_, le_rfl, by simp⟩
    rw [zero_mul] at h
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h), List.flatten_nil]
  | succ k ih =>
    obtain ⟨ls, h1, h2, h3⟩ := ih (l.drop n) (by
      rw [List.length_drop, Nat.sub_le_iff_le_add, ← Nat.succ_mul]; exact h)
    refine ⟨l.take n :: ls, by rw [List.flatten_cons, h1, List.take_append_drop], Nat.succ_le_succ h2,
      fun l' hl' => ?_⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact ⟨List.length_take_le n l, List.take_sublist n l⟩
    · exact ⟨(h3 l' hl').1, (h3 l' hl').2.trans (List.drop_sublist n l)⟩

/-- Rounds with too many regions are cut into `k` rounds each. -/
theorem exists_small_rounds {rounds : List (List ι)} {c R n k : ℕ} {Rel : ι → ι → Prop}
    (hc : rounds.length ≤ c) (hR : R ≤ k * n) (h : ∀ l ∈ rounds, l.length ≤ R ∧ l.Pairwise Rel) :
    ∃ rounds' : List (List ι), rounds'.flatten = rounds.flatten ∧ rounds'.length ≤ k * c ∧
      ∀ l ∈ rounds', l.length ≤ n ∧ l.Pairwise Rel := by
  suffices ∃ rounds' : List (List ι), rounds'.flatten = rounds.flatten ∧ rounds'.length ≤ k * rounds.length ∧
      ∀ l ∈ rounds', l.length ≤ n ∧ l.Pairwise Rel by
    obtain ⟨rs, h1, h2, h3⟩ := this
    exact ⟨rs, h1, h2.trans (Nat.mul_le_mul_left k hc), h3⟩
  clear hc
  induction rounds with
  | nil => exact ⟨[], rfl, Nat.zero_le _, by simp⟩
  | cons l rs ih =>
    obtain ⟨rs', h1, h2, h3⟩ := ih fun l' hl' => h l' (List.mem_cons_of_mem l hl')
    obtain ⟨hl, hp⟩ := h l List.mem_cons_self
    obtain ⟨ls, g1, g2, g3⟩ := exists_chunks l (hl.trans hR)
    refine ⟨ls ++ rs', by rw [List.flatten_append, g1, h1, List.flatten_cons], ?_, fun l' hl' => ?_⟩
    · rw [List.length_append, List.length_cons, Nat.mul_succ]
      omega
    · rcases List.mem_append.mp hl' with hl' | hl'
      · exact ⟨(g3 l' hl').1, hp.sublist (g3 l' hl').2⟩
      · exact h3 l' hl'

/-- A box of side `n` with `C n² / s²` regions in a round: this is at most `4 C` times the number `(n / s)²`
of the squares of side `s` that have room in the box. -/
theorem regions_le {n s : ℕ} (C : ℕ) (hs : 0 < s) (hsn : s ≤ n) :
    C * n ^ 2 / s ^ 2 ≤ 4 * C * (n / s) ^ 2 := by
  have h1 : n ≤ 2 * (s * (n / s)) := by
    have h2 := Nat.div_add_mod n s
    have h3 := Nat.mod_lt n hs
    have h4 := Nat.mul_le_mul_left s (Nat.div_pos hsn hs)
    omega
  refine Nat.div_le_of_le_mul ?_
  calc C * n ^ 2 ≤ C * (2 * (s * (n / s))) ^ 2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h1 2)
    _ = _ := by ring

/-- A product of commuting factors, with the factors of one kind first. -/
theorem prod_filter_mul_prod_filter {M : Type*} [Monoid M] (p : ι → Prop) [DecidablePred p] {X : ι → M}
    {l : List ι} (h : ∀ i ∈ l, ∀ j ∈ l, Commute (X i) (X j)) :
    ((l.filter fun i => ¬ p i).map X).prod * ((l.filter fun i => p i).map X).prod = (l.map X).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have ih := ih fun j hj k hk => h j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk)
    by_cases hi : p i
    · have h1 : Commute (X i) ((l.filter fun i => ¬ p i).map X).prod := by
        refine Commute.list_prod_right _ _ fun A hA => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
        exact h i List.mem_cons_self j (List.mem_cons_of_mem i (List.mem_filter.mp hj).1)
      rw [List.filter_cons_of_neg (by simpa using hi), List.filter_cons_of_pos (by simpa using hi),
        List.map_cons, List.prod_cons, ← mul_assoc, ← h1.eq, mul_assoc, ih, List.map_cons, List.prod_cons]
    · rw [List.filter_cons_of_pos (by simpa using hi), List.filter_cons_of_neg (by simpa using hi),
        List.map_cons, List.prod_cons, mul_assoc, ih, List.map_cons, List.prod_cons]

end Lists

/-! ### Permutations of the sites and blank letters -/

section Permutation
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {A Y : Finset V} {π : Equiv.Perm V}

omit [NeZero q] in
theorem permOp_star_mulVec (π : Equiv.Perm V) (ψ : Word V q → ℂ) (v : Word V q) :
    ((permOp π)ᴴ *ᵥ ψ) v = ψ (v ∘ π.symm) := by
  rw [permOp_conjTranspose, permOp_mulVec]
  rfl

/-- The letters on `Y` are tested after the permutation. If `π` maps only sites of `Y` into `A`, the letters
on `A` can be tested before. -/
theorem letterProj_permOp_star (hπ : ∀ y, π y ∈ A → y ∈ Y) (ψ : Word V q → ℂ) :
    letterProj Y 0 *ᵥ ((permOp π)ᴴ *ᵥ ψ) = letterProj Y 0 *ᵥ ((permOp π)ᴴ *ᵥ (letterProj A 0 *ᵥ ψ)) := by
  funext v
  rw [letterProj, mulVec_diagonal, mulVec_diagonal, permOp_star_mulVec, permOp_star_mulVec, letterProj,
    mulVec_diagonal]
  by_cases hv : AgreeOn Y v 0
  · rw [if_pos hv, one_mul, one_mul, if_pos (show AgreeOn A (v ∘ π.symm) 0 from fun y hy =>
      hv _ (hπ _ (by rwa [π.apply_symm_apply]))), one_mul]
  · rw [if_neg hv, zero_mul, zero_mul]

/-- A permutation of blank sites does nothing. -/
theorem permOp_star_mulVec_blank (hπ : ∀ y, y ∉ Y → π y = y) {ψ : Word V q → ℂ} (h : Blank Y ψ) :
    (permOp π)ᴴ *ᵥ ψ = ψ := by
  have key (u : Word V q) (hu : ∀ y ∈ Y, u y = 0) : u ∘ π = u := funext fun y => by
    by_cases hy : y ∈ Y
    · rw [Function.comp_apply, hu y hy]
      by_cases hy' : π y ∈ Y
      · exact hu _ hy'
      · exact absurd (by rw [π.injective (hπ _ hy')]; exact hy) hy'
    · rw [Function.comp_apply, hπ y hy]
  funext v
  rw [permOp_star_mulVec]
  have h1 : (v ∘ π.symm) ∘ π = v := funext fun y => congrArg v (π.symm_apply_apply y)
  by_cases h2 : ψ (v ∘ π.symm) = 0
  · by_contra h3
    have h4 := key v (h v fun h4 => h3 (h2.trans h4.symm))
    refine h3 (congrArg ψ (funext fun y => ?_))
    have h5 := congrFun h4 (π.symm y)
    rw [Function.comp_apply, π.apply_symm_apply] at h5
    exact h5.symm
  · rw [← key _ (h _ h2), h1]

end Permutation

/-! ### Two boxes far from each other -/

section Boxes
variable {L : ℕ} [NeZero L]

/-- Two squares of side `L / 4` at a distance larger than `L / 4`. -/
theorem far_boxes {x y : Site L} (hx : x ∈ box (0 : ZMod L) 0 (L / 4) (L / 4))
    (hy : y ∈ box ((L / 2 : ℕ) : ZMod L) 0 (L / 4) (L / 4)) : L / 4 < Site.dist x y := by
  obtain ⟨i, hi, j, -, rfl⟩ := mem_box.mp hx
  obtain ⟨i', hi', j', -, rfl⟩ := mem_box.mp hy
  rw [Site.dist_comm]
  refine lt_of_lt_of_le ?_ (Site.cyc_fst_le _ _)
  have e : ((L / 2 : ℕ) : ZMod L) + (i' : ZMod L) - (0 + (i : ZMod L)) = ((L / 2 + i' - i : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, zero_add]
  dsimp only
  rw [e, cyc_eq_min, ZMod.val_natCast_of_lt (by omega)]
  omega

end Boxes

end ParallelUpdate

end GibbsDepth
