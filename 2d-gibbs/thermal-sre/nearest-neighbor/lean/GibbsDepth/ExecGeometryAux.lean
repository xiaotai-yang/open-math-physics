import GibbsDepth.KeyPreparation
import GibbsDepth.KernelPhase
import GibbsDepth.KnownWord

/-!
# Geometry of the executor: tools for `ExecGeometry.lean`

* `ExecGeometry.depthOn_regions`: free circuits on many small sets of sites of a box run in parallel. The sets
  are moved to small squares by one permutation of the box, so they may have any shape.
* `ExecGeometry.exists_fanout`: a word is copied to `m` places at the same time for all letters, in depth `m`
  and with two permutations of the box.
* `ExecGeometry.blank_element`, `ExecGeometry.blank_list_prod`, `ExecGeometry.select_element`: matrix elements
  between blank letters, for operators with separate work spins, and the selection by a register.
* `ExecGeometry.copies_column`, `ExecGeometry.select_regions`: the key is copied twice along two indices, and
  every region reads its own copy.
* `ExecGeometry.exec_block`: the execution of all rounds in a box, with all data as separate arguments.
* `ExecGeometry.controlled_block`: a family that is applied under the condition of a flag.
* `ExecGeometry.exists_site_rotation`, `ExecGeometry.element_of_projected`: tools for the amplification.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open WordPhase Blocks LocalUpdates

/-- The depth of the executor in a box of side `n`, with `c` rounds of circuits of depth `d` on regions of at
most `s ^ 2` spins, and a preparation of the key of depth `d'`. -/
def execDepth (c n s d d' : ℕ) : ℕ := (12 * c + 48) * n + (c * d + 2 * d') * (8 * s + 2)

namespace ExecGeometry

/-! ### Circuits and permutations of the sites -/

section Move
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ}

/-- A permutation of the spins moves an operator along an injection. -/
theorem permOp_conj_extendOp (e : V ↪ W) (π : Equiv.Perm W) (A : Op V q) :
    permOp π * extendOp e A * (permOp π)ᴴ = extendOp (e.trans π.toEmbedding) A := by
  rw [extendOp_trans]
  ext i j
  rw [permOp_conj_apply, extendOp_apply π.toEmbedding, if_pos]
  · rfl
  · intro y hy
    exact absurd (mem_map.mpr ⟨π.symm y, mem_univ _, π.apply_symm_apply y⟩) hy

theorem permOp_star_mul (π : Equiv.Perm W) : (permOp π : Op W q)ᴴ * permOp π = 1 :=
  (Unitary.mem_iff.mp (permOp_unitary π)).1

/-- An operator from the operator that is moved by a permutation. -/
theorem eq_permOp_conj (π : Equiv.Perm W) (A : Op W q) :
    A = (permOp π)ᴴ * (permOp π * A * (permOp π)ᴴ) * permOp π := by
  calc A = (permOp π)ᴴ * permOp π * A * ((permOp π)ᴴ * permOp π) := by
        rw [permOp_star_mul, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end Move

section Lattice
variable {L q : ℕ} [NeZero L] {a b : ZMod L} {n s d m : ℕ}

/-- Undo a permutation of the sites of a box. -/
theorem depthOn_of_moved (hn : n ≤ L) {π : Equiv.Perm (Site L)} (hπ : ∀ x, x ∉ box a b n n → π x = x)
    {A : Op (Site L) q} (h : DepthOn (box a b n n) d (permOp π * A * (permOp π)ᴴ)) :
    DepthOn (box a b n n) (8 * n + d) A := by
  have hP := depthOn_permOp_box (q := q) hn hn hπ
  rw [eq_permOp_conj π A]
  exact ((hP.conjTranspose.mul h).mul hP).mono_depth (by omega)

/-- **Circuits on many small sets of sites of a box, in parallel.** The sets are moved to small squares of
side `s` by one permutation of the box. They may have any shape and at most `s ^ 2` elements. -/
theorem depthOn_regions [NeZero q] {r : ℕ} {Y : Fin r → Type*} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (hn : n ≤ L) (hs : 0 < s) (hr : r ≤ (n / s) ^ 2) (f : ∀ i, Y i ↪ Site L)
    (hf : ∀ i y, f i y ∈ box a b n n) (hdis : ∀ i j x y, i ≠ j → f i x ≠ f j y)
    (hY : ∀ i, Fintype.card (Y i) ≤ s ^ 2) {U : ∀ i, Op (Y i) q} (hU : ∀ i, FreeDepth d (U i)) :
    DepthOn (box a b n n) (8 * n + d * (8 * s + 2)) (List.ofFn fun i => extendOp (f i) (U i)).prod := by
  have hms : s * (n / s) ≤ n := Nat.mul_div_le n s
  generalize n / s = m at hr hms
  -- the corner of the small square with number `i`
  have hdiv (i : Fin r) : (i : ℕ) / m < m ∧ (i : ℕ) % m < m := by
    have h1 : (i : ℕ) < m * m := by rw [← sq]; exact i.2.trans_le hr
    have h2 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at h1
    exact ⟨Nat.div_lt_of_lt_mul h1, Nat.mod_lt _ h2⟩
  have hlt {k u : ℕ} (hk : k < m) (hu : u < s) : s * k + u < n := by
    have : s * (k + 1) ≤ s * m := Nat.mul_le_mul_left s hk
    rw [mul_add, mul_one] at this
    omega
  have hinj {k k' u u' : ℕ} (hk : k < m) (hk' : k' < m) (hu : u < s) (hu' : u' < s)
      (h : ((s * k + u : ℕ) : ZMod L) = ((s * k' + u' : ℕ) : ZMod L)) : k = k' ∧ u = u' := by
    have h1 := CircAux.natCast_inj_of_lt ((hlt hk hu).trans_le hn) ((hlt hk' hu').trans_le hn) h
    have h2 := congrArg (· / s) h1
    have h3 := congrArg (· % s) h1
    simp only [Nat.mul_add_div hs, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hu', add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu'] at h2 h3
    exact ⟨h2, h3⟩
  let ca (i : Fin r) : ZMod L := a + ((s * ((i : ℕ) / m) : ℕ) : ZMod L)
  let cb (i : Fin r) : ZMod L := b + ((s * ((i : ℕ) % m) : ℕ) : ZMod L)
  have hsub (i : Fin r) : box (ca i) (cb i) s s ⊆ box a b n n := fun x hx => by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_box.mp hx
    refine mem_box.mpr ⟨_, hlt (hdiv i).1 hu, _, hlt (hdiv i).2 hv, ?_⟩
    simp only [ca, cb]
    push_cast
    rw [add_assoc, add_assoc]
  have hbox (i j : Fin r) (hij : i ≠ j) : Disjoint (box (ca i) (cb i) s s) (box (ca j) (cb j) s s) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_box.mp hx
    obtain ⟨u', hu', v', hv', h⟩ := mem_box.mp hx'
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [ca, cb, add_assoc, ← Nat.cast_add] at h1 h2
    have h3 := (hinj (hdiv j).1 (hdiv i).1 hu' hu (add_left_cancel h1)).1
    have h4 := (hinj (hdiv j).2 (hdiv i).2 hv' hv (add_left_cancel h2)).1
    refine hij (Fin.ext ?_)
    rw [← Nat.div_add_mod (i : ℕ) m, ← Nat.div_add_mod (j : ℕ) m, h3, h4]
  -- the places in the small squares
  have hsL (i : Fin r) : s ≤ L := by
    have := hlt (hdiv i).1 (u := s - 1) (by omega)
    omega
  have hg (i : Fin r) : Nonempty (Y i ↪ {x // x ∈ box (ca i) (cb i) s s}) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_coe, card_box (hsL i) (hsL i), ← sq]
    exact hY i
  let g (i : Fin r) := (hg i).some
  let φ : (Σ i, Y i) → Site L := fun p => f p.1 p.2
  let ψ : (Σ i, Y i) → Site L := fun p => g p.1 p.2
  have hφ : Function.Injective φ := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    by_cases hij : i = j
    · subst hij
      exact congrArg (Sigma.mk i) ((f i).injective h)
    · exact absurd h (hdis i j x y hij)
  have hψ : Function.Injective ψ := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    by_cases hij : i = j
    · subst hij
      exact congrArg (Sigma.mk i) ((g i).injective (Subtype.ext h))
    · refine absurd (g i x).2 fun h1 => disjoint_left.mp (hbox i j hij) h1 ?_
      rw [show ((g i x : {x // x ∈ box (ca i) (cb i) s s}) : Site L) = g j y from h]
      exact (g j y).2
  obtain ⟨π, hπ, hπf⟩ := FreeCircuits.exists_perm hφ hψ (fun p => hf p.1 p.2) fun p => hsub _ (g p.1 p.2).2
  refine depthOn_of_moved hn hπ ?_
  have hu := Unitary.mem_iff.mp (permOp_unitary (q := q) π)
  rw [star_eq_conjTranspose] at hu
  rw [FreeCircuits.conj_list_prod hu.1 hu.2, List.map_ofFn, List.ofFn_eq_map]
  refine (DepthOn.parallel_map (R := fun i => box (ca i) (cb i) s s)
    ((List.nodup_finRange r).imp fun h => hbox _ _ h) fun i _ => ?_).mono_region
      (biUnion_subset.mpr fun i _ => hsub i)
  simp only [Function.comp_apply]
  rw [permOp_conj_extendOp]
  have h1 := FreeDepthOn.depthOn_box_along (a := ca i) (b := cb i) (hsL i) (hsL i) hs hs
    ((f i).trans π.toEmbedding) (fun y => by
      change π (f i y) ∈ _
      rw [show π (f i y) = g i y from hπf ⟨i, y⟩]
      exact (g i y).2) (hU i)
  exact h1.mono_depth (Nat.mul_le_mul_left d (by omega))

/-! ### Copies of letters -/

/-- Additions of single letters to the letters at neighboring sites, in parallel, are one layer. This is
`freeLayerOn_shear` on the lattice. -/
theorem isLayerOn_shear [NeZero q] {V : Type*} [Fintype V] [DecidableEq V] (e : V ↪ Site L)
    {T : Finset V} {p : V → V} (hp : Set.InjOn p T) (hT : ∀ s ∈ T, p s ∉ T)
    (hd : ∀ s ∈ T, Site.dist (e s) (e (p s)) = 1) :
    IsLayerOn ((T ∪ T.image p).map e) (extendOp e (wordOp (shear T fun w s => w (p s)) : Op V q)) := by
  induction T using Finset.induction_on with
  | empty =>
    have : shear (q := q) (∅ : Finset V) (fun w s => w (p s)) = 1 := by
      ext1 w
      funext s
      exact shear_of_notMem (notMem_empty s)
    rw [this, wordOp_one, map_one]
    exact .one _
  | insert s T hs ih =>
    have hsT : Disjoint {s} T := disjoint_singleton_left.mpr hs
    have h1 := ih (hp.mono (by simp)) (fun t ht h => hT t (mem_insert_of_mem ht) (mem_insert_of_mem h))
      fun t ht => hd t (mem_insert_of_mem ht)
    have h2 : IsLayerOn (({s, p s} : Finset V).map e)
        (extendOp e (wordOp (shear {s} fun w s => w (p s)) : Op V q)) := by
      refine .gate (.inr ⟨e s, e (p s), hd s (mem_insert_self s T), by rw [map_insert, map_singleton]⟩)
        subset_rfl (supportedOn_extendOp e (wordOp_supportedOn (fun w y hy => ?_) fun w w' hw y hy => ?_))
        (extendOp_unitary e (wordOp_unitary _))
      · exact shear_of_notMem fun h => hy (by simp [mem_singleton.mp h])
      · have hps : p s ∉ ({s} : Finset V) := fun h =>
          hT s (mem_insert_self s T) (mem_insert.mpr (.inl (mem_singleton.mp h)))
        rw [shear_apply, shear_apply, hw y hy]
        by_cases hys : y ∈ ({s} : Finset V)
        · obtain rfl := mem_singleton.mp hys
          rw [if_pos hys, if_pos hys, zeroOn_of_notMem hps, zeroOn_of_notMem hps, hw _ (by simp)]
        · rw [if_neg hys, if_neg hys]
    have hdis : Disjoint ({s, p s} : Finset V) (T ∪ T.image p) := by
      rw [disjoint_left]
      intro y hy hy'
      rcases mem_insert.mp hy with rfl | hy
      · rcases mem_union.mp hy' with h | h
        · exact hs h
        · obtain ⟨t, ht, h⟩ := mem_image.mp h
          exact hT t (mem_insert_of_mem ht) (h ▸ mem_insert_self _ T)
      · obtain rfl := mem_singleton.mp hy
        rcases mem_union.mp hy' with h | h
        · exact hT s (mem_insert_self s T) (mem_insert_of_mem h)
        · obtain ⟨t, ht, h⟩ := mem_image.mp h
          have := hp (by simp [ht]) (by simp) h
          exact hs (this ▸ ht)
    have h3 := h2.par ((disjoint_map e).mpr hdis) h1
    -- the letters that are added are not changed
    let f : Word V q → V → Fin q := fun w y => if y ∈ insert s T then w (p y) else 0
    have hf (Z : Finset V) (hZ : Z ⊆ insert s T) : shear Z (fun w y => w (p y)) = shear Z f := by
      ext1 w
      funext y
      rw [shear_apply, shear_apply]
      by_cases hy : y ∈ Z
      · rw [if_pos hy, if_pos hy]
        exact congrArg _ (if_pos (hZ hy)).symm
      · rw [if_neg hy, if_neg hy]
    have e1 : ({s} : Finset V) ∪ T = insert s T := singleton_union _ _
    have e2 : ({s, p s} : Finset V) ∪ (T ∪ T.image p) = insert s T ∪ (insert s T).image p := by
      ext y
      simp only [mem_union, mem_insert, mem_image, mem_singleton, exists_eq_or_imp, eq_comm (a := y)]
      tauto
    rw [hf {s} (by simp), hf T (subset_insert s T), ← map_mul, ← wordOp_mul, ← shear_union hsT, e1,
      ← map_union, e2] at h3
    · rwa [hf _ subset_rfl]
    · intro w w' h
      funext y
      by_cases hy : y ∈ insert s T
      · simp only [f, if_pos hy]
        exact h _ (by rw [singleton_union]; exact hT y hy)
      · simp only [f, if_neg hy]

/-- **Copies.** The letters at the sites `φ (0, i)` are copied to the `m` blank sites `φ (t + 1, i)`, for all
`i` at the same time. The sites of one letter are moved to neighboring places, and the letter is passed on
along them. The permutation `σ` of the words describes the action on all words. -/
theorem exists_fanout [NeZero q] {I : Type*} [Fintype I] [DecidableEq I] (hn : n ≤ L)
    (φ : Fin (m + 1) × I ↪ Site L) (hφ : ∀ p, φ p ∈ box a b n n) :
    ∃ σ : Equiv.Perm (Word (Fin (m + 1) × I) q),
      DepthOn (box a b n n) (8 * n + m) (extendOp φ (wordOp σ)) ∧
      ∀ c : Word I q, σ (fun p => if p.1 = 0 then c p.2 else 0) = fun p => c p.2 := by
  have hcard : (m + 1) * Fintype.card I ≤ n * n := by
    have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin (m + 1) × I))) (t := box a b n n) φ
      (fun p _ => hφ p) φ.injective.injOn
    rwa [card_univ, Fintype.card_prod, Fintype.card_fin, card_box hn hn] at this
  let num := Fintype.equivFin I
  let pos (p : Fin (m + 1) × I) : ℕ := (m + 1) * num p.2 + p.1
  have hpos (p : Fin (m + 1) × I) : pos p < n * n := by
    have h1 : (m + 1) * ((num p.2 : ℕ) + 1) ≤ (m + 1) * Fintype.card I := Nat.mul_le_mul_left _ (num p.2).2
    have h2 := p.1.2
    rw [mul_add, mul_one] at h1
    simp only [pos]
    omega
  have hinj : Function.Injective fun p => FreeCircuits.snakeSite a b n (pos p) := fun p p' h => by
    have h1 := FreeCircuits.snakeSite_inj hn hn (hpos p) (hpos p') h
    have h2 := congrArg (· / (m + 1)) h1
    have h3 := congrArg (· % (m + 1)) h1
    simp only [pos, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt p.1.2, Nat.div_eq_of_lt p'.1.2,
      add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.2, Nat.mod_eq_of_lt p'.1.2] at h2 h3
    exact Prod.ext (Fin.ext h3) (num.injective (Fin.ext h2))
  let χ : Fin (m + 1) × I ↪ Site L := ⟨_, hinj⟩
  have hχ (p) : χ p ∈ box a b n n := FreeCircuits.snakeSite_mem (hpos p)
  -- the letters are passed on step by step
  have key : ∀ k ≤ m, ∃ σ : Equiv.Perm (Word (Fin (m + 1) × I) q),
      DepthOn (box a b n n) k (extendOp χ (wordOp σ)) ∧ ∀ c : Word I q,
        σ (fun p => if p.1 = 0 then c p.2 else 0) = fun p => if (p.1 : ℕ) ≤ k then c p.2 else 0 := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨1, by rw [wordOp_one, map_one]; exact .one _ _, fun c => funext fun p => ?_⟩
      exact if_congr ⟨fun h => by simp [h], fun h => Fin.ext (Nat.le_zero.mp h)⟩ rfl rfl
    | succ k ih =>
      intro hk
      obtain ⟨σ, hσ, h⟩ := ih (by omega)
      let T : Finset (Fin (m + 1) × I) := {p | (p.1 : ℕ) = k + 1}
      let pr : Fin (m + 1) × I → Fin (m + 1) × I := fun p => (⟨(p.1 : ℕ) - 1, by omega⟩, p.2)
      have hT (p) : p ∈ T ↔ (p.1 : ℕ) = k + 1 := by simp [T]
      have hlayer := isLayerOn_shear (q := q) χ (T := T) (p := pr) (fun x hx y hy hxy => by
        have h1 := (hT x).mp hx
        have h2 := (hT y).mp hy
        exact Prod.ext (Fin.ext (by omega)) (congrArg (fun z => z.2) hxy)) (fun x hx hx' => by
        have h1 := (hT x).mp hx
        have h2 : (x.1 : ℕ) - 1 = k + 1 := (hT _).mp hx'
        omega) fun x hx => by
        have h1 := (hT x).mp hx
        have h2 : pos x = pos (pr x) + 1 := by simp only [pos, pr]; omega
        have h3 := FreeCircuits.dist_snakeSite (a := a) (b := b) hn hn (k := pos (pr x))
          (by rw [← h2]; exact hpos x)
        rw [Site.dist_comm]
        change Site.dist (FreeCircuits.snakeSite a b n (pos (pr x)))
          (FreeCircuits.snakeSite a b n (pos x)) = 1
        rw [h2]
        exact h3
      refine ⟨shear T (fun w s => w (pr s)) * σ, ?_, fun c => funext fun p => ?_⟩
      · rw [wordOp_mul, map_mul, add_comm k 1]
        refine (DepthOn.layer (hlayer.mono fun y hy => ?_)).mul hσ
        obtain ⟨x, -, rfl⟩ := mem_map.mp hy
        exact hχ x
      · rw [Equiv.Perm.mul_apply, h, shear_apply]
        by_cases hp : p ∈ T
        · have h1 := (hT p).mp hp
          have h2 : pr p ∉ T := fun h' => by
            have : (p.1 : ℕ) - 1 = k + 1 := (hT _).mp h'
            omega
          rw [if_pos hp, zeroOn_of_notMem h2, if_neg (by omega), if_pos (by simp only [pr]; omega), zero_add,
            if_pos (by omega)]
        · have h1 : (p.1 : ℕ) ≠ k + 1 := fun h' => hp ((hT p).mpr h')
          rw [if_neg hp]
          exact if_congr (by omega) rfl rfl
  obtain ⟨σ, hσ, h⟩ := key m le_rfl
  obtain ⟨π, hπ, hπφ⟩ := FreeCircuits.exists_perm φ.injective χ.injective hφ hχ
  refine ⟨σ, depthOn_of_moved hn hπ ?_, fun c =>
    (h c).trans (funext fun p => if_pos (Nat.lt_succ_iff.mp p.1.2))⟩
  rw [permOp_conj_extendOp, show φ.trans π.toEmbedding = χ from Function.Embedding.ext hπφ]
  exact hσ

end Lattice

/-! ### Matrix elements between blank letters -/

section Elements
variable {Y V B : Type*} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {q : ℕ} [NeZero q]

theorem letterProj_union (S S' : Finset Y) :
    letterProj (S ∪ S') (0 : Word Y q) = letterProj S 0 * letterProj S' 0 := by
  rw [letterProj, letterProj, letterProj, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [ite_zero_mul_ite_zero, one_mul]
  refine WordPhase.ite_congr' ⟨fun h => ⟨fun x hx => h x (mem_union_left _ hx), fun x hx =>
    h x (mem_union_right _ hx)⟩, fun h x hx => ?_⟩ rfl rfl
  exact (mem_union.mp hx).elim (h.1 x) (h.2 x)

/-- The test of the letters on the spins of `B`. -/
theorem letterProj_inr (e : V ⊕ B ↪ Y) :
    letterProj (univ.map (Function.Embedding.inr.trans e)) (0 : Word Y q) =
      extendOp e (addWord Function.Embedding.inl 0 * (addWord Function.Embedding.inl 0)ᴴ) := by
  have h : (univ.map (Function.Embedding.inl : V ↪ V ⊕ B))ᶜ = univ.map Function.Embedding.inr := by
    ext x
    rcases x with x | x <;> simp
  rw [addWord_mul_star, h, ← Finset.map_map]
  exact (extendOp_letterProj e _ 0).symm

/-- **Matrix elements between blank letters** of an operator that is moved along an injection. -/
theorem blank_element (e : V ⊕ B ↪ Y) (X : Op (V ⊕ B) q) :
    letterProj (univ.map (Function.Embedding.inr.trans e)) 0 * extendOp e X *
        letterProj (univ.map (Function.Embedding.inr.trans e)) 0 =
      extendOp (Function.Embedding.inl.trans e)
        ((addWord Function.Embedding.inl 0)ᴴ * X * addWord Function.Embedding.inl 0) *
        letterProj (univ.map (Function.Embedding.inr.trans e)) 0 := by
  have h1 (A : Op V q) : extendOp (Function.Embedding.inl : V ↪ V ⊕ B) A * addWord Function.Embedding.inl 0 =
      addWord Function.Embedding.inl 0 * A := extendOp_mul_addWord _ 0 A
  rw [letterProj_inr, extendOp_trans, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  generalize (addWord Function.Embedding.inl 0 : Matrix (Word (V ⊕ B) q) (Word V q) ℂ) = E at h1 ⊢
  rw [← Matrix.mul_assoc (extendOp _ _) E, h1]
  simp only [Matrix.mul_assoc]

/-- The blank matrix elements of operators with separate work spins multiply. The operator `T i` acts on `S i`
and has the work spins `W i`, and its matrix element is `C i`. -/
theorem blank_list_prod {J : Type*} {l : List J} {W S S' : J → Finset Y} {T C : J → Op Y q}
    (hW : l.Pairwise fun i j => Disjoint (S i) (W j) ∧ Disjoint (S j) (W i))
    (hT : ∀ i ∈ l, SupportedOn (S i) (T i)) (hC : ∀ i ∈ l, SupportedOn (S' i) (C i))
    (hS' : ∀ i ∈ l, ∀ j ∈ l, Disjoint (S' i) (W j))
    (h : ∀ i ∈ l, letterProj (W i) 0 * T i * letterProj (W i) 0 = C i * letterProj (W i) 0) :
    letterProj (suppUnion W l) 0 * (l.map T).prod * letterProj (suppUnion W l) 0 =
      (l.map C).prod * letterProj (suppUnion W l) 0 := by
  induction l with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, Matrix.mul_one, Matrix.one_mul]
    exact (letterProj_isProj _ _).sq
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hW
    have ih := ih h2 (fun j hj => hT j (by simp [hj])) (fun j hj => hC j (by simp [hj]))
      (fun j hj k hk => hS' j (by simp [hj]) k (by simp [hk])) fun j hj => h j (by simp [hj])
    have hsup : suppUnion W (i :: l) = W i ∪ suppUnion W l := rfl
    have hP (S : Finset Y) : SupportedOn S (letterProj S (0 : Word Y q)) :=
      FreeCircuits.supportedOn_letterProj S 0
    rw [hsup, letterProj_union, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    -- what commutes
    have c1 : letterProj (suppUnion W l) 0 * T i = T i * letterProj (suppUnion W l) 0 :=
      ((hP _).mul_comm (hT i (by simp)) (disjoint_suppUnion_right.mpr fun j hj => (h1 j hj).1).symm)
    have c2 : letterProj (W i) 0 * (l.map T).prod = (l.map T).prod * letterProj (W i) 0 := by
      refine (hP _).mul_comm (Z' := (W i)ᶜ) (SupportedOn.list_prod fun A hA => ?_) disjoint_compl_right
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
      exact (hT j (by simp [hj])).mono fun x hx => mem_compl.mpr (disjoint_left.mp (h1 j hj).2 hx)
    have c3 : letterProj (W i) 0 * (l.map C).prod = (l.map C).prod * letterProj (W i) 0 := by
      refine (hP _).mul_comm (Z' := (W i)ᶜ) (SupportedOn.list_prod fun A hA => ?_) disjoint_compl_right
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
      exact (hC j (by simp [hj])).mono fun x hx =>
        mem_compl.mpr (disjoint_left.mp (hS' j (by simp [hj]) i (by simp)) hx)
    have c4 : letterProj (W i) (0 : Word Y q) * letterProj (suppUnion W l) 0 =
        letterProj (suppUnion W l) 0 * letterProj (W i) 0 := by
      rw [← letterProj_union, ← letterProj_union, union_comm]
    have h3 := h i (by simp)
    generalize letterProj (W i) (0 : Word Y q) = P at *
    generalize letterProj (suppUnion W l) (0 : Word Y q) = R at *
    generalize (l.map T).prod = M at *
    generalize (l.map C).prod = N at *
    calc P * R * (T i * M) * (P * R) = P * (R * T i) * M * (P * R) := by simp only [Matrix.mul_assoc]
      _ = P * T i * (R * M * R) * P := by rw [c1, c4]; simp only [Matrix.mul_assoc]
      _ = P * T i * N * (R * P) := by rw [ih]; simp only [Matrix.mul_assoc]
      _ = P * T i * (P * N) * R := by rw [← c4, c3]; simp only [Matrix.mul_assoc]
      _ = P * T i * P * N * R := by simp only [Matrix.mul_assoc]
      _ = C i * (P * N) * R := by rw [h3]; simp only [Matrix.mul_assoc]
      _ = C i * N * (P * R) := by rw [c3]; simp only [Matrix.mul_assoc]

/-- **Coherent selection**, for an operator that is moved along an injection. -/
theorem select_element (e : V ⊕ B ↪ Y) {S : Op (V ⊕ B) q} {U : Word B q → Op V q}
    (h : ∀ b, S * addWord Function.Embedding.inl (Sum.elim 0 b) =
      addWord Function.Embedding.inl (Sum.elim 0 b) * U b) (P : Op B q) :
    letterProj (univ.map (Function.Embedding.inr.trans e)) 0 *
        ((extendOp (Function.Embedding.inr.trans e) P)ᴴ * extendOp e S *
          extendOp (Function.Embedding.inr.trans e) P) *
        letterProj (univ.map (Function.Embedding.inr.trans e)) 0 =
      extendOp (Function.Embedding.inl.trans e) (∑ b, (star (P b 0) * P b 0) • U b) *
        letterProj (univ.map (Function.Embedding.inr.trans e)) 0 := by
  rw [← select_eq h P P, ← blank_element, map_mul, map_mul, ← extendOp_star, ← extendOp_star,
    ← extendOp_trans, ← extendOp_trans]

omit [NeZero q] in
/-- A permutation of the words on some of the spins, applied to a word. -/
theorem extendOp_wordOp_mulVec_single (e : V ↪ Y) (σ : Equiv.Perm (Word V q)) (b : Word Y q) :
    extendOp e (wordOp σ) *ᵥ Pi.single b 1 = Pi.single (fillWord e b (σ fun v => b (e v))) 1 := by
  funext y
  rw [mulVec_single_one, col_apply, extendOp_apply, wordOp_apply, Pi.single_apply, ← ite_and]
  exact WordPhase.ite_congr' (fillWord_eq_iff e b _ y).symm rfl rfl

end Elements

/-! ### The key and its copies -/

section Copies
variable {K : Type*} [Fintype K] [DecidableEq K] {q : ℕ} [NeZero q] {m w' : ℕ}

/-- The spins of the key: copies of the digits, numbered by two indices, and the further spins of the
preparation. -/
abbrev KeySpins (K : Type*) (m w' : ℕ) := ((Fin (m + 1) × Fin (m + 1)) × K) ⊕ Fin w'

/-- The word with the key `κ` in every copy. -/
def fullWord (m : ℕ) (x : Word (K ⊕ Fin w') q) : Word (KeySpins K m w') q :=
  Sum.elim (fun y => x (Sum.inl y.2)) fun g => x (Sum.inr g)

omit [Fintype K] [DecidableEq K] [NeZero q] in
theorem fullWord_injective : Function.Injective (fullWord m : Word (K ⊕ Fin w') q → _) := fun x x' h => by
  funext y
  rcases y with i | g
  · exact congrFun h (Sum.inl ((0, 0), i))
  · exact congrFun h (Sum.inr g)

/-- The first copy and the further spins. -/
def firstCopy (K : Type*) (m w' : ℕ) : K ⊕ Fin w' ↪ KeySpins K m w' :=
  Function.Embedding.sumMap ⟨fun i => ((0, 0), i), fun _ _ h => congrArg Prod.snd h⟩
    (Function.Embedding.refl _)

/-- The copies in the first column. -/
def firstColumn (K : Type*) (m w' : ℕ) : Fin (m + 1) × K ↪ KeySpins K m w' :=
  ⟨fun p => Sum.inl ((p.1, 0), p.2), fun p p' h => by
    have h1 := Sum.inl_injective h
    exact Prod.ext (congrArg (fun z => z.1.1) h1) (congrArg (fun z => z.2) h1)⟩

/-- All copies. -/
def allCopies (K : Type*) (m w' : ℕ) : Fin (m + 1) × (Fin (m + 1) × K) ↪ KeySpins K m w' :=
  ⟨fun p => Sum.inl ((p.2.1, p.1), p.2.2), fun p p' h => by
    have h1 := Sum.inl_injective h
    exact Prod.ext (congrArg (fun z => z.1.2) h1) (Prod.ext (congrArg (fun z => z.1.1) h1)
      (congrArg (fun z => z.2) h1))⟩

/-- The key is prepared in the first copy and copied twice, along the first column and along the rows. -/
theorem copies_column {P : Op (K ⊕ Fin w') q} {σ₁ : Equiv.Perm (Word (Fin (m + 1) × K) q)}
    {σ₂ : Equiv.Perm (Word (Fin (m + 1) × (Fin (m + 1) × K)) q)}
    (h₁ : ∀ c : Word K q, σ₁ (fun p => if p.1 = 0 then c p.2 else 0) = fun p => c p.2)
    (h₂ : ∀ c : Word (Fin (m + 1) × K) q, σ₂ (fun p => if p.1 = 0 then c p.2 else 0) = fun p => c p.2)
    (b : Word (KeySpins K m w') q) :
    (extendOp (allCopies K m w') (wordOp σ₂) * (extendOp (firstColumn K m w') (wordOp σ₁) *
      extendOp (firstCopy K m w') P)) b 0 = ∑ x, if fullWord m x = b then P x 0 else 0 := by
  have hstep (x : Word (K ⊕ Fin w') q) : (extendOp (allCopies K m w') (wordOp σ₂) *
      extendOp (firstColumn K m w') (wordOp σ₁)) *ᵥ Pi.single (fillWord (firstCopy K m w') 0 x) 1 =
        Pi.single (fullWord m x) 1 := by
    have e1 : (fun v => fillWord (firstCopy K m w') (0 : Word (KeySpins K m w') q) x (firstColumn K m w' v)) =
        fun p => if p.1 = 0 then x (Sum.inl p.2) else 0 := by
      funext p
      split_ifs with hp
      · obtain ⟨r, i⟩ := p
        dsimp only at hp
        subst hp
        exact fillWord_apply (firstCopy K m w') 0 x (Sum.inl i)
      · refine fillWord_off _ _ _ fun v hv => hp ?_
        rcases v with v | v
        · exact (congrArg (fun z => z.1.1) (Sum.inl_injective hv)).symm
        · cases hv
    have e2 : (fun v => fillWord (firstColumn K m w')
        (fillWord (firstCopy K m w') (0 : Word (KeySpins K m w') q) x) (fun p => x (Sum.inl p.2))
          (allCopies K m w' v)) =
          fun p => if p.1 = 0 then (fun p' : Fin (m + 1) × K => x (Sum.inl p'.2)) p.2 else 0 := by
      funext p
      split_ifs with hp
      · obtain ⟨c, r, i⟩ := p
        dsimp only at hp
        subst hp
        exact fillWord_apply (firstColumn K m w') _ _ (r, i)
      · rw [fillWord_off, fillWord_off]
        · rfl
        · intro v hv
          rcases v with v | v
          · exact hp (congrArg (fun z => z.1.2) (Sum.inl_injective hv)).symm
          · cases hv
        · exact fun v hv => hp (congrArg (fun z => z.1.2) (Sum.inl_injective hv)).symm
    have h₁' : σ₁ (fun p => if p.1 = 0 then x (Sum.inl p.2) else 0) = fun p => x (Sum.inl p.2) :=
      h₁ fun i => x (Sum.inl i)
    have h₂' := h₂ fun p => x (Sum.inl p.2)
    rw [← mulVec_mulVec, extendOp_wordOp_mulVec_single, e1, h₁', extendOp_wordOp_mulVec_single, e2, h₂']
    congr 1
    funext y
    rcases y with ⟨⟨r, c⟩, i⟩ | g
    · exact fillWord_apply (allCopies K m w') _ _ (c, (r, i))
    · rw [fillWord_off, fillWord_off]
      · exact fillWord_apply (firstCopy K m w') 0 x (Sum.inr g)
      · intro v hv; cases hv
      · intro v hv; cases hv
  rw [← Matrix.mul_assoc, KeyPreparation.mul_extendOp_apply_zero]
  refine sum_congr rfl fun x _ => ?_
  have h3 := congrFun (hstep x) b
  rw [mulVec_single_one, col_apply, Pi.single_apply] at h3
  rw [h3, ite_mul, one_mul, zero_mul]
  exact if_congr eq_comm rfl rfl

/-- The weights of the words on the spins of the key after the preparation. -/
theorem sum_copies {E : Type*} [AddCommGroup E] [Module ℂ E] {P : Op (K ⊕ Fin w') q}
    {R : Op (KeySpins K m w') q} (hR : ∀ b, R b 0 = ∑ x, if fullWord m x = b then P x 0 else 0)
    {p : Word K q → ℝ} (hp : ∀ κ, p κ = ∑ g : Word (Fin w') q, ‖P (Sum.elim κ g) 0‖ ^ 2)
    (U : Word (KeySpins K m w') q → E) (U' : Word K q → E)
    (hU : ∀ x, U (fullWord m x) = U' fun i => x (Sum.inl i)) :
    ∑ b, (star (R b 0) * R b 0) • U b = ∑ κ, (p κ : ℂ) • U' κ := by
  have h1 (x : Word (K ⊕ Fin w') q) : R (fullWord m x) 0 = P x 0 := by
    rw [hR, sum_eq_single x, if_pos rfl]
    · exact fun y _ hy => if_neg fun h => hy (fullWord_injective h)
    · exact fun h => absurd (mem_univ _) h
  rw [← Fintype.sum_of_injective (fullWord m) fullWord_injective (fun x => (star (P x 0) * P x 0) •
    U' fun i => x (Sum.inl i)) _ (fun b hb => ?_) fun x => by rw [h1, hU]]
  · rw [KeyPreparation.sum_word]
    refine sum_congr rfl fun κ _ => ?_
    rw [hp, Complex.ofReal_sum, sum_smul]
    refine sum_congr rfl fun g _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  · have h2 : R b 0 = 0 := by
      rw [hR]
      exact sum_eq_zero fun x _ => if_neg fun h => hb ⟨x, h⟩
    rw [h2, mul_zero, zero_smul]

end Copies
/-! ### The selection of the operators of all regions -/

section Selection
variable {Y V K ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  {D : ι → Type*} [∀ ρ, Fintype (D ρ)] [∀ ρ, DecidableEq (D ρ)] {q : ℕ} [NeZero q] {m w' : ℕ}

theorem list_prod_intertwine {J n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {l : List J} {S : J → Matrix n n ℂ} {U : J → Matrix n' n' ℂ} {E : Matrix n n' ℂ}
    (h : ∀ i ∈ l, S i * E = E * U i) : (l.map S).prod * E = E * (l.map U).prod := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, Matrix.one_mul, Matrix.mul_one]
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Matrix.mul_assoc,
      ih fun j hj => h j (by simp [hj]), ← Matrix.mul_assoc, h i (by simp), Matrix.mul_assoc]

/-- The copy of the key with the number `t`. -/
def copyAt (K : Type*) {m : ℕ} (w' : ℕ) (t : Fin (m + 1) × Fin (m + 1)) : K ↪ KeySpins K m w' :=
  ⟨fun i => Sum.inl (t, i), fun _ _ e => congrArg Prod.snd (Sum.inl_injective e)⟩

/-- **The average over the key.** Every region reads its own copy of the key. The preparation of the key and
its copies is undone at the end. -/
theorem select_regions (ε : V ⊕ KeySpins K m w' ↪ Y) (r : ∀ ρ, D ρ ↪ V) (t : ι → Fin (m + 1) × Fin (m + 1))
    (G : ∀ ρ, Word K q → Op (D ρ) q) (l : List ι) {P : Op (K ⊕ Fin w') q} {R : Op (KeySpins K m w') q}
    (hR : ∀ b, R b 0 = ∑ x, if fullWord m x = b then P x 0 else 0) {p : Word K q → ℝ}
    (hp : ∀ κ, p κ = ∑ g : Word (Fin w') q, ‖P (Sum.elim κ g) 0‖ ^ 2) :
    letterProj (univ.map (Function.Embedding.inr.trans ε)) 0 *
        ((extendOp (Function.Embedding.inr.trans ε) R)ᴴ *
          (l.map fun ρ => extendOp (((r ρ).sumMap (copyAt K w' (t ρ))).trans ε) (choice (G ρ))).prod *
          extendOp (Function.Embedding.inr.trans ε) R) *
        letterProj (univ.map (Function.Embedding.inr.trans ε)) 0 =
      (∑ κ, (p κ : ℂ) •
        (l.map fun ρ => extendOp ((r ρ).trans (Function.Embedding.inl.trans ε)) (G ρ κ)).prod) *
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
  have h2 : (l.map fun ρ => extendOp (((r ρ).sumMap (copyAt K w' (t ρ))).trans ε) (choice (G ρ))).prod =
      extendOp ε (l.map S).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun ρ _ => extendOp_trans _ _ _)
  have h3 := select_element ε (S := (l.map S).prod) (U := fun x => (l.map fun ρ => U ρ x).prod)
    (fun x => list_prod_intertwine fun ρ _ => h1 ρ x) R
  rw [h2, h3, sum_copies hR hp _ (fun κ => (l.map fun ρ => extendOp (r ρ) (G ρ κ)).prod) fun x => rfl,
    map_sum]
  congr 1
  refine sum_congr rfl fun κ _ => ?_
  rw [map_smul, map_list_prod, List.map_map]
  congr 1
  exact congrArg List.prod (List.map_congr_left fun ρ _ => (extendOp_trans _ _ _).symm)

end Selection

/-! ### The executor -/

section Exec
variable {L q : ℕ} [NeZero L] [NeZero q] {Z A : Finset (Site L)} {c R s d n : ℕ} {a b : ZMod L}

/-- **The executor in a box**, with all data as separate arguments. -/
theorem exec_block (hn : n ≤ L) (hs : 0 < s) (hsn : s ≤ n) (hR : R ≤ (n / s) ^ 2) (hZ : Z ⊆ box a b n n)
    (hA : A ⊆ box a b n n) (hZA : Disjoint Z A) {K ι : Type} [Fintype K] [DecidableEq K] {w w' : ℕ}
    {p : Word K q → ℝ} {Q : ι → Finset (Site L)} {G : ∀ ρ, Word K q → Op (Q ρ) q} {rounds : List (List ι)}
    (hlaw : KeyLaw d w' p) (hblock : ∀ ρ, HasBlock d w 1 (choice (G ρ))) (hnd : rounds.flatten.Nodup)
    (hc : rounds.length ≤ c)
    (hdis : ∀ l ∈ rounds, l.length ≤ R ∧ l.Pairwise fun ρ ρ' => Disjoint (Q ρ) (Q ρ')) (hQ : ∀ ρ, Q ρ ⊆ Z)
    (harea : ∀ ρ, #(Q ρ) + Fintype.card K + w ≤ s ^ 2) (hkey : Fintype.card K + w' ≤ s ^ 2)
    (hwork : (4 * rounds.flatten.length + 1) * Fintype.card K + rounds.flatten.length * w + w' ≤ #A) :
    BoxBlock a b n (execDepth c n s d d) 1 (Z ∪ A) A
      (∑ κ, (p κ : ℂ) • (rounds.flatten.map fun ρ => embed (Q ρ) (G ρ κ)).prod) := by
  classical
  obtain ⟨P₀, hP₀, hp⟩ := hlaw
  choose _ F hF hFG using hblock
  -- the number of regions is less than `(m + 1) ^ 2`
  have hN : rounds.flatten.length ≤ c * R := by
    rw [List.length_flatten]
    refine (List.sum_le_card_nsmul _ R fun x hx => ?_).trans ?_
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact (hdis l hl).1
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right R hc
  generalize hl : rounds.flatten = l at *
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
  have hQA (ρ : ι) {y : Site L} (hy : y ∈ Q ρ) : y ∉ A := disjoint_left.mp hZA (hQ ρ hy)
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
  let f (ρ : ι) (h : ρ ∈ l) : (Q ρ ⊕ K) ⊕ Fin w ↪ Site L :=
    ⟨Sum.elim (Sum.elim Subtype.val fun i => ψ (Sum.inl (copyAt K w' (t ρ) i))) fun u =>
        ψ (Sum.inr (⟨l.idxOf ρ, hidx h⟩, u)), by
      refine Function.Injective.sumElim (Function.Injective.sumElim Subtype.val_injective (fun i i' e => ?_)
        fun y i e => hQA ρ y.2 ((show (y : Site L) = _ from e) ▸ hψ _)) (fun u u' e => ?_) fun x u e => ?_
      · exact (copyAt K w' (t ρ)).injective (Sum.inl_injective (ψ.injective e))
      · exact congrArg Prod.snd (Sum.inr_injective (ψ.injective e))
      · rcases x with y | i
        · exact hQA ρ y.2 ((show (y : Site L) = _ from e) ▸ hψ _)
        · cases ψ.injective e⟩
  have hfbox (ρ h) (x) : f ρ h x ∈ box a b n n := by
    rcases x with (y | i) | u
    · exact hZ (hQ ρ y.2)
    · exact hA (hψ _)
    · exact hA (hψ _)
  -- the spins of the key, and all other sites
  let ψB : KeySpins K m w' ↪ Site L := Function.Embedding.inl.trans ψ
  let SB : Finset (Site L) := univ.map ψB
  have hSB (x) : ψ (Sum.inl x) ∈ SB := mem_map.mpr ⟨x, mem_univ _, rfl⟩
  have hSBA : SB ⊆ A := fun y hy => by
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy
    exact hψ _
  let V := {y : Site L // y ∉ SB}
  let ε : V ⊕ KeySpins K m w' ↪ Site L := ⟨Sum.elim Subtype.val ψB,
    Function.Injective.sumElim Subtype.val_injective ψB.injective fun y x e =>
      y.2 (e ▸ mem_map_of_mem _ (mem_univ x))⟩
  have hεB : Function.Embedding.inr.trans ε = ψB := rfl
  -- the work sites of a region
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
  have hQW (ρ ρ' : ι) : Disjoint (Q ρ) (W ρ') := disjoint_left.mpr fun y hy hy' => hQA ρ hy (hWA ρ' hy')
  have hWf (ρ : ι) (h : ρ ∈ l) : W ρ = univ.map (Function.Embedding.inr.trans (f ρ h)) := by
    ext y
    rw [hW, mem_map]
    constructor
    · rintro ⟨⟨j, u⟩, hx, rfl⟩
      exact ⟨u, mem_univ _, congrArg ψ (congrArg Sum.inr (Prod.ext (Fin.ext hx.symm) rfl))⟩
    · rintro ⟨u, -, rfl⟩
      exact ⟨(⟨l.idxOf ρ, hidx h⟩, u), rfl, rfl⟩
  -- the data of a region and its copy of the key
  let r (ρ : ι) : Q ρ ↪ V := ⟨fun y => ⟨y, fun h => hQA ρ y.2 (hSBA h)⟩, fun y y' e =>
    Subtype.ext (congrArg (fun z : V => (z : Site L)) e)⟩
  let g (ρ : ι) : Q ρ ⊕ K ↪ Site L := ((r ρ).sumMap (copyAt K w' (t ρ))).trans ε
  have hfg (ρ h) : Function.Embedding.inl.trans (f ρ h) = g ρ :=
    Function.Embedding.ext fun y => by rcases y with y | y <;> rfl
  -- the circuits of the regions, and their matrix elements between blank work sites
  let T (ρ : ι) : Op (Site L) q := if h : ρ ∈ l then extendOp (f ρ h) (F ρ) else 1
  let C (ρ : ι) : Op (Site L) q := extendOp (g ρ) (choice (G ρ))
  have hT (ρ : ι) (h : ρ ∈ l) : T ρ = extendOp (f ρ h) (F ρ) := dif_pos h
  have hTC : ∀ ρ ∈ l, letterProj (W ρ) 0 * T ρ * letterProj (W ρ) 0 =
      C ρ * letterProj (W ρ) 0 := fun ρ h => by
    rw [hT ρ h, hWf ρ h, blank_element, hfg ρ h]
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
    · exact mem_union_left _ (mem_union_left _ y.2)
    · exact mem_union_left _ (mem_union_right _ (hSB _))
    · exact mem_union_right _ ((hW ρ _).mpr ⟨(⟨l.idxOf ρ, hidx h⟩, u), rfl, rfl⟩)
  have hCs (ρ : ι) : SupportedOn (Q ρ ∪ SB) (C ρ) := by
    refine (supportedOn_extendOp _ (SupportedOn.univ _)).mono fun y hy => ?_
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy
    rcases x with y | i
    · exact mem_union_left _ y.2
    · exact mem_union_right _ (hSB _)
  have hpair : l.Pairwise fun ρ ρ' => Disjoint ((Q ρ ∪ SB) ∪ W ρ) (W ρ') ∧
      Disjoint ((Q ρ' ∪ SB) ∪ W ρ') (W ρ) := by
    refine hnd.imp_of_mem fun {ρ ρ'} h h' hne => ⟨?_, ?_⟩
    · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hQW ρ ρ', hWB ρ'⟩, hWW h h' hne⟩
    · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hQW ρ' ρ, hWB ρ⟩, hWW h' h hne.symm⟩
  have e1 := blank_list_prod hpair hTs (fun ρ _ => hCs ρ)
    (fun ρ _ ρ' _ => disjoint_union_left.mpr ⟨hQW ρ ρ', hWB ρ'⟩) hTC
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
  have e2 := select_regions ε r t G l hcol hp
  rw [hεB] at e2
  have e3 (κ : Word K q) :
      (l.map fun ρ => extendOp ((r ρ).trans (Function.Embedding.inl.trans ε)) (G ρ κ)).prod =
        (l.map fun ρ => embed (Q ρ) (G ρ κ)).prod :=
    congrArg List.prod (List.map_congr_left fun ρ _ => KernelPhase.extendOp_subtype (Q ρ) (G ρ κ))
  simp only [e3] at e2
  -- the rounds
  have hTd : DepthOn (box a b n n) (c * (8 * n + d * (8 * s + 2))) (l.map T).prod := by
    have h3 : (l.map T).prod = (rounds.map fun l' => (l'.map T).prod).prod := by
      rw [← hl, List.map_flatten, List.prod_flatten, List.map_map]
      rfl
    rw [h3]
    refine (DepthOn.list_prod (d := 8 * n + d * (8 * s + 2)) fun U hU => ?_).mono_depth
      (Nat.mul_le_mul_right _ (by rwa [List.length_map]))
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hU
    obtain ⟨h4, h5⟩ := hdis l' hl'
    have hmem (i : Fin l'.length) : l'.get i ∈ l := by
      rw [← hl]; exact List.mem_flatten.mpr ⟨l', hl', List.get_mem l' i⟩
    have hnd' : l'.Nodup := by
      rw [← hl] at hnd
      exact (List.nodup_flatten.mp hnd).1 l' hl'
    have h6 := depthOn_regions (q := q) (Y := fun i => (Q (l'.get i) ⊕ K) ⊕ Fin w) (d := d) hn hs
      (h4.trans hR) (fun i => f (l'.get i) (hmem i)) (fun i => hfbox _ (hmem i)) (fun i j x y hij => ?_)
      (fun i => by
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        exact harea _) (U := fun i => F (l'.get i)) fun i => hF _
    · have h7 : l'.map T = List.ofFn fun i => extendOp (f (l'.get i) (hmem i)) (F (l'.get i)) := by
        conv_lhs => rw [← List.ofFn_get l', List.map_ofFn]
        congr 1
        funext i
        exact hT _ (hmem i)
      rw [h7]
      exact h6
    · -- the places of different regions are different
      have hne : l'.get i ≠ l'.get j := fun e => hij (hnd'.injective_get e)
      have hQQ : Disjoint (Q (l'.get i)) (Q (l'.get j)) := by
        rcases lt_or_gt_of_ne hij with h | h
        · exact List.pairwise_iff_get.mp h5 i j h
        · exact (List.pairwise_iff_get.mp h5 j i h).symm
      intro e
      rcases x with (x | x) | x <;> rcases y with (y | y) | y
      · exact disjoint_left.mp hQQ x.2 ((show (x : Site L) = y from e) ▸ y.2)
      · exact hQA _ x.2 ((show (x : Site L) = _ from e) ▸ hψ _)
      · exact hQA _ x.2 ((show (x : Site L) = _ from e) ▸ hψ _)
      · exact hQA _ y.2 ((show _ = (y : Site L) from e) ▸ hψ _)
      · have := Sum.inl_injective (Sum.inl_injective (ψ.injective e))
        exact ht (hmem i) (hmem j) hne (congrArg Prod.fst this)
      · cases ψ.injective e
      · exact hQA _ y.2 ((show _ = (y : Site L) from e) ▸ hψ _)
      · cases ψ.injective e
      · have := Sum.inr_injective (ψ.injective e)
        exact hidx' (hmem i) (hmem j) hne (congrArg (fun z => (z.1 : ℕ)) this)
  -- the whole circuit
  set M : Op (Site L) q := ∑ κ, (p κ : ℂ) • (l.map fun ρ => embed (Q ρ) (G ρ κ)).prod with hM
  have hMs : SupportedOn Z M := by
    refine SupportedOn.sum fun κ _ => (SupportedOn.list_prod fun X hX => ?_).smul _
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp hX
    exact (supportedOn_embed _ _).mono (hQ ρ)
  have hWl : suppUnion W l ⊆ A := suppUnion_subset_iff.mpr fun ρ _ => hWA ρ
  have hBW : Disjoint SB (suppUnion W l) := disjoint_suppUnion_right.mpr fun ρ _ => hWB ρ
  refine ⟨one_pos, subset_union_right, union_subset hZ hA, Prᴴ * (l.map T).prod * Pr, ?_, ?_, ?_⟩
  · refine ((hPrd.conjTranspose.mul hTd).mul hPrd).mono_depth ?_
    rw [execDepth]
    have h3 : 4 * m ≤ 4 * (c * n) := Nat.mul_le_mul_left 4 hmn
    ring_nf at h3 ⊢
    omega
  · have hB : SB ⊆ Z ∪ A := hSBA.trans subset_union_right
    refine ((hPrs.conjTranspose.mono hB).mul (SupportedOn.list_prod fun X hX => ?_)).mul (hPrs.mono hB)
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hX
    exact (hTs ρ hρ).mono (union_subset (union_subset ((hQ ρ).trans subset_union_left) hB)
      ((hWA ρ).trans subset_union_right))
  · have hP (S : Finset (Site L)) : SupportedOn S (letterProj S (0 : Word (Site L) q)) :=
      FreeCircuits.supportedOn_letterProj S 0
    have hA' : letterProj A (0 : Word (Site L) q) = letterProj (A \ (SB ∪ suppUnion W l)) 0 *
        (letterProj SB 0 * letterProj (suppUnion W l) 0) := by
      rw [← letterProj_union, ← letterProj_union, sdiff_union_of_subset (union_subset hSBA hWl)]
    have c1 : letterProj (suppUnion W l) 0 * Pr = Pr * letterProj (suppUnion W l) 0 :=
      (hP _).mul_comm hPrs hBW.symm
    have c2 : letterProj (suppUnion W l) 0 * Prᴴ = Prᴴ * letterProj (suppUnion W l) 0 :=
      (hP _).mul_comm hPrs.conjTranspose hBW.symm
    have c3 (S S' : Finset (Site L)) : letterProj S (0 : Word (Site L) q) * letterProj S' 0 =
        letterProj S' 0 * letterProj S 0 := by
      rw [← letterProj_union, ← letterProj_union, union_comm]
    have c4 : letterProj (A \ (SB ∪ suppUnion W l)) 0 * M = M * letterProj (A \ (SB ∪ suppUnion W l)) 0 :=
      (hP _).mul_comm hMs (disjoint_of_subset_left sdiff_subset hZA.symm)
    have c5 := (letterProj_isProj (A \ (SB ∪ suppUnion W l)) (0 : Word (Site L) q)).sq
    rw [Complex.ofReal_one, inv_one, one_smul, hA']
    have c6 := c3 (A \ (SB ∪ suppUnion W l)) SB
    have c7 := c3 (A \ (SB ∪ suppUnion W l)) (suppUnion W l)
    have c8 := c3 SB (suppUnion W l)
    generalize letterProj (A \ (SB ∪ suppUnion W l)) (0 : Word (Site L) q) = X at *
    generalize letterProj SB (0 : Word (Site L) q) = B at *
    generalize letterProj (suppUnion W l) (0 : Word (Site L) q) = Y at *
    have c9 : X * (B * Y) = Y * B * X := by
      rw [← c8, Matrix.mul_assoc B, ← c7, ← Matrix.mul_assoc, c6, Matrix.mul_assoc]
    calc X * (B * Y) * (Prᴴ * (l.map T).prod * Pr) * (X * (B * Y))
        = X * B * (Y * Prᴴ) * (l.map T).prod * Pr * (Y * B * X) := by
          rw [c9.symm]; simp only [Matrix.mul_assoc]
      _ = X * B * Prᴴ * (Y * (l.map T).prod * (Pr * Y)) * B * X := by rw [c2]; simp only [Matrix.mul_assoc]
      _ = X * B * Prᴴ * (Y * (l.map T).prod * Y) * Pr * B * X := by rw [← c1]; simp only [Matrix.mul_assoc]
      _ = X * B * Prᴴ * (l.map C).prod * (Y * Pr) * B * X := by rw [e1]; simp only [Matrix.mul_assoc]
      _ = X * B * Prᴴ * (l.map C).prod * Pr * (B * Y) * X := by rw [c1, c8]; simp only [Matrix.mul_assoc]
      _ = X * (B * (Prᴴ * (l.map C).prod * Pr) * B) * Y * X := by simp only [Matrix.mul_assoc]
      _ = (X * M) * (B * Y) * X := by rw [e2]; simp only [Matrix.mul_assoc]
      _ = M * (X * (B * Y)) * X := by rw [c4]; simp only [Matrix.mul_assoc]
      _ = M * (Y * B * (X * X)) := by rw [c9]; simp only [Matrix.mul_assoc]
      _ = M * (X * (B * Y)) := by rw [c5, c9]

end Exec

/-! ### Tools for programs -/

section Rules

theorem work_bound {N c R k w w' S : ℕ} (hN : N ≤ c * R) (hk : k + w' ≤ S) (hw : N = 0 ∨ w ≤ S) :
    (4 * N + 1) * k + N * w + w' ≤ (5 * (c * R) + 2) * S := by
  have h1 : N * k ≤ c * R * S := Nat.mul_le_mul hN (by omega)
  have h2 : N * w ≤ c * R * S := by
    rcases hw with rfl | hw
    · simp
    · exact Nat.mul_le_mul hN hw
  have h3 : (4 * N + 1) * k = 4 * (N * k) + k := by ring
  have h4 : (5 * (c * R) + 2) * S = 5 * (c * R * S) + 2 * S := by ring
  rw [h3, h4]
  omega

theorem length_flatten_le {ι : Type*} {rounds : List (List ι)} {c R : ℕ} (hc : rounds.length ≤ c)
    (hR : ∀ l ∈ rounds, l.length ≤ R) : rounds.flatten.length ≤ c * R := by
  rw [List.length_flatten]
  refine (List.sum_le_card_nsmul _ R fun x hx => ?_).trans ?_
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact hR l hl
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right R hc

theorem sum_word_option {M K : Type*} [AddCommMonoid M] [Fintype K] [DecidableEq K] {q : ℕ}
    (F : Word (Option K) q → M) : ∑ κ, F κ = ∑ a : Fin q, ∑ κ : Word K q, F fun o => o.elim a κ := by
  let e : Word (Option K) q ≃ Fin q × Word K q :=
    { toFun := fun κ => (κ none, fun i => κ (some i))
      invFun := fun x o => o.elim x.1 x.2
      left_inv := fun κ => funext fun o => by rcases o with _ | o <;> rfl
      right_inv := fun x => rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  rfl

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] {q : ℕ} [NeZero q]
  {d w n k : ℕ}

/-- **A family that is applied under the condition of a flag.** The circuit of the family is controlled by
copies of the flag on `n` blank spins. -/
theorem controlled_block (hq : 2 ≤ q) {G : Word K q → Op V q} (h : HasBlock d w 1 (choice G))
    (hn : Fintype.card V + Fintype.card K + w + 1 ≤ n) (hk : n ≤ 2 ^ k) :
    HasBlock (d * synthDepth q 3 + 2 * (synthDepth q 2 + k)) (w + n) 1
      (choice fun κ : Word (Option K) q => if κ none = 1 then G (fun i => κ (some i)) else 1) := by
  obtain ⟨-, U, hU, hUG⟩ := h
  let j : (V ⊕ K) ⊕ Fin w ↪ (V ⊕ Option K) ⊕ Fin w :=
    ((Function.Embedding.refl V).sumMap Function.Embedding.some).sumMap (Function.Embedding.refl _)
  let cond : Word ((V ⊕ Option K) ⊕ Fin w) q → Prop := fun x => x (Sum.inl (Sum.inr none)) = 1
  have hj (y) : j y ≠ Sum.inl (Sum.inr none) := by rcases y with (y | y) | y <;> intro h <;> cases h
  have hj' (x) (hx : x ≠ Sum.inl (Sum.inr none)) : ∃ y, j y = x := by
    rcases x with (x | _ | x) | x
    · exact ⟨Sum.inl (Sum.inl x), rfl⟩
    · exact absurd rfl hx
    · exact ⟨Sum.inl (Sum.inr x), rfl⟩
    · exact ⟨Sum.inr x, rfl⟩
  have hcond : ReadsOn {(Sum.inl (Sum.inr none) : (V ⊕ Option K) ⊕ Fin w)} cond := fun x x' hx => by
    change _ = _ ↔ _ = _
    rw [hx _ (mem_singleton_self _)]
  obtain ⟨C, hC, hC'⟩ := (hU.extend j).exists_controlled hq hcond (by
    rw [disjoint_singleton_left]
    intro hy
    obtain ⟨y, -, hy⟩ := mem_map.mp hy
    exact hj y hy) (n := n) (k := k) (by
      rw [card_map, card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]; omega) hk
  rw [card_singleton] at hC
  refine .of_embedding (Function.Embedding.inl.trans Function.Embedding.inl)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) one_pos hC ?_
  have h1 : (addWord ((Function.Embedding.inl : V ⊕ Option K ↪ (V ⊕ Option K) ⊕ Fin w).trans
      (Function.Embedding.inl : _ ↪ ((V ⊕ Option K) ⊕ Fin w) ⊕ Fin n)) 0)ᴴ * C * addWord
        (Function.Embedding.inl.trans Function.Embedding.inl) 0 =
      (blankIn w)ᴴ * controlled cond (extendOp j U) * blankIn w := by
    rw [addWord_zero_trans, conj_comp]
    change (blankIn w)ᴴ * ((blankIn n)ᴴ * C * blankIn n) * blankIn w = _
    rw [Matrix.mul_assoc _ C, hC', ← Matrix.mul_assoc _ (blankIn n), blankIn_star_mul_self, Matrix.one_mul]
  rw [h1, Complex.ofReal_one, inv_one, one_smul]
  refine choice_ext fun v v' b b' => ?_
  rw [blankIn, addWord_star_mul_mul, submatrix_apply, fillWord_inl, fillWord_inl]
  have hUe (x x' : Word (V ⊕ K) q) : U (Sum.elim x 0) (Sum.elim x' 0) = choice G x x' := by
    have := congrFun (congrFun hUG x) x'
    rwa [Complex.ofReal_one, inv_one, one_smul, blankIn, addWord_star_mul_mul, submatrix_apply, fillWord_inl,
      fillWord_inl] at this
  have hrow (v : Word V q) (b : Word (Option K) q) :
      (fun y => (Sum.elim (Sum.elim v b) fun _ => (0 : Fin q) : Word ((V ⊕ Option K) ⊕ Fin w) q) (j y)) =
        Sum.elim (Sum.elim v fun i => b (some i)) 0 := by
    funext y; rcases y with (y | y) | y <;> rfl
  have hoff : AgreeOff (univ.map j) (Sum.elim (Sum.elim v b) fun _ => (0 : Fin q) :
      Word ((V ⊕ Option K) ⊕ Fin w) q) (Sum.elim (Sum.elim v' b') fun _ => 0) ↔ b none = b' none := by
    refine ⟨fun H => H (Sum.inl (Sum.inr none)) fun h => ?_, fun H x hx => ?_⟩
    · obtain ⟨y, -, hy⟩ := mem_map.mp h
      exact hj y hy
    · by_cases h : x = Sum.inl (Sum.inr none)
      · subst h; exact H
      · obtain ⟨y, rfl⟩ := hj' x h
        exact absurd (mem_map_of_mem _ (mem_univ y)) hx
  have hb : b = b' ↔ b none = b' none ∧ (fun i => b (some i)) = fun i => b' (some i) := by
    refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => funext fun x => ?_⟩
    rcases x with _ | x
    · exact h.1
    · exact congrFun h.2 x
  change controlled cond (extendOp j U) (Sum.elim (Sum.elim v b) fun _ => 0)
    (Sum.elim (Sum.elim v' b') fun _ => 0) = _
  by_cases h1 : b none = 1
  · rw [controlled_of_pos (P := cond) h1, extendOp_apply, hrow, hrow, hUe, choice_elim, if_pos h1, ← ite_and]
    exact WordPhase.ite_congr' (by rw [hoff, hb]) rfl rfl
  · rw [controlled_of_neg (P := cond) h1, if_neg h1, one_apply, one_apply, ← ite_and]
    refine WordPhase.ite_congr' ⟨fun H => ?_, fun H => by rw [H.1, H.2]⟩ rfl rfl
    have H1 := (BlockRegisters.elim_injective_iff.mp H).1
    exact ⟨(BlockRegisters.elim_injective_iff.mp H1).2, (BlockRegisters.elim_injective_iff.mp H1).1⟩

end Rules

/-! ### Tools for the amplification -/

section Rotation
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- A rotation at one blank site has any number in `[0, 1]` as its matrix element. -/
theorem exists_site_rotation (hq : 2 ≤ q) {Λ : Finset (Site L)} {x : Site L} (hx : x ∈ Λ) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) : ∃ G : Op (Site L) q, DepthOn Λ 1 G ∧ SupportedOn {x} G ∧
      letterProj {x} 0 * G * letterProj {x} 0 = (r : ℂ) • letterProj {x} 0 := by
  classical
  have h01 : (0 : Fin q) ≠ 1 := (one_ne_zero_letter hq).symm
  have hs : SupportedOn {x} (Synth.ctl x ∅ (0 : Word (Site L) q) (duo false 0 1 (Real.arccos r))) := by
    simpa using Synth.ctl_supportedOn (x := x) (S := ∅) (c := (0 : Word (Site L) q))
      (M := duo false 0 1 (Real.arccos r))
  refine ⟨_, .gate (.inl ⟨x, rfl⟩) (singleton_subset_iff.mpr hx) hs
    (Synth.ctl_unitary (duo_unit h01 false _)), hs, ?_⟩
  have hR : duo false (0 : Fin q) 1 (Real.arccos r) 0 0 = r := by
    have := Synth.two_mulVec h01 (g := Synth.rot (Real.arccos r)) (Pi.single 0 1) 0
    rw [mulVec_single_one, col_apply] at this
    refine this.trans ?_
    rw [if_pos rfl, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, mul_one, mul_zero, add_zero]
    change (Real.cos (Real.arccos r) : ℂ) = r
    rw [Real.cos_arccos (by linarith) h1]
  have hA (i : Word (Site L) q) : AgreeOn {x} i 0 ↔ i x = 0 :=
    ⟨fun h => h x (mem_singleton_self x), fun h y hy => by rw [mem_singleton.mp hy]; exact h⟩
  ext i j
  rw [letterProj, mul_diagonal, diagonal_mul, Matrix.smul_apply, diagonal_apply, Synth.ctl, Synth.mux_apply,
    if_pos fun _ hy => absurd hy (notMem_empty _), smul_eq_mul]
  simp only [hA]
  by_cases hi : i x = 0 <;> by_cases hj : j x = 0
  · rw [if_pos hi, if_pos hj, one_mul, mul_one, hi, hj, hR]
    by_cases hij : i = j
    · rw [if_pos hij, mul_one, if_pos (hij ▸ fun _ _ => rfl)]
    · rw [if_neg hij, mul_zero, if_neg]
      refine fun h => hij (funext fun y => ?_)
      by_cases hy : y = x
      · rw [hy, hi, hj]
      · exact h y (by simpa using hy)
  · have hij : i ≠ j := fun e => hj (e ▸ hi)
    rw [if_neg hj, if_neg hij, mul_zero, mul_zero]
  · have hij : i ≠ j := fun e => hi (e ▸ hj)
    rw [if_neg hi, if_neg hij, zero_mul, zero_mul, mul_zero]
  · rw [if_neg hi, zero_mul, zero_mul, ite_self, mul_zero]

/-- Two matrices that agree on an invariant set of vectors have the same powers there. -/
theorem pow_mulVec_congr {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ} {p : (n → ℂ) → Prop}
    (h : ∀ ψ, p ψ → X *ᵥ ψ = Y *ᵥ ψ ∧ p (Y *ᵥ ψ)) (k : ℕ) {ψ : n → ℂ} (hψ : p ψ) :
    X ^ k *ᵥ ψ = Y ^ k *ᵥ ψ ∧ p (Y ^ k *ᵥ ψ) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mulVec]; exact ⟨rfl, hψ⟩
  | succ k ih =>
    rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, ih.1]
    exact h _ ih.2

omit [NeZero q] in
theorem depthOn_pow {Λ : Finset (Site L)} {d : ℕ} {U : Op (Site L) q} (h : DepthOn Λ d U) (k : ℕ) :
    DepthOn Λ (k * d) (U ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one _ _
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul h

/-- The matrix element of `W` between the vectors in the range of an isometry. -/
theorem element_of_projected {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {E : Matrix n m ℂ} {W M P : Matrix n n ℂ} {μ : Matrix m m ℂ} {c : ℂ} (hE : Eᴴ * E = 1) (hP : E * Eᴴ = P)
    (h : P * W * P = c • (M * P)) (hM : M * E = E * μ) : Eᴴ * W * E = c • μ := by
  subst hP
  calc Eᴴ * W * E = (Eᴴ * E) * (Eᴴ * W * E) * (Eᴴ * E) := by rw [hE, Matrix.one_mul, Matrix.mul_one]
    _ = Eᴴ * (E * Eᴴ * W * (E * Eᴴ)) * E := by simp only [Matrix.mul_assoc]
    _ = c • (Eᴴ * (M * E) * (Eᴴ * E)) := by
        rw [h, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    _ = c • μ := by rw [hM, hE, Matrix.mul_one, ← Matrix.mul_assoc, hE, Matrix.one_mul]

end Rotation

end ExecGeometry

end GibbsDepth
