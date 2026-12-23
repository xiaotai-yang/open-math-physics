import LocalExpectations.BranchLists
import LocalExpectations.RoundingFamilies
import LocalExpectations.ThermalFamilies

/-!
# The gates of a branch as families of gates

The list `branchOps` of BranchLists.lean contains the thermal corrections `G.lengthLayers H j` of the exact
Hamiltonian `H`, the rounding layers of `H` and the rounded Hamiltonian `H'`, and the physical layers of
`H'`. The rounded Hamiltonian is read from the table bits, so it is an `InputHam` with no low part. This file
puts all these gates into the form `GateFam` on the spins of the branch vector, with one type for all of
them.

* `exists_correctionFams`: the result for the short stages `j < j₁`, the rounding layers and the physical
  layers. For every input the gates of the families are those of the lists, lifted to all spins. The sets of
  sites have diameters of at most a constant times the length of the layer, and in one layer every site lies
  in at most one of them.
* `exists_stageFams`: the families for all stages `j < n`, with explicit bounds.
* `exists_longFams`: the same without any condition on the low digits. Here the bounds are not explicit. This
  is enough for the long stages, where only the sets of sites are used.
* `physLayers_sameTerms`: every gate of the physical layers depends only on the terms in its support.
* `exists_size_physLayers`: for large cells the gates of the physical layers are close to the identity. This
  is a hypothesis of the result.
* `exists_tableFam`: layers of gates that do not depend on the low digits are families, if they are local and
  bounded. `exists_physFam` is the result for the physical layers. `exists_someFam` is a version for all
  local gates, with bounds that are not explicit.
* `exists_tightFam`: the sets of sites of given families can be replaced by the supports of the gates.
  `exists_roundingFam_overlap` is the result for the rounding layers.
* `monoFams`, `liftFams`: the same families with weaker bounds, and on more spins.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations
open ThermalFamilies BranchVector RoundingFamilies

/-! ### Locality of the physical layers -/

section Physical
variable {L q r₀ : ℕ} [NeZero L] (G : Scales L r₀) {b b' : ℝ} {H : Interaction L q r₀ b}
  {H' : Interaction L q r₀ b'}

namespace ThermalFamilies

theorem gate_ext_op {V : Type*} [Fintype V] [DecidableEq V] {g g' : Gate V q} (h : g.supp = g'.supp)
    (h' : g.op = g'.op) : g = g' := Gate.ext h h' (Gate.inv_eq_of_op_eq h')

theorem stepRule_supp {ν : ℝ → ℂ} (hν : RapidKernel ν) (H : Interaction L q r₀ b) (Z : Finset (Site L)) :
    ((G.stepRule hν).gate (G.ops H) Z).supp = G.region 0 Z ∪ Z := rfl

theorem devRule_supp_eq {ν : ℝ → ℂ} (hν : RapidKernel ν) (H : Interaction L q r₀ b) (Z : Finset (Site L)) :
    ((G.devRule hν).gate (G.ops H) Z).supp = G.patch Z ∪ (G.region 0 Z ∪ Z) := OrientedBase.unitGate_supp _

/-- The rules for the steps depend only on the terms in the region. -/
theorem stepRule_congr {ν : ℝ → ℂ} (hν : RapidKernel ν) {Z : Finset (Site L)} (hZ : Z ∈ G.order)
    (h : ∀ Y ⊆ ((G.stepRule hν).gate (G.ops H) Z).supp, H.term Y = H'.term Y) :
    (G.stepRule hν).gate (G.ops H) Z = (G.stepRule hν).gate (G.ops H') Z := by
  rw [stepRule_supp] at h
  refine gate_ext_op ((stepRule_supp G hν H Z).trans (stepRule_supp G hν H' Z).symm) ?_
  refine (G.stepRule hν).gate_congr (G.ops H') (G.ops H) Z hZ fun Y hY => h Y ?_
  exact (mem_filter.mp hY).2.trans subset_union_left

theorem devRule_congr {ν : ℝ → ℂ} (hν : RapidKernel ν) {Z : Finset (Site L)} (hZ : Z ∈ G.order)
    (h : ∀ Y ⊆ ((G.devRule hν).gate (G.ops H) Z).supp, H.term Y = H'.term Y) :
    (G.devRule hν).gate (G.ops H) Z = (G.devRule hν).gate (G.ops H') Z := by
  rw [devRule_supp_eq] at h
  refine gate_ext_op ((devRule_supp_eq G hν H Z).trans (devRule_supp_eq G hν H' Z).symm) ?_
  refine (G.devRule hν).gate_congr (G.ops H') (G.ops H) Z hZ fun Y hY => h Y ?_
  exact (mem_filter.mp hY).2.trans subset_union_left

theorem leftCorr_eq (H : Interaction L q r₀ b) (i : ℕ) (Z : Finset (Site L)) : G.leftCorr H i Z =
    Gate.conj ((Restoration.after (G.late i) Z).map ((G.stepRule rapid_A).gate (G.ops H)))
      ((G.devRule rapid_F).gate (G.ops H) Z) := rfl

theorem leftCorr_supp_congr (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') (i : ℕ)
    (Z : Finset (Site L)) : (G.leftCorr H i Z).supp = (G.leftCorr H' i Z).supp := by
  have e : ((Restoration.after (G.late i) Z).map ((G.stepRule rapid_A).gate (G.ops H))).map Gate.supp =
      ((Restoration.after (G.late i) Z).map ((G.stepRule rapid_A).gate (G.ops H'))).map Gate.supp := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun Y _ =>
      (stepRule_supp G rapid_A H Y).trans (stepRule_supp G rapid_A H' Y).symm
  rw [leftCorr_eq, leftCorr_eq, Gate.conj_supp, Gate.conj_supp, devRule_supp_eq, devRule_supp_eq]
  exact cone_congr e

/-- **A physical correction depends only on the terms in its support.** -/
theorem leftCorr_congr {i : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late i)
    (h : ∀ Y ⊆ (G.leftCorr H i Z).supp, H.term Y = H'.term Y) : G.leftCorr H i Z = G.leftCorr H' i Z := by
  rw [leftCorr_eq, Gate.conj_supp] at h
  rw [leftCorr_eq, leftCorr_eq]
  have hlate : ∀ Y ∈ G.late i, Y ∈ G.order := fun Y hY => (G.late_sublist i).subset hY
  refine conj_map_congr (fun Y _ => (stepRule_supp G rapid_A H Y).trans (stepRule_supp G rapid_A H' Y).symm)
    (devRule_congr G rapid_F (hlate Z hZ) fun Y hY => h Y (hY.trans (subset_cone _ _))) fun Y hY hs => ?_
  exact stepRule_congr G rapid_A (hlate Y ((Restoration.after_sublist _ _).subset hY)) fun X hX =>
    h X (hX.trans hs)

end ThermalFamilies

/-- **Every gate of `physLayers` depends only on the terms in its support.** -/
theorem physLayers_sameTerms (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') (i : ℕ) :
    List.Forall₂ (List.Forall₂ (SameTerms H H')) (G.physLayers H i) (G.physLayers H' i) :=
  forall₂_adjLayers (forall₂_blockLayers _ _ _ _ fun Z hZ =>
    ⟨leftCorr_supp_congr G H H' i Z, leftCorr_congr G hZ⟩)

omit [NeZero L] in
/-- **The gates of `physLayers` are close to the identity** for large cells, see `oriented_base`. -/
theorem exists_size_physLayers (r₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {L q : ℕ} [NeZero L] {b : ℝ}
    (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M → C₀ * (1 + b) ≤ Real.log G.s →
      ∀ g ∈ (G.physLayers H 0).flatten, g.size ≤ 1 := by
  obtain ⟨C₀, C, c, hC₀, hc, h⟩ := oriented_base r₀ M
  refine ⟨C₀, hC₀, fun {L q} _ {b} H G hM hs g hg => ((h H G hM hs).2.1.2 g hg).trans ?_⟩
  rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
  have h1 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  exact mul_nonneg hc.le (mul_nonneg (by linarith) (Real.log_nonneg h1))

end Physical

/-! ### Families from tables -/

namespace ThermalFamilies

/-- A list that depends on a parameter but has a fixed shape is a list of functions. -/
theorem exists_transpose {ι α : Type*} [Nonempty ι] {R : ι → ι → α → α → Prop} (T : ι → List α)
    (h : ∀ x x', List.Forall₂ (R x x') (T x) (T x')) :
    ∃ gs : List (ι → α), (∀ x, (gs.map fun g => g x) = T x) ∧
      ∀ g ∈ gs, (∀ x x', R x x' (g x) (g x')) ∧ (∀ x, g x ∈ T x) ∧ ∀ x x', T x = T x' → g x = g x' := by
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  have hlen (x) : (T x).length = (T x₀).length := (h x x₀).length_eq
  let g (i : Fin (T x₀).length) (x : ι) : α := (T x).get (i.cast (hlen x).symm)
  refine ⟨List.ofFn g, fun x => ?_, fun f hf => ?_⟩
  · rw [List.map_ofFn]
    refine List.ext_get (by rw [List.length_ofFn, hlen x]) fun n h1 h2 => ?_
    rw [List.get_ofFn]
    rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    refine ⟨fun x x' => (h x x').get _ _, fun x => List.get_mem _ _, fun x x' hx => ?_⟩
    simp only [g, List.get_eq_getElem, Fin.val_cast, hx]

/-- Lifting a list along a map. -/
theorem exists_map_eq {α β : Type*} (e : β → α) {P : β → Prop} (l : List α)
    (h : ∀ a ∈ l, ∃ b, e b = a ∧ P b) : ∃ l' : List β, l'.map e = l ∧ ∀ b ∈ l', P b := by
  induction l with
  | nil => exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨b, rfl, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', rfl, hl'⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    exact ⟨b :: l', rfl, List.forall_mem_cons.mpr ⟨hb, hl'⟩⟩

end ThermalFamilies

section Tables
variable {L : ℕ} {𝒳 : Bits L} {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L} {q d : ℕ} {A ε : ℝ}

namespace ThermalFamilies

/-- Layers of local gates that depend on the input are layers of functions of the input. -/
theorem exists_gateFuns (T : 𝒳.Cfg → List (List (Gate W q)))
    (hloc : ∀ x x', List.Forall₂ (List.Forall₂ fun g g' =>
      g.supp = g'.supp ∧ (𝒳.AgreeOn (g.supp.image pos) x x' → g = g')) (T x) (T x')) :
    ∃ gss : List (List (𝒳.Cfg → Gate W q)), (∀ x, (gss.map fun gs => gs.map fun g => g x) = T x) ∧
      ∀ gs ∈ gss, ∀ g ∈ gs,
        (∀ x x', (g x).supp = (g x').supp ∧ (𝒳.AgreeOn ((g x).supp.image pos) x x' → g x = g x')) ∧
          (∀ x, g x ∈ (T x).flatten) ∧ ∀ x x', T x = T x' → g x = g x' := by
  obtain ⟨ls, hls, hls'⟩ := exists_transpose T hloc
  obtain ⟨gss, hgss, hgss'⟩ := exists_map_eq
    (fun gs : List (𝒳.Cfg → Gate W q) => fun x => gs.map fun g => g x)
    (P := fun gs => ∀ g ∈ gs,
      (∀ x x', (g x).supp = (g x').supp ∧ (𝒳.AgreeOn ((g x).supp.image pos) x x' → g x = g x')) ∧
        (∀ x, g x ∈ (T x).flatten) ∧ ∀ x x', T x = T x' → g x = g x') ls fun l hl => by
      obtain ⟨h1, h2, h3⟩ := hls' l hl
      obtain ⟨gs, hgs, hgs'⟩ := exists_transpose l h1
      refine ⟨gs, funext hgs, fun g hg => ?_⟩
      obtain ⟨h4, h5, h6⟩ := hgs' g hg
      exact ⟨h4, fun x => List.mem_flatten.mpr ⟨l x, h2 x, h5 x⟩, fun x x' hx => h6 x x' (h3 x x' hx)⟩
  refine ⟨gss, fun x => ?_, hgss'⟩
  rw [← hls x, ← hgss, List.map_map]
  rfl

/-- One local gate with given bounds for its digit norms. -/
theorem exists_localGate (g : 𝒳.Cfg → Gate W q)
    (hloc : ∀ x x', (g x).supp = (g x').supp ∧ (𝒳.AgreeOn ((g x).supp.image pos) x x' → g x = g x'))
    (hd : ∀ x, DiamLE ((g x).supp.image pos) d) (h₁ : ∀ u, digitNorm 𝒳.R (fun y => (g (u, y)).op) ≤ A)
    (h₂ : ∀ u, digitNorm 𝒳.R (fun y => (g (u, y)).inv) ≤ A)
    (h₃ : ∀ u, digitNorm 𝒳.R (fun y => (g (u, y)).op - (g (u, fun _ => false)).op) ≤ ε)
    (h₄ : ∀ u, digitNorm 𝒳.R (fun y => (g (u, y)).inv - (g (u, fun _ => false)).inv) ≤ ε) :
    ∃ F : GateFam 𝒳 pos q d A ε, F.gate = g ∧ ∀ x, (F.gate x).supp.image pos = F.sites := by
  set x₀ : 𝒳.Cfg := (fun _ => false, fun _ => false)
  have hsupp (x) : (g x).supp = (g x₀).supp := (hloc x x₀).1
  exact ⟨
    { gate := g
      sites := (g x₀).supp.image pos
      diam := hd x₀
      supp := fun x a ha => mem_spinsAt.mpr (mem_image_of_mem pos (hsupp x ▸ ha))
      loc := fun x x' hx => (hloc x x').2 (by rwa [hsupp x])
      digits_op := h₁
      digits_inv := h₂
      low_op := h₃
      low_inv := h₄ }, rfl, fun x => congrArg (image pos) (hsupp x)⟩

/-- Families for given functions. -/
theorem exists_famsOf (gss : List (List (𝒳.Cfg → Gate W q)))
    (h : ∀ gs ∈ gss, ∀ g ∈ gs, ∃ F : GateFam 𝒳 pos q d A ε,
      F.gate = g ∧ ∀ x, (F.gate x).supp.image pos = F.sites) :
    ∃ Fs : List (List (GateFam 𝒳 pos q d A ε)),
      (∀ x, layersAt Fs x = gss.map fun gs => gs.map fun g => g x) ∧
        ∀ l ∈ Fs, ∀ g ∈ l, ∀ x, (g.gate x).supp.image pos = g.sites := by
  obtain ⟨Fs, hFs, hFs'⟩ := exists_map_eq (fun F : List (GateFam 𝒳 pos q d A ε) => F.map GateFam.gate)
    (P := fun F => ∀ g ∈ F, ∀ x, (g.gate x).supp.image pos = g.sites) gss fun gs hgs =>
      exists_map_eq (fun F : GateFam 𝒳 pos q d A ε => F.gate)
        (P := fun F => ∀ x, (F.gate x).supp.image pos = F.sites) gs (h gs hgs)
  refine ⟨Fs, fun x => ?_, hFs'⟩
  rw [← hFs, layersAt, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp, gatesAt, List.map_map]
  rfl

end ThermalFamilies

/-- **Families from tables.** Let `T x` be layers of gates that depend on the input, but not on the low
digits. Every gate depends only on the bits at the sites of its support, and its norms are bounded. Then the
layers are families of gates, and the sets of sites are the sites of the supports. -/
theorem exists_tableFam (T : 𝒳.Cfg → List (List (Gate W q)))
    (hloc : ∀ x x', List.Forall₂ (List.Forall₂ fun g g' =>
      g.supp = g'.supp ∧ (𝒳.AgreeOn (g.supp.image pos) x x' → g = g')) (T x) (T x'))
    (hT : ∀ u y, T (u, y) = T (u, fun _ => false))
    (hd : ∀ x, ∀ g ∈ (T x).flatten, DiamLE (g.supp.image pos) d)
    (hA : ∀ x, ∀ g ∈ (T x).flatten, ‖g.op‖ ≤ A ∧ ‖g.inv‖ ≤ A) (hε : 0 ≤ ε) :
    ∃ Fs : List (List (GateFam 𝒳 pos q d A ε)), (∀ x, layersAt Fs x = T x) ∧
      ∀ l ∈ Fs, ∀ g ∈ l, ∀ x, (g.gate x).supp.image pos = g.sites := by
  obtain ⟨gss, hgss, hgss'⟩ := exists_gateFuns T hloc
  obtain ⟨Fs, hFs, hFs'⟩ := exists_famsOf (pos := pos) (d := d) (A := A) (ε := ε) gss fun gs hgs g hg => by
    obtain ⟨h1, h2, h3⟩ := hgss' gs hgs g hg
    have hy (u y) : g (u, y) = g (u, fun _ => false) := h3 _ _ (hT u y)
    refine exists_localGate g h1 (fun x => hd x _ (h2 x)) (fun u => ?_) (fun u => ?_) (fun u => ?_)
      fun u => ?_
    · simp only [hy u]; rw [digitNorm_const]; exact (hA _ _ (h2 _)).1
    · simp only [hy u]; rw [digitNorm_const]; exact (hA _ _ (h2 _)).2
    · simp only [hy u, sub_self]; rw [digitNorm_const, norm_zero]; exact hε
    · simp only [hy u, sub_self]; rw [digitNorm_const, norm_zero]; exact hε
  exact ⟨Fs, fun x => (hFs x).trans (hgss x), hFs'⟩

/-- **Families without explicit bounds.** Layers of local gates are families of gates for some bound `A`,
because there are only finitely many inputs. -/
theorem exists_someFam (T : 𝒳.Cfg → List (List (Gate W q)))
    (hloc : ∀ x x', List.Forall₂ (List.Forall₂ fun g g' =>
      g.supp = g'.supp ∧ (𝒳.AgreeOn (g.supp.image pos) x x' → g = g')) (T x) (T x'))
    (hd : ∀ x, ∀ g ∈ (T x).flatten, DiamLE (g.supp.image pos) d) :
    ∃ (A : ℝ) (Fs : List (List (GateFam 𝒳 pos q d A A))), (∀ x, layersAt Fs x = T x) ∧
      ∀ l ∈ Fs, ∀ g ∈ l, ∀ x, (g.gate x).supp.image pos = g.sites := by
  classical
  obtain ⟨gss, hgss, hgss'⟩ := exists_gateFuns T hloc
  -- the sum of all digit norms of a gate
  let N₁ (g : 𝒳.Cfg → Gate W q) (u) : ℝ := digitNorm 𝒳.R fun y => (g (u, y)).op
  let N₂ (g : 𝒳.Cfg → Gate W q) (u) : ℝ := digitNorm 𝒳.R fun y => (g (u, y)).inv
  let N₃ (g : 𝒳.Cfg → Gate W q) (u) : ℝ :=
    digitNorm 𝒳.R fun y => (g (u, y)).op - (g (u, fun _ => false)).op
  let N₄ (g : 𝒳.Cfg → Gate W q) (u) : ℝ :=
    digitNorm 𝒳.R fun y => (g (u, y)).inv - (g (u, fun _ => false)).inv
  let N (g : 𝒳.Cfg → Gate W q) : ℝ := ∑ u, (N₁ g u + N₂ g u + N₃ g u + N₄ g u)
  have h₁ (g u) : 0 ≤ N₁ g u := digitNorm_nonneg 𝒳.one_le_R
  have h₂ (g u) : 0 ≤ N₂ g u := digitNorm_nonneg 𝒳.one_le_R
  have h₃ (g u) : 0 ≤ N₃ g u := digitNorm_nonneg 𝒳.one_le_R
  have h₄ (g u) : 0 ≤ N₄ g u := digitNorm_nonneg 𝒳.one_le_R
  have hN (g u) : N₁ g u + N₂ g u + N₃ g u + N₄ g u ≤ N g :=
    single_le_sum (f := fun u => N₁ g u + N₂ g u + N₃ g u + N₄ g u)
      (fun u _ => by linarith [h₁ g u, h₂ g u, h₃ g u, h₄ g u]) (mem_univ u)
  obtain ⟨A, hA⟩ := (gss.flatten.map N).toFinset.exists_le
  obtain ⟨Fs, hFs, hFs'⟩ := exists_famsOf (pos := pos) (d := d) (A := A) (ε := A) gss fun gs hgs g hg => by
    obtain ⟨h1, h2, -⟩ := hgss' gs hgs g hg
    have h3 : N g ≤ A :=
      hA _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_flatten.mpr ⟨gs, hgs, hg⟩)))
    refine exists_localGate g h1 (fun x => hd x _ (h2 x)) (fun u => ?_) (fun u => ?_) (fun u => ?_)
      fun u => ?_
    · change N₁ g u ≤ A; linarith [hN g u, h₂ g u, h₃ g u, h₄ g u]
    · change N₂ g u ≤ A; linarith [hN g u, h₁ g u, h₃ g u, h₄ g u]
    · change N₃ g u ≤ A; linarith [hN g u, h₁ g u, h₂ g u, h₄ g u]
    · change N₄ g u ≤ A; linarith [hN g u, h₁ g u, h₂ g u, h₃ g u]
  exact ⟨A, Fs, fun x => (hFs x).trans (hgss x), hFs'⟩

end Tables

/-! ### Smaller sets of sites -/

section Tighten
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q d : ℕ} {A ε : ℝ}

/-- The same family with a smaller set of sites. -/
def GateFam.tighten (g : GateFam 𝒳 id q d A ε) (S : Finset (Site L)) (hd : DiamLE S d)
    (hs : ∀ x, (g.gate x).supp = S) (hl : ∀ x x', 𝒳.AgreeOn S x x' → g.gate x = g.gate x') :
    GateFam 𝒳 id q d A ε :=
  { g with sites := S, diam := hd, supp := fun x _ ha => mem_spinsAt.mpr (hs x ▸ ha), loc := hl }

/-- **Smaller sets of sites.** Let families of gates be given whose gates have fixed supports and depend only
on the bits at their supports. Then the supports can be taken as the sets of sites. In one layer every site
lies in at most one of them. -/
theorem exists_tightFam {Fs : List (List (GateFam 𝒳 id q d A ε))} {T : 𝒳.Cfg → List (List (Gate (Site L) q))}
    (hFs : ∀ x, layersAt Fs x = T x)
    (hloc : ∀ x x', List.Forall₂ (List.Forall₂ fun g g' =>
      g.supp = g'.supp ∧ (𝒳.AgreeOn g.supp x x' → g = g')) (T x) (T x'))
    (hT : ∀ x, ∀ l ∈ T x, DisjointLayer l ∧ ∀ g ∈ l, DiamLE g.supp d) :
    ∃ Fs' : List (List (GateFam 𝒳 id q d A ε)), (∀ x, layersAt Fs' x = T x) ∧
      ∀ l ∈ Fs', ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  set x₀ : 𝒳.Cfg := (fun _ => false, fun _ => false)
  have h1 : ∀ l ∈ Fs, ∀ g ∈ l, ∀ x x', (g.gate x).supp = (g.gate x').supp ∧
      (𝒳.AgreeOn (g.gate x).supp x x' → g.gate x = g.gate x') := fun l hl g hg x x' => by
    have h2 := hloc x x'
    rw [← hFs, ← hFs, layersAt, layersAt, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same] at h2
    have h3 := h2 l hl
    rw [gatesAt, gatesAt, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] at h3
    exact h3 g hg
  have h2 : ∀ l ∈ Fs, ∀ g ∈ l, DiamLE (g.gate x₀).supp d := fun l hl g hg => by
    have h3 : gatesAt l x₀ ∈ T x₀ := by rw [← hFs]; exact List.mem_map.mpr ⟨l, hl, rfl⟩
    exact (hT x₀ _ h3).2 _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  let Fs' : List (List (GateFam 𝒳 id q d A ε)) := Fs.attach.map fun l => l.1.attach.map fun g =>
    g.1.tighten (g.1.gate x₀).supp (h2 l.1 l.2 g.1 g.2) (fun x => (h1 l.1 l.2 g.1 g.2 x x₀).1)
      fun x x' hx => (h1 l.1 l.2 g.1 g.2 x x').2 (by rwa [(h1 l.1 l.2 g.1 g.2 x x₀).1])
  have h3 (x) : layersAt Fs' x = T x := by
    rw [← hFs, layersAt, layersAt, List.map_map, ← List.attach_map_val (l := Fs)]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp, gatesAt, List.map_map]
    rw [← List.attach_map_val (l := l.1)]
    rfl
  refine ⟨Fs', h3, overlap_of_exact h3 (fun x l hl => (hT x l hl).1) fun l hl g hg x => ?_⟩
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hg
  exact (h1 l.1 l.2 g.1 g.2 x x₀).1

end Tighten

/-! ### Weaker bounds, and more spins -/

section Lift
variable {L : ℕ} {𝒳 : Bits L} {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {pos : W → Site L} {pos' : V → Site L} {q d d' : ℕ} {A A' ε ε' : ℝ}

/-- The two properties of the sets of sites in one layer that are used later. They depend only on the list of
these sets. -/
theorem ThermalFamilies.sites_of_eq {l : List (GateFam 𝒳 pos q d A ε)} {l' : List (GateFam 𝒳 pos' q d' A' ε')}
    (e : l.map GateFam.sites = l'.map GateFam.sites) {D m₀ : ℕ}
    (h : (∀ g ∈ l', DiamLE g.sites D) ∧ ∀ y, (l'.filter fun g => y ∈ g.sites).length ≤ m₀) :
    (∀ g ∈ l, DiamLE g.sites D) ∧ ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀ := by
  refine ⟨fun g hg => ?_, fun y => ?_⟩
  · have h1 : g.sites ∈ l'.map GateFam.sites := e ▸ List.mem_map_of_mem hg
    obtain ⟨g', hg', h2⟩ := List.mem_map.mp h1
    exact h2 ▸ h.1 g' hg'
  · have h1 := congrArg (fun S => (S.filter fun s => y ∈ s).length) e
    simp only [List.filter_map, List.length_map] at h1
    exact h1.trans_le (h.2 y)

/-- The same families with weaker bounds. -/
def monoFams (hd : d ≤ d') (hA : A ≤ A') (hε : ε ≤ ε') (Fs : List (List (GateFam 𝒳 pos q d A ε))) :
    List (List (GateFam 𝒳 pos q d' A' ε')) := Fs.map fun l => l.map fun g => g.mono hd hA hε

section Mono
variable (hd : d ≤ d') (hA : A ≤ A') (hε : ε ≤ ε')

theorem layersAt_monoFams (Fs : List (List (GateFam 𝒳 pos q d A ε))) (x : 𝒳.Cfg) :
    layersAt (monoFams hd hA hε Fs) x = layersAt Fs x := by
  rw [layersAt, layersAt, monoFams, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp, gatesAt, List.map_map]
  rfl

/-- Weaker bounds do not change the sets of sites. -/
theorem sites_monoFams {Fs : List (List (GateFam 𝒳 pos q d A ε))} {D m₀ : ℕ}
    (h : ∀ l ∈ Fs, (∀ g ∈ l, DiamLE g.sites D) ∧ ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀) :
    ∀ l ∈ monoFams hd hA hε Fs,
      (∀ g ∈ l, DiamLE g.sites D) ∧ ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀ := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  refine sites_of_eq ?_ (h l' hl')
  rw [List.map_map]
  rfl

end Mono

variable [NeZero q] (e : V ↪ W) (he : ∀ v, pos (e v) = pos' v)

/-- **The lift of a family** along an embedding of the spins that respects the positions. The operators are
extended by the identity, and the set of sites does not change. -/
def GateFam.lift (g : GateFam 𝒳 pos' q d A ε) : GateFam 𝒳 pos q d A ε where
  gate x := extendGate e (g.gate x)
  sites := g.sites
  diam := g.diam
  supp x a ha := by
    obtain ⟨v, hv, rfl⟩ := mem_map.mp ha
    rw [mem_spinsAt, he]
    exact mem_spinsAt.mp (g.supp x hv)
  loc x x' h := by rw [g.loc x x' h]
  digits_op u := (digitNorm_comp (R := 𝒳.R) (f := fun y => (g.gate (u, y)).op)
    (extendOp e : Op V q →⋆ₐ[ℂ] Op W q).toRingHom.toAddMonoidHom (norm_extendOp e)).le.trans (g.digits_op u)
  digits_inv u := (digitNorm_comp (R := 𝒳.R) (f := fun y => (g.gate (u, y)).inv)
    (extendOp e : Op V q →⋆ₐ[ℂ] Op W q).toRingHom.toAddMonoidHom (norm_extendOp e)).le.trans (g.digits_inv u)
  low_op u := by
    have h := digitNorm_comp (R := 𝒳.R) (f := fun y => (g.gate (u, y)).op - (g.gate (u, fun _ => false)).op)
      (extendOp e : Op V q →⋆ₐ[ℂ] Op W q).toRingHom.toAddMonoidHom (norm_extendOp e)
    simp only [map_sub] at h
    exact h.le.trans (g.low_op u)
  low_inv u := by
    have h := digitNorm_comp (R := 𝒳.R) (f := fun y => (g.gate (u, y)).inv - (g.gate (u, fun _ => false)).inv)
      (extendOp e : Op V q →⋆ₐ[ℂ] Op W q).toRingHom.toAddMonoidHom (norm_extendOp e)
    simp only [map_sub] at h
    exact h.le.trans (g.low_inv u)

/-- The lift of all families in a list of layers. -/
def liftFams (Fs : List (List (GateFam 𝒳 pos' q d A ε))) : List (List (GateFam 𝒳 pos q d A ε)) :=
  Fs.map fun l => l.map (GateFam.lift e he)

theorem layersAt_liftFams (Fs : List (List (GateFam 𝒳 pos' q d A ε))) (x : 𝒳.Cfg) :
    layersAt (liftFams e he Fs) x = (layersAt Fs x).map fun l => l.map (extendGate e) := by
  rw [layersAt, layersAt, liftFams, List.map_map, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp, gatesAt, List.map_map]
  rfl

/-- The lift does not change the sets of sites. -/
theorem sites_liftFams {Fs : List (List (GateFam 𝒳 pos' q d A ε))} {D m₀ : ℕ}
    (h : ∀ l ∈ Fs, (∀ g ∈ l, DiamLE g.sites D) ∧ ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀) :
    ∀ l ∈ liftFams e he Fs,
      (∀ g ∈ l, DiamLE g.sites D) ∧ ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀ := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  refine sites_of_eq ?_ (h l' hl')
  rw [List.map_map]
  rfl

end Lift

/-! ### The physical layers and the rounding layers -/

section Phys
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} {b b' ε ε' η β θ : ℝ}

/-- A Hamiltonian with no low part does not depend on the low digits. -/
theorem InputHam.term_eq_of_table (Hf : InputHam 𝒳 q r₀ b 0) (u : 𝒳.I → Bool) (y : 𝒳.J → Bool)
    (Z : Finset (Site L)) : (Hf.H (u, y)).term Z = (Hf.H (u, fun _ => false)).term Z := by
  have h1 := le_antisymm (Hf.low Z u) (digitNorm_nonneg 𝒳.one_le_R)
  exact sub_eq_zero.mp (digitNorm_eq_zero 𝒳.one_le_R h1 y)

/-- Such a Hamiltonian has no low part for any weights. -/
theorem InputHam.lowLE_of_table (Hf : InputHam 𝒳 q r₀ b 0) (w : 𝒳.J → ℝ) (hη : 0 ≤ η) : Hf.LowLE w η := by
  intro Z u
  simp only [Hf.term_eq_of_table u, sub_self]
  rw [digitNorm_const, norm_zero]
  exact hη

/-- Lists for two interactions with the same terms are equal. -/
theorem ThermalFamilies.eq_of_sameTerms {H : Interaction L q r₀ b} {H' : Interaction L q r₀ b'}
    {ls ls' : List (List (Gate (Site L) q))} (h : List.Forall₂ (List.Forall₂ (SameTerms H H')) ls ls')
    (hH : ∀ Z, H.term Z = H'.term Z) : ls = ls' := by
  have key : ∀ {l l' : List (Gate (Site L) q)}, List.Forall₂ (SameTerms H H') l l' → l = l' := fun h => by
    induction h with
    | nil => rfl
    | cons h1 _ ih => rw [h1.2 fun Y _ => hH Y, ih]
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [key h1, ih]

/-- **The gates of `physLayers` as families of gates**, for a Hamiltonian that is read from the table bits.
The low digits do not occur. In one layer every site lies in at most one of the sets of sites. -/
theorem exists_physFam (Hf : InputHam 𝒳 q r₀ b 0) (G : Scales L r₀) (i : ℕ)
    (hsize : ∀ x, ∀ g ∈ (G.physLayers (Hf.H x) i).flatten, g.size ≤ 1) (hε : 0 ≤ ε) :
    ∃ Fs : List (List (GateFam 𝒳 id q (3 * G.M ^ 2 * G.s) 2 ε)),
      (∀ x, layersAt Fs x = G.physLayers (Hf.H x) i) ∧
        ∀ l ∈ Fs, ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  have hnorm : ∀ A : Op (Site L) q, ‖A - 1‖ ≤ 1 → ‖A‖ ≤ 2 := fun A hA => by
    calc ‖A‖ = ‖(A - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖A - 1‖ + ‖(1 : Op (Site L) q)‖ := norm_add_le _ _
      _ ≤ 2 := by linarith [norm_one_matrix_le (n := Word (Site L) q)]
  obtain ⟨Fs, hFs, hex⟩ : ∃ Fs : List (List (GateFam 𝒳 id q (3 * G.M ^ 2 * G.s) 2 ε)),
      (∀ x, layersAt Fs x = G.physLayers (Hf.H x) i) ∧
        ∀ l ∈ Fs, ∀ g ∈ l, ∀ x, (g.gate x).supp.image id = g.sites := by
    refine exists_tableFam (fun x => G.physLayers (Hf.H x) i) (fun x x' => ?_) (fun u y => ?_)
      (fun x g hg => ?_) (fun x g hg => ?_) hε
    · refine (physLayers_sameTerms G (Hf.H x) (Hf.H x') i).imp fun l l' hl => hl.imp fun g g' hg =>
        ⟨hg.1, fun hx => ?_⟩
      rw [image_id] at hx
      exact hg.2 (agree_terms hx)
    · exact eq_of_sameTerms (physLayers_sameTerms G _ _ i) (Hf.term_eq_of_table u y)
    · obtain ⟨l, hl, hg⟩ := List.mem_flatten.mp hg
      rw [image_id]
      exact ((G.layered_physLayers (Hf.H x) i).2 l hl).2 g hg
    · have h1 := hsize x g hg
      rw [Gate.size] at h1
      exact ⟨hnorm _ (by linarith [norm_nonneg (g.inv - 1)]), hnorm _ (by linarith [norm_nonneg (g.op - 1)])⟩
  refine ⟨Fs, hFs, overlap_of_exact hFs (fun x l hl => ((G.layered_physLayers (Hf.H x) i).2 l hl).1)
    fun l hl g hg x => ?_⟩
  rw [← hex l hl g hg x, image_id]

/-- **The gates of `roundingLayers` as families of gates**, with disjoint sets of sites in every layer. This
is `exists_roundingFam` with the supports of the gates as the sets of sites. -/
theorem exists_roundingFam_overlap [NeZero q] (Hf : InputHam 𝒳 q r₀ b ε) (Hf' : InputHam 𝒳 q r₀ b' ε')
    (G : Scales L r₀) {w : 𝒳.J → ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hw : ∀ j, 𝒳.R j ≤ θ * w j)
    (h : Hf.LowLE w η) (h' : Hf'.LowLE w η) (hη : cellCount G * η ≤ 1 / 5) (hb : b ≤ β) (hb' : b' ≤ β) :
    ∃ Fs : List (List (GateFam 𝒳 id q (roundingDiam G.M * G.s) (Real.exp (roundingCost G.M G.s β))
        (θ * Real.exp (roundingCost G.M G.s β)))),
      (∀ x, layersAt Fs x = roundingLayers G (Hf.H x) (Hf'.H x)) ∧
        ∀ l ∈ Fs, ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  obtain ⟨Fs, hFs⟩ := exists_roundingFam G hθ0 hθ1 hw h h' hη hb hb'
  refine exists_tightFam hFs (fun x x' => ?_) fun x => (layered_roundingLayers G (Hf.H x) (Hf'.H x)).2
  exact (roundingLayers_local G (Hf.H x) (Hf'.H x) (Hf.H x') (Hf'.H x')).imp fun l l' hl =>
    hl.imp fun g g' hg => ⟨hg.1, fun hx => hg.2 fun Z hZ => ⟨agree_terms hx Z hZ, agree_terms hx Z hZ⟩⟩

end Phys

/-! ### The gates of a branch -/

/-- The constant for the sets of sites: their diameters are at most this number times the length. -/
def famDiam (M : ℕ) : ℕ := 3 * M ^ 2 + roundingDiam M

/-- The constant for the digit norms of the gates of a branch. -/
def famConst (r₀ M s : ℕ) (β : ℝ) : ℝ := lengthConst r₀ M + cellConst r₀ M + roundingCost M s β + 1

section Branch
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b b' ε η β θ : ℝ}

omit [NeZero L] in
/-- The sets of sites of the stage `j` have diameters of at most a constant times the length of the stage. -/
theorem three_side_le_famDiam (G : Scales L r₀) {j : ℕ} (hj : j + 1 ≤ G.p) :
    3 * G.side (j + 1) ≤ famDiam G.M * G.len j := by
  calc 3 * G.side (j + 1) ≤ 3 * (G.M ^ 2 * G.len j) :=
        Nat.mul_le_mul_left 3 ((Nat.le_succ _).trans (G.side_succ_le hj))
    _ = 3 * G.M ^ 2 * G.len j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- **The gates of all stages `j < n` as families of gates**, with one type for all of them. The digit norms
are at most `A = exp (C (1 + b) σ³)` with `σ = side n`, and the low digits change the gates by at most `θ A`.
The sets of sites of the stage `j` have diameters of at most `3 side (j + 1)`, and in one layer every site
lies in at most one of them. -/
theorem exists_stageFams (Hf : InputHam 𝒳 q r₀ b ε) (G : Scales L r₀) {w : 𝒳.J → ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hw : ∀ j, 𝒳.R j ≤ θ * w j) (h : Hf.LowLE w η) {n : ℕ}
    (hη : η * (lengthConst r₀ G.M * (G.side n : ℝ) ^ 2) ≤ 1) {d : ℕ} (hd : 3 * G.side n ≤ d) {A : ℝ}
    (hA : Real.exp (lengthConst r₀ G.M * (1 + b) * (G.side n : ℝ) ^ 3) ≤ A) :
    ∃ Fs : ℕ → List (List (GateFam 𝒳 Spins.pos q d A (θ * A))), ∀ j < n,
      (∀ x, layersAt (Fs j) x = (G.lengthLayers (Hf.H x) j).map fun l => l.map (extendGate phys)) ∧
        ∀ l ∈ Fs j, (∀ g ∈ l, DiamLE g.sites (3 * G.side (j + 1))) ∧
          ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  have hη0 := low_nonneg (fun j => (one_le_weight hθ0 hθ1 hw j).1) h
  have hb0 := Hf.bound_nonneg
  have hC := lengthConst_nonneg r₀ G.M
  have key : ∀ j, ∃ F : List (List (GateFam 𝒳 Spins.pos q d A (θ * A))), j < n →
      (∀ x, layersAt F x = (G.lengthLayers (Hf.H x) j).map fun l => l.map (extendGate phys)) ∧
        ∀ l ∈ F, (∀ g ∈ l, DiamLE g.sites (3 * G.side (j + 1))) ∧
          ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := fun j => by
    by_cases hj : j < n
    swap
    · exact ⟨[], fun h => absurd h hj⟩
    have h1 : G.side (j + 1) ≤ G.side n := G.side_mono hj
    have h1' : (G.side (j + 1) : ℝ) ≤ G.side n := by exact_mod_cast h1
    obtain ⟨F, hF, hF'⟩ := exists_lengthFam Hf G hθ0 hθ1 hw h j (le_trans (by gcongr) hη)
    have h2 : Real.exp (lengthConst r₀ G.M * (1 + b) * (G.side (j + 1) : ℝ) ^ 3) ≤ A :=
      (Real.exp_le_exp.mpr (by gcongr)).trans hA
    refine ⟨liftFams (pos' := id) phys (fun _ => rfl)
      (monoFams ((Nat.mul_le_mul_left 3 h1).trans hd) h2 (mul_le_mul_of_nonneg_left h2 hθ0) F),
      fun _ => ⟨fun x => ?_, ?_⟩⟩
    · rw [layersAt_liftFams, layersAt_monoFams, hF]
    · exact sites_liftFams _ _ (sites_monoFams _ _ _ fun l hl => ⟨fun g _ => g.diam, hF' l hl⟩)
  choose Fs hFs using key
  exact ⟨Fs, hFs⟩

/-- **The gates of all stages as families of gates, without conditions on the low digits.** The bound `A` for
the digit norms is not explicit. The sets of sites have the same properties as in `exists_stageFams`. -/
theorem exists_longFams (Hf : InputHam 𝒳 q r₀ b ε) (G : Scales L r₀) (n : ℕ) :
    ∃ (A : ℝ) (Fs : ℕ → List (List (GateFam 𝒳 Spins.pos q (3 * G.side n) A A))), ∀ j < n,
      (∀ x, layersAt (Fs j) x = (G.lengthLayers (Hf.H x) j).map fun l => l.map (extendGate phys)) ∧
        ∀ l ∈ Fs j, (∀ g ∈ l, DiamLE g.sites (3 * G.side (j + 1))) ∧
          ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  have key : ∀ j, ∃ (A : ℝ) (F : List (List (GateFam 𝒳 id q (3 * G.side (j + 1)) A A))),
      (∀ x, layersAt F x = G.lengthLayers (Hf.H x) j) ∧
        ∀ l ∈ F, ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := fun j => by
    have hlay (x) := (G.layered_lengthLayers (Hf.H x) j).2
    obtain ⟨A, F, hF, hex⟩ := exists_someFam (pos := id) (d := 3 * G.side (j + 1))
      (fun x => G.lengthLayers (Hf.H x) j)
      (fun x x' => (lengthLayers_sameTerms G (Hf.H x) (Hf.H x') j).imp fun l l' hl => hl.imp fun g g' hg =>
        ⟨hg.1, fun hx => hg.2 (agree_terms (by rwa [image_id] at hx))⟩)
      fun x g hg => by
        obtain ⟨l, hl, hg⟩ := List.mem_flatten.mp hg
        rw [image_id]
        exact (hlay x l hl).2 g hg
    refine ⟨A, F, hF, overlap_of_exact hF (fun x l hl => (hlay x l hl).1) fun l hl g hg x => ?_⟩
    rw [← hex l hl g hg x, image_id]
  choose A F hF hF' using key
  obtain ⟨B, hB⟩ := ((range n).image A).exists_le
  have hB' {j : ℕ} (hj : j < n) : A j ≤ B := hB _ (mem_image_of_mem A (mem_range.mpr hj))
  refine ⟨B, fun j => if hj : j < n then liftFams (pos' := id) phys (fun _ => rfl)
    (monoFams (Nat.mul_le_mul_left 3 (G.side_mono hj)) (hB' hj) (hB' hj) (F j)) else [], fun j hj => ?_⟩
  beta_reduce
  rw [dif_pos hj]
  refine ⟨fun x => ?_, ?_⟩
  · rw [layersAt_liftFams, layersAt_monoFams, hF]
  · exact sites_liftFams _ _ (sites_monoFams _ _ _ fun l hl => ⟨fun g _ => g.diam, hF' j l hl⟩)

/-- **The gates of a branch as families of gates.** Let `Hf` be the exact Hamiltonian, and let `Hf'` be the
rounded one, which is read from the table bits. For every `j₁ ≤ p` there are families `Fs j` for the gates of
`lengthLayers` of the stages `j < j₁`, and families `Cf` for the rounding layers and the physical layers. All
of them have one type. With `t = M² r_{j₁}` the digit norms are at most `A = exp (C (1 + b) t³)`, and the low
digits change the gates by at most `θ A`. The sets of sites have diameters of at most `famDiam M` times the
length of the layer, and in one layer every site lies in at most one of them. -/
theorem exists_correctionFams (Hf : InputHam 𝒳 q r₀ b ε) (Hf' : InputHam 𝒳 q r₀ b' 0) (G : Scales L r₀)
    {w : 𝒳.J → ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hw : ∀ j, 𝒳.R j ≤ θ * w j) (h : Hf.LowLE w η) (hb : b ≤ β)
    (hb' : b' ≤ β) (hsize : ∀ x, ∀ g ∈ (G.physLayers (Hf'.H x) 0).flatten, g.size ≤ 1) {j₁ : ℕ}
    (hj₁ : j₁ ≤ G.p) (hη : η * (famConst r₀ G.M G.s β * ((G.M : ℝ) ^ 2 * G.len j₁) ^ 2) ≤ 1) {d : ℕ}
    (hd : famDiam G.M * G.len (j₁ - 1) ≤ d) {A : ℝ}
    (hA : Real.exp (famConst r₀ G.M G.s β * (1 + b) * ((G.M : ℝ) ^ 2 * G.len j₁) ^ 3) ≤ A) :
    ∃ (Fs : ℕ → List (List (GateFam 𝒳 Spins.pos q d A (θ * A))))
      (Cf : List (List (GateFam 𝒳 Spins.pos q d A (θ * A)))),
      (∀ j < j₁, (∀ x, layersAt (Fs j) x = (G.lengthLayers (Hf.H x) j).map fun l => l.map (extendGate phys)) ∧
        ∀ l ∈ Fs j, (∀ g ∈ l, DiamLE g.sites (famDiam G.M * G.len j)) ∧
          ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1) ∧
      (∀ x, layersAt Cf x = (roundingLayers G (Hf.H x) (Hf'.H x) ++ G.physLayers (Hf'.H x) 0).map
        fun l => l.map (extendGate phys)) ∧
      ∀ l ∈ Cf, (∀ g ∈ l, DiamLE g.sites (famDiam G.M * G.s)) ∧
        ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  have hη0 := low_nonneg (fun j => (one_le_weight hθ0 hθ1 hw j).1) h
  have hb0 := Hf.bound_nonneg
  have hC1 := lengthConst_nonneg r₀ G.M
  have hC2 := cellConst_nonneg r₀ G.M
  have hR : 0 ≤ roundingCost G.M G.s β := by
    have := gateCost_nonneg (M := G.M) (s := G.s) (hb0.trans hb)
    unfold roundingCost; positivity
  set K := famConst r₀ G.M G.s β with hK
  have hK1 : lengthConst r₀ G.M ≤ K := by rw [hK, famConst]; linarith
  have hK2 : cellConst r₀ G.M ≤ K := by rw [hK, famConst]; linarith
  have hK3 : roundingCost G.M G.s β ≤ K := by rw [hK, famConst]; linarith
  have hK4 : 1 ≤ K := by rw [hK, famConst]; linarith
  -- the length `t`
  set t : ℝ := (G.M : ℝ) ^ 2 * G.len j₁ with ht
  have hM : (1 : ℝ) ≤ (G.M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast G.M_pos)
  have hs : (G.s : ℝ) ≤ t := by
    have h1 : (G.s : ℝ) ≤ G.len j₁ := by exact_mod_cast G.s_le_len j₁
    exact h1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hM)
  have ht1 : 1 ≤ t := (one_le_s G).trans hs
  have hside : G.side j₁ ≤ G.M ^ 2 * G.len j₁ :=
    (G.side_lt hj₁).le.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero _))
  have hside' : (G.side j₁ : ℝ) ≤ t := by
    rw [ht]
    exact_mod_cast hside
  -- the number `A`
  have hA1 : Real.exp K ≤ A := by
    refine (Real.exp_le_exp.mpr ?_).trans hA
    have h1 : 1 ≤ (1 + b) * t ^ 3 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ ht1)
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * ((1 + b) * t ^ 3) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = _ := by ring
  have hA2 : 2 ≤ A := by linarith [Real.add_one_le_exp K]
  have hA3 : 0 ≤ θ * A := mul_nonneg hθ0 (by linarith)
  have hlen : G.s ≤ G.len (j₁ - 1) := G.s_le_len _
  -- the stages
  have hside₃ : 3 * G.side j₁ ≤ d := by
    refine le_trans ?_ hd
    rcases Nat.eq_zero_or_pos j₁ with rfl | h1
    · calc 3 * G.side 0 ≤ 3 * (G.M ^ 2 * G.len 0) := Nat.mul_le_mul_left 3 hside
        _ = 3 * G.M ^ 2 * G.len 0 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · have h2 := three_side_le_famDiam G (j := j₁ - 1) (by omega)
      rwa [Nat.sub_add_cancel h1] at h2
  obtain ⟨Fs, hFs⟩ := exists_stageFams Hf G hθ0 hθ1 hw h (n := j₁) (le_trans (by gcongr) hη) hside₃
    ((Real.exp_le_exp.mpr (by gcongr)).trans hA)
  -- the layers at the cell size
  have hd₂ : roundingDiam G.M * G.s ≤ famDiam G.M * G.s := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hd₃ : 3 * G.M ^ 2 * G.s ≤ famDiam G.M * G.s := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hd₁ : famDiam G.M * G.s ≤ d := (Nat.mul_le_mul_left _ hlen).trans hd
  obtain ⟨F₂, hF₂, hF₂'⟩ := exists_roundingFam_overlap Hf Hf' G hθ0 hθ1 hw h (Hf'.lowLE_of_table w hη0)
    (small_of_mul_le hη0 (cellCount_le G) (le_trans (by gcongr) hη)) hb hb'
  obtain ⟨F₃, hF₃, hF₃'⟩ := exists_physFam Hf' G 0 hsize hA3
  have h2 : Real.exp (roundingCost G.M G.s β) ≤ A := (Real.exp_le_exp.mpr hK3).trans hA1
  refine ⟨Fs, liftFams (pos' := id) phys (fun _ => rfl)
    (monoFams (hd₂.trans hd₁) h2 (mul_le_mul_of_nonneg_left h2 hθ0) F₂ ++
      monoFams (hd₃.trans hd₁) hA2 le_rfl F₃),
    fun j hj => ⟨(hFs j hj).1, fun l hl => ⟨fun g hg => (((hFs j hj).2 l hl).1 g hg).mono
      (three_side_le_famDiam G (by omega)), ((hFs j hj).2 l hl).2⟩⟩,
    fun x => ?_, sites_liftFams _ _ fun l hl => ?_⟩
  · rw [layersAt_liftFams, layersAt_append, layersAt_monoFams, layersAt_monoFams, hF₂, hF₃]
  · rcases List.mem_append.mp hl with hl | hl
    · exact sites_monoFams _ _ _ (fun l hl => ⟨fun g _ => g.diam.mono hd₂, hF₂' l hl⟩) l hl
    · exact sites_monoFams _ _ _ (fun l hl => ⟨fun g _ => g.diam.mono hd₃, hF₃' l hl⟩) l hl

end Branch

end LocalExpectations
