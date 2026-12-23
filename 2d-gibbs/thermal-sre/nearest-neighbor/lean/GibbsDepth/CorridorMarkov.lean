import GibbsDepth.GibbsMarkov
import Mathlib.Data.Nat.Nth

/-!
# Markov bounds for a corridor (Section 16.4 with Lemma 22)

A corridor of the main mesh joins two opened disks. It is divided into chambers by lines that run along the
whole corridor and pass through openings of both disks. The Hamiltonian has ordinary terms and large terms. A
large term lies in one chamber, for example the field of an arc, or in the set `J` of the terminals, where the
pressure corrections `B^±` act. The clearance `w` of an opening is short, so a single line does not separate
its two sides well enough. As in Lemma 22 the bounds use many lines.

## Main results

* `CorridorTerms`: the hypotheses on the terms, the chambers, and the clearance at the lines.
* `CorridorTerms.bufferInfo_le`: if the sites of `N` are separated by at least `10 d³²` chambers from all
  sites outside `N'`, then `I(N : N'ᶜ | N' \ N) ≤ C exp (-d⁵ / 2)` in the Gibbs state. The sets `N` and `N'`
  are arbitrary, and the constant `C = corridorConst q κ r₀ C₀ C₁` does not depend on the corridor.
* `CorridorTerms.compatiblePressure`: the pressure estimate (311) with the same error.
* `CorridorTerms.addTerminal`: an operator on the terminals can be added to the terms.
* `CorridorTerms.stripSystem`: the system of strips for which Lemma 22 is used.

## The proof

`N` is enlarged to the union of all chambers that it meets, and `N'` is reduced to the chambers near them. Let
`p` be the set of the chambers of `N`. A strip is the part of the belt in one gap of `p`, so no term meets two
strips. The coarse chamber of a chamber `c` depends only on the distance from `c` to `p`: each coarse chamber
consists of two consecutive distances, and the last one contains all larger distances. Hence a coarse cut in
one strip has at most two lines, `lineAbove` and `lineBelow`, and the clearance bounds its exceptional terms.
The ball around any other crossing term contains only ordinary terms in the neighboring chambers. So a ball at
the reserve cut does not reach the central cut.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Reg

/-! ### The terms of a corridor -/

/-- **The Hamiltonian of a corridor.** The corridor `D` is divided into chambers by lines that run along the
whole corridor, and `ch x` is the number of the chamber of the site `x`. Chambers that are not neighbors have
distance at least `u`.

* The ordinary terms act on at most `κ` sites with distance at most `r₀` from each other, and they have total
  norm at most `b` at every site.
* Every other term is large. It is an arbitrary Hermitian operator on sites of `core` in one chamber, or on
  sites of the set `J` (the terminals), which may lie in different chambers.
* `clear` is the clearance at the lines: the ordinary terms that cross one line at a distance of at most `l`
  from the core have total norm at most `C₁ b (l + w)`. -/
structure CorridorTerms {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (D : Finset V)
    (dst : V → V → ℕ) (ch : V → ℕ) (E : Finset ι) (k : ι → Op V q) (Sp : ι → Finset V) (ord : ι → Prop)
    [DecidablePred ord] (core J : Finset V) (κ r₀ u : ℕ) (b w C₁ : ℝ) : Prop
    extends OrdinaryTerms dst E k Sp ord κ r₀ b where
  dist_self : ∀ x, dst x x = 0
  inside : ∀ e ∈ E, Sp e ⊆ D
  far : ∀ x ∈ D, ∀ y ∈ D, ch x + 2 ≤ ch y ∨ ch y + 2 ≤ ch x → u ≤ dst x y
  large : ∀ e ∈ E, ¬ ord e → (Sp e ⊆ core ∧ ∀ x ∈ Sp e, ∀ y ∈ Sp e, ch x = ch y) ∨ Sp e ⊆ J
  clear : ∀ j l : ℕ, l < u → ∑ e ∈ E with ord e ∧ (∃ x ∈ Sp e, ch x = j) ∧ (∃ x ∈ Sp e, ch x = j + 1) ∧
    ∃ x ∈ Sp e, ∃ y ∈ core, dst x y ≤ l, ‖k e‖ ≤ C₁ * b * (l + w)

/-- The constant of the Markov bounds for a corridor. It depends only on the dimension `q` of a spin, the size
`κ` and the diameter `r₀` of the ordinary terms, and the constants in the dimensions of the corridor. -/
def corridorConst (q κ r₀ : ℕ) (C₀ C₁ : ℝ) : ℝ := ManyStrips.stripConst q κ C₀ (C₁ * (4 * r₀ + 2)) 1

theorem corridorConst_pos (q κ r₀ : ℕ) (C₀ C₁ : ℝ) : 0 < corridorConst q κ r₀ C₀ C₁ :=
  ManyStrips.stripConst_pos _ _ _ _ _

namespace CorridorMarkov

/-! ### Distances between chambers -/

/-- The chamber `c` has distance at most `2 j + 2` from the set `p` of chambers. -/
def Near (p : ℕ → Prop) (j c : ℕ) : Prop := ∃ a, p a ∧ a ≤ c + (2 * j + 2) ∧ c ≤ a + (2 * j + 2)

open Classical in
/-- The number of the coarse chamber of the chamber `c`, in a belt around the set `p` of chambers. Two
consecutive distances from `p` form one coarse chamber, and the last one has the number `m + 2`. -/
def coarse (p : ℕ → Prop) (m c : ℕ) : ℕ :=
  Nat.find (⟨m + 2, Or.inr le_rfl⟩ : ∃ j, Near p j c ∨ m + 2 ≤ j)

open Classical in
/-- The number of chambers in `p` below `c`. It distinguishes the gaps of `p`. -/
def gapIndex (p : ℕ → Prop) (c : ℕ) : ℕ := Nat.count p c

/-- The line of the cut `j` above the chambers in `p`, in the gap `i`. The line `x` separates the chambers `x`
and `x + 1`. -/
def lineAbove (p : ℕ → Prop) (i j : ℕ) : ℕ := Nat.nth p (i - 1) + (2 * j + 2)

/-- The line of the cut `j` below the chambers in `p`, in the gap `i`. -/
def lineBelow (p : ℕ → Prop) (i j : ℕ) : ℕ := Nat.nth p i - (2 * j + 3)

section Chambers
variable {p p' : ℕ → Prop} {m i j a c c' : ℕ}

theorem Near.mono {j' : ℕ} (h : Near p j c) (hj : j ≤ j') : Near p j' c := by
  obtain ⟨a, ha, h1, h2⟩ := h
  exact ⟨a, ha, by omega, by omega⟩

theorem coarse_le_iff : coarse p m c ≤ j ↔ Near p j c ∨ m + 2 ≤ j := by
  classical
  rw [coarse, Nat.find_le_iff]
  refine ⟨?_, fun h => ⟨j, le_rfl, h⟩⟩
  rintro ⟨i, hi, h | h⟩
  exacts [Or.inl (h.mono hi), Or.inr (h.trans hi)]

theorem coarse_le_succ (h1 : c ≤ c' + 1) (h2 : c' ≤ c + 1) : coarse p m c ≤ coarse p m c' + 1 := by
  rcases coarse_le_iff.mp (le_refl (coarse p m c')) with ⟨a, ha, h3, h4⟩ | h
  · exact coarse_le_iff.mpr (Or.inl ⟨a, ha, by omega, by omega⟩)
  · exact coarse_le_iff.mpr (Or.inr (by omega))

theorem coarse_eq_zero (ha : p a) (h1 : a ≤ c + 1) (h2 : c ≤ a + 1) : coarse p m c = 0 :=
  Nat.le_zero.mp (coarse_le_iff.mpr (Or.inl ⟨a, ha, by omega, by omega⟩))

theorem lt_coarse (h : ∀ a, p a → a + (2 * j + 2) < c ∨ c + (2 * j + 2) < a) (hj : j < m + 2) :
    j < coarse p m c := by
  by_contra h1
  rcases coarse_le_iff.mp (not_lt.mp h1) with ⟨a, ha, h3, h4⟩ | h2
  · have := h a ha
    omega
  · omega

theorem gapIndex_congr (hac : a ≤ c) (h : ∀ x, a ≤ x → x < c → ¬ p x) : gapIndex p c = gapIndex p a := by
  classical
  induction c, hac using Nat.le_induction with
  | base => rfl
  | succ c hac ih =>
    rw [← ih fun x h1 h2 => h x h1 (by omega), gapIndex, gapIndex]
    convert Nat.count_succ_eq_count_iff.mpr (h c hac (by omega))

/-- Neighboring chambers outside `p` lie in the same gap. -/
theorem gapIndex_eq (hc : ¬ p c) (hc' : ¬ p c') (h1 : c ≤ c' + 1) (h2 : c' ≤ c + 1) :
    gapIndex p c = gapIndex p c' := by
  have key : ∀ {a b : ℕ}, ¬ p a → a ≤ b → b ≤ a + 1 → gapIndex p b = gapIndex p a := fun {a b} ha h3 h4 =>
    gapIndex_congr h3 fun x h5 h6 => by rwa [show x = a by omega]
  rcases le_total c c' with h | h
  · exact (key hc h h2).symm
  · exact key hc' h h1

theorem gapIndex_succ (ha : p a) : gapIndex p (a + 1) = gapIndex p a + 1 := by
  classical
  rw [gapIndex, gapIndex]
  convert Nat.count_succ_eq_succ_count_iff.mpr ha

theorem nth_gapIndex (ha : p a) : Nat.nth p (gapIndex p a) = a := by
  classical
  rw [gapIndex]
  convert Nat.nth_count ha

/-- **The lines of a cut.** A coarse cut in one gap of `p` consists of at most two lines. -/
theorem coarse_cross (hi : gapIndex p c = i) (h1 : c ≤ c' + 1) (h2 : c' ≤ c + 1) (hj : j < m + 2)
    (e1 : coarse p m c = j) (e2 : coarse p m c' = j + 1) :
    (c = lineAbove p i j ∧ c' = lineAbove p i j + 1) ∨
      (c' = lineBelow p i j ∧ c = lineBelow p i j + 1) := by
  obtain ⟨a, ha, h3, h4⟩ : Near p j c := (coarse_le_iff.mp e1.le).resolve_right (by omega)
  have h6 : ∀ x, p x → x + (2 * j + 2) < c' ∨ c' + (2 * j + 2) < x := fun x hx => by
    by_contra h7
    have := coarse_le_iff.mpr (Or.inl (b := m + 2 ≤ j) (⟨x, hx, by omega, by omega⟩ : Near p j c'))
    omega
  rcases h6 a ha with h7 | h7
  · left
    have h8 : gapIndex p c = gapIndex p a + 1 := by
      rw [← gapIndex_succ ha]
      refine gapIndex_congr (by omega) fun x h9 h10 hx => ?_
      have := h6 x hx
      omega
    have h9 : lineAbove p i j = a + (2 * j + 2) := by
      rw [lineAbove, ← hi, h8, Nat.add_sub_cancel, nth_gapIndex ha]
    omega
  · right
    have h8 : gapIndex p a = gapIndex p c := by
      refine gapIndex_congr (by omega) fun x h9 h10 hx => ?_
      have := h6 x hx
      omega
    have h9 : lineBelow p i j = a - (2 * j + 3) := by
      rw [lineBelow, ← hi, ← h8, nth_gapIndex ha]
    omega

/-- A distance of more than `t` chambers. -/
theorem lt_or_lt_of_abs {t : ℕ} {g : ℝ} (h : g ≤ |(a : ℝ) - c|) (ht : (t : ℝ) < g) :
    a + t < c ∨ c + t < a := by
  rcases le_abs.mp h with h1 | h1
  · right
    have : ((c + t : ℕ) : ℝ) < a := by push_cast; linarith
    exact_mod_cast this
  · left
    have : ((a + t : ℕ) : ℝ) < c := by push_cast; linarith
    exact_mod_cast this

end Chambers

/-! ### Regions, strips and exceptional terms -/

section Regions
variable {V ι : Type*}

/-- The term `e` has a site at a distance of at most `l` from the core. -/
def NearCore (dst : V → V → ℕ) (core : Finset V) (Sp : ι → Finset V) (l : ℕ) (e : ι) : Prop :=
  ∃ x ∈ Sp e, ∃ y ∈ core, dst x y ≤ l

/-- The exceptional crossing terms are those close to the core. The distance is `H r₀` for the further cuts,
and `h r₀` for the reserve cut. -/
def Exceptional (dst : V → V → ℕ) (core : Finset V) (Sp : ι → Finset V) (B : ℕ → Finset V) (cc : V → ℕ)
    (m h H r₀ : ℕ) (e : ι) : Prop :=
  (∃ i, ∃ j < m, ManyStrips.CrossesCut Sp (B i) cc j e ∧ NearCore dst core Sp (H * r₀) e) ∨
    ∃ i, ManyStrips.CrossesCut Sp (B i) cc (m + 1) e ∧ NearCore dst core Sp (h * r₀) e

variable [Fintype V] {ch : V → ℕ} {p p' : ℕ → Prop} {i : ℕ} {x : V}

open Classical in
/-- The sites in the chambers of a set `p`. -/
def region (ch : V → ℕ) (p : ℕ → Prop) : Finset V := {x | p (ch x)}

open Classical in
/-- The part of the belt between the regions of `p` and `p'` that lies in the gap `i` of `p`. -/
def strip (ch : V → ℕ) (p p' : ℕ → Prop) (i : ℕ) : Finset V :=
  {x | p' (ch x) ∧ ¬ p (ch x) ∧ gapIndex p (ch x) = i}

@[simp] theorem mem_region : x ∈ region ch p ↔ p (ch x) := by simp [region]

@[simp] theorem mem_strip : x ∈ strip ch p p' i ↔ p' (ch x) ∧ ¬ p (ch x) ∧ gapIndex p (ch x) = i := by
  simp [strip]

/-- The ordinary terms of a list with one further operator, which is not ordinary. -/
def onSome (ord : ι → Prop) : Option ι → Prop
  | none => False
  | some e => ord e

instance (ord : ι → Prop) [DecidablePred ord] : DecidablePred (onSome ord)
  | none => inferInstanceAs (Decidable False)
  | some e => inferInstanceAs (Decidable (ord e))

end Regions

/-- The buffered information grows if the outer region becomes smaller. -/
theorem bufferInfo_anti {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {ρ : Matrix (Joint R) (Joint R) ℂ} {N N' N'' : Finset ι} (hρ : IsDensity ρ)
    (h : N ⊆ N') (h' : N' ⊆ N'') : bufferInfo ρ N N'' ≤ bufferInfo ρ N N' := by
  have h1 := cmi_union_cond_le hρ (A := N) (C := N'' \ N') (Finset.disjoint_left.mpr fun x hx hx' =>
    (mem_sdiff.mp hx').2 (h hx)) N''ᶜ (N' \ N)
  have e1 : N' \ N ∪ N'' \ N' = N'' \ N := by
    ext i
    have := @h i
    have := @h' i
    simp only [mem_union, mem_sdiff]
    tauto
  have e2 : N'' \ N' ∪ N''ᶜ = N'ᶜ := by
    ext i
    have := @h' i
    simp only [mem_union, mem_sdiff, mem_compl]
    tauto
  rw [e1, e2] at h1
  exact h1

/-- The dimensions of the strips: the balls have radii `d⁸` and `d²⁰`, and there are `d³²` further cuts. -/
theorem scales {d b w C₁ : ℝ} {r₀ u : ℕ} (hd : 1 ≤ d) (hb0 : 0 ≤ b) (hb : b ≤ d) (hw : w ≤ d ^ 4)
    (hC₁ : 0 ≤ C₁) (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u) :
    ⌈d ^ 8⌉₊ ≤ ⌈d ^ 20⌉₊ ∧ (⌈d ^ 20⌉₊ + 1) * r₀ < u ∧
      2 * (C₁ * b * ((⌈d ^ 8⌉₊ * r₀ : ℕ) + w)) ≤ C₁ * (4 * r₀ + 2) * d ^ 9 ∧
      2 * (C₁ * b * ((⌈d ^ 20⌉₊ * r₀ : ℕ) + w)) ≤ C₁ * (4 * r₀ + 2) * d ^ 21 ∧
      ((2 * ⌈d ^ 32⌉₊ + 6 : ℕ) : ℝ) < 10 * d ^ 32 := by
  have hd0 : 0 ≤ d := by linarith
  have key : ∀ t : ℕ, 4 ≤ t → 1 ≤ d ^ t ∧ d ^ 4 ≤ d ^ t ∧ (⌈d ^ t⌉₊ : ℝ) < d ^ t + 1 := fun t ht =>
    ⟨one_le_pow₀ hd, pow_le_pow_right₀ hd ht, Nat.ceil_lt_add_one (by positivity)⟩
  have hβ : ∀ t : ℕ, 4 ≤ t →
      2 * (C₁ * b * ((⌈d ^ t⌉₊ * r₀ : ℕ) + w)) ≤ C₁ * (4 * r₀ + 2) * d ^ (t + 1) := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := key t ht
    have h4 : ((⌈d ^ t⌉₊ * r₀ : ℕ) : ℝ) + w ≤ 2 * d ^ t * r₀ + d ^ t := by
      push_cast
      have : (⌈d ^ t⌉₊ : ℝ) * r₀ ≤ 2 * d ^ t * r₀ := by gcongr; linarith
      linarith
    calc 2 * (C₁ * b * ((⌈d ^ t⌉₊ * r₀ : ℕ) + w)) ≤ 2 * (C₁ * b * (2 * d ^ t * r₀ + d ^ t)) := by gcongr
      _ ≤ 2 * (C₁ * d * (2 * d ^ t * r₀ + d ^ t)) := by gcongr
      _ = _ := by ring
  refine ⟨Nat.ceil_le_ceil (pow_le_pow_right₀ hd (by norm_num)), ?_, hβ 8 (by norm_num),
    hβ 20 (by norm_num), ?_⟩
  · obtain ⟨h1, -, h3⟩ := key 20 (by norm_num)
    have h4 : (((⌈d ^ 20⌉₊ + 1) * r₀ : ℕ) : ℝ) < u := by
      push_cast
      calc ((⌈d ^ 20⌉₊ : ℝ) + 1) * r₀ ≤ 3 * d ^ 20 * r₀ := by gcongr; linarith
        _ < 3 * d ^ 20 * (r₀ + 1) := by gcongr; linarith
        _ ≤ u := hu
    exact_mod_cast h4
  · obtain ⟨h1, -, h3⟩ := key 32 (by norm_num)
    push_cast
    linarith

end CorridorMarkov

namespace CorridorTerms
open CorridorMarkov ManyStrips

variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {D core J : Finset V} {dst : V → V → ℕ}
  {ch : V → ℕ} {E : Finset ι} {k : ι → Op V q} {Sp : ι → Finset V} {ord : ι → Prop} [DecidablePred ord]
  {κ r₀ u : ℕ} {b w C₁ : ℝ}

/-- Sites at a distance less than `u` lie in the same chamber or in neighboring chambers. -/
theorem chamber_near (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) {x y : V} (hx : x ∈ D)
    (hy : y ∈ D) (hd : dst x y < u) : ch x ≤ ch y + 1 ∧ ch y ≤ ch x + 1 := by
  by_contra h1
  have := h.far x hx y hy (by omega)
  omega

/-- A term meets at most two chambers, which are neighbors, or it is supported in the terminals. -/
theorem chamber_le (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hu : r₀ < u) {e : ι}
    (he : e ∈ E) : (∀ x ∈ Sp e, ∀ y ∈ Sp e, ch x ≤ ch y + 1) ∨ Sp e ⊆ J := by
  by_cases ho : ord e
  · exact Or.inl fun x hx y hy => (h.chamber_near (h.inside e he hx) (h.inside e he hy)
      ((h.diam e he ho x hx y hy).trans_lt hu)).1
  · exact (h.large e he ho).imp (fun h1 x hx y hy => (h1.2 x hx y hy).le.trans (Nat.le_succ _)) id

/-- **An operator on the terminals can be added to the terms.** -/
theorem addTerminal (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) {T : Op V q}
    (hT : T.IsHermitian) (hTs : SupportedOn J T) (hJ : J ⊆ D) :
    CorridorTerms D dst ch (insertNone E) (GibbsMarkov.addTerm T k) (GibbsMarkov.addSupp J Sp)
      (onSome ord) core J κ r₀ u b w C₁ where
  herm o ho := by
    rcases o with _ | e
    exacts [hT, h.herm e (some_mem_insertNone.mp ho)]
  supp o ho := by
    rcases o with _ | e
    exacts [hTs, h.supp e (some_mem_insertNone.mp ho)]
  nonneg := h.nonneg
  triangle := h.triangle
  card o ho hn := by
    rcases o with _ | e
    exacts [(hn : False).elim, h.card e (some_mem_insertNone.mp ho) hn]
  diam o ho hn := by
    rcases o with _ | e
    exacts [(hn : False).elim, h.diam e (some_mem_insertNone.mp ho) hn]
  incident v := by
    rw [GibbsMarkov.sum_insertNone_filter _ _ fun h1 => h1.1]
    exact h.incident v
  dist_self := h.dist_self
  inside o ho := by
    rcases o with _ | e
    exacts [hJ, h.inside e (some_mem_insertNone.mp ho)]
  far := h.far
  large o ho hn := by
    rcases o with _ | e
    exacts [Or.inr Subset.rfl, h.large e (some_mem_insertNone.mp ho) hn]
  clear j l hl := by
    rw [GibbsMarkov.sum_insertNone_filter _ _ fun h1 => h1.1]
    exact h.clear j l hl

/-! ### The cuts -/

section Cuts
variable {p p' : ℕ → Prop} {m i j n : ℕ} {e : ι}

/-- The terms that cross a cut are ordinary. -/
theorem cross_ord (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hJ : ∀ x ∈ J, ¬ p' (ch x))
    (he : e ∈ E) (hc : CrossesCut Sp (strip ch p p' i) (fun x => coarse p m (ch x)) j e) : ord e := by
  obtain ⟨hs, ⟨x, hx, ex⟩, y, hy, ey⟩ := hc
  by_contra ho
  rcases h.large e he ho with ⟨-, h1⟩ | h1
  · have h2 := h1 x hx y hy
    simp only at ex ey
    rw [h2] at ex
    omega
  · exact hJ x (h1 hx) (mem_strip.mp (hs hx)).1

theorem cross_near (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hu : r₀ < u)
    (hJ : ∀ x ∈ J, ¬ p' (ch x)) (he : e ∈ E)
    (hc : CrossesCut Sp (strip ch p p' i) (fun x => coarse p m (ch x)) j e) :
    ∀ x ∈ Sp e, ∀ y ∈ Sp e, ch x ≤ ch y + 1 := by
  refine (h.chamber_le hu he).resolve_right fun h1 => ?_
  obtain ⟨hs, ⟨x, hx, -⟩, -⟩ := hc
  exact hJ x (h1 hx) (mem_strip.mp (hs hx)).1

/-- **The exceptional terms at a cut.** A cut of one strip has at most two lines, so the clearance bounds the
crossing terms close to the core. -/
theorem cut_sum_le (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hu : r₀ < u)
    (hJ : ∀ x ∈ J, ¬ p' (ch x)) (i : ℕ) (hj : j < m + 2) {l : ℕ} (hl : l < u) {P : ι → Prop}
    [DecidablePred P]
    (hP : ∀ e ∈ E, P e → CrossesCut Sp (strip ch p p' i) (fun x => coarse p m (ch x)) j e ∧
      NearCore dst core Sp l e) : ∑ e ∈ E with P e, ‖k e‖ ≤ 2 * (C₁ * b * (l + w)) := by
  classical
  let X : ℕ → Finset ι := fun t => {e ∈ E | ord e ∧ (∃ x ∈ Sp e, ch x = t) ∧ (∃ x ∈ Sp e, ch x = t + 1) ∧
    ∃ x ∈ Sp e, ∃ y ∈ core, dst x y ≤ l}
  have hX : ∀ t, ∑ e ∈ X t, ‖k e‖ ≤ C₁ * b * (l + w) := fun t => h.clear t l hl
  have hsub : ({e ∈ E | P e} : Finset ι) ⊆ X (lineAbove p i j) ∪ X (lineBelow p i j) := by
    intro e he
    obtain ⟨he, hPe⟩ := mem_filter.mp he
    obtain ⟨hc, hn⟩ := hP e he hPe
    have ho := h.cross_ord hJ he hc
    have h1 := h.cross_near hu hJ he hc
    obtain ⟨hs, ⟨x, hx, ex⟩, y, hy, ey⟩ := hc
    rcases coarse_cross (mem_strip.mp (hs hx)).2.2 (h1 x hx y hy) (h1 y hy x hx) hj ex ey with
      ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨he, ho, ⟨x, hx, h2⟩, ⟨y, hy, h3⟩, hn⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he, ho, ⟨y, hy, h2⟩, ⟨x, hx, h3⟩, hn⟩)
  have h2 := sum_union_inter (s₁ := X (lineAbove p i j)) (s₂ := X (lineBelow p i j)) (f := fun e => ‖k e‖)
  have h3 : 0 ≤ ∑ e ∈ X (lineAbove p i j) ∩ X (lineBelow p i j), ‖k e‖ :=
    sum_nonneg fun _ _ => norm_nonneg _
  have h4 := sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => norm_nonneg (k e)
  linarith [hX (lineAbove p i j), hX (lineBelow p i j)]

/-- The chambers next to a term that crosses a cut belong to the belt. -/
theorem cross_belt (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hu : r₀ < u)
    (hJ : ∀ x ∈ J, ¬ p' (ch x))
    (hgap : ∀ a c, p a → ¬ p' c → a + (2 * m + 6) < c ∨ c + (2 * m + 6) < a) (hj : j < m + 2)
    (he : e ∈ E) (hc : CrossesCut Sp (strip ch p p' i) (fun x => coarse p m (ch x)) j e) {x : V}
    (hx : x ∈ Sp e) {c : ℕ} (h1 : c ≤ ch x + 1) (h2 : ch x ≤ c + 1) :
    p' c ∧ ¬ p c ∧ (j = m + 1 → m < coarse p m c) := by
  have h3 := h.cross_near hu hJ he hc
  obtain ⟨hs, ⟨y, hy, ey⟩, z, hz, ez⟩ := hc
  have a1 := h3 x hx y hy
  have a2 := h3 y hy x hx
  have a3 := h3 x hx z hz
  have a4 := h3 z hz x hx
  obtain ⟨a, ha, h4, h5⟩ : Near p j (ch y) := (coarse_le_iff.mp (Eq.le ey)).resolve_right (by omega)
  have h6 : ∀ a, p a → a + (2 * j + 2) < ch z ∨ ch z + (2 * j + 2) < a := fun a ha => by
    by_contra h7
    have := coarse_le_iff.mpr (Or.inl (b := m + 2 ≤ j) (⟨a, ha, by omega, by omega⟩ : Near p j (ch z)))
    simp only at ez
    omega
  refine ⟨?_, fun hp => ?_, fun hjm => lt_coarse (fun a ha => ?_) (by omega)⟩
  · by_contra h7
    have := hgap a c ha h7
    omega
  · have := h6 c hp
    omega
  · have := h6 a ha
    omega

/-- **The balls around the crossing terms.** Around a term that crosses a cut and is not close to the core all
terms are ordinary, and they stay in the neighboring chambers. -/
theorem clear_ball (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hu : (n + 1) * r₀ < u)
    (hJ : ∀ x ∈ J, ¬ p' (ch x))
    (hgap : ∀ a c, p a → ¬ p' c → a + (2 * m + 6) < c ∨ c + (2 * m + 6) < a) (hj : j < m + 2)
    (he : e ∈ E) (hc : CrossesCut Sp (strip ch p p' i) (fun x => coarse p m (ch x)) j e)
    (hfar : ¬ NearCore dst core Sp (n * r₀) e) :
    ClearBall (region ch p) (region ch p')ᶜ E Sp ord n e ∧
      ∀ f ∈ E, WithinSteps E Sp n e f → ∀ v ∈ Sp f, ∃ x ∈ Sp e, ch v ≤ ch x + 1 ∧ ch x ≤ ch v + 1 := by
  have e1 : (n + 1) * r₀ = n * r₀ + r₀ := Nat.succ_mul n r₀
  have hu' : r₀ < u := lt_of_le_of_lt (by omega) hu
  have key : ∀ f ∈ E, (∃ x ∈ Sp e, ∃ v ∈ Sp f, dst x v ≤ n * r₀) →
      ord f ∧ ∀ v ∈ Sp f, ∃ x ∈ Sp e, ch v ≤ ch x + 1 ∧ ch x ≤ ch v + 1 := by
    rintro f hf ⟨x, hx, v, hv, hd⟩
    have h1 : ch v ≤ ch x + 1 ∧ ch x ≤ ch v + 1 :=
      (h.chamber_near (h.inside e he hx) (h.inside f hf hv) (by omega)).symm
    have ho : ord f := by
      by_contra ho
      rcases h.large f hf ho with ⟨h2, -⟩ | h2
      · exact hfar ⟨x, hx, v, h2 hv, hd⟩
      · exact hJ v (h2 hv) (h.cross_belt hu' hJ hgap hj he hc hx h1.1 h1.2).1
    refine ⟨ho, fun v' hv' => ⟨x, hx, ?_⟩⟩
    have h2 := h.triangle x v v'
    have h3 := h.diam f hf ho v hv v' hv'
    exact (h.chamber_near (h.inside e he hx) (h.inside f hf hv') (by omega)).symm
  have hne : (Sp e).Nonempty := by
    obtain ⟨-, ⟨x, hx, -⟩, -⟩ := hc
    exact ⟨x, hx⟩
  have hdiam : ∀ f ∈ E, (∃ x ∈ Sp e, ∃ v ∈ Sp f, dst x v ≤ n * r₀) →
      ∀ v ∈ Sp f, ∀ v' ∈ Sp f, dst v v' ≤ r₀ := fun f hf h1 => h.diam f hf (key f hf h1).1
  refine ⟨clearBall_of_dist h.dist_self h.triangle hne fun f hf h1 => ⟨hdiam f hf h1, (key f hf h1).1,
    ?_, ?_⟩, fun f hf hn v hv => ?_⟩
  · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨x, hx, h2, h3⟩ := (key f hf h1).2 v hv
    exact (h.cross_belt hu' hJ hgap hj he hc hx h2 h3).2.1 (mem_region.mp hv')
  · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨x, hx, h2, h3⟩ := (key f hf h1).2 v hv
    exact mem_compl.mp hv' (mem_region.mpr (h.cross_belt hu' hJ hgap hj he hc hx h2 h3).1)
  · obtain ⟨x, hx, h2⟩ := WithinSteps.exists_dist_le h.dist_self h.triangle hdiam hf hn v hv
    exact (key f hf ⟨x, hx, v, hv, h2⟩).2 v hv

/-! ### The system of strips -/

open Classical in
/-- **The system of strips around a set of chambers.** The left end is the region of the chambers in `p`, and
the right end is the complement of the region of `p'`. Every chamber outside `p'` has distance more than
`2 m + 6` from every chamber in `p`. The strips are the parts of the belt in the gaps of `p`. -/
theorem stripSystem (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) {hh HH : ℕ} {d tot : ℝ}
    (hbd : b ≤ d) (hpp : ∀ c, p c → p' c) (hJ : ∀ x ∈ J, ¬ p' (ch x))
    (hgap : ∀ a c, p a → ¬ p' c → a + (2 * m + 6) < c ∨ c + (2 * m + 6) < a)
    (hhH : hh ≤ HH) (hu : (HH + 1) * r₀ < u) (htot : ∑ e ∈ E with ord e, ‖k e‖ ≤ tot) :
    StripSystem (region ch p) (region ch p')ᶜ E k Sp ord
      (Exceptional dst core Sp (strip ch p p') (fun x => coarse p m (ch x)) m hh HH r₀) (strip ch p p')
      (fun _ => True) (fun x => coarse p m (ch x)) κ m hh HH d tot
      (2 * (C₁ * b * ((hh * r₀ : ℕ) + w))) (2 * (C₁ * b * ((HH * r₀ : ℕ) + w))) := by
  have e1 : (HH + 1) * r₀ = HH * r₀ + r₀ := Nat.succ_mul HH r₀
  have hu' : r₀ < u := lt_of_le_of_lt (by omega) hu
  have hhr : hh * r₀ ≤ HH * r₀ := Nat.mul_le_mul_right r₀ hhH
  have huh : (hh + 1) * r₀ < u := lt_of_le_of_lt (Nat.mul_le_mul_right r₀ (by omega)) hu
  have hJB : ∀ x ∈ J, ∀ i, x ∉ strip ch p p' i := fun x hx i hi => hJ x hx (mem_strip.mp hi).1
  have mono : ∀ {l l' : ℕ} {e : ι}, l ≤ l' → NearCore dst core Sp l e → NearCore dst core Sp l' e := by
    rintro l l' e hl ⟨x, hx, y, hy, hd⟩
    exact ⟨x, hx, y, hy, hd.trans hl⟩
  exact
  { herm := h.herm
    supp := h.supp
    disj_ends := Finset.disjoint_left.mpr fun x hx hx' =>
      mem_compl.mp hx' (mem_region.mpr (hpp _ (mem_region.mp hx)))
    disj_left := fun i => Finset.disjoint_left.mpr fun x hx hx' => (mem_strip.mp hx).2.1 (mem_region.mp hx')
    disj_right := fun i => Finset.disjoint_left.mpr fun x hx hx' =>
      mem_compl.mp hx' (mem_region.mpr (mem_strip.mp hx).1)
    disj_strips := fun i j hij => Finset.disjoint_left.mpr fun x hx hx' =>
      hij ((mem_strip.mp hx).2.2.symm.trans (mem_strip.mp hx').2.2)
    cover := fun x => by
      by_cases h1 : p (ch x)
      · exact Or.inl (mem_region.mpr h1)
      by_cases h2 : p' (ch x)
      · exact Or.inr (Or.inr ⟨_, mem_strip.mpr ⟨h2, h1, rfl⟩⟩)
      · exact Or.inr (Or.inl (mem_compl.mpr fun h3 => h2 (mem_region.mp h3)))
    one_end := fun e he => by
      rcases h.chamber_le hu' he with h1 | h1
      · by_contra h2
        rw [not_or] at h2
        obtain ⟨x, hx, hxp⟩ := Finset.not_disjoint_iff.mp h2.1
        obtain ⟨y, hy, hyp⟩ := Finset.not_disjoint_iff.mp h2.2
        have h3 := hgap (ch x) (ch y) (mem_region.mp hxp) fun h4 => mem_compl.mp hyp (mem_region.mpr h4)
        have h4 := h1 x hx y hy
        have h5 := h1 y hy x hx
        omega
      · exact Or.inl (Finset.disjoint_left.mpr fun x hx hx' => hJ x (h1 hx) (hpp _ (mem_region.mp hx')))
    one_strip := fun e he i hne => by
      obtain ⟨x, hx, hxB⟩ := Finset.not_disjoint_iff.mp hne
      have h1 := (h.chamber_le hu' he).resolve_right fun h1 => hJB x (h1 hx) i hxB
      obtain ⟨-, h2, h3⟩ := mem_strip.mp hxB
      intro y hy
      by_cases h4 : p (ch y)
      · exact mem_union_right _ (mem_union_left _ (mem_region.mpr h4))
      by_cases h5 : p' (ch y)
      · refine mem_union_left _ (mem_strip.mpr ⟨h5, h4, ?_⟩)
        rw [← h3]
        exact gapIndex_eq h4 h2 (h1 y hy x hx) (h1 x hx y hy)
      · exact mem_union_right _ (mem_union_right _ (mem_compl.mpr fun h6 => h5 (mem_region.mp h6)))
    coupling := fun e he i hne hns => by
      obtain ⟨x, hx, hxB⟩ := Finset.not_disjoint_iff.mp hne
      by_contra ho
      rcases h.large e he ho with ⟨-, h1⟩ | h1
      · refine hns fun y hy => ?_
        rw [mem_strip, ← h1 x hx y hy]
        exact mem_strip.mp hxB
      · exact hJB x (h1 hx) i hxB
    card_le := fun e he ho _ => h.card e he ho
    incident := fun v _ _ => (h.incident v).trans hbd
    total := (sum_le_sum_of_subset_of_nonneg (fun e he => by
      rw [mem_filter] at he ⊢
      exact ⟨he.1, he.2.1⟩) fun _ _ _ => norm_nonneg _).trans htot
    left_end := fun e he hne i v hv hvB => by
      obtain ⟨x, hx, hxp⟩ := Finset.not_disjoint_iff.mp hne
      have h1 := (h.chamber_le hu' he).resolve_right fun h1 => hJB v (h1 hv) i hvB
      exact coarse_eq_zero (mem_region.mp hxp) (h1 x hx v hv) (h1 v hv x hx)
    right_end := fun e he hne i v hv hvB => by
      obtain ⟨x, hx, hxp⟩ := Finset.not_disjoint_iff.mp hne
      have h1 := (h.chamber_le hu' he).resolve_right fun h1 => hJB v (h1 hv) i hvB
      have h2 : m + 1 < coarse p m (ch v) := by
        refine lt_coarse (fun a ha => ?_) (by omega)
        have h3 := hgap a (ch x) ha fun h4 => mem_compl.mp hxp (mem_region.mpr h4)
        have h4 := h1 x hx v hv
        have h5 := h1 v hv x hx
        omega
      exact ⟨by omega, fun _ => by omega⟩
    ordinary_cut := fun i hi => absurd trivial hi
    step := fun i _ e he hs v hv v' hv' => by
      have h1 := (h.chamber_le hu' he).resolve_right fun h1 => hJB v (h1 hv) i (hs hv)
      exact coarse_le_succ (h1 v hv v' hv') (h1 v' hv' v hv)
    cross_ord := fun i _ e he j hc => h.cross_ord hJ he hc
    further_exc := fun i _ j hj => h.cut_sum_le hu' hJ i (j := j) (m := m) (by omega) (by omega)
      fun e _ h1 => ⟨h1.2, h1.1.elim (fun ⟨_, _, _, _, h2⟩ => h2) fun ⟨_, _, h2⟩ => mono hhr h2⟩
    further_ball := fun i _ j hj e he hex hc =>
      (h.clear_ball hu hJ hgap (by omega) he hc fun h1 => hex (Or.inl ⟨i, j, hj, hc, h1⟩)).1
    reserve_exc := fun i _ => h.cut_sum_le hu' hJ i (j := m + 1) (m := m) (by omega) (by omega)
      fun e he h1 => by
        refine ⟨h1.2, ?_⟩
        rcases h1.1 with ⟨i', j, hj, hc, -⟩ | ⟨-, -, h2⟩
        · exfalso
          have h2 := h.cross_near hu' hJ he hc
          obtain ⟨-, ⟨x, hx, ex⟩, -⟩ := hc
          obtain ⟨-, -, y, hy, ey⟩ := h1.2
          have h3 := coarse_le_succ (p := p) (m := m) (h2 y hy x hx) (h2 x hx y hy)
          simp only at ex ey
          omega
        · exact h2
    reserve_ball := fun i _ e he hex hc => by
      obtain ⟨h1, h2⟩ := h.clear_ball huh hJ hgap (by omega) he hc fun h1 => hex (Or.inr ⟨i, hc, h1⟩)
      refine ⟨h1, fun f hf hn hcf => ?_⟩
      obtain ⟨-, ⟨v, hv, ev⟩, -⟩ := hcf
      obtain ⟨x, hx, h3, h4⟩ := h2 f hf hn v hv
      have h5 := (h.cross_belt hu' hJ hgap (by omega) he hc hx h3 h4).2.2 rfl
      simp only at ev
      omega }

end Cuts

/-! ### The bounds -/

section Bounds
variable {C₀ d : ℝ} [NeZero q]

/-- **The Markov bound for a corridor** (Lemma 22 in Section 16.4). Let every site of `N` be separated by at
least `10 d³²` chambers from every site outside `N'`, and let the terminals lie outside `N'`. Then the
information between `N` and the outside of `N'`, given the belt, is at most `C exp (-d⁵ / 2)`. The sets need
not be unions of chambers, and the number of their components does not enter. -/
theorem bufferInfo_le (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hd : 1 ≤ d) (hb : b ≤ d)
    (hw : w ≤ d ^ 4) (hC₁ : 0 ≤ C₁) (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u)
    (htot : ∑ e ∈ E with ord e, ‖k e‖ ≤ Real.exp (C₀ * d ^ 4)) {K : Op V q} (hK : K = ∑ e ∈ E, k e)
    {N N' : Finset V} (hJ : Disjoint J N') (hN : ∀ x ∈ N, ∀ y ∉ N', 10 * d ^ 32 ≤ |(ch x : ℝ) - ch y|) :
    bufferInfo (R := fun _ : V => Fin q) (gibbsState K) N N' ≤
      corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) := by
  classical
  obtain ⟨s1, s2, s3, s4, s5⟩ := scales hd h.nonneg hb hw hC₁ hu
  set m := ⌈d ^ 32⌉₊ with hm
  -- replace `N` and `N'` by unions of chambers
  let p : ℕ → Prop := fun a => ∃ x ∈ N, ch x = a
  let p' : ℕ → Prop := fun c => ∃ a, p a ∧ a ≤ c + (2 * m + 6) ∧ c ≤ a + (2 * m + 6)
  have hpp : ∀ c, p c → p' c := fun c hc => ⟨c, hc, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  have h1 : N ⊆ region ch p := fun x hx => mem_region.mpr ⟨x, hx, rfl⟩
  have h2 : region ch p ⊆ region ch p' := fun x hx => mem_region.mpr (hpp _ (mem_region.mp hx))
  have h3 : region ch p' ⊆ N' := by
    intro y hy
    by_contra hyN
    obtain ⟨a, ⟨x, hx, rfl⟩, h4, h5⟩ := mem_region.mp hy
    have := lt_or_lt_of_abs (hN x hx y hyN) s5
    omega
  have hgap : ∀ a c, p a → ¬ p' c → a + (2 * m + 6) < c ∨ c + (2 * m + 6) < a := fun a c ha hc => by
    by_contra h4
    exact hc ⟨a, ha, by omega, by omega⟩
  have hs := h.stripSystem hb hpp
    (fun x hx hx' => Finset.disjoint_left.mp hJ hx (h3 (mem_region.mpr hx'))) hgap s1 s2 htot
  have hdens : IsDensity (gibbsState K) := by
    rw [hK]
    exact isDensity_gibbsState (EvoAux.isHermitian_sum h.herm)
  refine (Separation.bufferInfo_mono hdens h1 (h2.trans h3)).trans ((bufferInfo_anti hdens h2 h3).trans ?_)
  exact bufferInfo_le_of_strips hs hK one_pos hd (by rw [one_mul]; exact Nat.le_ceil _)
    (by rw [one_mul]; exact Nat.le_ceil _) (by rw [one_mul]; exact Nat.le_ceil _) le_rfl s3 s4

/-- **The compatible pressure for a corridor**, Eq. (311) from Lemma 22. The operator `KA` acts on the
chambers outside `p`, and `KC` on the chambers in `p'`. The chambers in `p` have distance at least `10 d³²`
from those outside `p'`. -/
theorem compatiblePressure (h : CorridorTerms D dst ch E k Sp ord core J κ r₀ u b w C₁) (hd : 1 ≤ d)
    (hb : b ≤ d) (hw : w ≤ d ^ 4) (hC₁ : 0 ≤ C₁) (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u)
    (htot : ∑ e ∈ E with ord e, ‖k e‖ ≤ Real.exp (C₀ * d ^ 4)) {A C : Finset V} {KA : Op A q} {KC : Op C q}
    (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : V => Fin q) A KA + place (R := fun _ : V => Fin q) C KC = ∑ e ∈ E, k e)
    {p p' : ℕ → Prop} (hAp : ∀ x, x ∈ A ↔ ¬ p (ch x)) (hCp : ∀ x, x ∈ C ↔ p' (ch x)) (hJ : Disjoint J C)
    (hgap : ∀ a c, p a → ¬ p' c → 10 * d ^ 32 ≤ |(a : ℝ) - c|) :
    CompatiblePressure (R := fun _ : V => Fin q) KA KC
      (corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2))) := by
  classical
  obtain ⟨s1, s2, s3, s4, s5⟩ := scales hd h.nonneg hb hw hC₁ hu
  have hpp : ∀ c, p c → p' c := fun c hc => by
    by_contra h1
    have h2 := hgap c c hc h1
    rw [sub_self, abs_zero] at h2
    have : 0 < d ^ 32 := by positivity
    linarith
  have hs := h.stripSystem hb hpp (fun x hx hx' => Finset.disjoint_left.mp hJ hx ((hCp x).mpr hx'))
    (fun a c ha hc => lt_or_lt_of_abs (hgap a c ha hc) s5) s1 s2 htot
  refine (compatiblePressure_of_stripSystem hs ?_ ?_ ?_ ?_ hC hA (by rw [add_comm, hK]) one_pos hd
    (by rw [one_mul]; exact Nat.le_ceil _) (by rw [one_mul]; exact Nat.le_ceil _)
    (by rw [one_mul]; exact Nat.le_ceil _) le_rfl s3 s4).symm
  · intro x hx
    rw [mem_sdiff, hAp, not_not] at hx
    exact mem_region.mpr hx.2
  · intro x hx
    rw [mem_sdiff, hCp] at hx
    exact mem_compl.mpr fun h1 => hx.2 (mem_region.mp h1)
  · exact Finset.disjoint_left.mpr fun x hx hx' => (hAp x).mp hx' (mem_region.mp hx)
  · exact Finset.disjoint_left.mpr fun x hx hx' => mem_compl.mp hx (mem_region.mpr ((hCp x).mp hx'))

end Bounds

end CorridorTerms

end GibbsDepth
