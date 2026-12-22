import GibbsDepth.SectorMarkov
import GibbsDepth.CorridorPressure

/-!
# The comparison of pressures for a ring with many sectors (Section 15.4)

The Hamiltonian `K` of a ring with many sectors is compared with two operators `B⁺` and `B⁻` on the outer
chambers, which may act jointly on all sectors. If the pressures of `K_A - ∑ᵢ Fᵢ + B⁺` and `K_A - ∑ᵢ Fᵢ + B⁻`
compare for all separate fields `Fᵢ` on the sectors, then so do the pressures of `K + B⁺` and `K + B⁻`. Here
`K_A` consists of all terms that meet the outer part of the ring, where the levels are below `-1`. This is the
comparison for a fixed assignment of the first squares in the proof of Proposition 13. The file generalizes
`GibbsDepth/CorridorPressure.lean`.

## Levels

The chambers of a sector are the strips between consecutive level lines, see `SectorTerms`. The chamber `c` of
`n` chambers has the level `sectorLevel n c = 100 ((c + 1/2) / n - 1/2)`. This is the number `v / a` of
Section 15.4. It increases from `-50` outside of the ring to `50` in its interior.

## Main results

* `sector_pressure_le`: the comparison with the error `M⁻ᵃ` for every fixed `a`, where `M` bounds all sizes
  and the number of sectors. The fields have norms up to `M ^ (2 a + 40)`.
* `SectorTerms.pressure_le_explicit`: the same with an arbitrary number `n₁` of steps of the sweep and an
  arbitrary cap `H₀` for the fields. The error is `ε + 16000 M⁴ (ε^{1/8000} + 2^{-n₁} + H₀^{-1/2})`, where
  `ε = C exp (-d⁵ / 2)` is the error of the Markov bounds.
* `SectorTerms.outer_term`: every term of `K_A` has levels at most one, and it lies in one sector or in the
  outer chambers. `SectorTerms.outer_split`: a part of `K_A` whose terms lie in single sectors, minus the
  separate fields, is a sum of operators on the disjoint sets `sectorArcSites` of the sectors.
* `SectorTerms.markov_gap`: the Markov bounds for the levels of the separation theorem.
* `exists_sectorStore`: the storage for the copies exists if there are enough sites with levels above `10` in
  every sector.

## The proof

The separation theorem with one scale is used in the form `pressure_le_of_gaps_uniform`, on the sites of the
ring. It needs the Markov bounds for all pairs of regions of one sector whose levels have a gap of at least
`2 / (3 n₁)`, and for the whole overlap. A level gap `δ` is a distance of at least `δ n / 100` chambers
(`chamber_gap`), so `SectorTerms.bufferInfo_le` applies. Its constant does not depend on the number of
sectors. The copies in the separation theorem are stored inside with `Sectors.fields_of_stored`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Reg

/-! ### Levels and field sites -/

/-- **The level of a chamber**, `100 ((c + 1/2) / n - 1/2)` for the chamber `c` of `n` chambers. This is the
number `v / a` of Section 15.4. The levels increase from the outside to the inside. -/
def sectorLevel (n c : ℕ) : ℝ := 100 * (((c : ℝ) + 1 / 2) / n - 1 / 2)

section Sites
variable {V 𝒥 : Type*} [DecidableEq V] [DecidableEq 𝒥] (D : Finset V) (n : ℕ) (sec : V → 𝒥) (ch : V → ℕ)
  (store : V → V) (i : 𝒥)

/-- The sites of the separate field on the sector `i`: the sites of the sector with levels in `[-10, 10]`, and
the stored copies of its sites with levels in `[-6, 6]`. -/
def sectorFieldSites : Finset V :=
  {x ∈ D | sec x = i ∧ |sectorLevel n (ch x)| ≤ 10} ∪
    ({x ∈ D | sec x = i ∧ |sectorLevel n (ch x)| ≤ 6} : Finset V).image store

/-- The sites of the sector `i` in the comparison for the separate fields: its sites with levels at most `10`,
and the stored copies. -/
def sectorArcSites : Finset V :=
  {x ∈ D | sec x = i ∧ sectorLevel n (ch x) ≤ 10} ∪
    ({x ∈ D | sec x = i ∧ |sectorLevel n (ch x)| ≤ 6} : Finset V).image store

theorem sectorFieldSites_subset : sectorFieldSites D n sec ch store i ⊆ sectorArcSites D n sec ch store i :=
  union_subset_union_left fun _ hx => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1, h2, (le_abs_self _).trans h3⟩

end Sites

namespace SectorPressure

/-- The levels and the sectors as data for the separation theorem. -/
def sectors {V 𝒥 : Type*} (n : ℕ) (sec : V → 𝒥) (ch : V → ℕ) : Sectors V 𝒥 where
  lev x := sectorLevel n (ch x)
  sec := sec

section Levels
variable {n c c' lo hi : ℕ}

theorem sectorLevel_sub (n c c' : ℕ) :
    sectorLevel n c - sectorLevel n c' = 100 / n * ((c : ℝ) - c') := by
  rw [sectorLevel, sectorLevel]
  ring

/-- A difference of levels gives a distance in chambers. -/
theorem chamber_gap (hn : 0 < n) {δ : ℝ} (h : δ ≤ |sectorLevel n c - sectorLevel n c'|) :
    δ / 100 * n ≤ |(c : ℝ) - c'| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sectorLevel_sub, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, le_div_iff₀ hn'] at h
  linarith

/-- The levels of the outer chambers. -/
theorem level_outer (hn : 0 < n) (hlo : 5 * lo ≤ 2 * n) (hc : c < lo) : sectorLevel n c < -10 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (5 : ℝ) * (c + 1) ≤ 2 * n := by exact_mod_cast (by omega : 5 * (c + 1) ≤ 2 * n)
  have h2 : ((c : ℝ) + 1 / 2) / n < 2 / 5 := by rw [div_lt_iff₀ hn']; linarith
  rw [sectorLevel]
  linarith

/-- The levels of the inner chambers. -/
theorem level_inner (hn : 0 < n) (hhi : 7 * n ≤ 10 * hi) (hc : hi ≤ c) : 20 < sectorLevel n c := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (7 : ℝ) * n ≤ 10 * c := by exact_mod_cast (by omega : 7 * n ≤ 10 * c)
  have h2 : 7 / 10 < ((c : ℝ) + 1 / 2) / n := by rw [lt_div_iff₀ hn']; linarith
  rw [sectorLevel]
  linarith

/-- The neighbors of a chamber with a level below `-1` have levels at most one. -/
theorem level_near (hn : 100 ≤ n) (h : c' ≤ c + 1) (hc : sectorLevel n c < -1) : sectorLevel n c' ≤ 1 := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (c' : ℝ) - c ≤ 1 := by
    have : (c' : ℝ) ≤ c + 1 := by exact_mod_cast h
    linarith
  have h2 : 100 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
  have h3 : 100 / (n : ℝ) * ((c' : ℝ) - c) ≤ 100 / n * 1 := by gcongr
  have h4 := sectorLevel_sub n c' c
  linarith

end Levels

/-- A set of sites can be stored in every set that is at least as large. -/
theorem exists_injOn {V : Type*} [DecidableEq V] {S T : Finset V} (h : #S ≤ #T) :
    ∃ f : V → V, Set.InjOn f S ∧ ∀ x ∈ S, f x ∈ T := by
  obtain ⟨φ⟩ : Nonempty (S ↪ T) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨fun x => if hx : x ∈ S then φ ⟨x, hx⟩ else x, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · simp only [dif_pos (mem_coe.mp hx), dif_pos (mem_coe.mp hy)] at hxy
    exact congrArg Subtype.val (φ.injective (Subtype.ext hxy))
  · simp only [dif_pos hx]
    exact (φ _).2

end SectorPressure

/-- **The storage for the copies.** For every sector `i` let `T i` be a set of at least as many sites as there
are sites with levels in `[-6, 6]` in this sector. If these sets are disjoint, then the copies of the sites of
the sector `i` can be stored in `T i`. -/
theorem exists_sectorStore {V 𝒥 : Type*} [DecidableEq V] [DecidableEq 𝒥] {D : Finset V} {n : ℕ} {sec : V → 𝒥}
    {ch : V → ℕ} {T : 𝒥 → Finset V} (hT : ∀ i, #{x ∈ D | sec x = i ∧ |sectorLevel n (ch x)| ≤ 6} ≤ #(T i))
    (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j)) :
    ∃ store : V → V, Set.InjOn store {x | x ∈ D ∧ |sectorLevel n (ch x)| ≤ 6} ∧
      ∀ x ∈ D, |sectorLevel n (ch x)| ≤ 6 → store x ∈ T (sec x) := by
  choose f hinj hf using fun i => SectorPressure.exists_injOn (hT i)
  have hmem : ∀ {x : V} {i : 𝒥}, x ∈ D → sec x = i → |sectorLevel n (ch x)| ≤ 6 →
      x ∈ ({x ∈ D | sec x = i ∧ |sectorLevel n (ch x)| ≤ 6} : Finset V) := fun h1 h2 h3 =>
    mem_filter.mpr ⟨h1, h2, h3⟩
  refine ⟨fun x => f (sec x) x, fun x hx y hy hxy => ?_, fun x hx h2 => hf _ x (hmem hx rfl h2)⟩
  have h1 : f (sec x) x = f (sec y) y := hxy
  have h2 : sec x = sec y := by
    by_contra h3
    refine Finset.disjoint_left.mp (hdis _ _ h3) (hf _ x (hmem hx.1 rfl hx.2)) ?_
    rw [h1]
    exact hf _ y (hmem hy.1 rfl hy.2)
  rw [← h2] at h1
  exact hinj _ (hmem hx.1 rfl hx.2) (hmem hy.1 h2.symm hy.2) h1

/-- Different sectors with their stored copies are disjoint. -/
theorem disjoint_sectorArcSites {V 𝒥 : Type*} [DecidableEq V] [DecidableEq 𝒥] {D : Finset V} {n : ℕ}
    {sec : V → 𝒥} {ch : V → ℕ} {store : V → V}
    (hinj : Set.InjOn store {x | x ∈ D ∧ |sectorLevel n (ch x)| ≤ 6})
    (hstore : ∀ x ∈ D, |sectorLevel n (ch x)| ≤ 6 → store x ∈ D ∧ 10 < sectorLevel n (ch (store x)))
    {i j : 𝒥} (hij : i ≠ j) :
    Disjoint (sectorArcSites D n sec ch store i) (sectorArcSites D n sec ch store j) := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  rcases mem_union.mp hx with h1 | h1 <;> rcases mem_union.mp hx' with h2 | h2
  · exact hij ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
    obtain ⟨hyD, -, hy6⟩ := mem_filter.mp hy
    linarith [(mem_filter.mp h1).2.2, (hstore y hyD hy6).2]
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
    obtain ⟨hyD, -, hy6⟩ := mem_filter.mp hy
    linarith [(mem_filter.mp h2).2.2, (hstore y hyD hy6).2]
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
    obtain ⟨z, hz, hyz⟩ := mem_image.mp h2
    obtain ⟨hyD, hya, hy6⟩ := mem_filter.mp hy
    obtain ⟨hzD, hza, hz6⟩ := mem_filter.mp hz
    obtain rfl := hinj ⟨hzD, hz6⟩ ⟨hyD, hy6⟩ hyz
    exact hij (hya.symm.trans hza)

namespace SectorTerms
open SectorPressure SectorMarkov
open CorridorMarkov hiding Exceptional region strip mem_region mem_strip

variable {V 𝒥 : Type} {ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq 𝒥] {q : ℕ} {D core J : Finset V}
  {dst : V → V → ℕ} {sec : V → 𝒥} {ch : V → ℕ} {lo hi : ℕ} {E : Finset ι} {k : ι → Op V q}
  {Sp : ι → Finset V} {ord : ι → Prop} [DecidablePred ord] {κ r₀ u n n₁ : ℕ} {b w C₁ C₀ d M : ℝ}
  {Bp Bm : Op V q} {e : ι}

/-! ### The outer part of the ring -/

/-- **The terms of the outer part.** A term that meets the levels below `-1` has levels at most one. It lies
in the outer chambers, or in one sector. -/
theorem outer_term (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hu : r₀ < u)
    (hn : 100 ≤ n) (hlo : 5 * lo ≤ 2 * n) (hhi : 7 * n ≤ 10 * hi) (he : e ∈ E)
    (h1 : ∃ x ∈ Sp e, sectorLevel n (ch x) < -1) : (∀ y ∈ Sp e, sectorLevel n (ch y) ≤ 1) ∧
      ((∀ y ∈ Sp e, ch y < lo) ∨ ∃ i, ∀ y ∈ Sp e, sec y = i) := by
  have hn0 : 0 < n := by omega
  obtain ⟨x, hx, hlx⟩ := h1
  have hxhi : ch x < hi := not_le.mp fun h2 => by
    linarith [level_inner hn0 hhi h2]
  have hpair : ∀ y ∈ Sp e, (ch x < lo ∧ ch y < lo) ∨
      (sec x = sec y ∧ ch x ≤ ch y + 1 ∧ ch y ≤ ch x + 1) := fun y hy =>
    (h.pair hu he hx hy).imp_right fun h2 => h2.resolve_left fun h3 => absurd h3.1 (not_le.mpr hxhi)
  constructor
  · intro y hy
    rcases hpair y hy with h2 | h2
    · linarith [level_outer hn0 hlo h2.2]
    · exact level_near hn h2.2.2 hlx
  · by_cases h2 : ∀ y ∈ Sp e, ch y < lo
    · exact Or.inl h2
    · push Not at h2
      obtain ⟨z, hz, hlz⟩ := h2
      have hzhi : ch z < hi := by
        rcases hpair z hz with h3 | h3
        · omega
        · refine not_le.mp fun h4 => ?_
          linarith [level_inner hn0 hhi h4, level_near hn h3.2.2 hlx]
      exact Or.inr ⟨sec z, fun y hy => (h.term_near hu he hz ⟨hlz, hzhi⟩ hy).1⟩

/-- **The sectors of the outer part.** Let `E'` be a set of terms of `K_A`, each of which lies in one
sector. Then the sum of these terms, minus the separate fields, is a sum of operators on the sets
`sectorArcSites` of the sectors, which are disjoint by `disjoint_sectorArcSites`. -/
theorem outer_split [Fintype 𝒥] (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁)
    (hu : r₀ < u) (hn : 100 ≤ n) (hlo : 5 * lo ≤ 2 * n) (hhi : 7 * n ≤ 10 * hi) {E' : Finset ι} (hE : E' ⊆ E)
    (hE' : ∀ e ∈ E', (∃ x ∈ Sp e, sectorLevel n (ch x) < -1) ∧ ∃ i, ∀ y ∈ Sp e, sec y = i) {store : V → V}
    {F : 𝒥 → Op V q}
    (hF : ∀ i, (F i).IsHermitian ∧ SupportedOn (sectorFieldSites D n sec ch store i) (F i)) :
    ∃ K' : 𝒥 → Op V q,
      (∀ i, (K' i).IsHermitian ∧ SupportedOn (sectorArcSites D n sec ch store i) (K' i)) ∧
      ∑ e ∈ E', k e - ∑ i, F i = ∑ i, K' i := by
  classical
  rcases isEmpty_or_nonempty 𝒥 with h𝒥 | h𝒥
  · refine ⟨F, fun i => isEmptyElim i, ?_⟩
    rw [eq_empty_of_forall_notMem (s := E') fun e he => isEmptyElim (hE' e he).2.choose]
    simp
  choose! g hg using fun e he => (hE' e he).2
  refine ⟨fun i => ∑ e ∈ E' with g e = i, k e - F i, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (EvoAux.isHermitian_sum fun e he => h.herm e (hE (mem_filter.mp he).1)).sub (hF i).1
  · refine (SupportedOn.sum fun e he => ?_).sub ((hF i).2.mono (sectorFieldSites_subset ..))
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    refine (h.supp e (hE h1)).mono fun y hy => mem_union_left _ (mem_filter.mpr ⟨h.inside e (hE h1) hy,
      (hg e h1 y hy).trans h2, ?_⟩)
    exact ((h.outer_term hu hn hlo hhi (hE h1) (hE' e h1).1).1 y hy).trans (by norm_num)
  · rw [sum_sub_distrib, sum_fiberwise]

/-! ### The comparison on the sites of the ring -/

variable [NeZero q]

/-- **The Markov bounds for the levels of the separation theorem**, for the whole overlap and for all regions
of one sector with a level gap of at least `2 / (3 n₁)`. -/
theorem markov_gap (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁)
    (hlo : 5 * lo ≤ 2 * n) (hhi : 7 * n ≤ 10 * hi) (hd : 1 ≤ d) (hb : b ≤ d) (hw : w ≤ d ^ 4) (hC₁ : 0 ≤ C₁)
    (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u) (htot : ∑ e ∈ E with ord e, ‖k e‖ ≤ Real.exp (C₀ * d ^ 4))
    (hn₁ : 1 ≤ n₁) (hn : 1500 * d ^ 32 * n₁ ≤ n) {K : Op V q} (hK : K = ∑ e ∈ E, k e) :
    bufferInfo (R := fun _ : V => Fin q) (gibbsState K) (sectors n sec ch).V (sectors n sec ch).C ≤
        corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) ∧
      ∀ (i : 𝒥) (N N' : Finset V), N ⊆ N' → N' ⊆ (sectors n sec ch).block i (-10) 20 →
        (sectors n sec ch).Gap (2 / (3 * n₁)) N N' →
        bufferInfo (R := fun _ : V => Fin q) (gibbsState K) N N' ≤
          corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) := by
  have hn₁' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hD : 1 ≤ d ^ 32 := one_le_pow₀ hd
  have hn3 : 1500 * d ^ 32 ≤ n := by
    refine le_trans ?_ hn
    have : 1500 * d ^ 32 * 1 ≤ 1500 * d ^ 32 * n₁ := by gcongr
    linarith
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  constructor
  · refine h.bufferInfo_le hd hb hw hC₁ hu htot hK (Or.inr fun x hx hx' => ?_)
      (Or.inl fun x hx => Sectors.mem_V.mpr ?_) fun x hx y hy _ => ?_
    · have h1 : -1 ≤ sectorLevel n (ch x) := Sectors.mem_C.mp hx'
      linarith [level_outer hn0 hlo hx]
    · have h1 := level_inner hn0 hhi hx
      change 1 < sectorLevel n (ch x)
      linarith
    · have h1 : 1 < sectorLevel n (ch x) := Sectors.mem_V.mp hx
      have h2 : sectorLevel n (ch y) < -1 := not_le.mp fun h3 => hy (Sectors.mem_C.mpr h3)
      have h3 := chamber_gap (δ := 2) hn0 ((by linarith : (2 : ℝ) ≤ sectorLevel n (ch x) -
        sectorLevel n (ch y)).trans (le_abs_self _))
      linarith
  · intro i N N' hNN hN' hgap
    have hlev : ∀ x ∈ N', -10 ≤ sectorLevel n (ch x) ∧ sectorLevel n (ch x) ≤ 20 := fun x hx =>
      (Sectors.mem_block.mp (hN' hx)).2
    refine h.bufferInfo_le hd hb hw hC₁ hu htot hK (Or.inr fun x hx hx' => ?_)
      (Or.inr fun x hx hx' => ?_) fun x hx y hy hs => ?_
    · linarith [level_outer hn0 hlo hx, (hlev x hx').1]
    · linarith [level_inner hn0 hhi hx, (hlev x hx').2]
    · refine le_trans ?_ (chamber_gap hn0 (hgap x hx y hy hs.symm))
      rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith

variable [Fintype 𝒥]

/-- The explicit form of the comparison of pressures, if `M` bounds the log dimension of all sites. -/
theorem pressure_le_aux (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁)
    (hlo : 5 * lo ≤ 2 * n) (hhi : 7 * n ≤ 10 * hi) (hJD : J ⊆ D) (hJ : ∀ x ∈ J, ch x < lo) (hd : 1 ≤ d)
    (hb : b ≤ d) (hw : w ≤ d ^ 4) (hC₁ : 0 ≤ C₁) (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u) (hM : 1 ≤ M)
    (hMd : M ≤ Real.exp (C₀ * d ^ 4)) (hn₁ : 1 ≤ n₁) (hn : 1500 * d ^ 32 * n₁ ≤ n)
    (hdim : Fintype.card V * Real.log q ≤ M) (hsec : (Fintype.card 𝒥 : ℝ) ≤ M) (hnorm : ∑ e ∈ E, ‖k e‖ ≤ M)
    (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian) (sBp : SupportedOn J Bp) (sBm : SupportedOn J Bm)
    (nBp : ‖Bp‖ ≤ M) (nBm : ‖Bm‖ ≤ M) {store : V → V}
    (hinj : Set.InjOn store {x | |sectorLevel n (ch x)| ≤ 6})
    (hstore : ∀ x, |sectorLevel n (ch x)| ≤ 6 → 10 < sectorLevel n (ch (store x))) {η₀ H₀ : ℝ}
    (hH₀ : 0 < H₀)
    (hF : ∀ F : 𝒥 → Op V q, (∀ i, (F i).IsHermitian ∧ ‖F i‖ ≤ H₀ ∧
        SupportedOn (sectorFieldSites univ n sec ch store i) (F i)) →
      pressure ((∑ e ∈ E with ∃ x ∈ Sp e, sectorLevel n (ch x) < -1, k e) - ∑ i, F i + Bm) - η₀ ≤
        pressure ((∑ e ∈ E with ∃ x ∈ Sp e, sectorLevel n (ch x) < -1, k e) - ∑ i, F i + Bp)) :
    pressure (∑ e ∈ E, k e + Bm) - η₀ - (corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) +
        16000 * M ^ 4 * ((corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2))) ^ (1 / 8000 : ℝ) +
          1 / 2 ^ n₁ + 1 / √H₀)) ≤ pressure (∑ e ∈ E, k e + Bp) := by
  classical
  set ε := corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) with hε
  have hn₁' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hD : 1 ≤ d ^ 32 := one_le_pow₀ hd
  have hn3 : 1500 * d ^ 32 ≤ n := by
    refine le_trans ?_ hn
    have : 1500 * d ^ 32 * 1 ≤ 1500 * d ^ 32 * n₁ := by gcongr
    linarith
  have hn100 : 100 ≤ n := by
    have : (100 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hn0 : 0 < n := by omega
  have hu' : r₀ < u := by
    have h1 : (r₀ : ℝ) < u := by
      refine lt_of_lt_of_le ?_ hu
      have : 1 ≤ d ^ 20 := one_le_pow₀ hd
      nlinarith [(Nat.cast_nonneg r₀ : (0 : ℝ) ≤ r₀)]
    exact_mod_cast h1
  set g := sectors n sec ch with hg
  set EA : Finset ι := {e ∈ E | ∃ x ∈ Sp e, sectorLevel n (ch x) < -1} with hEA
  set EC : Finset ι := {e ∈ E | ¬ ∃ x ∈ Sp e, sectorLevel n (ch x) < -1} with hEC
  have hEAE : EA ⊆ E := filter_subset _ _
  have hECE : EC ⊆ E := filter_subset _ _
  have hsum : ∑ e ∈ EA, k e + ∑ e ∈ EC, k e = ∑ e ∈ E, k e := sum_filter_add_sum_filter_not _ _ _
  -- supports
  have sA : SupportedOn g.A (∑ e ∈ EA, k e) := SupportedOn.sum fun e he => by
    obtain ⟨he, h1⟩ := mem_filter.mp he
    exact (h.supp e he).mono fun y hy =>
      Sectors.mem_A.mpr ((h.outer_term hu' hn100 hlo hhi he h1).1 y hy)
  have sC : SupportedOn g.C (∑ e ∈ EC, k e) := SupportedOn.sum fun e he => by
    obtain ⟨he, h1⟩ := mem_filter.mp he
    refine (h.supp e he).mono fun y hy => Sectors.mem_C.mpr ?_
    by_contra h2
    exact h1 ⟨y, hy, not_le.mp h2⟩
  have hJA : J ⊆ g.A := fun x hx =>
    Sectors.mem_A.mpr ((level_outer hn0 hlo (hJ x hx)).le.trans (by norm_num))
  have herA : (∑ e ∈ EA, k e).IsHermitian := EvoAux.isHermitian_sum fun e he => h.herm e (hEAE he)
  have herC : (∑ e ∈ EC, k e).IsHermitian := EvoAux.isHermitian_sum fun e he => h.herm e (hECE he)
  -- the Hamiltonians on the two parts
  have pA : ∀ {T : Op V q}, SupportedOn J T →
      place (R := fun _ : V => Fin q) g.A (restrict g.A (∑ e ∈ EA, k e + T)) = ∑ e ∈ EA, k e + T :=
    fun hT => place_restrict (sA.add (hT.mono hJA))
  have pC : place (R := fun _ : V => Fin q) g.C (restrict g.C (∑ e ∈ EC, k e)) = ∑ e ∈ EC, k e :=
    place_restrict sC
  have pAC : ∀ {T : Op V q}, SupportedOn J T →
      place (R := fun _ : V => Fin q) g.A (restrict g.A (∑ e ∈ EA, k e + T)) +
        place (R := fun _ : V => Fin q) g.C (restrict g.C (∑ e ∈ EC, k e)) = ∑ e ∈ E, k e + T := fun hT => by
    rw [pA hT, pC, ← hsum]; abel
  have pO : ∀ T : Op V q, ∑ e ∈ E, k e + T = ∑ o ∈ insertNone E, GibbsMarkov.addTerm T k o := fun T => by
    rw [sum_insertNone, add_comm]; rfl
  -- sizes
  have nA : ∀ {T : Op V q}, ‖T‖ ≤ M → ‖restrict g.A (∑ e ∈ EA, k e + T)‖ ≤ 2 * M := fun {T} hT => by
    refine (norm_restrict_le _ _).trans ((norm_add_le _ _).trans ?_)
    have h1 : ‖∑ e ∈ EA, k e‖ ≤ ∑ e ∈ E, ‖k e‖ := (norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg hEAE fun _ _ _ => norm_nonneg _)
    linarith
  have nC : ‖restrict g.C (∑ e ∈ EC, k e)‖ ≤ 2 * M := by
    refine (norm_restrict_le _ _).trans ?_
    have h1 : ‖∑ e ∈ EC, k e‖ ≤ ∑ e ∈ E, ‖k e‖ := (norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg hECE fun _ _ _ => norm_nonneg _)
    linarith
  have htot : ∀ T : Op V q, ∑ o ∈ insertNone E with onSome ord o, ‖GibbsMarkov.addTerm T k o‖ ≤
      Real.exp (C₀ * d ^ 4) := fun T => by
    rw [GibbsMarkov.sum_insertNone_filter _ _ fun h1 => h1]
    refine le_trans ?_ (hnorm.trans hMd)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _
  -- the two pressure comparisons
  have hcomp : g.Comparison (S := fun _ : V => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bp))
      (restrict g.A (∑ e ∈ EA, k e + Bm)) (restrict g.C (∑ e ∈ EC, k e)) ε η₀ H₀ (2 * M) := by
    refine
    { Kp_herm := restrict_isHermitian _ (herA.add hBp)
      Km_herm := restrict_isHermitian _ (herA.add hBm)
      Kc_herm := restrict_isHermitian _ herC
      joint := ?_
      fields := ?_
      field_pos := hH₀
      one_le := by linarith
      dim_le := ?_
      card_le := by linarith
      Kp_le := nA nBp
      Km_le := nA nBm
      Kc_le := nC }
    · refine (h.addFree hBp sBp hJD (Or.inl hJ)).compatiblePressure (p := fun _ c => 1 < sectorLevel n c)
        (p' := fun _ c => -1 ≤ sectorLevel n c) hd hb hw hC₁ hu (htot Bp)
        (restrict_isHermitian _ (herA.add hBp)) (restrict_isHermitian _ herC) ((pAC sBp).trans (pO Bp))
        (fun x => Sectors.mem_A.trans not_lt.symm) (fun x => Sectors.mem_C) (Or.inr fun x hx hx' => ?_)
        (Or.inl fun x hx hx' => ?_) fun _ a c ha hc => ?_
      · have h1 : -1 ≤ sectorLevel n (ch x) := Sectors.mem_C.mp hx'
        linarith [level_outer hn0 hlo hx]
      · have h1 : sectorLevel n (ch x) ≤ 1 := Sectors.mem_A.mp hx'
        linarith [level_inner hn0 hhi hx]
      · have h3 := chamber_gap (n := n) (c := a) (c' := c) (δ := 2) hn0
          ((by linarith [not_le.mp hc] : (2 : ℝ) ≤ sectorLevel n a - sectorLevel n c).trans
            (le_abs_self _))
        linarith
    · intro P hP
      refine g.fields_of_stored (q := q) (store := store)
        (fun x hx y hy hxy => hinj (abs_le.mpr hx) (abs_le.mpr hy) hxy)
        (fun x h1 h2 => hstore x (abs_le.mpr ⟨h1, h2⟩)) (restrict_isHermitian _ (herA.add hBp))
        (restrict_isHermitian _ (herA.add hBm)) (η₀ := η₀) (H₀ := H₀) (fun F hFi => ?_) P hP
      rw [pA sBm, pA sBp]
      have h1 := hF F fun i => ⟨(hFi i).1, (hFi i).2.1, (hFi i).2.2.mono fun x hx => ?_⟩
      · rw [sub_add_eq_add_sub, sub_add_eq_add_sub] at h1
        exact h1
      · have e1 : ∀ {t : ℝ} {x : V}, x ∈ g.block i (-t) t ↔
            sec x = i ∧ |sectorLevel n (ch x)| ≤ t := fun {t x} => by
          rw [Sectors.mem_block, abs_le]; rfl
        rcases mem_union.mp hx with h2 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, e1.mp h2⟩)
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
          exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, e1.mp hy⟩))
    · simp only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul]
      linarith
  -- the Markov bounds
  have hgibbs : g.gibbs (S := fun _ : V => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bm))
      (restrict g.C (∑ e ∈ EC, k e)) = gibbsState (∑ o ∈ insertNone E, GibbsMarkov.addTerm Bm k o) := by
    rw [Sectors.gibbs, pAC sBm, pO]
  obtain ⟨hUV, hN⟩ := (h.addFree hBm sBm hJD (Or.inl hJ)).markov_gap hlo hhi hd hb hw hC₁ hu (htot Bm)
    hn₁ hn rfl
  have key := pressure_le_of_gaps_uniform (n := n₁) (ε₀ := ε) hcomp (by rw [hgibbs]; exact hUV)
    fun i N N' h1 h2 h3 => by rw [hgibbs]; exact hN i N N' h1 h2 h3
  rw [pAC sBm, pAC sBp] at key
  refine le_trans (le_of_eq ?_) key
  change pressure _ - η₀ - _ = pressure _ - η₀ - ε - _
  ring

/-! ### Rings inside a larger set of sites -/

omit [NeZero q] [Fintype 𝒥] in
/-- The terms of a ring as operators on the sites `D` of the ring. -/
theorem onSites (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) :
    SectorTerms (univ : Finset D) (fun x y => dst x y) (fun x => sec x) (fun x => ch x) lo hi E
      (fun e => restrict D (k e)) (fun e => (Sp e).subtype (· ∈ D)) ord (core.subtype (· ∈ D)) κ r₀ u b w
      C₁ where
  herm e he := restrict_isHermitian D (h.herm e he)
  supp e he := CorridorPressure.supportedOn_restrict D (h.supp e he)
  nonneg := h.nonneg
  triangle x y z := h.triangle x y z
  card e he ho := by
    rw [card_subtype]
    exact (card_filter_le _ _).trans (h.card e he ho)
  diam e he ho x hx y hy := h.diam e he ho x (mem_subtype.mp hx) y (mem_subtype.mp hy)
  incident x := by
    simp only [mem_subtype]
    exact (sum_le_sum fun e _ => norm_restrict_le D (k e)).trans (h.incident x)
  dist_self x := h.dist_self x
  inside e _ := subset_univ _
  near x _ y _ hxy := h.near x x.2 y y.2 hxy
  large e he ho := by
    refine (h.large e he ho).imp (fun h1 x hx => h1 x (mem_subtype.mp hx)) fun h1 => h1.imp
      (fun h2 x hx => h2 x (mem_subtype.mp hx)) fun h2 => ⟨fun x hx =>
        mem_subtype.mpr (h2.1 (mem_subtype.mp hx)), fun x hx y hy =>
          h2.2 x (mem_subtype.mp hx) y (mem_subtype.mp hy)⟩
  clear i j l h1 h2 hl := by
    refine le_trans (sum_le_sum fun e _ => norm_restrict_le D (k e)) (le_trans ?_ (h.clear i j l h1 h2 hl))
    refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => norm_nonneg _
    obtain ⟨h0, h1, h2, ⟨x, hx, ex⟩, ⟨y, hy, ey⟩, z, hz, z', hz', hd⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h0, h1, fun v hv => h2 ⟨v, h.inside e h0 hv⟩ (mem_subtype.mpr hv),
      ⟨x, mem_subtype.mp hx, ex⟩, ⟨y, mem_subtype.mp hy, ey⟩, z, mem_subtype.mp hz, z',
      mem_subtype.mp hz', hd⟩

/-- **The comparison of pressures for a ring with many sectors, explicit form.** The sweep has `n₁` steps, and
`H₀` is the cap for the separate fields. See `sector_pressure_le` for the meaning of the hypotheses. -/
theorem pressure_le_explicit (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁)
    (hlo : 5 * lo ≤ 2 * n) (hhi : 7 * n ≤ 10 * hi) (hJD : J ⊆ D) (hJ : ∀ x ∈ J, ch x < lo) (hd : 1 ≤ d)
    (hb : b ≤ d) (hw : w ≤ d ^ 4) (hC₁ : 0 ≤ C₁) (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u) (hM : 1 ≤ M)
    (hMd : M ≤ Real.exp (C₀ * d ^ 4)) (hn₁ : 1 ≤ n₁) (hn : 1500 * d ^ 32 * n₁ ≤ n)
    (hdim : #D * Real.log q ≤ M) (hsec : (Fintype.card 𝒥 : ℝ) ≤ M) (hnorm : ∑ e ∈ E, ‖k e‖ ≤ M)
    (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian) (sBp : SupportedOn J Bp) (sBm : SupportedOn J Bm)
    (nBp : ‖Bp‖ ≤ M) (nBm : ‖Bm‖ ≤ M) {store : V → V}
    (hinj : Set.InjOn store {x | x ∈ D ∧ |sectorLevel n (ch x)| ≤ 6})
    (hstore : ∀ x ∈ D, |sectorLevel n (ch x)| ≤ 6 → store x ∈ D ∧ 10 < sectorLevel n (ch (store x)))
    {η₀ H₀ : ℝ} (hH₀ : 0 < H₀)
    (hF : ∀ F : 𝒥 → Op V q, (∀ i, (F i).IsHermitian ∧ ‖F i‖ ≤ H₀ ∧
        SupportedOn (sectorFieldSites D n sec ch store i) (F i)) →
      pressure ((∑ e ∈ E with ∃ x ∈ Sp e, sectorLevel n (ch x) < -1, k e) - ∑ i, F i + Bm) - η₀ ≤
        pressure ((∑ e ∈ E with ∃ x ∈ Sp e, sectorLevel n (ch x) < -1, k e) - ∑ i, F i + Bp)) :
    pressure (∑ e ∈ E, k e + Bm) - η₀ - (corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) +
        16000 * M ^ 4 * ((corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2))) ^ (1 / 8000 : ℝ) +
          1 / 2 ^ n₁ + 1 / √H₀)) ≤ pressure (∑ e ∈ E, k e + Bp) := by
  classical
  set EA : Finset ι := {e ∈ E | ∃ x ∈ Sp e, sectorLevel n (ch x) < -1} with hEA
  have hEAE : EA ⊆ E := filter_subset _ _
  have sE : ∀ {E' : Finset ι}, E' ⊆ E → SupportedOn D (∑ e ∈ E', k e) := fun hE =>
    SupportedOn.sum fun e he => (h.supp e (hE he)).mono (h.inside e (hE he))
  have herE : ∀ {E' : Finset ι}, E' ⊆ E → (∑ e ∈ E', k e).IsHermitian := fun hE =>
    EvoAux.isHermitian_sum fun e he => h.herm e (hE he)
  have sJ : ∀ {T : Op V q}, SupportedOn J T → SupportedOn D T := fun hT => hT.mono hJD
  let store' : D → D := fun x => if hx : store x ∈ D then ⟨store x, hx⟩ else x
  have hst : ∀ x : D, |sectorLevel n (ch x)| ≤ 6 → (store' x : V) = store x := fun x hx => by
    simp only [store', dif_pos (hstore x x.2 hx).1]
  have hEA' : ({e ∈ E | ∃ x ∈ (Sp e).subtype (· ∈ D), sectorLevel n (ch x) < -1} : Finset ι) = EA := by
    refine filter_congr fun e he => ⟨?_, ?_⟩
    · rintro ⟨x, hx, h1⟩
      exact ⟨x, mem_subtype.mp hx, h1⟩
    · rintro ⟨x, hx, h1⟩
      exact ⟨⟨x, h.inside e he hx⟩, mem_subtype.mpr hx, h1⟩
  have key := h.onSites.pressure_le_aux (J := J.subtype (· ∈ D)) (n := n) (n₁ := n₁) (C₀ := C₀) (d := d)
    (M := M) (Bp := restrict D Bp) (Bm := restrict D Bm) (store := store') (η₀ := η₀) (H₀ := H₀) hlo hhi
    (subset_univ _) (fun x hx => hJ x (mem_subtype.mp hx)) hd hb hw hC₁ hu hM hMd hn₁ hn
    (by rwa [Fintype.card_coe]) hsec
    ((sum_le_sum fun e _ => norm_restrict_le D (k e)).trans hnorm) (restrict_isHermitian D hBp)
    (restrict_isHermitian D hBm) (CorridorPressure.supportedOn_restrict D sBp)
    (CorridorPressure.supportedOn_restrict D sBm) ((norm_restrict_le D _).trans nBp)
    ((norm_restrict_le D _).trans nBm) ?_ ?_ hH₀ ?_
  · rw [← map_sum, ← map_add, ← map_add, sub_sub] at key
    rw [sub_sub]
    exact (pressure_restrict_le_iff ((herE Subset.rfl).add hBm) ((herE Subset.rfl).add hBp)
      ((sE Subset.rfl).add (sJ sBm)) ((sE Subset.rfl).add (sJ sBp))).mp key
  · intro x hx y hy hxy
    have h1 := congrArg Subtype.val hxy
    rw [hst x hx, hst y hy] at h1
    exact Subtype.ext (hinj ⟨x.2, hx⟩ ⟨y.2, hy⟩ h1)
  · intro x hx
    rw [hst x hx]
    exact (hstore x x.2 hx).2
  · intro F' hF'
    rw [hEA']
    have h1 := hF (fun i => place (R := fun _ : V => Fin q) D (F' i)) fun i =>
      ⟨Separation.isHermitian_place (hF' i).1, (norm_place _).le.trans (hF' i).2.1, ?_⟩
    · have e1 : ∀ T : Op V q,
          restrict D (∑ e ∈ EA, k e - ∑ i, place (R := fun _ : V => Fin q) D (F' i) + T) =
            ∑ e ∈ EA, restrict D (k e) - ∑ i, F' i + restrict D T := fun T => by
        rw [map_add, map_sub, map_sum, map_sum]
        simp only [restrict_place]
      have sF : SupportedOn D (∑ i, place (R := fun _ : V => Fin q) D (F' i)) :=
        SupportedOn.sum fun i _ => supportedOn_place D _
      have heF : (∑ i, place (R := fun _ : V => Fin q) D (F' i)).IsHermitian :=
        EvoAux.isHermitian_sum fun i _ => Separation.isHermitian_place (hF' i).1
      rw [← e1, ← e1]
      exact (pressure_restrict_le_iff (((herE hEAE).sub heF).add hBm) (((herE hEAE).sub heF).add hBp)
        (((sE hEAE).sub sF).add (sJ sBm)) (((sE hEAE).sub sF).add (sJ sBp))).mpr h1
    · change SupportedOn _ (place (R := fun _ : V => Fin q) D (F' i))
      rw [place_eq_push]
      refine (supportedOn_push _ (hF' i).2.2).mono fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      rcases mem_union.mp hy with h2 | h2
      · obtain ⟨-, h3⟩ := mem_filter.mp h2
        exact mem_union_left _ (mem_filter.mpr ⟨y.2, h3⟩)
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp h2
        obtain ⟨-, h3⟩ := mem_filter.mp hz
        refine mem_union_right _ (mem_image.mpr ⟨z, mem_filter.mpr ⟨z.2, h3⟩, ?_⟩)
        exact (hst z h3.2).symm

end SectorTerms

/-! ### The final form -/

/-- **The comparison of pressures for a ring with many sectors, Section 15.4.** Let `K = ∑ e ∈ E, k e` be the
Hamiltonian of a ring `D` with `n` chambers in every sector, as in `SectorTerms`. Let `B⁺` and `B⁻` be
Hermitian operators on sites `J` in the outer chambers. They may act jointly on all sectors. Let `K_A` be the
sum of all terms that meet the levels below `-1`. Suppose that
`P(K_A - ∑ᵢ Fᵢ + B⁻) - η₀ ≤ P(K_A - ∑ᵢ Fᵢ + B⁺)` for all Hermitian operators `Fᵢ` of norm at most
`M ^ (2 a + 40)`, where `Fᵢ` acts on the sector `i`: on its sites with levels in `[-10, 10]`, and on the
stored copies of its sites with levels in `[-6, 6]`. Then `P(K + B⁻) - η₀ - M⁻ᵃ ≤ P(K + B⁺)`.

* `M ≥ 2` bounds the log dimension of the ring, the number of sectors, the total norm of all terms, and the
  norms of `B⁺` and `B⁻`.
* `d` is at least `corridorScale q κ r₀ C₀ C₁ a`, which depends only on the constants. It bounds the strength
  `b` of the ordinary terms, the clearance `w ≤ d⁴`, and the size `log M ≤ C₀ d⁴`.
* The distance `u` in `SectorTerms.near` is at least `3 d²⁰ (r₀ + 1)`, and there are
  `n ≥ 3000 (a + 21) d³² log M` chambers.
* The chambers with levels in `[-10, 20]` are middle chambers: `5 lo ≤ 2 n` and `7 n ≤ 10 hi`.
* `store` puts the copies on sites of the ring with levels above `10`. By `exists_sectorStore` it exists if
  every sector has enough such sites. -/
theorem sector_pressure_le {q κ r₀ : ℕ} [NeZero q] {C₀ C₁ a : ℝ} (ha : 0 ≤ a) (hC₁ : 0 ≤ C₁)
    {V 𝒥 : Type} {ι : Type*} [Fintype V] [DecidableEq V] [Fintype 𝒥] [DecidableEq 𝒥] {D core J : Finset V}
    {dst : V → V → ℕ} {sec : V → 𝒥} {ch : V → ℕ} {lo hi : ℕ} {E : Finset ι} {k : ι → Op V q}
    {Sp : ι → Finset V} {ord : ι → Prop} [DecidablePred ord] {u n : ℕ} {b w d M : ℝ}
    (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁)
    (hd : corridorScale q κ r₀ C₀ C₁ a ≤ d) (hb : b ≤ d) (hw : w ≤ d ^ 4) (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u)
    (hM : 2 ≤ M) (hlog : Real.log M ≤ C₀ * d ^ 4) (hn : 3000 * (a + 21) * d ^ 32 * Real.log M ≤ n)
    (hlo : 5 * lo ≤ 2 * n) (hhi : 7 * n ≤ 10 * hi)
    (hdim : #D * Real.log q ≤ M) (hsec : (Fintype.card 𝒥 : ℝ) ≤ M) (hnorm : ∑ e ∈ E, ‖k e‖ ≤ M)
    (hJD : J ⊆ D) (hJ : ∀ x ∈ J, ch x < lo)
    {Bp Bm : Op V q} (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian) (sBp : SupportedOn J Bp)
    (sBm : SupportedOn J Bm) (nBp : ‖Bp‖ ≤ M) (nBm : ‖Bm‖ ≤ M)
    {store : V → V} (hinj : Set.InjOn store {x | x ∈ D ∧ |sectorLevel n (ch x)| ≤ 6})
    (hstore : ∀ x ∈ D, |sectorLevel n (ch x)| ≤ 6 → store x ∈ D ∧ 10 < sectorLevel n (ch (store x)))
    {η₀ : ℝ}
    (hF : ∀ F : 𝒥 → Op V q, (∀ i, (F i).IsHermitian ∧ ‖F i‖ ≤ M ^ (2 * a + 40) ∧
        SupportedOn (sectorFieldSites D n sec ch store i) (F i)) →
      pressure ((∑ e ∈ E with ∃ x ∈ Sp e, sectorLevel n (ch x) < -1, k e) - ∑ i, F i + Bm) - η₀ ≤
        pressure ((∑ e ∈ E with ∃ x ∈ Sp e, sectorLevel n (ch x) < -1, k e) - ∑ i, F i + Bp)) :
    pressure (∑ e ∈ E, k e + Bm) - η₀ - M ^ (-a) ≤ pressure (∑ e ∈ E, k e + Bp) := by
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  have hM0 : 0 < M := by linarith
  have hlog2 : 1 / 2 ≤ Real.log M := by
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_log two_pos hM
    linarith
  set n₁ := ⌈2 * (a + 20) * Real.log M⌉₊ with hn₁
  have h1 : 2 * (a + 20) * Real.log M ≤ n₁ := Nat.le_ceil _
  have h2 : (n₁ : ℝ) ≤ 2 * (a + 21) * Real.log M := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (a + 20) * Real.log M)
    linarith
  have h3 : 1 ≤ n₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have h4 : 1500 * d ^ 32 * n₁ ≤ n := by
    refine le_trans ?_ hn
    calc 1500 * d ^ 32 * n₁ ≤ 1500 * d ^ 32 * (2 * (a + 21) * Real.log M) := by gcongr
      _ = _ := by ring
  have hMd : M ≤ Real.exp (C₀ * d ^ 4) := by rwa [← Real.log_le_iff_le_exp hM0]
  have h5 := h.pressure_le_explicit hlo hhi hJD hJ hd1 hb hw hC₁ hu (by linarith) hMd h3 h4 hdim hsec hnorm
    hBp hBm sBp sBm nBp nBm hinj hstore (Real.rpow_pos_of_pos hM0 _) hF
  have h6 := CorridorPressure.error_le (S := corridorConst q κ r₀ C₀ C₁) (corridorConst_pos q κ r₀ C₀ C₁)
    ha hM hd1 ((le_max_right _ _).trans hd) hlog h1
  linarith

end GibbsDepth
