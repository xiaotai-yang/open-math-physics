import GibbsDepth.MeshLocalityAux

/-!
# Locality on the opened mesh

This file applies Lemma 17 to the mesh with opened disks. It compares real-time evolutions near the lines of
the mesh with restricted ones: for the errors of the seams in the replaced amplitude (Eqs. (249) and (250)),
for the terms at the edges of the narrow bands (Proposition 10), and for the relative order at a corridor
(Section 16.4). It combines `LineLocality.lean` and `LineLists.lean` with the geometry of the mesh.

**Hypotheses.** Let `s = G.s` be the size of the cells.
* `A.IsMeshHam exc ξ P`: the Hamiltonian `P` consists of kept terms and of large terms of arbitrary norm on
  some of the fields of the opened disks.
* `t.LineGates exc ξ I₁ I₂ F N κ k₀ k₁ a Cs κ₀ b`: the list `N` of gates is tame. The gates lie within `κ s`
  of kept terms that cross one of the closed curves in `I₁` or one of the designated lines in `I₂`, or in one
  of the end regions `F j`. There are at most `k₀` lines and `k₁` end regions, and any number of curves. The
  other conditions are `log s ≥ C (1 + b)`, `t.h₀ ≤ Cs s` and `s ^ 5 ≤ Cs t.kw`. The lengths of
  `MeshScales.lean` satisfy the last two, see `exists_tight_of_lengths`. `t.lineEnds exc ξ I₂` are the end
  regions of the lines in `I₂`.
* `t.Start exc ξ P I₁ S₀ E l₀`: the evolved operator lies in a start `S₀` with the region `E`. There are
  ordinary starts far from the large terms, low starts at the end of a line, and starts in the middle of a
  corridor.

**Results.** All of them hold for times up to `s ^ (1 / 3)`, and the errors are `e^{-c s log s}` with
`c = lineRate ρ₀`.
* `LineGates.localData`: the hypotheses of the abstract results for every start.
* `LineGates.locality`: the three estimates. The evolution with all terms is close to the one with the terms
  inside `E`, before and after the similarity by the gates, and gates that miss `E` hardly change the evolved
  operator. `exists_mesh_locality` is the same theorem with all hypotheses written out.
* `LineGates.locality_term`: for one term of the interaction, which can also be present in the Hamiltonian
  with a further coefficient. `low_or_far_of_crossesMark`, `far_of_crossesBox`, `far_of_disjoint` and
  `exists_start_of_crossesMark` give the start of a term that crosses a line or a curve, according to its
  height.
* `LineGates.norm_pull_evoDiff_le`: the errors of the seams, in the form of the hypothesis of
  `Patchwork.norm_right_error_le`. `LineGates.norm_pull_sub_le` is for any patchwork and any start.
* `LineGates.quietData`, `quietData_of_crossesBox`, `exists_quietData_of_crossesMark`: the input of
  Proposition 10.
* `LineGates.corridor_quiet`: operators in the middle of a corridor, for the relative order.
* `Start.fewBalls_lineSites`, `inBalls_markEnd`: the few-balls property at the starts and at the end regions.

**Large starts and closed curves.** A start in a corridor can be as large as the corridor. Then no closed
curve of gates may run through it. Otherwise the similarity can increase the norm of an operator on the start
by a factor that is exponential in the radius `r` of the ring, and the error `e^{-c s log s}` does not
compensate this. A start of diameter at most `3 h₀` has no such condition.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Assembly OrientedBase

/-! ### The starts -/

namespace MeshLocality
open RingData RingGeometry

/-- The graph distance is at most the sum of the differences of the coordinates of a face. -/
theorem dist_le_face {L : ℕ} (R : RingData L) (f : Fin 4) (x y : Site L) :
    Site.dist x y ≤ (R.nrm f x - R.nrm f y).natAbs + (R.tan f x - R.tan f y).natAbs := by
  have h₁ : cyc (x.1 - y.1) ≤ (R.X x - R.X y).natAbs := cyc_sub_le_displ _ _ _
  have h₂ : cyc (x.2 - y.2) ≤ (R.Y x - R.Y y).natAbs := cyc_sub_le_displ _ _ _
  rw [Site.dist]
  obtain rfl | rfl | rfl | rfl := fin4 f <;>
    simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] <;> omega

end MeshLocality

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ}

/-- **The starts.** `t.Start exc ξ P I₁ S₀ E l₀` says that `S₀` is a start of one of three kinds for the
Hamiltonian `P`, with the region `E` of the restricted evolution and the radius `l₀`. The set `I₁` contains
the closed curves along which there are gates.

* An ordinary start is small and far from all large terms, and `E` is its neighborhood of radius `lb`.
* A low start consists of all sites near the end of the line of a mark in an opened disk. The region is
  `t.markEnd ξ v μ`. Its radius is `3 h₀`.
* A start in a corridor lies in the inner chambers, and all terms of the Hamiltonian lie in this corridor. It
  can be as large as the corridor. Then it has to be away from the closed curves with gates. The region is
  `t.corrEnd P e S₀`. -/
inductive Start (t : SeamScales A) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) {B : Type*} [Fintype B]
    (P : CoreHam L q ρ₀ b B) (I₁ : Finset (Vtx A.n × ℕ)) : Finset (Site L) → Finset (Site L) → ℕ → Prop
  | ordinary {S₀ : Finset (Site L)} (hd : DiamLE S₀ t.lb)
      (hfar : ∀ x ∈ S₀, ∀ y ∈ P.cores, 3 * t.lb < Site.dist x y) :
      Start t exc ξ P I₁ S₀ (thicken S₀ t.lb) t.lb
  | low {v : Vtx A.n} (hv : v ∉ exc) (μ : (A.dsk v).Mark) :
      Start t exc ξ P I₁ (t.markStart ξ v μ) (t.markEnd ξ v μ) (3 * t.h₀)
  | corridor {S₀ : Finset (Site L)} {e : Edg A.n} (hS : S₀ ⊆ A.innerCorr e (A.numCh / 8 - 1))
      (hF : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ A.corr e) (hcore : ∀ i, P.core i ⊆ A.corr e)
      (hcurve : DiamLE S₀ (3 * t.h₀) ∨ ∀ i ∈ I₁, ∀ x ∈ S₀, (A.dsk i.1).rho x + A.D / 8 ≤ i.2 ∨
        i.2 + A.D / 8 ≤ (A.dsk i.1).rho x) :
      Start t exc ξ P I₁ S₀ (t.corrEnd P e S₀) (3 * t.h₀)

end Defs

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {e : Edg A.n} {v : Vtx A.n} {x y : Site L}
  {S₀ E Z : Finset (Site L)} {B : Type*} [Fintype B] {P : CoreHam L q ρ₀ b B} {I₁ : Finset (Vtx A.n × ℕ)}
  {I₂ : Finset (Edg A.n × Fin 6)} {l₀ : ℕ}

/-- The start of a line is small. -/
theorem diamLE_markStart (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (v : Vtx A.n) (μ : (A.dsk v).Mark) :
    DiamLE (t.markStart ξ v μ) (3 * t.h₀) := fun x hx y hy => by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  have hw : ρ₀ ≤ A.w := A.range_le
  obtain ⟨-, x₁, x₂, x₃⟩ := mem_lineStart.mp hx
  obtain ⟨-, y₁, y₂, y₃⟩ := mem_lineStart.mp hy
  have h₂ := MeshLocality.dist_le_face (A.dsk v).toRingData μ.1 x y
  have e₁ : (A.dsk v).w = A.w := rfl
  rw [e₁] at x₂ y₂
  rw [off] at x₁ y₁
  rw [elev] at x₂ x₃ y₂ y₃
  omega

namespace Start

theorem size (h : t.Start exc ξ P I₁ S₀ E l₀) : t.lb ≤ l₀ ∧ l₀ ≤ 3 * t.h₀ := by
  have h₁ := t.scales
  cases h <;> omega

/-- The region lies near the start and the fields. -/
theorem region_subset (h : t.Start exc ξ P I₁ S₀ E l₀) (hP : A.IsMeshHam exc ξ P) :
    E ⊆ thicken (S₀ ∪ A.allFields exc ξ) l₀ := by
  cases h with
  | ordinary hd hfar => exact thicken_mono subset_union_left le_rfl
  | @low v hv μ =>
    intro x hx
    rcases mem_union.mp (mem_lineEnd.mp hx).2.1 with h₁ | h₁
    · exact thicken_mono subset_union_left le_rfl h₁
    · refine thicken_mono (fun y hy => mem_union_right _ ?_) le_rfl h₁
      exact mem_biUnion.mpr ⟨v, mem_compl.mpr hv, hy⟩
  | corridor hS hF hcore hcurve =>
    refine inter_subset_right.trans fun x hx => ?_
    obtain ⟨z, hz, h₁⟩ := P.mem_near.mp hx
    exact mem_thicken.mpr ⟨z, union_subset_union Subset.rfl hP.cores_subset hz, h₁⟩

/-- **The regions have the form of `CoreHam.IsCut`**, if there are enough walls. -/
theorem isCut (h : t.Start exc ξ P I₁ S₀ E l₀) (hP : A.IsMeshHam exc ξ P) {C₀ T : ℝ} (hC₀ : 0 ≤ C₀)
    (hT0 : 0 ≤ T) (hT : C₀ * (1 + 2 * t.wallSize ρ₀ * b) * T * (3 * t.h₀ : ℕ) ≤ t.kw) :
    P.IsCut C₀ T S₀ l₀ E := by
  have h₁ := t.scales
  cases h with
  | ordinary hd hfar => exact P.isCut_thicken C₀ T (by omega) hfar
  | low hv μ =>
    refine t.isCut_markEnd hv μ hP.kept (fun i => ?_) (le_trans ?_ hT)
    · obtain ⟨v, -, a, h⟩ := hP.core i
      exact ⟨v, a, h⟩
    · have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
      have h₂ : (0 : ℝ) ≤ t.wallSize ρ₀ * b := by positivity
      have h₃ : 1 + (t.wallSize ρ₀ : ℝ) * b ≤ 1 + 2 * t.wallSize ρ₀ * b := by linarith
      gcongr
  | corridor hS hF hcore hcurve => exact t.isCut_corrEnd hP hS hF hcore hT

/-- **Few balls at the start.** A small start is close to one ball, and a large start in a corridor is far
from all curves and lines. -/
theorem fewBalls (h : t.Start exc ξ P I₁ S₀ E l₀) {l₀' l₁ : ℕ} (hl₀ : l₀ ≤ l₀') (hl₁ : 16 * l₁ ≤ A.D) :
    FewBalls ((A.crossTerms exc ξ I₁ I₂).biUnion id) S₀ 1 2 l₀' l₁ := by
  have h₀ := A.toDiskLengths.scales
  have small : ∀ {S : Finset (Site L)}, DiamLE S l₀ →
      FewBalls ((A.crossTerms exc ξ I₁ I₂).biUnion id) S 1 2 l₀' l₁ := fun hS =>
    FewBalls.of_diamLE (C := 1) (hS.mono (by omega)) _ _
  cases h with
  | ordinary hd hfar => exact small hd
  | low hv μ => exact small (t.diamLE_markStart ξ _ μ)
  | corridor hS hF hcore hcurve =>
    rcases hcurve with hd | hcurve
    · exact small hd
    refine FewBalls.of_far (fun x hx y hy => ?_) _ _ _
    obtain ⟨Z, hZ, hx⟩ := mem_biUnion.mp hx
    obtain ⟨hZ, -, ⟨i, hi, hc⟩ | ⟨i, hi, hc⟩⟩ := mem_crossTerms.mp hZ
    · have := le_dist_of_crossesBox_of_rho hZ hc hx (hcurve i hi y hy)
      omega
    · have := le_dist_of_crossesLine_of_inner hZ hc hx (hS hy)
      omega

end Start

end Facts

end SeamScales

/-! ### The locality theorem -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality

/-- **A list of gates along curves and lines of the opened mesh.** The gates of `N` are small and lie near
closed curves about the junctions or near designated lines of the edges, see `MeshData.lineSites`, or they lie
in one of the end regions `F j`. The pairs `(v, n)` in `I₁` stand for the curves and the pairs `(e, j)` in
`I₂` for the lines. There can be any number of curves. The numbers `κ, k₀, k₁, a, Cs` and `κ₀` are constants,
and `b` is the strength of the interaction. -/
structure LineGates {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} (t : SeamScales A)
    (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) (I₁ : Finset (Vtx A.n × ℕ))
    (I₂ : Finset (Edg A.n × Fin 6)) {J : Type*} [Fintype J] (F : J → Finset (Site L))
    (N : List (Gate (Site L) q)) (κ k₀ k₁ a Cs : ℕ) (κ₀ b : ℝ) : Prop where
  /-- The numerical conditions on the parameters of the seams. -/
  tight : t.Tight Cs
  /-- The cells are large. -/
  cells : cellConst ρ₀ κ k₀ k₁ a Cs κ₀ * (1 + b) ≤ Real.log G.s
  /-- The curves lie outside of the rings and not far from the disks. -/
  curves : ∀ i ∈ I₁, A.r + A.D / 4 ≤ i.2 ∧ i.2 ≤ A.r + 2 * A.D
  /-- The number of lines. -/
  lines : #I₂ ≤ k₀
  /-- The number of end regions. -/
  ends : #{j | (F j).Nonempty} ≤ k₁
  slope : 0 ≤ κ₀
  /-- The gates form a tame list, with a radius `R = O(s)` and with costs `O(1 + b)` per unit length. -/
  gates : ∃ (Tm R : ℕ) (K : ℝ), TameList (A.lineSites exc ξ I₁ I₂ κ) F Tm G.s N R K ∧ R ≤ Tm ∧ R ≤ a * G.s ∧
    K ≤ κ₀ * (1 + b)

section Main
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {S₀ E W : Finset (Site L)} {B : Type*} [Fintype B]
  {P : CoreHam L q ρ₀ b B} {I₁ : Finset (Vtx A.n × ℕ)} {I₂ : Finset (Edg A.n × Fin 6)} {l₀ : ℕ} {J : Type*}
  [Fintype J] {F : J → Finset (Site L)} {N : List (Gate (Site L) q)} {κ k₀ k₁ a Cs : ℕ} {κ₀ T τ : ℝ}
  {A₀ Y : Op (Site L) q}

/-- **The locality data of all starts.** For times up to `s ^ (1 / 3)`, every start has the properties that
the results of `LineLocality.lean` need: the relations between the parameters, a region cut at enough walls,
and the costs of the gates in the neighborhoods of the start and of the region, up to the radius `D / 64`. The
cost per unit length is a constant times `1 + b`. -/
theorem LineGates.localData (h : t.LineGates exc ξ I₁ I₂ F N κ k₀ k₁ a Cs κ₀ b) (hP : A.IsMeshHam exc ξ P)
    (hW : Real.log (#W + 2) ≤ G.s) (hS : t.Start exc ξ P I₁ S₀ E l₀) (hT : 1 ≤ T)
    (hT' : T ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    P.LocalData W N T S₀ E l₀ (A.D / 64) (costFactor κ k₀ k₁ a Cs * (κ₀ * (1 + b))) := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
  have hκ₀ := h.slope
  have hD := h.tight.mul_s_le hb hκ₀ h.cells
  have hs := G.s_le_side 0
  have hs0 := G.s_pos
  obtain ⟨hl₁, hl₂⟩ := hS.size
  have hsl : G.s ≤ l₀ := by omega
  have hh := h.tight.h₀_le
  obtain ⟨Tm, R, K, hN, hR, hRa, hK⟩ := h.gates
  have e₁ : (κ + a + 1) * G.s = κ * G.s + a * G.s + G.s := by ring
  -- few balls
  have hw : ρ₀ + A.w + 1 ≤ (Cs + 1) * (l₀ + R) := by
    have h₂ : Cs * G.s ≤ Cs * (l₀ + R) := Nat.mul_le_mul_left _ (by omega)
    have h₃ : (Cs + 1) * (l₀ + R) = Cs * (l₀ + R) + (l₀ + R) := by ring
    omega
  have b₁ : FewBalls ((A.crossTerms exc ξ I₁ I₂).biUnion id) S₀ 1 2 (l₀ + R) (2 * (A.D / 64)) :=
    hS.fewBalls (by omega) (by omega)
  have b₂ : FewBalls ((A.crossTerms exc ξ I₁ I₂).biUnion id) (A.allFields exc ξ) (2 * #I₂) (2 * (Cs + 1 + 1))
      (l₀ + R) (2 * (A.D / 64)) := fewBalls_allFields h.curves hw (by omega)
  have b₃ : FewBalls ((A.crossTerms exc ξ I₁ I₂).biUnion id) (S₀ ∪ A.allFields exc ξ) (1 + 2 * k₀)
      (2 * (Cs + 2)) (l₀ + R) (2 * (A.D / 64)) :=
    (b₁.mono Subset.rfl Subset.rfl le_rfl (by omega) le_rfl le_rfl).union_right
      (b₂.mono Subset.rfl Subset.rfl (Nat.mul_le_mul_left _ h.lines) (by omega) le_rfl le_rfl)
  -- the costs
  have key : ∀ X : Finset (Site L), X ⊆ thicken (S₀ ∪ A.allFields exc ξ) l₀ → ConeCost (P.near X) W N logCost
      (costFactor κ k₀ k₁ a Cs * (κ₀ * (1 + b))) l₀ (A.D / 64) := fun X hX => by
    have a₁ : κ * G.s ≤ (κ + a + 1) * (l₀ + R) := Nat.mul_le_mul (by omega) (by omega)
    have a₂ : a * G.s ≤ (κ + a + 1) * l₀ := Nat.mul_le_mul (by omega) hsl
    have a₃ : 1 * G.s ≤ (κ + a + 1) * l₀ := Nat.mul_le_mul (by omega) hsl
    refine (coneCost_of_fewBalls (E := X) (a := κ + a + 1) (n₁ := k₁) (W := W) hN hR b₃ hP.cores_subset hX
      h.ends (by omega) (hRa.trans a₂) a₁ (by omega) (by omega) (by omega) (by omega)).mono_const ?_
    exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)
  exact ⟨lineScale hb hκ₀ h.cells hT hT' hsl hW,
    hS.isCut hP (lineConst_pos ρ₀).le (by linarith) (h.tight.walls hb hκ₀ h.cells hT hT'),
    key S₀ (subset_union_left.trans (subset_thicken _ _)), key E (hS.region_subset hP)⟩

/-- **Locality on the opened mesh** (Lemma 17). Let the evolved operator `Y` and the additional term `A₀` of
the Hamiltonian lie in a start `S₀` with the region `E`. Then up to the time `s ^ (1 / 3)` the evolution with
all terms and the evolution with the terms inside `E` differ by at most `‖Y‖ e^{-c s log s}`, before and after
the similarity by the gates. If all gates miss `E`, the similarity hardly changes the evolved operator, Eq.
(247). -/
theorem LineGates.locality (h : t.LineGates exc ξ I₁ I₂ F N κ k₀ k₁ a Cs κ₀ b) (hP : A.IsMeshHam exc ξ P)
    (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W) (hv : Real.log (#W + 2) ≤ G.s) (hS : t.Start exc ξ P I₁ S₀ E l₀)
    (hA : A₀.IsHermitian) (hAS : SupportedOn S₀ A₀) (hY : SupportedOn S₀ Y)
    (hτ : |τ| ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    ‖ginv N * (evo (P.total + A₀) τ Y - evo (P.ham E + A₀) τ Y) * gprod N‖ ≤
        ‖Y‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) ∧
      ‖evo (P.total + A₀) τ Y - evo (P.ham E + A₀) τ Y‖ ≤
        ‖Y‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) ∧
      ((∀ g ∈ N, Disjoint g.supp E) →
        ‖ginv N * evo (P.total + A₀) τ Y * gprod N - evo (P.total + A₀) τ Y‖ ≤
          2 * ‖Y‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s))) := by
  have hs0 := G.s_pos
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast hs0
  have hd := h.localData hP hv hS (Real.one_le_rpow hs1 (by norm_num)) le_rfl
  have h₁ := t.scales
  have h₂ := G.s_le_side 0
  have he := exp_neg_le (ρ₀ := ρ₀) hs0 (show G.s ≤ l₀ by have := hS.size; omega)
  have hY0 := norm_nonneg Y
  exact ⟨(hd.norm_conj_sub_le hW hA hAS hY hτ).trans (mul_le_mul_of_nonneg_left he hY0),
    (hd.norm_sub_le hW hA hAS hY hτ).trans (mul_le_mul_of_nonneg_left he hY0),
    fun hN => (hd.norm_conj_self_le hW hN hA hAS hY hτ).trans
      (mul_le_mul_of_nonneg_left he (by positivity))⟩

end Main

end SeamScales

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality

/-! ### The end regions of the lines -/

section Ends
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G}

open Classical in
/-- **The end regions of the given lines** in the opened disks. The index `(v, l)` stands for the designated
line `l` of the disk at `v`. The set is empty if the disk is not opened or if the line is not in `I₂`. -/
def lineEnds (t : SeamScales A) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
    (I₂ : Finset (Edg A.n × Fin 6)) (i : Vtx A.n × (Fin 4 × Fin 6)) : Finset (Site L) :=
  if i.1 ∉ exc ∧ (edgeAt i.1 i.2.1, i.2.2) ∈ I₂ then t.lineEnd ξ i.1 i.2 else ∅

/-- Every line has at most two end regions. -/
theorem card_lineEnds_le (t : SeamScales A) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
    (I₂ : Finset (Edg A.n × Fin 6)) : #{i | (t.lineEnds exc ξ I₂ i).Nonempty} ≤ 2 * #I₂ := by
  classical
  have h : ({i | (t.lineEnds exc ξ I₂ i).Nonempty} : Finset (Vtx A.n × (Fin 4 × Fin 6))) ⊆
      (I₂ ×ˢ (univ : Finset Bool)).image fun p =>
        if p.2 then (p.1.1.1, (out p.1.1.2, p.1.2)) else (tip p.1.1, (inn p.1.1.2, p.1.2)) := by
    rintro ⟨v, f, j⟩ hi
    have hi := (mem_filter_univ _).mp hi
    by_cases h : v ∉ exc ∧ (edgeAt v f, j) ∈ I₂
    · refine mem_image.mpr ?_
      rcases (edgeAt_eq_iff (v := v) (f := f) (e := edgeAt v f)).mp rfl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨((edgeAt v f, j), true), mem_product.mpr ⟨h.2, mem_univ _⟩, by
          simp only [if_true]; rw [← h₁, ← h₂]⟩
      · exact ⟨((edgeAt v f, j), false), mem_product.mpr ⟨h.2, mem_univ _⟩, by
          simp only [Bool.false_eq_true, if_false]; rw [← h₁, ← h₂]⟩
    · rw [lineEnds, if_neg h] at hi
      exact absurd hi not_nonempty_empty
  refine (card_le_card h).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm]

end Ends

/-! ### The starts for single terms -/

section Terms
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {S₀ E W Z : Finset (Site L)} {B : Type*} [Fintype B]
  {P : CoreHam L q ρ₀ b B} {I₁ : Finset (Vtx A.n × ℕ)} {I₂ : Finset (Edg A.n × Fin 6)} {l₀ n : ℕ}
  {v : Vtx A.n} {e e' : Edg A.n} {k : Fin A.K} {j : Fin 6} {μ : (A.dsk v).Mark} {x y : Site L}

/-- The set `Z` is farther than `3 lb` from the fields of all opened disks. -/
def Far (t : SeamScales A) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) (Z : Finset (Site L)) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ A.allFields exc ξ, 3 * t.lb < Site.dist x y

/-- **A term far from all fields is an ordinary start.** -/
theorem Start.of_far (hP : A.IsMeshHam exc ξ P) (hZ : DiamLE Z ρ₀) (h : t.Far exc ξ Z) :
    t.Start exc ξ P I₁ Z (thicken Z t.lb) t.lb :=
  .ordinary (hZ.mono (by have := t.scales; omega)) fun x hx y hy => h x hx y (hP.cores_subset hy)

/-- **The terms that cross a closed curve** are far from all fields. -/
theorem far_of_crossesBox (t : SeamScales A) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
    (hZ : DiamLE Z ρ₀) (hn : A.r + A.D / 4 ≤ n) (hn' : n ≤ A.r + 2 * A.D) (h : A.CrossesBox v n Z) :
    t.Far exc ξ Z := fun x hx y hy => by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  obtain ⟨v', -, a, hy⟩ := mem_allFields.mp hy
  have := le_dist_of_crossesBox hZ hn hn' h hx hy
  omega

/-- **The terms outside of the boxes** of the opened disks are far from all fields. These are for example the
terms that cross a line of an edge outside of the boxes, and all terms away from the disks. -/
theorem far_of_disjoint (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q)
    (h : ∀ v ∉ exc, Disjoint Z (A.dsk v).cbox) : t.Far exc ξ Z := fun x hx y hy => by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  obtain ⟨v, hv, a, hy⟩ := mem_allFields.mp hy
  have h₂ : A.D ≤ 4 * Site.dist y x :=
    dist_fld_of_notMem_cbox (fld_subset _ a hy) (disjoint_left.mp (h v hv) hx)
  rw [Site.dist_comm] at h₂
  omega

/-- **The terms above the end blocks** are far from all fields: they cross the line of a mark in an opened
disk, and all their sites are higher than `h₀`. -/
theorem far_of_elev (hZ : DiamLE Z ρ₀) (hK : A.Kept exc ξ Z) (hv : v ∉ exc) (hd : Z ⊆ (A.dsk v).disk)
    (hc : (A.dsk v).Crosses μ Z) (hh : ∀ x ∈ Z, (t.h₀ : ℤ) < (A.dsk v).elev (ξ v).σ μ x) :
    t.Far exc ξ Z := fun x hx y hy => by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have h₁ := t.scales
  obtain ⟨v', -, a, hy⟩ := mem_allFields.mp hy
  by_cases e₁ : v = v'
  · subst e₁
    have ho := (kept_iff_isOuter hv ⟨x, hx⟩ hd).mp hK
    have h₂ := (elev_bounds_disk hZ ho hd hc hx).1 a y hy
    have h₃ := hh x hx
    omega
  · have := dist_disk_disk e₁ (hd hx) (cbox_subset v' ((A.dsk v').fld_subset_cbox _ a hy))
    omega

/-- **The terms at the line of a mark in an opened disk** lie in the start of this line, or they are far from
all fields. The first case holds if some site has height at most `h₀`. -/
theorem low_or_far_of_crosses (hZ : DiamLE Z ρ₀) (hK : A.Kept exc ξ Z) (hv : v ∉ exc)
    (hd : Z ⊆ (A.dsk v).disk) (hc : (A.dsk v).Crosses μ Z) : Z ⊆ t.markStart ξ v μ ∨ t.Far exc ξ Z := by
  by_cases hlow : ∃ y ∈ Z, (A.dsk v).elev (ξ v).σ μ y ≤ t.h₀
  · obtain ⟨y, hy, hlow⟩ := hlow
    exact .inl (DiskData.subset_lineStart t.w_le hZ ((kept_iff_isOuter hv ⟨y, hy⟩ hd).mp hK) hd hc hy hlow)
  · push Not at hlow
    exact .inr (far_of_elev hZ hK hv hd hc hlow)

/-- **The terms at the line of a mark along an edge.** A kept term that crosses the line of a central mark,
anywhere on the mesh, lies in the start of this line in an opened disk at one end of the edge, or it is far
from all fields. There is no condition on the two ends of the edge. -/
theorem low_or_far_of_crossesMark (t : SeamScales A) (hk : A.Central k) (hZ : DiamLE Z ρ₀)
    (hK : A.Kept exc ξ Z) (hc : A.CrossesMark e k Z) :
    (∃ v ∉ exc, ∃ f, edgeAt v f = e ∧ Z ⊆ t.markStart ξ v (f, k)) ∨ t.Far exc ξ Z := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  by_cases hfar : t.Far exc ξ Z
  · exact .inr hfar
  left
  simp only [Far, not_forall, not_lt] at hfar
  obtain ⟨x, hx, y, hy, hxy⟩ := hfar
  obtain ⟨v, hv, a, hy⟩ := mem_allFields.mp hy
  obtain ⟨f, hf, hd, ho, hc⟩ := near_field_of_crossesMark hk hZ hK hc hv hx hy (by omega)
  have h₂ := (dist_rim_le_of_crosses hZ hd ho hc hx hy).1
  exact ⟨v, hv, f, hf, DiskData.subset_lineStart t.w_le hZ ho hd hc hx (by omega)⟩

/-- **The start of a term at the line of a mark.** -/
theorem exists_start_of_crossesMark (t : SeamScales A) (hP : A.IsMeshHam exc ξ P) (hk : A.Central k)
    (hZ : DiamLE Z ρ₀) (hK : A.Kept exc ξ Z) (hc : A.CrossesMark e k Z) : ∃ S₀ E l₀, Z ⊆ S₀ ∧
      t.Start exc ξ P I₁ S₀ E l₀ ∧ ((S₀ = Z ∧ E = thicken Z t.lb) ∨
        ∃ v ∉ exc, ∃ f, edgeAt v f = e ∧ S₀ = t.markStart ξ v (f, k) ∧ E = t.markEnd ξ v (f, k)) := by
  rcases low_or_far_of_crossesMark t hk hZ hK hc with ⟨v, hv, f, hf, h⟩ | h
  · exact ⟨_, _, _, h, .low hv (f, k), .inr ⟨v, hv, f, hf, rfl, rfl⟩⟩
  · exact ⟨_, _, _, Subset.rfl, .of_far hP hZ h, .inl ⟨rfl, rfl⟩⟩

/-- **A start in the middle of a corridor**, of any size, for gates along lines only. -/
theorem Start.of_middle (hS : S₀ ⊆ A.middle e) (hF : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ A.corr e)
    (hcore : ∀ i, P.core i ⊆ A.corr e) : t.Start exc ξ P ∅ S₀ (t.corrEnd P e S₀) (3 * t.h₀) :=
  .corridor ((hS.trans (A.middle_subset_innerCorr e)).trans (innerCorr_mono (Nat.sub_le _ _))) hF hcore
    (.inr fun i hi => absurd hi (notMem_empty i))

/-- A term in a corridor that meets the inner chambers does not leave them by more than one chamber. -/
theorem subset_innerCorr_of_meets {c : ℕ} (hd : DiamLE Z ρ₀) (hZ : Z ⊆ A.corr e)
    (h : ¬ Disjoint Z (A.innerCorr e c)) : Z ⊆ A.innerCorr e (c - 1) := fun x hx => by
  obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp h
  obtain ⟨-, h₁, h₂⟩ := mem_innerCorr.mp hy'
  have h₃ := chamber_le_add_one hd hZ hx hy
  have h₄ := chamber_le_add_one hd hZ hy hx
  have h₅ := (chamber_spec (hZ hx)).1
  exact mem_innerCorr.mpr ⟨hZ hx, by omega, by omega⟩

/-- A field in a corridor that meets the inner chambers lies in them. -/
theorem fld_subset_innerCorr_of_meets {c : ℕ} {σ : (A.dsk v).Choice} {a : (A.dsk v).Arc}
    (hc : (A.dsk v).fld σ a ⊆ A.corr e) (h : ¬ Disjoint ((A.dsk v).fld σ a) (A.innerCorr e c)) :
    (A.dsk v).fld σ a ⊆ A.innerCorr e c := fun x hx => by
  obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp h
  obtain ⟨-, h₁, h₂⟩ := mem_innerCorr.mp hy'
  have h₃ : A.chamber e x = A.chamber e y := by
    rcases exists_isEnd (hc hy) (cbox_subset v ((A.dsk v).fld_subset_cbox _ a hy)) with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h.chamber_eq (hc hx) (hc hy) hx hy, h.chamber_eq (hc hx) (hc hy) hx hy]
  exact mem_innerCorr.mpr ⟨hc hx, by omega, by omega⟩

/-- **A start in a corridor that is one term**, at any height, for gates along lines and curves. The term
meets the chambers `n / 8, …, n - n / 8 - 1`, and it can leave them. -/
theorem Start.of_corridor_term (hd : DiamLE Z ρ₀) (hZ : Z ⊆ A.corr e)
    (h : ¬ Disjoint Z (A.innerCorr e (A.numCh / 8)))
    (hF : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ A.corr e) (hcore : ∀ i, P.core i ⊆ A.corr e) :
    t.Start exc ξ P I₁ Z (t.corrEnd P e Z) (3 * t.h₀) :=
  .corridor (subset_innerCorr_of_meets hd hZ h) hF hcore (.inl (hd.mono (by have := t.scales; omega)))

/-- **A start in a corridor that is the support of a field**, for gates along lines only. -/
theorem Start.of_corridor_fld {σ : (A.dsk v).Choice} {a : (A.dsk v).Arc} (hc : (A.dsk v).fld σ a ⊆ A.corr e)
    (h : ¬ Disjoint ((A.dsk v).fld σ a) (A.innerCorr e (A.numCh / 8)))
    (hF : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ A.corr e) (hcore : ∀ i, P.core i ⊆ A.corr e) :
    t.Start exc ξ P ∅ ((A.dsk v).fld σ a) (t.corrEnd P e ((A.dsk v).fld σ a)) (3 * t.h₀) :=
  .corridor ((fld_subset_innerCorr_of_meets hc h).trans (innerCorr_mono (Nat.sub_le _ _))) hF hcore
    (.inr fun i hi => absurd hi (notMem_empty i))

/-- **The designated lines miss the region of a start in a corridor.** The strips contain the zones of all
lines by `lineZone_subset_strip`. -/
theorem disjoint_strip_innerCorr (e e' : Edg A.n) (j : Fin 6) :
    Disjoint (A.strip e' j (A.D₁ / 50)) (A.innerCorr e (A.numCh / 16)) := by
  have h₀ := A.toDiskLengths.scales
  refine disjoint_left.mpr fun p hp hp' => ?_
  have hpc := innerCorr_subset e _ hp'
  by_cases he : e' = e
  · subst he
    have p₁ := (mem_markStrip.mp hp).2.1
    rw [← linePos_eq] at p₁
    obtain ⟨-, h₂, h₃⟩ := mem_innerCorr.mp hp'
    have h₄ := tr_of_notMem_terminals hpc (Nat.div_le_self A.numCh 16) fun h => by
      have := (mem_terminals.mp h).2; omega
    obtain ⟨n₁, n₂, n₃⟩ := A.numCh_bounds
    have h₅ : A.u * A.numCh ≤ A.u * (16 * (A.numCh / 16) + 15) := Nat.mul_le_mul_left _ (by omega)
    have h₆ : A.u * (16 * (A.numCh / 16) + 15) = 16 * (A.u * (A.numCh / 16)) + 15 * A.u := by ring
    have h₇ : (A.u : ℤ) * ((A.numCh / 16 : ℕ) : ℤ) = ((A.u * (A.numCh / 16) : ℕ) : ℤ) := by push_cast; rfl
    rw [h₇] at h₄
    have hl := linePos_near_cut e' j
    omega
  · exact disjoint_left.mp (disjoint_corr he) (mem_union_right _ (strip_subset_band (by omega) hp))
      (mem_union_left _ hpc)

/-- **Terms away from the boxes are kept if all disks are opened.** With `exc = ∅` and any configuration the
locality theorem applies to the original Hamiltonian in the bands around the disks, where there are no fields.
-/
theorem kept_empty_of_disjoint (ξ : ∀ v, Cfg (A.dsk v) q) (h : ∀ v, Disjoint Z (A.dsk v).cbox) :
    A.Kept ∅ ξ Z := ⟨fun v _ => .inl (h v), fun v hv => absurd hv (notMem_empty v)⟩

/-- The terms that cross a closed curve outside of the curve `c` do not meet the boxes. -/
theorem disjoint_cbox_of_crossesBox (hZ : DiamLE Z ρ₀) (hn : A.r + A.D / 2 + A.u ≤ n)
    (hn' : n ≤ A.r + 2 * A.D) (h : A.CrossesBox v n Z) (v' : Vtx A.n) : Disjoint Z (A.dsk v').cbox :=
  disjoint_left.mpr fun x hx hx' => by
    have h₀ := A.toDiskLengths.scales
    obtain ⟨h₁, h₂⟩ := rho_of_cross_box hZ h hx
    have h₃ : (A.dsk v').rho x ≤ A.r + A.D / 2 + 2 * G.side 0 + 2 := rho_le_of_mem_cbox hx'
    have e : v = v' := vtx_unique (x := x) (by omega) (by omega)
    subst e
    omega

end Terms

/-! ### Locality for single terms -/

section Locality
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {S₀ E W Z : Finset (Site L)} {B : Type*} [Fintype B]
  {P : CoreHam L q ρ₀ b B} {I₁ : Finset (Vtx A.n × ℕ)} {I₂ : Finset (Edg A.n × Fin 6)} {l₀ : ℕ} {J : Type*}
  [Fintype J] {F : J → Finset (Site L)} {N : List (Gate (Site L) q)} {κ k₀ k₁ a Cs : ℕ} {κ₀ T τ : ℝ}

/-- **Locality for one term.** The term `H.term Z` with support in a start evolves, and it is also present in
the Hamiltonian with an additional coefficient `w`. -/
theorem LineGates.locality_term (h : t.LineGates exc ξ I₁ I₂ F N κ k₀ k₁ a Cs κ₀ b) (hP : A.IsMeshHam exc ξ P)
    (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W) (hv : Real.log (#W + 2) ≤ G.s) (hS : t.Start exc ξ P I₁ S₀ E l₀)
    (hZ : Z ⊆ S₀) (w : ℝ) (hτ : |τ| ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    ‖ginv N * (evo (P.total + (w : ℂ) • P.H.term Z) τ (P.H.term Z) -
        evo (P.ham E + (w : ℂ) • P.H.term Z) τ (P.H.term Z)) * gprod N‖ ≤
        ‖P.H.term Z‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) ∧
      ‖evo (P.total + (w : ℂ) • P.H.term Z) τ (P.H.term Z) -
          evo (P.ham E + (w : ℂ) • P.H.term Z) τ (P.H.term Z)‖ ≤
        ‖P.H.term Z‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) ∧
      ((∀ g ∈ N, Disjoint g.supp E) →
        ‖ginv N * evo (P.total + (w : ℂ) • P.H.term Z) τ (P.H.term Z) * gprod N -
            evo (P.total + (w : ℂ) • P.H.term Z) τ (P.H.term Z)‖ ≤
          2 * ‖P.H.term Z‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s))) := by
  have h₁ := (P.H.support Z).mono hZ
  refine h.locality hP hW hv hS ?_ (h₁.smul _) h₁ hτ
  rw [IsHermitian, conjTranspose_smul, (P.H.hermitian Z).eq, Complex.star_def, Complex.conj_ofReal]

/-- **The data for Proposition 10** (`CoreHam.QuietData`) for a term with support in a start, if all gates
miss the region of the start. The time in `QuietData` is doubled, so `T = s ^ (1 / 4)` is allowed as well as
`2 T ≤ s ^ (1 / 4)`. -/
def LineGates.quietData (h : t.LineGates exc ξ I₁ I₂ F N κ k₀ k₁ a Cs κ₀ b) (hP : A.IsMeshHam exc ξ P)
    (hv : Real.log (#W + 2) ≤ G.s) (hS : t.Start exc ξ P I₁ S₀ E l₀) (hZ : Z ⊆ S₀)
    (hN : ∀ g ∈ N, Disjoint g.supp E) (hT : 1 ≤ 2 * T) (hT' : 2 * T ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    P.QuietData W N T Z l₀ :=
  (h.localData hP hv hS hT hT').quietData hZ hN

end Locality

end SeamScales

/-! ### Few balls along the lines -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality

section Balls
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {S₀ E : Finset (Site L)} {B : Type*} [Fintype B]
  {P : CoreHam L q ρ₀ b B} {I₁ : Finset (Vtx A.n × ℕ)} {I₂ : Finset (Edg A.n × Fin 6)}
  {κ κ' c l₀ l₀' l₁ T : ℕ} {v : Vtx A.n}

/-- **Few balls** for the sites near the curves and lines, as seen from a start and from all fields. -/
theorem Start.fewBalls_lineSites (h : t.Start exc ξ P I₁ S₀ E l₀)
    (hI₁ : ∀ i ∈ I₁, A.r + A.D / 4 ≤ i.2 ∧ i.2 ≤ A.r + 2 * A.D) (hl₀ : l₀ ≤ l₀')
    (hw : ρ₀ + A.w + 1 ≤ (c + 1) * l₀') (hκ : κ * G.s ≤ κ' * l₀') (hl₁ : 16 * (l₁ + κ * G.s) ≤ A.D) :
    FewBalls (A.lineSites exc ξ I₁ I₂ κ) (S₀ ∪ A.allFields exc ξ) (1 + 2 * #I₂)
      (2 * (c + 2) * (κ' + 1) + κ') l₀' l₁ :=
  (((h.fewBalls hl₀ hl₁).mono Subset.rfl Subset.rfl le_rfl (by omega) le_rfl le_rfl).union_right
    (fewBalls_allFields hI₁ hw (by omega))).thicken_left hκ le_rfl

/-- **Few balls at an end region.** The sites near the curves and lines that come close to the end region of a
mark line lie in boundedly many balls. This is the hypothesis of `Tame.withEnds` and `Tame.extendEnds`. -/
theorem inBalls_markEnd (t : SeamScales A) (hv : v ∉ exc) (μ : (A.dsk v).Mark)
    (hI₁ : ∀ i ∈ I₁, A.r + A.D / 4 ≤ i.2 ∧ i.2 ≤ A.r + 2 * A.D)
    (hκ : κ * G.s ≤ κ' * (3 * t.h₀)) (hT : 16 * (3 * t.h₀ + T + κ * G.s) ≤ A.D) :
    InBalls (A.lineSites exc ξ I₁ I₂ κ ∩ thicken (t.markEnd ξ v μ) T) (1 + 2 * #I₂)
      ((6 * (κ' + 1) + κ') * (3 * t.h₀ + T)) := by
  have hw : ρ₀ ≤ A.w := A.range_le
  have hw1 : 1 ≤ A.w := A.one_le_w
  have hwh := t.w_le
  have b₁ : FewBalls ((A.crossTerms exc ξ I₁ I₂).biUnion id) (t.markStart ξ v μ) 1 6 (3 * t.h₀)
      (3 * t.h₀ + T + κ * G.s) :=
    (FewBalls.of_diamLE (C := 1) ((t.diamLE_markStart ξ v μ).mono (by omega)) _ _).mono Subset.rfl Subset.rfl
      le_rfl (by omega) le_rfl le_rfl
  have b₂ := fewBalls_allFields (I₂ := I₂) (exc := exc) (ξ := ξ) (c := 2) (l₀ := 3 * t.h₀)
    (l₁ := 3 * t.h₀ + T + κ * G.s) hI₁ (by omega) (by omega)
  refine ((b₁.union_right b₂).thicken_left (l₁' := 3 * t.h₀ + T) hκ le_rfl).inBalls_end (h := 3 * t.h₀)
    (fun x hx => ?_) (by omega) le_rfl
  rcases mem_union.mp (mem_lineEnd.mp hx).2.1 with h₁ | h₁
  · exact thicken_mono subset_union_left le_rfl h₁
  · refine thicken_mono (fun y hy => mem_union_right _ ?_) le_rfl h₁
    exact mem_biUnion.mpr ⟨v, mem_compl.mpr hv, hy⟩

end Balls

end SeamScales

/-! ### The errors of the seams -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality

section Seams
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {W Z : Finset (Site L)}
  {I₁ : Finset (Vtx A.n × ℕ)} {I₂ : Finset (Edg A.n × Fin 6)} {J : Type*} [Fintype J]
  {F : J → Finset (Site L)}
  {N m : List (Gate (Site L) q)} {κ k₀ k₁ a Cs : ℕ} {κ₀ τ w : ℝ} {k : (t.seams exc ξ).full.Ops q}

/-- **Every seam has a start**, and the region of the seam is the region of this start. -/
theorem exists_start_of_mem_seams {B : Type*} [Fintype B] {P : CoreHam L q ρ₀ b B} (hP : A.IsMeshHam exc ξ P)
    (hZ : Z ∈ (t.seams exc ξ).seams) :
    ∃ S₀ l₀, Z ⊆ S₀ ∧ t.Start exc ξ P I₁ S₀ (t.region exc ξ Z) l₀ := by
  have hd := (G.mem_order.mp (mem_seams.mp hZ).1).2
  by_cases hl : t.IsLower exc ξ Z
  · obtain ⟨v, hv, l, h⟩ := hl
    rw [region_of_lower hd hv h]
    exact ⟨_, _, h.subset_lineStart t.w_le hd, .low hv ((A.dsk v).line l)⟩
  · rw [region_of_not_lower hl]
    refine ⟨Z, _, Subset.rfl, .of_far hP hd fun x hx y hy => ?_⟩
    obtain ⟨v, -, a, hy⟩ := mem_allFields.mp hy
    exact dist_fld_of_mem_seams hZ hl hx hy

/-- **The errors of the seams.** Let the operators `k` be those of the replaced amplitude, possibly after cuts
or in a part of the amplitude, with all supports in `W`. Then for every seam the exact and the restricted
evolution of the seam differ by at most `‖k Z‖ e^{-c s log s}`, before and after the similarity by a list of
gates along curves and lines. -/
theorem LineGates.norm_evoDiff_le (h : t.LineGates exc ξ I₁ I₂ F N κ k₀ k₁ a Cs κ₀ b)
    (hk : ∀ Y, k Y ≠ 0 → k Y = A.kop H exc ξ Y) (hW : ∀ Y, k Y ≠ 0 → Y ⊆ W) (hv : Real.log (#W + 2) ≤ G.s)
    (hZ : Z ∈ ((t.seams exc ξ).patch k).order) (w : ℝ) (hτ : |τ| ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    ‖ginv N * ((t.seams exc ξ).patch k).evoDiff Z w τ * gprod N‖ ≤
        ‖k Z‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) ∧
      ‖((t.seams exc ξ).patch k).evoDiff Z w τ‖ ≤
        ‖k Z‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) := by
  classical
  set Pw := (t.seams exc ξ).patch k with hPw
  by_cases h0 : k Z = 0
  · have e : Pw.evoDiff Z w τ = 0 := Pw.evoDiff_of_zero h0 w τ
    rw [e, h0, Matrix.mul_zero, Matrix.zero_mul, norm_zero, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hP, e₁, e₂⟩ := isMeshHam_ofAtoms (A := A) (H := H) (exc := exc) (ξ := ξ) (σ := Pw.toSchedule)
    (k := Pw.k) (I := Pw.before Z) (fun _ => rfl) fun Y _ hY => hk Y hY
  obtain ⟨S₀, l₀, hZS, hS⟩ := exists_start_of_mem_seams (I₁ := I₁) hP hZ
  have hY : SupportedOn S₀ (Pw.k Z) := (k.supp Z).mono hZS
  have hA : ((w : ℂ) • Pw.k Z).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (Pw.k.herm Z).eq, Complex.star_def, Complex.conj_ofReal]
  have h₁ := h.locality hP (CoreHam.ofAtoms_region fun Y _ hY => hW Y hY) hv hS hA (hY.smul _) hY hτ
  rw [e₁, e₂] at h₁
  exact ⟨h₁.1, h₁.2.1⟩

/-- **The errors of the seams after the similarity by the tail of the seams**, the hypothesis of
`Patchwork.norm_right_error_le`, `norm_left_error_le` and `norm_right_error_adjoint_le`. The list consists of
the restricted suffix at the seam `Z` and of a further list `m`. -/
theorem LineGates.norm_pull_evoDiff_le {ν : ℝ → ℂ} (hν : RapidKernel ν)
    (h : t.LineGates exc ξ I₁ I₂ F (((t.seams exc ξ).patch k).tail hν Z w ++ m) κ k₀ k₁ a Cs κ₀ b)
    (hk : ∀ Y, k Y ≠ 0 → k Y = A.kop H exc ξ Y) (hW : ∀ Y, k Y ≠ 0 → Y ⊆ W) (hv : Real.log (#W + 2) ≤ G.s)
    (hZ : Z ∈ ((t.seams exc ξ).patch k).order) (hτ : |τ| ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    ‖((t.seams exc ξ).patch k).pull hν (gprod m) (ginv m) Z w (((t.seams exc ξ).patch k).evoDiff Z w τ)‖ ≤
      ‖k Z‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) := by
  rw [Patchwork.pull_gprod]
  exact (h.norm_evoDiff_le hk hW hv hZ w hτ).1

end Seams

/-! ### The middle of a corridor -/

section Middle
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {S₀ : Finset (Site L)}
  {I₂ : Finset (Edg A.n × Fin 6)} {J : Type*} [Fintype J] {F : J → Finset (Site L)}
  {N : List (Gate (Site L) q)} {κ k₀ k₁ a Cs : ℕ} {κ₀ τ : ℝ} {e : Edg A.n} {X : Op (Site L) q}
  {σ : Schedule (Site L) (Finset (Site L))} {k : σ.Ops q} {I : Finset (Finset (Site L))}

/-- **Quiet evolutions in the middle of a corridor**, for the relative order at the corridor. The Hamiltonian
is a sum of operators `kop` with supports in the corridor, for instance all of them. An operator `X` on the
inner chambers, of any size, evolves in the corridor without the outer sixteenths of the chambers. So the
similarity by gates along designated lines that miss this region hardly changes the evolved operator. -/
theorem LineGates.corridor_quiet (h : t.LineGates exc ξ ∅ I₂ F N κ k₀ k₁ a Cs κ₀ b) (hσ : ∀ Z, σ.S Z = Z)
    (hk : ∀ Z ∈ I, k Z ≠ 0 → k Z = A.kop H exc ξ Z) (hI : ∀ Z ∈ I, k Z ≠ 0 → Z ⊆ A.corr e)
    (hv : Real.log (#(A.corr e) + 2) ≤ G.s) (hS : S₀ ⊆ A.innerCorr e (A.numCh / 8 - 1))
    (hX : SupportedOn S₀ X)
    (hN : ∀ g ∈ N, Disjoint g.supp (A.innerCorr e (A.numCh / 16))) (hτ : |τ| ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    ‖ginv N * evo (∑ Z ∈ I, k Z) τ X * gprod N - evo (∑ Z ∈ I, k Z) τ X‖ ≤
      2 * ‖X‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) := by
  classical
  obtain ⟨hP, e₁, -⟩ := isMeshHam_ofAtoms (σ := σ) hσ hk
  have hW : ∀ Z ∈ (CoreHam.ofAtoms H k I fun Z => DiamLE Z ρ₀).F,
      (CoreHam.ofAtoms H k I fun Z => DiamLE Z ρ₀).H.term Z ≠ 0 → Z ⊆ A.corr e :=
    CoreHam.ofAtoms_region fun Z hZ h0 => by rw [hσ]; exact hI Z hZ h0
  have hcore : ∀ i, (CoreHam.ofAtoms H k I fun Z => DiamLE Z ρ₀).core i ⊆ A.corr e := fun i => by
    obtain ⟨h₁, -, h₂⟩ := mem_filter.mp i.2
    change σ.S i.1 ⊆ _
    rw [hσ]
    exact hI _ h₁ h₂
  have h₁ := (h.locality hP hW hv (.corridor hS hW hcore (.inr fun i hi => absurd hi (notMem_empty i)))
    isHermitian_zero (supportedOn_zero S₀) hX hτ).2.2 fun g hg =>
      disjoint_of_subset_right inter_subset_left (hN g hg)
  rwa [add_zero, e₁] at h₁

end Middle

/-! ### Similarities by the suffix of a patchwork -/

section Pull
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {S₀ E W : Finset (Site L)} {B : Type*} [Fintype B]
  {P : CoreHam L q ρ₀ b B} {I₁ : Finset (Vtx A.n × ℕ)} {I₂ : Finset (Edg A.n × Fin 6)} {l₀ : ℕ} {J : Type*}
  [Fintype J] {F : J → Finset (Site L)} {m : List (Gate (Site L) q)} {κ k₀ k₁ a Cs : ℕ} {κ₀ τ w : ℝ}
  {A₀ Y : Op (Site L) q} {ι : Type*} [DecidableEq ι] {c : ι}

/-- **Locality after the similarity of a regular amplitude**, for any patchwork and any start. -/
theorem LineGates.norm_pull_sub_le (Pw : Patchwork (Site L) q ι) {ν : ℝ → ℂ} (hν : RapidKernel ν)
    (h : t.LineGates exc ξ I₁ I₂ F (Pw.tail hν c w ++ m) κ k₀ k₁ a Cs κ₀ b) (hP : A.IsMeshHam exc ξ P)
    (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W) (hv : Real.log (#W + 2) ≤ G.s) (hS : t.Start exc ξ P I₁ S₀ E l₀)
    (hA : A₀.IsHermitian) (hAS : SupportedOn S₀ A₀) (hY : SupportedOn S₀ Y)
    (hτ : |τ| ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    ‖Pw.pull hν (gprod m) (ginv m) c w (evo (P.total + A₀) τ Y - evo (P.ham E + A₀) τ Y)‖ ≤
      ‖Y‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) := by
  rw [Patchwork.pull_gprod]
  exact (h.locality hP hW hv hS hA hAS hY hτ).1

end Pull

end SeamScales

/-- **The tame list of a suffix followed by a list.** If the steps of the patchwork and the list `m` are tame
with the same end regions, so is the list for `Patchwork.pull`. -/
theorem MeshLocality.tameList_tail_append {L q : ℕ} [NeZero L] {J ι : Type*} [DecidableEq ι]
    {γ : Finset (Site L)} {F : J → Finset (Site L)} {Pw : Patchwork (Site L) q ι} {Tm s R R' : ℕ} {K K' w : ℝ}
    {m : List (Gate (Site L) q)} {c : ι}
    (h : Tame γ F Tm s Pw.Ω (fun a => flowConst * ‖Pw.k a‖) Pw.order R K) (h' : TameList γ F Tm s m R' K')
    (hF : EndsApart F (R + R')) {ν : ℝ → ℂ} (hν : RapidKernel ν) (hc : c ∈ Pw.order)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : TameList γ F Tm s (Pw.tail hν c w ++ m) (R + R') (K + K') :=
  ((h.patchwork hν).2.2 c hc w hw).append h' hF

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality

/-! ### The terms at the edges of the narrow bands -/

section Bands
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {W Z : Finset (Site L)} {B : Type*} [Fintype B]
  {P : CoreHam L q ρ₀ b B} {I₁ : Finset (Vtx A.n × ℕ)} {I₂ : Finset (Edg A.n × Fin 6)} {J : Type*} [Fintype J]
  {F : J → Finset (Site L)} {N : List (Gate (Site L) q)} {κ k₀ k₁ a Cs n : ℕ} {κ₀ T : ℝ} {v : Vtx A.n}
  {e : Edg A.n} {k : Fin A.K}

/-- **The data for Proposition 10 at the bands around the disks**: for a term that crosses a closed curve. The
gates have to miss the ball of radius `lb` about the term. -/
def LineGates.quietData_of_crossesBox (h : t.LineGates exc ξ I₁ I₂ F N κ k₀ k₁ a Cs κ₀ b)
    (hP : A.IsMeshHam exc ξ P) (hv : Real.log (#W + 2) ≤ G.s) (hZ : DiamLE Z ρ₀) (hn : A.r + A.D / 4 ≤ n)
    (hn' : n ≤ A.r + 2 * A.D) (hc : A.CrossesBox v n Z) (hN : ∀ g ∈ N, Disjoint g.supp (thicken Z t.lb))
    (hT : 1 ≤ 2 * T) (hT' : 2 * T ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) : P.QuietData W N T Z t.lb :=
  h.quietData hP hv (.of_far hP hZ (far_of_crossesBox t exc ξ hZ hn hn' hc)) Subset.rfl hN hT hT'

/-- **The data for Proposition 10 at the bands along the edges**: for a kept term that crosses the line of a
central mark of an edge between two opened disks. The gates have to miss the strip of width `D₁ / 50` about
this line. For the edges of the narrow bands and the zones of the designated lines this is
`disjoint_edge_lineZone`. -/
theorem LineGates.exists_quietData_of_crossesMark (h : t.LineGates exc ξ I₁ I₂ F N κ k₀ k₁ a Cs κ₀ b)
    (hP : A.IsMeshHam exc ξ P) (hv : Real.log (#W + 2) ≤ G.s) (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc)
    (hk : A.Central k) (hZ : Z ∈ A.mcut exc ξ e k)
    (hN : ∀ g ∈ N, Disjoint g.supp (A.markStrip e k (A.D₁ / 50))) (hT : 1 ≤ 2 * T)
    (hT' : 2 * T ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    ∃ l₀, G.s ≤ l₀ ∧ Nonempty (P.QuietData W N T Z l₀) := by
  have h₃ := t.scales
  have h₄ := G.s_le_side 0
  obtain ⟨hd, hK, hc⟩ := mem_mcut.mp hZ
  obtain ⟨S₀, E, l₀, hZS, hS, hE⟩ := exists_start_of_crossesMark (I₁ := I₁) t hP hk hd hK hc
  have hE : E ⊆ A.markStrip e k (A.D₁ / 50) := by
    rcases hE with ⟨-, rfl⟩ | ⟨v, -, f, rfl, -, rfl⟩
    · exact t.ball_subset_markStrip h₁ h₂ hk hZ
    · exact t.markEnd_subset_markStrip ξ hk v f
  have hl := hS.size
  exact ⟨l₀, by omega, ⟨h.quietData hP hv hS hZS (fun g hg => disjoint_of_subset_right hE (hN g hg)) hT hT'⟩⟩

end Bands

/-! ### The theorem with constants -/

/-- **Locality on the opened mesh, with constants.** This is `LineGates.locality` with all hypotheses written
out. The rate `c` depends only on the range `ρ₀`. The condition on the cells is `log s ≥ C₀ (1 + b)`, and `C₀`
depends on the range, on the number `k₀` of lines and `k₁` of end regions, and on the constants `κ, a, κ₀` of
the list and `Cs` of the parameters `t`. -/
theorem exists_mesh_locality (ρ₀ : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (κ k₀ k₁ a Cs : ℕ) {κ₀ : ℝ}, 0 ≤ κ₀ →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {L q : ℕ} [NeZero L] {b : ℝ} {G : Scales L ρ₀} {A : MeshData G} (t : SeamScales A)
      {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {B : Type*} [Fintype B] {P : CoreHam L q ρ₀ b B}
      {W S₀ E : Finset (Site L)} {I₁ : Finset (Vtx A.n × ℕ)} {I₂ : Finset (Edg A.n × Fin 6)} {J : Type*}
      [Fintype J] {F : J → Finset (Site L)} {N : List (Gate (Site L) q)} {Tm R l₀ : ℕ} {K τ : ℝ}
      {A₀ Y : Op (Site L) q},
      C₀ * (1 + b) ≤ Real.log G.s → t.h₀ ≤ Cs * G.s → G.s ^ 5 ≤ Cs * t.kw → A.IsMeshHam exc ξ P →
      (∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W) → Real.log (#W + 2) ≤ G.s →
      (∀ i ∈ I₁, A.r + A.D / 4 ≤ i.2 ∧ i.2 ≤ A.r + 2 * A.D) → #I₂ ≤ k₀ → #{j | (F j).Nonempty} ≤ k₁ →
      TameList (A.lineSites exc ξ I₁ I₂ κ) F Tm G.s N R K → R ≤ Tm → R ≤ a * G.s → K ≤ κ₀ * (1 + b) →
      t.Start exc ξ P I₁ S₀ E l₀ → A₀.IsHermitian → SupportedOn S₀ A₀ → SupportedOn S₀ Y →
      |τ| ≤ (G.s : ℝ) ^ (1 / 4 : ℝ) →
      ‖ginv N * (evo (P.total + A₀) τ Y - evo (P.ham E + A₀) τ Y) * gprod N‖ ≤
          ‖Y‖ * Real.exp (-(c * G.s * Real.log G.s)) ∧
        ‖evo (P.total + A₀) τ Y - evo (P.ham E + A₀) τ Y‖ ≤ ‖Y‖ * Real.exp (-(c * G.s * Real.log G.s)) ∧
        ((∀ g ∈ N, Disjoint g.supp E) →
          ‖ginv N * evo (P.total + A₀) τ Y * gprod N - evo (P.total + A₀) τ Y‖ ≤
            2 * ‖Y‖ * Real.exp (-(c * G.s * Real.log G.s))) := by
  refine ⟨lineRate ρ₀, lineRate_pos ρ₀, fun κ k₀ k₁ a Cs κ₀ hκ₀ =>
    ⟨cellConst ρ₀ κ k₀ k₁ a Cs κ₀, one_le_cellConst ρ₀ κ k₀ k₁ a Cs hκ₀, ?_⟩⟩
  intro L q _ b G A t exc ξ B _ P W S₀ E I₁ I₂ J _ F N Tm R l₀ K τ A₀ Y hs hh hk hP hW hv hI₁ hI₂ hF hN hR hRa
    hK hS hA hAS hY hτ
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  exact LineGates.locality ⟨⟨hh, hk⟩, hs, hI₁, hI₂, hF, hκ₀, Tm, R, K, hN, hR, hRa, hK⟩ hP hW hv hS hA hAS hY
    (hτ.trans (Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)))

/-- **The lengths of `MeshScales.lean` satisfy the numerical conditions.** -/
theorem exists_tight_of_lengths {L ρ₀ : ℕ} {G : Scales L ρ₀} (K : LengthConsts) {y : ℝ} (h : K.Good y G.s ρ₀)
    (hM : G.M = 10000) (hL : 100 * K.ringRadius y G.s ≤ L) {A : MeshData G}
    (hA : A.toDiskLengths = K.diskLengths y G h hM hL) {c₁ c₂ : ℕ} (h₁ : 1 ≤ c₁) (h₁' : c₁ ≤ 1000)
    (h₂ : 8 ≤ c₂) (hs : 2000000 ≤ G.s) (hs' : c₁ * c₂ ≤ G.s) :
    ∃ t : SeamScales A, t.lb = c₁ * G.side 0 ∧ t.h₀ = c₂ * (c₁ * G.side 0) ∧ t.kw = G.s ^ 5 ∧
      t.Tight (10000 * (c₁ * c₂)) := by
  obtain ⟨t, t₁, t₂, t₃⟩ := exists_of_lengths K h hM hL hA h₁ h₁' h₂ hs hs'
  have hside : G.side 0 ≤ 10000 * G.s := by
    have := G.side_lt (Nat.zero_le G.p)
    rw [G.len_zero, hM] at this
    omega
  refine ⟨t, t₁, t₂, t₃, ⟨?_, ?_⟩⟩
  · rw [t₂]
    calc c₂ * (c₁ * G.side 0) = c₁ * c₂ * G.side 0 := by ring
      _ ≤ c₁ * c₂ * (10000 * G.s) := Nat.mul_le_mul_left _ hside
      _ = _ := by ring
  · rw [t₃]
    exact Nat.le_mul_of_pos_left _ (by positivity)

end SeamScales

end GibbsDepth
