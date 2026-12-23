import GibbsDepth.CircuitStepAux

/-!
# One change of scale with circuits
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open LengthSteps WordPhase Blocks DataRepair

namespace CircuitStep

/-! ### Branches that are ready for the repair -/

section Ready
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- **The ideal data of a branch with the frame `us`**: ideal unitary layers `vs` of diameter at most `d` and defects
`ds` of diameter at most `ρ` and size at most `δ`, with the property `range` of `IdealBranch`. -/
def IdealData (k d ρ : ℕ) (δ : ℝ) (w : Word (Site L) q) (us : List (List (Gate (Site L) q))) : Prop :=
  ∃ vs ds : List (List (Gate (Site L) q)), Layered k d vs ∧ (∀ g ∈ vs.flatten, g.IsUnitary) ∧ Layered k ρ ds ∧
    (∀ g ∈ ds.flatten, g.size ≤ δ) ∧ ∀ (J : Finset (Site L)) (v : Word (Site L) q → ℂ), RightOn w J v →
      ∃ v' : Word (Site L) q → ℂ, RightOn w (univ.filter fun y => nbhd {y} ρ ⊆ J) v' ∧
        gprod us.flatten *ᵥ v = gprod ds.flatten *ᵥ (gprod vs.flatten *ᵥ v')

/-- **A branch that is ready for the repair.** `B` is a positive combination of operators `ϱ z`, and a product `Ds z` of
tiny local gates changes `ϱ z` into a branch of the output format: weak gates `ws z` with exact data, frame gates `us z`
with exact circuits, an input with maximally mixed spins on `R z`, and the ideal data. -/
def ReadyBranch (k d ρ r : ℕ) (η δ : ℝ) (Cr F D T : ℕ) (B : Op (Site L) q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (ϱ : Z → Op (Site L) q) (Ds : Z → List (Gate (Site L) q))
    (ws us : Z → List (List (Gate (Site L) q))) (R : Z → Finset (Site L)),
    (∀ z, 0 ≤ c z) ∧ B = ∑ z, (c z : ℂ) • ϱ z ∧
    (∀ z, WeakProduct (Cr * ρ) (ρ ^ 4) (Real.exp (-(ρ : ℝ) ^ 14)) (Ds z) ∧
      gprod (Ds z) * ϱ z * (gprod (Ds z))ᴴ =
        gprod ((ws z).flatten ++ (us z).flatten) * inputDens (fun _ => 0) (R z) *
          (gprod ((ws z).flatten ++ (us z).flatten))ᴴ) ∧
    (∀ z, Layered k d (ws z) ∧ ∀ g ∈ (ws z).flatten, g.size ≤ η ∧ ExactData F T η g) ∧
    (∀ z, FrameGates k ρ F D (us z)) ∧ (∀ z x, ∃ y ∈ R z, Site.dist x y ≤ r) ∧
    ∀ z (w' : Word (Site L) q), (∀ x, x ∉ R z → w' x = 0) → IdealData k d ρ δ w' (us z)

/-- **The repair of all branches.** If all branches are ready, Lemma 35 with exact data gives the output format of one
change of scale: the repair gates act last, and all diameters are at most `6 Cr ρ`. -/
theorem scaleResolutionI_of_ready (hq : 2 ≤ q) {A : Op (Site L) q} {Z : Type} [Fintype Z] {γ : Z → ℝ}
    {B : Z → Op (Site L) q} {k K X ρ r Cr F D T TH : ℕ} {η c δ : ℝ} (hF : 1 ≤ F) (hγ : ∀ z, 0 ≤ γ z)
    (hA : A = ∑ z, (γ z : ℂ) • B z) (hB : ∀ z, ReadyBranch k (K * X) ρ r η δ Cr F D T (B z))
    (hrep : ∀ {κ : Type} [Fintype κ] {c : κ → ℝ} {ϱ : κ → Op (Site L) q} {D : κ → List (Gate (Site L) q)},
      (∀ z, WeakProduct (Cr * ρ) (ρ ^ 4) (Real.exp (-(ρ : ℝ) ^ 14)) (D z)) → A = ∑ z, (c z : ℂ) • ϱ z →
      ∃ (Y : Type) (_ : Fintype Y) (w : κ → Y → ℝ) (Hs : Y → List (List (Gate (Site L) q))),
        (∀ z y, 0 < w z y) ∧
        A = ∑ z, ∑ y, ((c z * w z y : ℝ) : ℂ) •
          (gprod (Hs y).flatten * (gprod (D z) * ϱ z * (gprod (D z))ᴴ) * (gprod (Hs y).flatten)ᴴ) ∧
        ∀ y, Layered 442 (6 * (Cr * ρ)) (Hs y) ∧ ∀ g ∈ (Hs y).flatten,
          g.size ≤ Real.exp (-(ρ : ℝ) ^ 2) ∧ ExactData F TH (Real.exp (-(ρ : ℝ) ^ 2)) g)
    (hCr : 1 ≤ Cr) (hK : K * X ≤ 6 * (Cr * ρ)) (hTH : TH + 1 ≤ T) (h1 : Real.exp (-(ρ : ℝ) ^ 2) ≤ η)
    (h2 : Real.exp (-(ρ : ℝ) ^ 2) ≤ Real.exp (-(c * ((6 * (Cr * ρ) : ℕ) * Real.log (6 * (Cr * ρ) : ℕ)))))
    (h3 : δ ≤ Real.exp (-(c * ((6 * (Cr * ρ) : ℕ) * Real.log (6 * (Cr * ρ) : ℕ))))) :
    ScaleResolutionI (442 + k) K (6 * (Cr * ρ)) r X η c F D T A := by
  choose Zz hZz cz ϱz Dz wz uz Rz hc hBsum hD hw hu hR hI using hB
  have hρ : ρ ≤ 6 * (Cr * ρ) := by nlinarith
  obtain ⟨Y, _, w, Hs, hw0, hAsum, hHs⟩ := hrep (κ := Σ z, Zz z) (c := fun x => γ x.1 * cz x.1 x.2)
    (ϱ := fun x => ϱz x.1 x.2) (D := fun x => Dz x.1 x.2) (fun x => (hD x.1 x.2).1) (by
      rw [hA, Fintype.sum_sigma]
      refine sum_congr rfl fun z _ => ?_
      rw [hBsum z, smul_sum]
      exact sum_congr rfl fun z' _ => by rw [smul_smul, Complex.ofReal_mul])
  refine ⟨(Σ z, Zz z) × Y, inferInstance, fun x => γ x.1.1 * cz x.1.1 x.1.2 * w x.1 x.2, fun x => Hs x.2,
    fun x => wz x.1.1 x.1.2, fun x => uz x.1.1 x.1.2, fun _ _ => 0, fun x => Rz x.1.1 x.1.2,
    fun x => mul_nonneg (mul_nonneg (hγ _) (hc _ _)) (hw0 _ _).le, fun x => ?_, fun x g hg => ?_, fun x => ?_,
    fun x => hR _ _, fun x w' hw' => ?_, ?_⟩
  · exact (hHs x.2).1.append ((hw _ _).1.mono le_rfl hK)
  · rw [List.flatten_append] at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨h4, h5⟩ := (hHs x.2).2 g hg
      exact ⟨h4.trans h1, ExactRoom.ExactData.mono hq hF h5 hTH h1⟩
    · exact (hw _ _).2 g hg
  · exact ⟨(hu _ _).1.mono (Nat.le_add_left _ _) hρ, (hu _ _).2⟩
  · obtain ⟨vs, ds, h4, h5, h6, h7, h8⟩ := hI _ _ w' hw'
    refine ⟨vs, ds, ⟨fun g hg => (hw _ _).1.diamLE hg, fun g hg => (hHs x.2).1.diamLE hg,
      fun g hg => ((hHs x.2).2 g hg).1.trans h2, h4.mono (Nat.le_add_left _ _) le_rfl, h5,
      h6.mono (Nat.le_add_left _ _) hρ, fun g hg => (h7 g hg).trans h3, fun J v hv => ?_⟩⟩
    obtain ⟨v', h9, h10⟩ := h8 J v hv
    refine ⟨v', fun u hu y hy => h9 u hu y ?_, h10⟩
    rw [mem_filter] at hy ⊢
    exact ⟨hy.1, (nbhd_mono Subset.rfl hρ).trans hy.2⟩
  · rw [hAsum, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    congr 1
    rw [(hD x.1 x.2).2, List.flatten_append, List.append_assoc, gprod_append (Hs y).flatten,
      conjTranspose_mul (gprod (Hs y).flatten)]
    simp only [Matrix.mul_assoc]

end Ready

/-! ### From the visits to separated branches -/

section Visits
open Visits Blocks ChangeOfScale CircuitStages
variable {L n q : ℕ} [NeZero L] [NeZero q]

/-- **The stages for an ensemble of first codes, with a frame on the left.** The operator is a positive combination of
branches `ws (us vs)` applied to inputs with one maximally mixed spin in every tile. The unitaries `vs` of the visits form
`74` layers. The weak changes of the visits are conjugated by the unitaries before them, and they form at most
`74 · 6005²` layers of diameter at most `3000` tile sides, if the frame radius is at most one tile side. -/
theorem exists_separated_branches {F P X : ℕ} {c' : ℝ} (hn : 1 ≤ n) (hn6 : 6 ∣ n) (hL : 1 ≤ L / n)
    {l : List (WGate L q)} {E : Type} [Fintype E] {p : E → ℝ} {A : E → Op (Site L) q} (hp : ∀ e, 0 ≤ p e)
    (hA : ∀ e, ∃ (good : ℕ → ∀ b, Op {x // cell hn x = b} q → Prop) (x₀ : ∀ b, {x // cell hn x = b}),
      State (cell hn) (good 9) l (A e) ∧
      (∀ b₀ : Fin n × Fin n, ∀ j < 9, VisitOKBy (visitPB hn F P X c') (visitPW hn F P X) (cell hn) l
        (good (j + 1)) (good j) ⟨around 1 b₀, {b₀}, patchOf hn 2 b₀⟩) ∧
      ∀ b : Fin n × Fin n, VisitOKBy (visitPB hn F P X c') (visitPW hn F P X) (cell hn) []
        (good 0) (fun b ρ => ρ = TileCodes.pointDens (x₀ b)) ⟨{b}, ∅, patchOf hn 0 b⟩)
    {k₀ ρ₀ : ℕ} {us : List (List (Gate (Site L) q))} (hus : Layered k₀ ρ₀ us) (hR : k₀ * ρ₀ ≤ L / n) :
    ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (ws vs : Z → List (List (Gate (Site L) q)))
      (x₀ : Z → ∀ b : Fin n × Fin n, {x : Site L // cell hn x = b}), (∀ z, 0 ≤ c z) ∧
      (∀ z, Layered 74 (20 * (L / n)) (vs z) ∧ ∀ g ∈ (vs z).flatten, g.IsUnitary ∧ visitPW hn F P X g) ∧
      (∀ z, Layered (74 * 6005 ^ 2) (3000 * (L / n)) (ws z) ∧ ∀ w ∈ (ws z).flatten, ∃ g vs',
        vs' <+: vs z ∧ visitPB hn F P X c' g ∧ w = Gate.push (us ++ vs').flatten g) ∧
      gprod us.flatten * (∑ e, (p e : ℂ) • A e) * (gprod us.flatten)ᴴ =
        ∑ z, (c z : ℂ) • (gprod ((ws z).flatten ++ (us ++ vs z).flatten) * inputDens (fun _ => 0) (points (x₀ z)) *
          (gprod ((ws z).flatten ++ (us ++ vs z).flatten))ᴴ) := by
  let 𝒜 : Op (Site L) q → Prop := fun A => ∃ x₀ : ∀ b : Fin n × Fin n, {x : Site L // cell hn x = b},
    A = inputDens (fun _ => 0) (points x₀)
  have h : LayersBy (visitPB hn F P X c') (visitPW hn F P X) 𝒜 (0 + 74) (20 * (L / n)) (∑ e, (p e : ℂ) • A e) := by
    let ℬ : Op (Site L) q → Prop := fun B => ∃ e, B = A e
    refine (LayersBy.of_sum (𝒜 := ℬ) hp fun e => ⟨e, rfl⟩).trans fun B hB => ?_
    obtain ⟨e, rfl⟩ := hB
    obtain ⟨good, x₀, h1, h2, h3⟩ := hA e
    have h4 := stages q hn hn6 _ _ good _ l (A e) (20 * (L / n)) (by omega) h2 h3 h1
    exact LayersBy.mono h4 le_rfl le_rfl (fun _ h => h) (fun _ h => h) fun B hB => ⟨x₀, inputDens_of_state x₀ hB⟩
  obtain ⟨Z, i, c, ws, vs, A', h1, h2, h3, h4, h5⟩ := h.separate hn hL hus.cone_reverse_subset_nbhd (j := 3002)
    (fun g hg => by
      obtain ⟨⟨b, h | h⟩, -⟩ := hg
      · exact ⟨b, h ▸ patchOf_zero_subset hn 2 b⟩
      · exact ⟨b, h ▸ Subset.rfl⟩) (by omega)
  choose x₀ hx₀ using h4
  refine ⟨Z, i, c, ws, vs, x₀, h1, h2, fun z => ⟨(h3 z).1.mono (by norm_num) (by omega), (h3 z).2⟩, ?_⟩
  rw [h5]
  exact sum_congr rfl fun z _ => by rw [hx₀ z]

end Visits

/-! ### Physical circuits and rounded weak gates for one branch -/

section Physical
open Blocks
variable {L n q : ℕ} [NeZero L] [NeZero q]

/-- The body of `PhysicalFramesStatement` for `k` layers with the constant `C`. -/
def FramesAt (q k C : ℕ) [NeZero q] : Prop :=
  ∀ {L : ℕ} [NeZero L] {R S F d ρ m : ℕ} {ε : ℝ}
    {vs : List (List (Gate (Site L) q))} (w : Word (Site L) q) (Rm : Finset (Site L)),
    1 ≤ F → 1 ≤ m → Layered k R vs → (∀ g ∈ vs.flatten, g.IsUnitary) →
    (∀ g ∈ vs.flatten, ApproxOn (F * d) S ε (restrict g.supp g.op)) →
    (∀ (x : Site L) (r : ℕ), #(Rm.filter fun y => Site.dist x y ≤ r) ≤ (r / m + 2) ^ 2) →
    C * (R + S + m + 1) ≤ ρ → C * ρ ≤ L → 0 ≤ ε → (C : ℝ) * (ρ : ℝ) ^ C * ε ≤ 1 / 2 →
    ∃ us ds : List (List (Gate (Site L) q)),
      FrameGates C ρ F (C * ρ ^ C * (d + 1)) us ∧
      Layered C ρ ds ∧ (∀ g ∈ ds.flatten, g.size ≤ (C : ℝ) * (ρ : ℝ) ^ C * ε) ∧
      ∀ w' : Word (Site L) q, (∀ x, x ∉ Rm → w' x = w x) →
        gprod us.flatten *ᵥ Pi.single w' 1 = gprod ds.flatten *ᵥ (gprod vs.flatten *ᵥ Pi.single w' 1) ∧
        ∀ (J : Finset (Site L)) (v : Word (Site L) q → ℂ), RightOn w' J v →
          ∃ v' : Word (Site L) q → ℂ, RightOn w' (univ.filter fun y => nbhd {y} ρ ⊆ J) v' ∧
            gprod us.flatten *ᵥ v = gprod ds.flatten *ᵥ (gprod vs.flatten *ᵥ v')

theorem physicalFramesStatement_iff : PhysicalFramesStatement q ↔ ∀ k, ∃ C, 1 ≤ C ∧ FramesAt q k C := Iff.rfl

/-- The number of gates of `k` layers of diameter at most `R` in the cone of a set of diameter at most `R`. -/
def hitBound (k R : ℕ) : ℕ := k * ((2 * R + 1) ^ 2 * (2 * (k * R) + 1) ^ 2)

/-- **Physical circuits and rounded weak gates.** Let `us ++ vs` be at most `k` layers of unitaries with approximate
circuits (depth `F d`, work `S`, error `ε`), and let every gate of `ws` be a weak change with an approximate block,
conjugated by the unitaries before it. Then there are exact frames `ut` and weak gates `wt` with exact data such that
`D (ws (us vs)) ν = (wt ut) ν` on the input `ν` with one mixed spin in every tile, for a product `D` of tiny local gates.
The frames `ut` have the ideal data `us ++ vs`. -/
theorem exists_physical_branch (hq : 2 ≤ q) {k C : ℕ} (hphy : FramesAt q k C) {hn : 1 ≤ n} (hn4 : 4 ≤ n)
    (x₀ : ∀ b : Fin n × Fin n, {x : Site L // cell hn x = b}) {F d S R m ρ kw dw : ℕ} {ε ζ : ℝ}
    {us vs ws : List (List (Gate (Site L) q))} (hF : synthDepth q 1 ≤ F) (hF1 : 1 ≤ F) (hd : 1 ≤ d) (hS : S ≤ d)
    (hlay : Layered k R (us ++ vs))
    (hU : ∀ u ∈ (us ++ vs).flatten, u.IsUnitary ∧ ApproxOn (F * d) S ε (restrict u.supp u.op))
    (hws : Layered kw dw ws)
    (hpush : ∀ w ∈ ws.flatten, ∃ (g : Gate (Site L) q) (vs' : List (List (Gate (Site L) q))), vs' <+: vs ∧
      DiamLE g.supp R ∧ g.size ≤ ζ ∧
      (∃ b : Op g.supp q, HasBlock (F * d) S ζ b ∧ ‖b - restrict g.supp (g.op - 1)‖ ≤ ε) ∧
      w = Gate.push (us ++ vs').flatten g)
    (hm : 1 ≤ m) (hmL : 4 * m ≤ L / n) (hρ : C * (R + S + m + 1) ≤ ρ) (hρL : C * ρ ≤ L) (hε : 0 ≤ ε)
    (hε2 : (C : ℝ) * (ρ : ℝ) ^ C * ε ≤ 1 / 2) (hkw : kw * dw ≤ ρ) (hζ : ζ ≤ 1 / 3) :
    ∃ (wt ut : List (List (Gate (Site L) q))) (D : List (Gate (Site L) q)),
      WeakProduct (5 * ρ) ((4 * (kw * dw) + 1) ^ 2 * kw + (2 * (kw * dw) + 1) ^ 2 * C)
        ((6 * ((2 * hitBound k R + 1) * ε) + C * (ρ : ℝ) ^ C * ε) *
          Real.exp (4 * ((6 * ρ + 1) ^ 2 * kw : ℕ))) D ∧
      gprod D * gprod (ws.flatten ++ (us ++ vs).flatten) * inputDens (fun _ => 0) (points x₀) =
        gprod (wt.flatten ++ ut.flatten) * inputDens (fun _ => 0) (points x₀) ∧
      Layered kw dw wt ∧
      (∀ g ∈ wt.flatten, g.size ≤ 3 * ζ ∧ ExactData F ((2 * hitBound k R + 1) * d) ζ g) ∧
      FrameGates C ρ F (C * ρ ^ C * (d + 1)) ut ∧
      ∀ w' : Word (Site L) q, (∀ x, x ∉ points x₀ → w' x = 0) →
        IdealData (max k C) R ρ (C * (ρ : ℝ) ^ C * ε) w' ut := by
  obtain ⟨ut, ds, h1, h2, h3, h4⟩ := hphy (S := S) (d := d) (m := m) (vs := us ++ vs) (fun _ => 0) (points x₀) hF1 hm
    hlay (fun g hg => (hU g hg).1) (fun g hg => (hU g hg).2) (card_filter_points_le x₀ hn4 hm hmL) hρ hρL hε hε2
  have hδ : 0 ≤ (C : ℝ) * (ρ : ℝ) ^ C * ε := by positivity
  -- the gates before a weak change
  have hpre : ∀ {vs'}, vs' <+: vs → Layered k R (us ++ vs') ∧ ∀ u ∈ (us ++ vs').flatten, u ∈ (us ++ vs).flatten :=
    fun {vs'} h => by
      have h5 : (us ++ vs').Sublist (us ++ vs) := (List.Sublist.refl us).append h.sublist
      exact ⟨⟨h5.length_le.trans hlay.1, fun l hl => hlay.2 l (h5.subset hl)⟩, fun u hu => h5.flatten.subset hu⟩
  obtain ⟨wt, D, h5, h6, h7, h8⟩ := exists_rounded_branch hq (d := d) (m := hitBound k R) (ε := ε) (ζ := ζ)
    (ds := ds) (kd := C) (ρ' := ρ) hF hd hε hζ hδ hws (fun w hw => by
      obtain ⟨g, vs', h9, -, h10, -, rfl⟩ := hpush w hw
      refine (Gate.push _ g).costLE_size.mono ?_
      rw [Gate.size_push_of_isUnitary fun u hu => (hU u ((hpre h9).2 u hu)).1]
      linarith) (fun w hw => by
      obtain ⟨g, vs', h9, h10, -, ⟨b, h11, h12⟩, rfl⟩ := hpush w hw
      refine ⟨_, g, fun u hu => ⟨(hU u ((hpre h9).2 u hu)).1, (hU u ((hpre h9).2 u hu)).2.mono le_rfl hS le_rfl⟩,
        ⟨b, h11.mono le_rfl hS, h12⟩, ?_, rfl⟩
      rw [List.reverse_flatten]
      refine ((hpre h9).1.reverse.length_hit_le g.supp).trans ?_
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (GateBlocks.card_le_of_diamLE h10)))
    (weakProduct_layered h2 h3) hkw
  refine ⟨wt, ut, D, h8, ?_, h6, h7, h1, fun w' hw' => ?_⟩
  · have h9 : gprod ut.flatten * inputDens (fun _ => 0) (points x₀) =
        gprod ds.flatten * gprod (us ++ vs).flatten * inputDens (fun _ => 0) (points x₀) :=
      mul_inputDens_congr fun w' hw' => by rw [(h4 w' hw').1, mulVec_mulVec]
    rw [gprod_append, gprod_append, Matrix.mul_assoc (gprod wt.flatten), h9, ← Matrix.mul_assoc (gprod D), h5]
    simp only [Matrix.mul_assoc]
  · exact ⟨us ++ vs, ds, hlay.mono (le_max_left _ _) le_rfl, fun g hg => (hU g hg).1,
      h2.mono (le_max_right _ _) le_rfl, h3, (h4 w' hw').2⟩

/-- The input is Hermitian, so an identity on the left gives the identity for the conjugated input. -/
theorem conj_inputDens_congr {V : Type*} [Fintype V] [DecidableEq V] {A B : Op V q} {w : Word V q} {R : Finset V}
    (h : A * inputDens w R = B * inputDens w R) : A * inputDens w R * Aᴴ = B * inputDens w R * Bᴴ := by
  have h1 : (inputDens w R)ᴴ = inputDens w R := by
    rw [BlockEnsemble.inputDens_eq_sum, conjTranspose_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [conjTranspose_smul, wordState, conjTranspose_single, star_one, Complex.star_def, Complex.conj_ofReal]
  have h2 : inputDens w R * Aᴴ = inputDens w R * Bᴴ := by
    have h3 := congrArg conjTranspose h
    rwa [conjTranspose_mul, conjTranspose_mul, h1] at h3
  rw [h, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]

end Physical

/-! ### The numbers of one change of scale -/

/-- The constants of the parts: the layers `k` of the old frame, a bound `A` for the cones of the weak list, the power
`PR` of the costs after making room, the constants `Cs`, `Ks` of the rounding, `KV` and `PV` of the visits, and `CP` of
the physical frames. -/
structure Consts where
  k : ℕ
  A : ℕ
  PR : ℕ
  Cs : ℕ
  Ks : ℕ
  KV : ℕ
  PV : ℕ
  CP : ℕ

namespace Consts
variable (K : Consts) (X : ℕ)

/-- The number of layers of weak gates after the stages. -/
def kw : ℕ := 74 * 6005 ^ 2

/-- The range `ρ'` of the physical circuits, larger than the work of all data. -/
def rho : ℕ := X ^ (K.PV + 3)

/-- The accuracy `N`. All errors are at most `2^(-N)`, up to factors that are much smaller than `2^N`. -/
def acc : ℕ := K.rho X ^ 15

/-- The depth factor of the rounding of the weak list. -/
def D0 : ℕ := K.Cs * ((2 * (K.A * X) + 1) ^ 2 + K.PR * (X + 1) ^ K.PR + K.acc X + 1) ^ K.Ks + 1

/-- The work of the data of the visits. It contains only the logarithm of the accuracy. -/
def work : ℕ := K.PV * (X + 1) ^ K.PV * (Nat.log 2 (K.acc X + 2) + 1)

/-- The depth of all data, without the factor `F`. -/
def depth : ℕ := K.D0 X * (K.PV * (X + K.acc X + 1) ^ K.PV) + X + K.work X

/-- The bound for the errors before the conjugations. -/
def err : ℝ := (1 / 2) ^ K.acc X

/-- The conditions on `X`, which hold for all large `X`. -/
structure Good (cV c : ℝ) : Prop where
  four_le : 4 ≤ X
  index : 2 * (K.PR * (X + 1) ^ K.PR) + 2 * indexSize (K.acc X) + 1 ≤ (2 * K.PR + 3) * (X + 1) ^ (2 * K.PR + 3)
  frame : K.CP * (40 * K.KV * X + K.work X + K.KV * X + 1) ≤ K.rho X
  radius : kw * (6000 * K.KV * X) ≤ K.rho X
  diam : 5 * (K.A * X) + 2 * X ≤ K.rho X
  count : ((4 * (kw * (6000 * K.KV * X)) + 1) ^ 2 * kw + (2 * (kw * (6000 * K.KV * X)) + 1) ^ 2 * K.CP) +
    (2 * X + 1) ^ 2 * ((4 * (K.A * X) + 1) ^ 2 * X ^ 4) ≤ K.rho X ^ 4
  err_branch : (6 * ((2 * hitBound (K.k + 74) (40 * K.KV * X) + 1) * K.err X) + K.CP * (K.rho X : ℝ) ^ K.CP * K.err X) *
    Real.exp (4 * ((6 * K.rho X + 1) ^ 2 * kw : ℕ)) ≤ Real.exp (-(K.rho X : ℝ) ^ 14)
  err_list : 6 * K.err X * Real.exp (4 * ((6 * (K.A * X) + 1) ^ 2 * X ^ 4 : ℕ)) ≤ Real.exp (-(K.rho X : ℝ) ^ 14)
  err_frame : K.CP * (K.rho X : ℝ) ^ K.CP * K.err X ≤ Real.exp (-(K.rho X : ℝ) ^ 14)
  scale : 3 * Real.exp (-(cV * (X * Real.log X))) ≤ Real.exp (-(c * (X * Real.log X)))
  scale_le : 3 * Real.exp (-(cV * (X * Real.log X))) ≤ 1

end Consts

/-! ### One branch after making room -/

section Room
open Visits Blocks
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- The conclusion of `VisitsStatement` for one weak list `l` and the operator `B` of the branch. -/
def HasVisits (K P' X F : ℕ) (c' : ℝ) (l : List (WGate L q)) (B : Op (Site L) q) : Prop :=
  ∃ (n : ℕ) (hn : 1 ≤ n), 6 ∣ n ∧ K * X ≤ L / n ∧ L / n ≤ 2 * (K * X) ∧
    ∃ (E : Type) (_ : Fintype E) (p : E → ℝ) (A : E → Op (Site L) q), (∀ e, 0 ≤ p e) ∧ B = ∑ e, (p e : ℂ) • A e ∧
      ∀ e, ∃ (good : ℕ → ∀ b, Op {x // cell hn x = b} q → Prop) (x₀ : ∀ b, {x // cell hn x = b}),
        State (cell hn) (good 9) l (A e) ∧
        (∀ b₀ : Fin n × Fin n, ∀ j < 9, VisitOKBy (visitPB hn F P' X c') (visitPW hn F P' X) (cell hn) l
          (good (j + 1)) (good j) ⟨around 1 b₀, {b₀}, patchOf hn 2 b₀⟩) ∧
        ∀ b : Fin n × Fin n, VisitOKBy (visitPB hn F P' X c') (visitPW hn F P' X) (cell hn) []
          (good 0) (fun b ρ => ρ = TileCodes.pointDens (x₀ b)) ⟨{b}, ∅, patchOf hn 0 b⟩

theorem idealData_mono {k k' d d' ρ : ℕ} {δ δ' : ℝ} {w : Word (Site L) q} {us : List (List (Gate (Site L) q))}
    (h : IdealData k d ρ δ w us) (hk : k ≤ k') (hd : d ≤ d') (hδ : δ ≤ δ') : IdealData k' d' ρ δ' w us := by
  obtain ⟨vs, ds, h1, h2, h3, h4, h5⟩ := h
  exact ⟨vs, ds, h1.mono hk hd, h2, h3.mono hk le_rfl, fun g hg => (h4 g hg).trans hδ, h5⟩

/-- A frame gate with an exact circuit has an exact circuit on its own spins. -/
theorem approxOn_of_depthOn {g : Gate (Site L) q} {d d' S : ℕ} {ε : ℝ} (h : DepthOn g.supp d g.op) (hd : d ≤ d')
    (hε : 0 ≤ ε) : ApproxOn d' S ε (restrict g.supp g.op) :=
  (ApproxOn.of_circuit (ExactRoom.freeDepth_restrict_of h.free)).mono hd (Nat.zero_le _) hε

/-- **The core of one branch.** After the rounding of the weak list, the visits are possible (`HasVisits`). The operator
of the branch, with the old frame `us` on the left, is a positive combination of operators `ϱ z` such that a product of
tiny local gates changes `ϱ z` into a branch of the output format. -/
theorem readyBranch_of_visits (hq : 2 ≤ q) {K : Consts} {X F D ρ T' D' k' : ℕ} {cV c : ℝ} (g : K.Good X cV c)
    (hKV : 1 ≤ K.KV) (hphy : FramesAt q (K.k + 74) K.CP) (hF : synthDepth q 1 ≤ F) (hF1 : 1 ≤ F)
    (hL : K.CP * K.rho X ≤ L) {us : List (List (Gate (Site L) q))} (hus : FrameGates K.k ρ F D us) (hD : D ≤ X)
    (hkρ : K.k * ρ ≤ X) (hρX : ρ ≤ X) {l : List (WGate L q)} {B : Op (Site L) q}
    (hvis : HasVisits K.KV K.PV X (F * K.D0 X) cV l B)
    (hT : (2 * hitBound (K.k + 74) (40 * K.KV * X) + 1) * K.depth X + 1 ≤ T')
    (hD' : K.CP * K.rho X ^ K.CP * (K.depth X + 1) ≤ D') (hk1 : Consts.kw ≤ k') (hk2 : K.k + 74 ≤ k') (hk3 : K.CP ≤ k')
    {D₁ : List (Gate (Site L) q)} (hD₁ : WeakProduct (7 * K.rho X)
      ((2 * X + 1) ^ 2 * ((4 * (K.A * X) + 1) ^ 2 * X ^ 4)) (Real.exp (-(K.rho X : ℝ) ^ 14)) D₁)
    {B₀ : Op (Site L) q} (hB₀ : B₀ = ginv D₁ * (gprod us.flatten * B * (gprod us.flatten)ᴴ) * (ginv D₁)ᴴ) :
    ReadyBranch k' (6000 * K.KV * X) (K.rho X) (6 * K.KV * X) (Real.exp (-(c * (X * Real.log X))))
      (Real.exp (-(K.rho X : ℝ) ^ 14)) 7 F D' T' B₀ := by
  obtain ⟨n, hn, hn6, hs1, hs2, E, _, p, A, hp, rfl, hA⟩ := hvis
  have hX4 := g.four_le
  have hs : 4 ≤ L / n := (hX4.trans (Nat.le_mul_of_pos_left X hKV)).trans hs1
  have hn4 : 4 ≤ n := (by norm_num : 4 ≤ 6).trans (Nat.le_of_dvd hn hn6)
  have hXs : X ≤ L / n := (Nat.le_mul_of_pos_left X hKV).trans hs1
  obtain ⟨Z, _, a, ws, vs, x₀, ha, hvs, hws, hsum⟩ := exists_separated_branches hn hn6 (by omega) hp hA hus.1
    (hkρ.trans hXs)
  -- the data of all unitaries
  have hε : 0 ≤ K.err X := by unfold Consts.err; positivity
  have hKX : ∀ b : ℕ, b * K.KV * X = b * (K.KV * X) := fun b => mul_assoc _ _ _
  have hXK : X ≤ K.KV * X := Nat.le_mul_of_pos_left X hKV
  have hR : 20 * (L / n) ≤ 40 * K.KV * X := by rw [hKX]; omega
  have hXR : X ≤ 40 * K.KV * X := by rw [hKX]; omega
  have hlay : ∀ z, Layered (K.k + 74) (40 * K.KV * X) (us ++ vs z) := fun z =>
    (hus.1.mono le_rfl (hρX.trans hXR)).append ((hvs z).1.mono le_rfl hR)
  have hdep : K.D0 X * (K.PV * (X + K.acc X + 1) ^ K.PV) ≤ K.depth X := by
    unfold Consts.depth; omega
  have hU : ∀ z, ∀ u ∈ (us ++ vs z).flatten, u.IsUnitary ∧
      ApproxOn (F * K.depth X) (K.work X) (K.err X) (restrict u.supp u.op) := fun z u hu => by
    rw [List.flatten_append] at hu
    rcases List.mem_append.mp hu with hu | hu
    · refine ⟨(hus.2 u hu).1, approxOn_of_depthOn (hus.2 u hu).2 (Nat.mul_le_mul_left F ?_) hε⟩
      unfold Consts.depth; omega
    · refine ⟨((hvs z).2 u hu).1, (((hvs z).2 u hu).2.2 (K.acc X)).mono ?_ le_rfl le_rfl⟩
      rw [mul_assoc]
      exact Nat.mul_le_mul_left F hdep
  set ζ := Real.exp (-(cV * (X * Real.log X))) with hζdef
  have hζ : ζ ≤ 1 / 3 := by have := g.scale_le; linarith
  have hδ2 : (K.CP : ℝ) * (K.rho X : ℝ) ^ K.CP * K.err X ≤ 1 / 2 := by
    refine g.err_frame.trans ?_
    have h1 : (1 : ℝ) ≤ (K.rho X : ℝ) ^ 14 := by
      refine one_le_pow₀ ?_
      have : 1 ≤ K.rho X := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast this
    calc Real.exp (-(K.rho X : ℝ) ^ 14) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by have := Real.exp_neg_one_lt_d9; linarith
  have hdw : 3000 * (L / n) ≤ 6000 * K.KV * X := by rw [hKX]; omega
  have hphys := fun z => exists_physical_branch hq hphy hn4 (x₀ z) (F := F) (d := K.depth X) (S := K.work X)
    (R := 40 * K.KV * X) (m := L / n / 4) (ρ := K.rho X) (kw := Consts.kw) (dw := 6000 * K.KV * X) (ε := K.err X)
    (ζ := ζ) (us := us) (vs := vs z) (ws := ws z) hF hF1 (by unfold Consts.depth; omega)
    (by unfold Consts.depth; omega) (hlay z) (hU z) ((hws z).1.mono le_rfl hdw) (fun w hw => by
      obtain ⟨u, vs', h1, ⟨h2, h3⟩, rfl⟩ := (hws z).2 w hw
      obtain ⟨b, h4, h5⟩ := h3.2 (K.acc X)
      refine ⟨u, vs', h1, ?_, h3.1, ⟨b, h4.mono ?_ le_rfl, h5⟩, rfl⟩
      · obtain ⟨b₀, h6 | h6⟩ := h2
        · rw [h6]; exact (diamLE_patchOf hn 2 b₀).mono (by omega)
        · rw [h6]; exact (diamLE_patchOf hn 0 b₀).mono (by omega)
      · rw [mul_assoc]
        exact Nat.mul_le_mul_left F hdep) (by omega) (by omega) (by
      refine le_trans (Nat.mul_le_mul_left _ ?_) g.frame
      have : L / n / 4 ≤ K.KV * X := by omega
      omega) hL hε hδ2 g.radius hζ
  choose wt ut D₂ h1 h2 h3 h4 h5 h6 using hphys
  -- the changed operators
  let Y : Z → Op (Site L) q := fun z => gprod ((ws z).flatten ++ (us ++ vs z).flatten)
  let ν : Z → Op (Site L) q := fun z => inputDens (fun _ => 0) (points (x₀ z))
  refine ⟨Z, inferInstance, a, fun z => ginv D₁ * (Y z * ν z * (Y z)ᴴ) * (ginv D₁)ᴴ, fun z => D₂ z ++ D₁, wt, ut,
    fun z => points (x₀ z), ha, ?_, fun z => ⟨?_, ?_⟩, fun z => ⟨(h3 z).mono hk1 le_rfl, fun g' hg' => ?_⟩,
    fun z => ⟨(h5 z).1.mono hk3 le_rfl, fun u hu => ⟨((h5 z).2 u hu).1, ((h5 z).2 u hu).2.mono_depth ?_⟩⟩,
    fun z x => ?_, fun z w' hw' => ?_⟩
  · rw [hB₀, hsum, Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun z _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  · refine weakProduct_mono (weakProduct_append (weakProduct_mono (h1 z) (r' := 7 * K.rho X) (by omega) le_rfl
      g.err_branch) hD₁) le_rfl g.count le_rfl
  · have h7 : gprod (D₂ z ++ D₁) * (ginv D₁ * (Y z * ν z * (Y z)ᴴ) * (ginv D₁)ᴴ) * (gprod (D₂ z ++ D₁))ᴴ =
        gprod (D₂ z) * Y z * ν z * (gprod (D₂ z) * Y z)ᴴ := by
      have h8 : gprod (D₂ z ++ D₁) * ginv D₁ = gprod (D₂ z) := by rw [gprod_append, mul_gprod_mul_ginv]
      calc _ = (gprod (D₂ z ++ D₁) * ginv D₁) * (Y z * ν z * (Y z)ᴴ) * (gprod (D₂ z ++ D₁) * ginv D₁)ᴴ := by
            rw [conjTranspose_mul (gprod _) (ginv _)]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [h8, conjTranspose_mul (gprod (D₂ z)) (Y z)]
            simp only [Matrix.mul_assoc]
    rw [h7]
    exact conj_inputDens_congr (h2 z)
  · obtain ⟨h7, h8⟩ := h4 z g' hg'
    refine ⟨h7.trans g.scale, ExactRoom.ExactData.mono hq hF1 h8 hT ?_⟩
    have := g.scale
    have h9 := (Real.exp_pos (-(cV * (X * Real.log X)))).le
    linarith
  · exact Nat.mul_le_mul_left F hD'
  · obtain ⟨y, hy, hxy⟩ := exists_mem_points (x₀ z) x
    refine ⟨y, hy, hxy.trans ?_⟩
    rw [hKX]
    omega
  · exact idealData_mono (h6 z w' hw') (max_le hk2 hk3) (by rw [hKX, hKX]; omega) g.err_frame

end Room

end CircuitStep
end GibbsDepth
