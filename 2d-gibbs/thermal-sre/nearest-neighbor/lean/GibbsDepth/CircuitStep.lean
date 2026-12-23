import GibbsDepth.CircuitStepAux

/-!
# One change of scale with circuits

`circuitStep_of` proves `CircuitStepStatement q r₀` of `ScaleCircuits.lean` from its four parts: making room
(`RoomStatement`), the visits (`VisitsStatement`), physical circuits for ideal unitaries
(`PhysicalFramesStatement`) and the repair with exact data (`ExactRepairStatement`). The stages are
`CircuitStages.lean`, and the tools between the parts are in `CircuitStepAux.lean`.

**The proof.** Let `V V† = ∑ γ_z U_z G_z ν_z (…)†` be the resolution after making room, with the old frame
`U_z`, the product `G_z` of a list in weak form, and a noisy input `ν_z`.
1. The gates of `G_z` are rounded to exact blocks, with the accuracy `2^(-N)` (`exists_rounded_list`).
2. By the visits and the stages the rounded branch is a positive combination of branches `W V₀ ν` with one
   maximally mixed spin in every tile. The weak gates `W` are conjugated by the unitaries before them, and
   `V₀` is the product of the old frame and of the ideal unitaries of the visits
   (`exists_separated_branches`).
3. The weak gates are rounded once more, now to gates `W̃` with exact data at the same scale. The product `V₀`
   is replaced by exact circuits `U'` with defects `ds`: `U' ν U'† = (ds V₀) ν (ds V₀)†`
   (`exists_physical_branch`).
4. All these changes are products of tiny local gates, so every summand is in the form that the repair needs
   (`ReadyBranch`, `readyBranch_of_room`). The repair gates act last (`scaleResolutionI_of_ready`).

**The order of the constants** (`Consts`, `Consts.Good`). The range `ρ' = X ^ (P' + 3)` is larger than the
work `X ^ P' log N` of the data of the visits. The accuracy `N = ρ' ^ 15` is chosen after the range, and it
enters the work only through its logarithm. The errors `2^(-N)` are smaller than the size `e^{-ρ'^14}` that
the repair needs. The depth of the rounding is a polynomial in `N`. It is a part of the factor `F` in the
visits, which hold for every `F`.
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

/-- **The ideal data of a branch with the frame `us`**: ideal unitary layers `vs` of diameter at most `d`
and defects `ds` of diameter at most `ρ` and size at most `δ`, with the property `range` of `IdealBranch`.
-/
def IdealData (k d ρ : ℕ) (δ : ℝ) (w : Word (Site L) q) (us : List (List (Gate (Site L) q))) : Prop :=
  ∃ vs ds : List (List (Gate (Site L) q)), Layered k d vs ∧ (∀ g ∈ vs.flatten, g.IsUnitary) ∧ Layered k ρ ds ∧
    (∀ g ∈ ds.flatten, g.size ≤ δ) ∧ ∀ (J : Finset (Site L)) (v : Word (Site L) q → ℂ), RightOn w J v →
      ∃ v' : Word (Site L) q → ℂ, RightOn w (univ.filter fun y => nbhd {y} ρ ⊆ J) v' ∧
        gprod us.flatten *ᵥ v = gprod ds.flatten *ᵥ (gprod vs.flatten *ᵥ v')

/-- **A branch that is ready for the repair.** `B` is a positive combination of operators `ϱ z`, and a
product `Ds z` of tiny local gates changes `ϱ z` into a branch of the output format: weak gates `ws z` with
exact data, frame gates `us z` with exact circuits, an input with maximally mixed spins on `R z`, and the
ideal data. -/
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

/-- **The repair of all branches.** If all branches are ready, Lemma 35 with exact data gives the output
format of one change of scale: the repair gates act last, and all diameters are at most `6 Cr ρ`. -/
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

/-- **The stages for an ensemble of first codes, with a frame on the left.** The operator is a positive
combination of branches `ws (us vs)` applied to inputs with one maximally mixed spin in every tile. The
unitaries `vs` of the visits form `74` layers. The weak changes of the visits are conjugated by the
unitaries before them, and they form at most `74 · 6005²` layers of diameter at most `3000` tile sides, if
the frame radius is at most one tile side. -/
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
        ∑ z, (c z : ℂ) • (gprod ((ws z).flatten ++ (us ++ vs z).flatten) *
          inputDens (fun _ => 0) (points (x₀ z)) * (gprod ((ws z).flatten ++ (us ++ vs z).flatten))ᴴ) := by
  let 𝒜 : Op (Site L) q → Prop := fun A => ∃ x₀ : ∀ b : Fin n × Fin n, {x : Site L // cell hn x = b},
    A = inputDens (fun _ => 0) (points x₀)
  have h : LayersBy (visitPB hn F P X c') (visitPW hn F P X) 𝒜 (0 + 74) (20 * (L / n))
      (∑ e, (p e : ℂ) • A e) := by
    let ℬ : Op (Site L) q → Prop := fun B => ∃ e, B = A e
    refine (LayersBy.of_sum (𝒜 := ℬ) hp fun e => ⟨e, rfl⟩).trans fun B hB => ?_
    obtain ⟨e, rfl⟩ := hB
    obtain ⟨good, x₀, h1, h2, h3⟩ := hA e
    have h4 := stages q hn hn6 _ _ good _ l (A e) (20 * (L / n)) (by omega) h2 h3 h1
    exact LayersBy.mono h4 le_rfl le_rfl (fun _ h => h) (fun _ h => h)
      fun B hB => ⟨x₀, inputDens_of_state x₀ hB⟩
  obtain ⟨Z, i, c, ws, vs, A', h1, h2, h3, h4, h5⟩ := h.separate hn hL hus.cone_reverse_subset_nbhd
    (j := 3002) (fun g hg => by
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
    1 ≤ F → 4 ≤ m → Layered k R vs → (∀ g ∈ vs.flatten, g.IsUnitary) →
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

/-- **Physical circuits and rounded weak gates.** Let `us ++ vs` be at most `k` layers of unitaries with
approximate circuits (depth `F d`, work `S`, error `ε`), and let every gate of `ws` be a weak change with an
approximate block, conjugated by the unitaries before it. Then there are exact frames `ut` and weak gates
`wt` with exact data such that `D (ws (us vs)) ν = (wt ut) ν` on the input `ν` with one mixed spin in every
tile, for a product `D` of tiny local gates. The frames `ut` have the ideal data `us ++ vs`. -/
theorem exists_physical_branch (hq : 2 ≤ q) {k C : ℕ} (hphy : FramesAt q k C) {hn : 1 ≤ n} (hn4 : 4 ≤ n)
    (x₀ : ∀ b : Fin n × Fin n, {x : Site L // cell hn x = b}) {F d S R m ρ kw dw : ℕ} {ε ζ : ℝ}
    {us vs ws : List (List (Gate (Site L) q))} (hF : synthDepth q 1 ≤ F) (hF1 : 1 ≤ F) (hd : 1 ≤ d)
    (hS : S ≤ d) (hlay : Layered k R (us ++ vs))
    (hU : ∀ u ∈ (us ++ vs).flatten, u.IsUnitary ∧ ApproxOn (F * d) S ε (restrict u.supp u.op))
    (hws : Layered kw dw ws)
    (hpush : ∀ w ∈ ws.flatten, ∃ (g : Gate (Site L) q) (vs' : List (List (Gate (Site L) q))), vs' <+: vs ∧
      DiamLE g.supp R ∧ g.size ≤ ζ ∧
      (∃ b : Op g.supp q, HasBlock (F * d) S ζ b ∧ ‖b - restrict g.supp (g.op - 1)‖ ≤ ε) ∧
      w = Gate.push (us ++ vs').flatten g)
    (hm : 4 ≤ m) (hmL : 4 * m ≤ L / n) (hρ : C * (R + S + m + 1) ≤ ρ) (hρL : C * ρ ≤ L) (hε : 0 ≤ ε)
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
  obtain ⟨ut, ds, h1, h2, h3, h4⟩ := hphy (S := S) (d := d) (m := m) (vs := us ++ vs) (fun _ => 0)
    (points x₀) hF1 hm hlay (fun g hg => (hU g hg).1) (fun g hg => (hU g hg).2)
    (card_filter_points_le x₀ hn4 (by omega) hmL) hρ hρL hε hε2
  have hδ : 0 ≤ (C : ℝ) * (ρ : ℝ) ^ C * ε := by positivity
  -- the gates before a weak change
  have hpre : ∀ {vs'}, vs' <+: vs → Layered k R (us ++ vs') ∧
      ∀ u ∈ (us ++ vs').flatten, u ∈ (us ++ vs).flatten := fun {vs'} h => by
    have h5 : (us ++ vs').Sublist (us ++ vs) := (List.Sublist.refl us).append h.sublist
    exact ⟨⟨h5.length_le.trans hlay.1, fun l hl => hlay.2 l (h5.subset hl)⟩,
      fun u hu => h5.flatten.subset hu⟩
  obtain ⟨wt, D, h5, h6, h7, h8⟩ := exists_rounded_branch hq (d := d) (m := hitBound k R) (ε := ε) (ζ := ζ)
    (ds := ds) (kd := C) (ρ' := ρ) hF hd hε hζ hδ hws (fun w hw => by
      obtain ⟨g, vs', h9, -, h10, -, rfl⟩ := hpush w hw
      refine (Gate.push _ g).costLE_size.mono ?_
      rw [Gate.size_push_of_isUnitary fun u hu => (hU u ((hpre h9).2 u hu)).1]
      linarith) (fun w hw => by
      obtain ⟨g, vs', h9, h10, -, ⟨b, h11, h12⟩, rfl⟩ := hpush w hw
      refine ⟨_, g, fun u hu => ⟨(hU u ((hpre h9).2 u hu)).1,
        (hU u ((hpre h9).2 u hu)).2.mono le_rfl hS le_rfl⟩, ⟨b, h11.mono le_rfl hS, h12⟩, ?_, rfl⟩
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
theorem conj_inputDens_congr {V : Type*} [Fintype V] [DecidableEq V] {A B : Op V q} {w : Word V q}
    {R : Finset V} (h : A * inputDens w R = B * inputDens w R) :
    A * inputDens w R * Aᴴ = B * inputDens w R * Bᴴ := by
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

/-- The constants of the parts: the layers `k` of the old frame, a bound `A` for the cones of the weak list,
the power `PR` of the costs after making room, the constants `Cs`, `Ks` of the rounding, `KV` and `PV` of
the visits, and `CP` of the physical frames. -/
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
@[irreducible] def kw : ℕ := 74 * 6005 ^ 2

theorem kw_eq : kw = 74 * 6005 ^ 2 := by rw [kw]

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
  sixteen_le : 16 ≤ X
  index : 2 * (K.PR * (X + 1) ^ K.PR) + 2 * indexSize (K.acc X) + 1 ≤
    (2 * K.PR + 3) * (X + 1) ^ (2 * K.PR + 3)
  frame : K.CP * (40 * K.KV * X + K.work X + K.KV * X + 1) ≤ K.rho X
  radius : kw * (6000 * K.KV * X) ≤ K.rho X
  diam : 5 * (K.A * X) + 2 * X ≤ K.rho X
  count : ((4 * (kw * (6000 * K.KV * X)) + 1) ^ 2 * kw + (2 * (kw * (6000 * K.KV * X)) + 1) ^ 2 * K.CP) +
    (2 * X + 1) ^ 2 * ((4 * (K.A * X) + 1) ^ 2 * X ^ 4) ≤ K.rho X ^ 4
  err_branch : (6 * ((2 * hitBound (K.k + 74) (40 * K.KV * X) + 1) * K.err X) +
    K.CP * (K.rho X : ℝ) ^ K.CP * K.err X) * Real.exp (4 * ((6 * K.rho X + 1) ^ 2 * kw : ℕ)) ≤
      Real.exp (-(K.rho X : ℝ) ^ 14)
  err_list : 6 * K.err X * Real.exp (4 * ((6 * (K.A * X) + 1) ^ 2 * X ^ 4 : ℕ)) ≤
    Real.exp (-(K.rho X : ℝ) ^ 14)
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
    ∃ (E : Type) (_ : Fintype E) (p : E → ℝ) (A : E → Op (Site L) q), (∀ e, 0 ≤ p e) ∧
      B = ∑ e, (p e : ℂ) • A e ∧
      ∀ e, ∃ (good : ℕ → ∀ b, Op {x // cell hn x = b} q → Prop) (x₀ : ∀ b, {x // cell hn x = b}),
        State (cell hn) (good 9) l (A e) ∧
        (∀ b₀ : Fin n × Fin n, ∀ j < 9, VisitOKBy (visitPB hn F P' X c') (visitPW hn F P' X) (cell hn) l
          (good (j + 1)) (good j) ⟨around 1 b₀, {b₀}, patchOf hn 2 b₀⟩) ∧
        ∀ b : Fin n × Fin n, VisitOKBy (visitPB hn F P' X c') (visitPW hn F P' X) (cell hn) []
          (good 0) (fun b ρ => ρ = TileCodes.pointDens (x₀ b)) ⟨{b}, ∅, patchOf hn 0 b⟩

omit [NeZero q] in
theorem idealData_mono {k k' d d' ρ : ℕ} {δ δ' : ℝ} {w : Word (Site L) q} {us : List (List (Gate (Site L) q))}
    (h : IdealData k d ρ δ w us) (hk : k ≤ k') (hd : d ≤ d') (hδ : δ ≤ δ') : IdealData k' d' ρ δ' w us := by
  obtain ⟨vs, ds, h1, h2, h3, h4, h5⟩ := h
  exact ⟨vs, ds, h1.mono hk hd, h2, h3.mono hk le_rfl, fun g hg => (h4 g hg).trans hδ, h5⟩

/-- A frame gate with an exact circuit has an exact circuit on its own spins. -/
theorem approxOn_of_depthOn {g : Gate (Site L) q} {d d' S : ℕ} {ε : ℝ} (h : DepthOn g.supp d g.op)
    (hd : d ≤ d') (hε : 0 ≤ ε) : ApproxOn d' S ε (restrict g.supp g.op) :=
  (ApproxOn.of_circuit (ExactRoom.freeDepth_restrict_of h.free)).mono hd (Nat.zero_le _) hε

/-- **The core of one branch.** After the rounding of the weak list, the visits are possible (`HasVisits`).
The operator of the branch, with the old frame `us` on the left, is a positive combination of operators `ϱ
z` such that a product of tiny local gates changes `ϱ z` into a branch of the output format. -/
theorem readyBranch_of_visits (hq : 2 ≤ q) {K : Consts} {X F D ρ T' D' k' : ℕ} {cV c : ℝ} (g : K.Good X cV c)
    (hKV : 1 ≤ K.KV) (hphy : FramesAt q (K.k + 74) K.CP) (hF : synthDepth q 1 ≤ F) (hF1 : 1 ≤ F)
    (hL : K.CP * K.rho X ≤ L) {us : List (List (Gate (Site L) q))} (hus : FrameGates K.k ρ F D us)
    (hD : D ≤ X) (hkρ : K.k * ρ ≤ X) (hρX : ρ ≤ X) {l : List (WGate L q)} {B : Op (Site L) q}
    (hvis : HasVisits K.KV K.PV X (F * K.D0 X) cV l B)
    (hT : (2 * hitBound (K.k + 74) (40 * K.KV * X) + 1) * K.depth X + 1 ≤ T')
    (hD' : K.CP * K.rho X ^ K.CP * (K.depth X + 1) ≤ D') (hk1 : Consts.kw ≤ k') (hk2 : K.k + 74 ≤ k')
    (hk3 : K.CP ≤ k') {D₁ : List (Gate (Site L) q)} (hD₁ : WeakProduct (7 * K.rho X)
      ((2 * X + 1) ^ 2 * ((4 * (K.A * X) + 1) ^ 2 * X ^ 4)) (Real.exp (-(K.rho X : ℝ) ^ 14)) D₁)
    {B₀ : Op (Site L) q} (hB₀ : B₀ = ginv D₁ * (gprod us.flatten * B * (gprod us.flatten)ᴴ) * (ginv D₁)ᴴ) :
    ReadyBranch k' (6000 * K.KV * X) (K.rho X) (6 * K.KV * X) (Real.exp (-(c * (X * Real.log X))))
      (Real.exp (-(K.rho X : ℝ) ^ 14)) 7 F D' T' B₀ := by
  obtain ⟨n, hn, hn6, hs1, hs2, E, _, p, A, hp, rfl, hA⟩ := hvis
  have hX16 := g.sixteen_le
  have hs : 16 ≤ L / n := (hX16.trans (Nat.le_mul_of_pos_left X hKV)).trans hs1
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
    (R := 40 * K.KV * X) (m := L / n / 4) (ρ := K.rho X) (kw := Consts.kw) (dw := 6000 * K.KV * X)
    (ε := K.err X) (ζ := ζ) (us := us) (vs := vs z) (ws := ws z) hF hF1 (by unfold Consts.depth; omega)
    (by unfold Consts.depth; omega) (hlay z) (hU z) ((hws z).1.mono Consts.kw_eq.ge hdw) (fun w hw => by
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
  refine ⟨Z, inferInstance, a, fun z => ginv D₁ * (Y z * ν z * (Y z)ᴴ) * (ginv D₁)ᴴ, fun z => D₂ z ++ D₁,
    wt, ut, fun z => points (x₀ z), ha, ?_, fun z => ⟨?_, ?_⟩,
    fun z => ⟨(h3 z).mono hk1 le_rfl, fun g' hg' => ?_⟩,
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

theorem readyBranch_smul {k d ρ r Cr F D T : ℕ} {η δ t : ℝ} {B : Op (Site L) q}
    (h : ReadyBranch k d ρ r η δ Cr F D T B) (ht : 0 ≤ t) :
    ReadyBranch k d ρ r η δ Cr F D T ((t : ℂ) • B) := by
  obtain ⟨Z, i, c, ϱ, Ds, ws, us, R, hc, rfl, h⟩ := h
  refine ⟨Z, i, fun z => t * c z, ϱ, Ds, ws, us, R, fun z => mul_nonneg ht (hc z), ?_, h⟩
  rw [smul_sum]
  exact sum_congr rfl fun z _ => by rw [smul_smul, Complex.ofReal_mul]

/-- **One branch after making room is ready for the repair.** Gates with empty support are scalars and are
removed. The other gates of the weak list are rounded to exact blocks, with the accuracy `2^(-N)`. This
changes only the depth of the data by a factor, which is a part of `F` in the visits. -/
theorem readyBranch_of_room (hq : 2 ≤ q) {K : Consts} {X F D ρ T' D' k' : ℕ} {CR cR cV c : ℝ}
    (g : K.Good X cV c) (hKV : 1 ≤ K.KV) (hphy : FramesAt q (K.k + 74) K.CP)
    (hround : RoundsLists q K.Cs K.Ks) (hF : synthDepth q 1 ≤ F) (hF1 : 1 ≤ F) (hL : K.CP * K.rho X ≤ L)
    {us : List (List (Gate (Site L) q))} (hus : FrameGates K.k ρ F D us)
    (hD : D ≤ X) (hkρ : K.k * ρ ≤ X) (hρX : ρ ≤ X) (hCR : 1 ≤ CR) (hcR : 0 ≤ cR) (hA : CR * (CR + 1) ≤ K.A)
    {l : List (WGate L q)} {ν : Op (Site L) q} (hl : PreWeakForm CR cR X l)
    (hdata : ∀ e ∈ l, ExactData F (K.PR * (X + 1) ^ K.PR) (sizeBound cR X e.len / 8) e.gate)
    (hvis : ∀ l' : List (WGate L q), PreWeakForm CR cR X l' → (∀ e ∈ l', e.gate.supp.Nonempty) →
      (∀ e ∈ l', HasBlock (F * K.D0 X * ((2 * K.PR + 3) * (X + 1) ^ (2 * K.PR + 3)))
        ((2 * K.PR + 3) * (X + 1) ^ (2 * K.PR + 3)) (sizeBound cR X e.len)
        (restrict e.gate.supp (e.gate.op - 1))) →
      HasVisits K.KV K.PV X (F * K.D0 X) cV l' (wprod l' * ν * (wprod l')ᴴ))
    (hT : (2 * hitBound (K.k + 74) (40 * K.KV * X) + 1) * K.depth X + 1 ≤ T')
    (hD' : K.CP * K.rho X ^ K.CP * (K.depth X + 1) ≤ D') (hk1 : Consts.kw ≤ k') (hk2 : K.k + 74 ≤ k')
    (hk3 : K.CP ≤ k') :
    ReadyBranch k' (6000 * K.KV * X) (K.rho X) (6 * K.KV * X) (Real.exp (-(c * (X * Real.log X))))
      (Real.exp (-(K.rho X : ℝ) ^ 14)) 7 F D' T'
      (gprod us.flatten * wprod l * ν * (wprod l)ᴴ * (gprod us.flatten)ᴴ) := by
  have hX1 : 1 ≤ X := by have := g.sixteen_le; omega
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  obtain ⟨a, ha⟩ := ChangeOfScale.wprod_eq_smul_filter l
  set l₀ := l.filter fun e => decide e.gate.supp.Nonempty with hl₀
  have hsub : l₀.Sublist l := List.filter_sublist
  have hne : ∀ e ∈ l₀, e.gate.supp.Nonempty := fun e he => by simpa using (List.mem_filter.mp he).2
  obtain ⟨l', D₀, h1, h2, h3, h4, h5⟩ := hround (r := K.A * X) (preWeakForm_sublist hl hsub) hCR hcR hX1
    hF1 (by
      push_cast
      have : CR * (CR * X + 1) ≤ CR * (CR + 1) * X := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_right hA (by positivity)))
    (fun e he => hdata e (hsub.subset he)) (K.acc X)
  have hun : ∀ u ∈ us.flatten, u.IsUnitary := fun u hu => (hus.2 u hu).1
  have hready := readyBranch_of_visits hq g hKV hphy hF hF1 hL hus hD hkρ hρX
    (hvis l' h1 (h2 hne) fun e he => (h3 e he).mono (Nat.le_mul_of_pos_right _ (by positivity)) g.index)
    hT hD' hk1 hk2 hk3 (D₁ := D₀.map (Gate.push us.flatten)) (weakProduct_mono (weakProduct_push h5 hun
      (hus.1.cone_reverse_subset_nbhd)) (by have := g.diam; omega)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)) g.err_list)
    (B₀ := gprod us.flatten * wprod l₀ * ν * (wprod l₀)ᴴ * (gprod us.flatten)ᴴ) (by
      have h6 : gprod us.flatten * wprod l₀ =
          ginv (D₀.map (Gate.push us.flatten)) * (gprod us.flatten * wprod l') := by
        rw [← gprod_mul_eq_iff, gprod_map_push, ← h4]
        simp only [Matrix.mul_assoc, ginv_mul_gprod_mul]
      calc _ = (gprod us.flatten * wprod l₀) * ν * (gprod us.flatten * wprod l₀)ᴴ := by
            rw [conjTranspose_mul (gprod us.flatten)]; simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [h6, conjTranspose_mul (ginv _), conjTranspose_mul (gprod us.flatten)]
            simp only [Matrix.mul_assoc])
  have h7 := readyBranch_smul hready (sq_nonneg ‖a‖)
  convert h7 using 1
  rw [ha, conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end Room

/-! ### The numbers for large `X` -/

section Numbers

theorem poly_le_pow (C m : ℕ) : ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X ≥ X₀, C * (X + 1) ^ m ≤ X ^ (m + 1) := by
  refine ⟨C * 2 ^ m + 1, by omega, fun X hX => ?_⟩
  calc C * (X + 1) ^ m ≤ C * (2 * X) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = C * 2 ^ m * X ^ m := by rw [mul_pow]; ring
    _ ≤ X * X ^ m := Nat.mul_le_mul_right _ (by omega)
    _ = X ^ (m + 1) := by rw [pow_succ']

theorem pow_add_two_le (a : ℕ) : ∃ X₀ : ℕ, ∀ X ≥ X₀, X ^ a + 2 ≤ 2 ^ X := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt a (one_lt_two : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨max X₀ 2, fun X hX => ?_⟩
  have h1 := hX₀ X ((le_max_left _ _).trans hX)
  rw [div_lt_iff₀ (by positivity)] at h1
  have h2 : (2 : ℝ) ^ 2 ≤ 2 ^ X := pow_le_pow_right₀ (by norm_num) ((le_max_right _ _).trans hX)
  have h3 : (X : ℝ) ^ a + 2 ≤ 2 ^ X := by linarith
  exact_mod_cast h3

/-- Every fixed power is beaten by the accuracy `2^(-ρ^15)`. -/
theorem err_le (A B : ℕ) : ∃ ρ₀ : ℕ, 1 ≤ ρ₀ ∧ ∀ ρ ≥ ρ₀,
    A * (ρ : ℝ) ^ B * (1 / 2) ^ (ρ ^ 15) * Real.exp (A * (ρ : ℝ) ^ 7) ≤ Real.exp (-(ρ : ℝ) ^ 14) := by
  refine ⟨2 * (2 * A + B + 1), by omega, fun ρ hρ => ?_⟩
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (show 1 ≤ ρ by omega)
  have hρ2 : 2 * (2 * (A : ℝ) + B + 1) ≤ ρ := by exact_mod_cast hρ
  have h1 : (A : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp (A : ℝ)]
  have h2 : (ρ : ℝ) ^ B ≤ Real.exp (B * ρ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (ρ : ℝ)]) B
  have h3 : ((1 : ℝ) / 2) ^ (ρ ^ 15) = Real.exp (-(Real.log 2 * (ρ : ℝ) ^ 15)) := by
    rw [one_div, inv_pow, Real.exp_neg, mul_comm, ← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log two_pos]
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hp : ∀ m ≤ 14, (ρ : ℝ) ^ m ≤ (ρ : ℝ) ^ 14 := fun m hm => pow_le_pow_right₀ hρ1 hm
  have h14 : (0 : ℝ) < (ρ : ℝ) ^ 14 := by positivity
  calc A * (ρ : ℝ) ^ B * (1 / 2) ^ (ρ ^ 15) * Real.exp (A * (ρ : ℝ) ^ 7)
      ≤ Real.exp A * Real.exp (B * ρ) * Real.exp (-(Real.log 2 * (ρ : ℝ) ^ 15)) *
          Real.exp (A * (ρ : ℝ) ^ 7) := by
        rw [h3]
        gcongr
    _ = Real.exp (A + B * ρ - Real.log 2 * (ρ : ℝ) ^ 15 + A * (ρ : ℝ) ^ 7) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        have e1 : (ρ : ℝ) ^ 15 = ρ * (ρ : ℝ) ^ 14 := by ring
        have h4 : (A : ℝ) ≤ A * (ρ : ℝ) ^ 14 := by
          have := hp 0 (by norm_num); rw [pow_zero] at this; nlinarith [Nat.cast_nonneg (α := ℝ) A]
        have h5 : (B : ℝ) * ρ ≤ B * (ρ : ℝ) ^ 14 := by
          have := hp 1 (by norm_num); rw [pow_one] at this
          exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        have h6 : (A : ℝ) * (ρ : ℝ) ^ 7 ≤ A * (ρ : ℝ) ^ 14 :=
          mul_le_mul_of_nonneg_left (hp 7 (by norm_num)) (Nat.cast_nonneg _)
        have h7 : (2 * (A : ℝ) + B + 1) * (ρ : ℝ) ^ 14 ≤ Real.log 2 * (ρ : ℝ) ^ 15 := by
          rw [e1]
          have h8 : (2 * (A : ℝ) + B + 1) ≤ Real.log 2 * ρ := by nlinarith
          nlinarith
        nlinarith

namespace Consts
variable (K : Consts)

theorem le_rho {X : ℕ} (hX : 1 ≤ X) (m : ℕ) (hm : m ≤ K.PV + 3) : X ^ m ≤ K.rho X :=
  Nat.pow_le_pow_right hX hm

/-- `(a x + 1)² ≤ (a + 1)² x²` for `x ≥ 1`. -/
theorem sq_mul_add_one_le (a : ℕ) {x : ℕ} (hx : 1 ≤ x) : (a * x + 1) ^ 2 ≤ (a + 1) ^ 2 * x ^ 2 := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by rw [add_mul, one_mul]; omega) 2

/-- The number of gates in a cone is at most `X ^ 5` for large `X`. -/
theorem hitBound_le {k a X : ℕ} (hX : 1 ≤ X) (h : k * ((2 * a + 1) ^ 2 * (2 * (k * a) + 1) ^ 2) ≤ X) :
    hitBound k (a * X) ≤ X ^ 5 := by
  have h1 : (2 * (a * X) + 1) ^ 2 ≤ (2 * a + 1) ^ 2 * X ^ 2 := by
    have := sq_mul_add_one_le (2 * a) hX; rwa [mul_assoc] at this
  have h2 : (2 * (k * (a * X)) + 1) ^ 2 ≤ (2 * (k * a) + 1) ^ 2 * X ^ 2 := by
    have := sq_mul_add_one_le (2 * (k * a)) hX
    rwa [mul_assoc, mul_assoc] at this
  calc hitBound k (a * X) ≤ k * ((2 * a + 1) ^ 2 * X ^ 2 * ((2 * (k * a) + 1) ^ 2 * X ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = k * ((2 * a + 1) ^ 2 * (2 * (k * a) + 1) ^ 2) * X ^ 4 := by ring
    _ ≤ X * X ^ 4 := Nat.mul_le_mul_right _ h
    _ = X ^ 5 := by ring

/-- **The conditions on `X` hold for all large `X`.** -/
theorem exists_good {cV c : ℝ} (hcV : 0 < cV) (hc : 0 ≤ c) (hc2 : c ≤ cV / 2) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, K.Good X cV c := by
  obtain ⟨X₁, h1⟩ := pow_add_two_le ((K.PV + 3) * 15)
  obtain ⟨X₂, -, h2⟩ := poly_le_pow (K.CP * (41 * K.KV + K.PV + 1)) (K.PV + 1)
  obtain ⟨ρ₁, -, h3⟩ := err_le (18 + K.CP + 196 * kw) (K.CP + 5)
  obtain ⟨ρ₂, -, h4⟩ := err_le (6 + 4 * (6 * K.A + 1) ^ 2) 0
  obtain ⟨ρ₃, -, h5⟩ := err_le K.CP K.CP
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = (4 * (kw * (6000 * K.KV)) + 1) ^ 2 * kw +
    (2 * (kw * (6000 * K.KV)) + 1) ^ 2 * K.CP + 9 * (4 * K.A + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = (K.k + 74) * ((2 * (40 * K.KV) + 1) ^ 2 *
    (2 * ((K.k + 74) * (40 * K.KV)) + 1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨M₃, hM₃⟩ : ∃ M, M = kw * (6000 * K.KV) := ⟨_, rfl⟩
  refine ⟨16 + X₁ + X₂ + ρ₁ + ρ₂ + ρ₃ + M₁ + M₂ + M₃ + (5 * K.A + 2) + ⌈4 / cV⌉₊, fun X hX => ?_⟩
  have hX16 : 16 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hρX : X ≤ K.rho X := by simpa using K.le_rho hX1 1 (by omega)
  have hρ2 : X ^ 2 ≤ K.rho X := K.le_rho hX1 2 (by omega)
  have hρ3 : X ^ 3 ≤ K.rho X := K.le_rho hX1 3 (by omega)
  have hρ1 : 1 ≤ K.rho X := hX1.trans hρX
  have hacc : K.acc X + 2 ≤ 2 ^ X := by
    have := h1 X (by omega)
    rwa [pow_mul] at this
  have hidx : indexSize (K.acc X) ≤ X := Nat.clog_le_of_le_pow hacc
  have hlog : Nat.log 2 (K.acc X + 2) ≤ X := (Nat.log_mono_right hacc).trans_eq (Nat.log_pow one_lt_two X)
  -- the errors, for `ρ ≥ X`
  have hρr : (1 : ℝ) ≤ K.rho X := by exact_mod_cast hρ1
  have hpow : ∀ {a b : ℕ}, a ≤ b → (K.rho X : ℝ) ^ a ≤ (K.rho X : ℝ) ^ b := fun h => pow_le_pow_right₀ hρr h
  have he : K.err X = (1 / 2) ^ (K.rho X ^ 15) := rfl
  have he0 : 0 < K.err X := by rw [he]; positivity
  have ht : (X : ℝ) ≤ X * Real.log X := by
    have h6 : Real.exp 1 ≤ X := by
      have := Real.exp_one_lt_d9
      have h7 : (16 : ℝ) ≤ X := by exact_mod_cast hX16
      linarith
    have h8 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le (by positivity)).mpr h6
    nlinarith [Nat.cast_nonneg (α := ℝ) X]
  have hscale : 3 * Real.exp (-(cV * (X * Real.log X))) ≤ Real.exp (-(c * (X * Real.log X))) := by
    have h6 : 4 ≤ cV * X := by
      have h7 : 4 / cV ≤ X := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 / cV⌉₊ ≤ X))
      rwa [div_le_iff₀ hcV, mul_comm] at h7
    have h8 : (3 : ℝ) ≤ Real.exp (cV / 2 * (X * Real.log X)) := by
      have := Real.add_one_le_exp (cV / 2 * (X * Real.log X))
      nlinarith
    calc 3 * Real.exp (-(cV * (X * Real.log X))) ≤
        Real.exp (cV / 2 * (X * Real.log X)) * Real.exp (-(cV * (X * Real.log X))) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp (-(cV / 2 * (X * Real.log X))) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by
          rw [Real.exp_le_exp]
          have : c * (X * Real.log X) ≤ cV / 2 * (X * Real.log X) :=
            mul_le_mul_of_nonneg_right hc2 ((Nat.cast_nonneg X).trans ht)
          linarith
  refine ⟨hX16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hscale, hscale.trans ?_⟩
  · -- the work of the rounded list
    have h6 : (X + 1) ^ K.PR ≤ (X + 1) ^ (2 * K.PR + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : X + 1 ≤ (X + 1) ^ (2 * K.PR + 3) := Nat.le_self_pow (by omega) _
    have h8 : K.PR * (X + 1) ^ K.PR ≤ K.PR * (X + 1) ^ (2 * K.PR + 3) := Nat.mul_le_mul_left _ h6
    calc _ ≤ 2 * (K.PR * (X + 1) ^ (2 * K.PR + 3)) + 2 * (X + 1) ^ (2 * K.PR + 3) := by omega
      _ ≤ _ := by
          have : (2 * K.PR + 3) * (X + 1) ^ (2 * K.PR + 3) = 2 * (K.PR * (X + 1) ^ (2 * K.PR + 3)) +
            3 * (X + 1) ^ (2 * K.PR + 3) := by ring
          omega
  · -- the range is larger than the work
    have h6 : K.work X ≤ K.PV * (X + 1) ^ (K.PV + 1) := by
      unfold work
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have h7 : X + 1 ≤ (X + 1) ^ (K.PV + 1) := Nat.le_self_pow (by omega) _
    calc K.CP * (40 * K.KV * X + K.work X + K.KV * X + 1) ≤
        K.CP * ((41 * K.KV + K.PV + 1) * (X + 1) ^ (K.PV + 1)) := by
          refine Nat.mul_le_mul_left _ ?_
          have h8 : K.KV * X ≤ K.KV * (X + 1) ^ (K.PV + 1) := Nat.mul_le_mul_left _ (by omega)
          have h9 : (41 * K.KV + K.PV + 1) * (X + 1) ^ (K.PV + 1) = 41 * (K.KV * (X + 1) ^ (K.PV + 1)) +
            K.PV * (X + 1) ^ (K.PV + 1) + (X + 1) ^ (K.PV + 1) := by ring
          have h10 : 40 * K.KV * X = 40 * (K.KV * X) := mul_assoc _ _ _
          omega
      _ = K.CP * (41 * K.KV + K.PV + 1) * (X + 1) ^ (K.PV + 1) := by ring
      _ ≤ X ^ (K.PV + 1 + 1) := h2 X (by omega)
      _ ≤ K.rho X := K.le_rho hX1 _ (by omega)
  · -- the radius of the weak gates
    calc kw * (6000 * K.KV * X) = M₃ * X := by rw [hM₃]; ring
      _ ≤ X * X := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ 2 := by ring
      _ ≤ _ := hρ2
  · calc 5 * (K.A * X) + 2 * X = (5 * K.A + 2) * X := by ring
      _ ≤ X * X := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ 2 := by ring
      _ ≤ _ := hρ2
  · -- the number of gates at a site
    have h6 : (4 * (kw * (6000 * K.KV * X)) + 1) ^ 2 ≤ (4 * (kw * (6000 * K.KV)) + 1) ^ 2 * X ^ 2 := by
      have := sq_mul_add_one_le (4 * (kw * (6000 * K.KV))) hX1
      rwa [mul_assoc, mul_assoc] at this
    have h7 : (2 * (kw * (6000 * K.KV * X)) + 1) ^ 2 ≤ (2 * (kw * (6000 * K.KV)) + 1) ^ 2 * X ^ 2 := by
      have := sq_mul_add_one_le (2 * (kw * (6000 * K.KV))) hX1
      rwa [mul_assoc, mul_assoc] at this
    have h8 : (4 * (K.A * X) + 1) ^ 2 ≤ (4 * K.A + 1) ^ 2 * X ^ 2 := by
      have := sq_mul_add_one_le (4 * K.A) hX1; rwa [mul_assoc] at this
    have h9 : (2 * X + 1) ^ 2 ≤ 9 * X ^ 2 := by have := sq_mul_add_one_le 2 hX1; linarith
    have h10 : X ^ 2 ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
    calc _ ≤ ((4 * (kw * (6000 * K.KV)) + 1) ^ 2 * X ^ 2 * kw +
          (2 * (kw * (6000 * K.KV)) + 1) ^ 2 * X ^ 2 * K.CP) +
          9 * X ^ 2 * ((4 * K.A + 1) ^ 2 * X ^ 2 * X ^ 4) := by gcongr
      _ = ((4 * (kw * (6000 * K.KV)) + 1) ^ 2 * kw + (2 * (kw * (6000 * K.KV)) + 1) ^ 2 * K.CP) * X ^ 2 +
          9 * (4 * K.A + 1) ^ 2 * X ^ 8 := by ring
      _ ≤ ((4 * (kw * (6000 * K.KV)) + 1) ^ 2 * kw + (2 * (kw * (6000 * K.KV)) + 1) ^ 2 * K.CP) * X ^ 8 +
          9 * (4 * K.A + 1) ^ 2 * X ^ 8 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h10) _
      _ = M₁ * X ^ 8 := by rw [hM₁]; ring
      _ ≤ X * X ^ 8 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ X ^ 12 := by rw [← pow_succ']; exact Nat.pow_le_pow_right hX1 (by norm_num)
      _ = (X ^ 3) ^ 4 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hρ3 4
  · -- the errors of a branch
    have h6 : hitBound (K.k + 74) (40 * K.KV * X) ≤ K.rho X ^ 5 :=
      (hitBound_le hX1 (by rw [← hM₂]; omega)).trans (Nat.pow_le_pow_left hρX 5)
    have h6' : (hitBound (K.k + 74) (40 * K.KV * X) : ℝ) ≤ (K.rho X : ℝ) ^ 5 := by exact_mod_cast h6
    have h7 : (6 * K.rho X + 1) ^ 2 * kw ≤ 49 * kw * K.rho X ^ 2 := by
      have := Nat.mul_le_mul_right kw (sq_mul_add_one_le 6 hρ1)
      calc _ ≤ (6 + 1) ^ 2 * K.rho X ^ 2 * kw := this
        _ = _ := by ring
    have h7' : (((6 * K.rho X + 1) ^ 2 * kw : ℕ) : ℝ) ≤ 49 * kw * (K.rho X : ℝ) ^ 2 := by exact_mod_cast h7
    refine le_trans ?_ (h3 (K.rho X) (by omega))
    rw [← he]
    have h8 : (K.rho X : ℝ) ^ 5 ≤ (K.rho X : ℝ) ^ (K.CP + 5) := hpow (by omega)
    have h9 : (K.rho X : ℝ) ^ K.CP ≤ (K.rho X : ℝ) ^ (K.CP + 5) := hpow (by omega)
    have h10 : (1 : ℝ) ≤ (K.rho X : ℝ) ^ (K.CP + 5) := one_le_pow₀ hρr
    have hkw0 : (0 : ℝ) ≤ kw := Nat.cast_nonneg _
    have hCP0 : (0 : ℝ) ≤ K.CP := Nat.cast_nonneg _
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    · calc 6 * ((2 * (hitBound (K.k + 74) (40 * K.KV * X) : ℝ) + 1) * K.err X) +
            K.CP * (K.rho X : ℝ) ^ K.CP * K.err X
          = (6 * (2 * (hitBound (K.k + 74) (40 * K.KV * X) : ℝ) + 1) +
              K.CP * (K.rho X : ℝ) ^ K.CP) * K.err X := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ he0.le
            push_cast
            have h11 : (K.CP : ℝ) * (K.rho X : ℝ) ^ K.CP ≤ K.CP * (K.rho X : ℝ) ^ (K.CP + 5) :=
              mul_le_mul_of_nonneg_left h9 hCP0
            have h12 : (0 : ℝ) ≤ 196 * kw * (K.rho X : ℝ) ^ (K.CP + 5) := by positivity
            nlinarith
    · push_cast at h7' ⊢
      have h11 : (K.rho X : ℝ) ^ 2 ≤ (K.rho X : ℝ) ^ 7 := hpow (by norm_num)
      have h12 : (0 : ℝ) ≤ (18 + K.CP) * (K.rho X : ℝ) ^ 7 := by positivity
      have h13 : 49 * (kw : ℝ) * (K.rho X : ℝ) ^ 2 ≤ 49 * kw * (K.rho X : ℝ) ^ 7 :=
        mul_le_mul_of_nonneg_left h11 (by positivity)
      linarith
  · -- the errors of the weak list
    have h7 : (6 * (K.A * X) + 1) ^ 2 * X ^ 4 ≤ (6 * K.A + 1) ^ 2 * K.rho X ^ 7 := by
      have h8 := sq_mul_add_one_le (6 * K.A) hX1
      rw [mul_assoc] at h8
      calc _ ≤ (6 * K.A + 1) ^ 2 * X ^ 2 * X ^ 4 := Nat.mul_le_mul_right _ h8
        _ = (6 * K.A + 1) ^ 2 * X ^ 6 := by ring
        _ ≤ (6 * K.A + 1) ^ 2 * K.rho X ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hρX 6)
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hρ1 (by norm_num))
    have h7' : (((6 * (K.A * X) + 1) ^ 2 * X ^ 4 : ℕ) : ℝ) ≤ (6 * (K.A : ℝ) + 1) ^ 2 * (K.rho X : ℝ) ^ 7 := by
      exact_mod_cast h7
    refine le_trans ?_ (h4 (K.rho X) (by omega))
    rw [← he, pow_zero, mul_one]
    have h12 : (0 : ℝ) ≤ 6 * (K.rho X : ℝ) ^ 7 := by positivity
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ he0.le) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (by positivity)
    · push_cast
      have := sq_nonneg (6 * (K.A : ℝ) + 1)
      linarith
    · push_cast at h7' ⊢
      linarith
  · -- the defects
    refine le_trans ?_ (h5 (K.rho X) (by omega))
    rw [← he]
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  · rw [Real.exp_le_one_iff]
    have := mul_nonneg hc ((Nat.cast_nonneg X).trans ht)
    linarith

/-- **All costs are polynomial in `X`.** -/
theorem exists_poly (CE PE : ℕ) : ∃ P : ℕ, ∀ X : ℕ,
    (2 * hitBound (K.k + 74) (40 * K.KV * X) + 1) * K.depth X + 1 ≤ P * (X + 1) ^ P ∧
    K.CP * K.rho X ^ K.CP * (K.depth X + 1) ≤ P * (X + 1) ^ P ∧
    PE * (K.rho X + 1) ^ PE + 1 ≤ P * (X + 1) ^ P ∧
    6 * (CE * K.rho X) ≤ P * (X + 1) ^ P ∧ 6 * K.KV * X ≤ P * X := by
  let s : ℕ → ℕ := id
  have hX : PolyBound s fun X => X := .of_le fun _ => le_rfl
  have hc : ∀ a : ℕ, PolyBound s fun _ => a := fun a => .const a
  have hX1 := hX.add (hc 1)
  have hrho : PolyBound s fun X => K.rho X := hX.pow _
  have hacc : PolyBound s fun X => K.acc X := hrho.pow 15
  have hD0 : PolyBound s fun X => K.D0 X := ((hc K.Cs).mul ((((((((hc 2).mul ((hc K.A).mul hX)).add
    (hc 1)).pow 2).add ((hc K.PR).mul (hX1.pow K.PR))).add hacc).add (hc 1)).pow K.Ks)).add (hc 1)
  have hwork : PolyBound s fun X => K.work X := ((hc K.PV).mul (hX1.pow K.PV)).mul
    (((hacc.add (hc 2)).mono fun X => Nat.log_le_self 2 _).add (hc 1))
  have hdepth : PolyBound s fun X => K.depth X := ((hD0.mul ((hc K.PV).mul (((hX.add hacc).add (hc 1)).pow
    K.PV))).add hX).add hwork
  have hR : PolyBound s fun X => 40 * K.KV * X := (hc _).mul hX
  have hhit : PolyBound s fun X => hitBound (K.k + 74) (40 * K.KV * X) := (hc _).mul
    (((((hc 2).mul hR).add (hc 1)).pow 2).mul ((((hc 2).mul ((hc _).mul hR)).add (hc 1)).pow 2))
  obtain ⟨C, m, h⟩ := ((((((hc 2).mul hhit).add (hc 1)).mul hdepth).add (hc 1)).add
    (((hc K.CP).mul (hrho.pow K.CP)).mul (hdepth.add (hc 1)))).add
      ((((hc PE).mul ((hrho.add (hc 1)).pow PE)).add (hc 1)).add ((hc 6).mul ((hc CE).mul hrho)))
  refine ⟨C + m + 6 * K.KV, fun X => ?_⟩
  have h1 := h X
  have h2 : C * (X + 1) ^ m ≤ (C + m + 6 * K.KV) * (X + 1) ^ (C + m + 6 * K.KV) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  simp only [s, id] at h1
  refine ⟨?_, ?_, ?_, ?_, Nat.mul_le_mul_right _ (by omega)⟩ <;> omega

end Consts

end Numbers

/-! ### The assembly -/

section Assembly
variable {q : ℕ} [NeZero q]

/-- The scales of the repair at the range `ρ ≥ X`. -/
theorem exists_scales {Cr : ℕ} (hCr : 1 ≤ Cr) {c : ℝ} (hc1 : c ≤ 1) :
    ∃ ρ₀ : ℕ, ∀ ρ ≥ ρ₀, ∀ X : ℕ, 1 ≤ X → X ≤ ρ →
      Real.exp (-(ρ : ℝ) ^ 2) ≤ Real.exp (-(c * (X * Real.log X))) ∧
      Real.exp (-(ρ : ℝ) ^ 2) ≤ Real.exp (-(c * ((6 * (Cr * ρ) : ℕ) * Real.log (6 * (Cr * ρ) : ℕ)))) ∧
      Real.exp (-(ρ : ℝ) ^ 14) ≤ Real.exp (-(c * ((6 * (Cr * ρ) : ℕ) * Real.log (6 * (Cr * ρ) : ℕ)))) := by
  refine ⟨4 * (6 * Cr) ^ 3, fun ρ hρ X hX hXρ => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXρ' : (X : ℝ) ≤ ρ := by exact_mod_cast hXρ
  have hρ1 : (1 : ℝ) ≤ ρ := hX1.trans hXρ'
  have hCr' : (1 : ℝ) ≤ Cr := by exact_mod_cast hCr
  have ha : (1 : ℝ) ≤ 6 * Cr := by linarith
  have hρ' : 4 * (6 * (Cr : ℝ)) ^ 3 ≤ ρ := by exact_mod_cast hρ
  have h1 : c * ((6 * (Cr * ρ) : ℕ) * Real.log (6 * (Cr * ρ) : ℕ)) ≤ (ρ : ℝ) ^ 2 := by
    push_cast
    rw [show (6 : ℝ) * (Cr * ρ) = 6 * Cr * ρ by ring]
    set a : ℝ := 6 * Cr with hadef
    have hx : 0 < a * ρ := by positivity
    have h2 : Real.log (a * ρ) ≤ 2 * Real.sqrt (a * ρ) := by
      have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
      rw [Real.log_sqrt hx.le] at h3
      linarith
    have h4 : Real.sqrt (a * ρ) ≤ ρ / (2 * a) := by
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      nlinarith
    have h5 : 0 ≤ Real.log (a * ρ) := Real.log_nonneg (by nlinarith)
    calc c * (a * ρ * Real.log (a * ρ)) ≤ 1 * (a * ρ * Real.log (a * ρ)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ a * ρ * (2 * (ρ / (2 * a))) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hx.le
      _ = (ρ : ℝ) ^ 2 := by field_simp
  refine ⟨?_, ?_, ?_⟩ <;> rw [Real.exp_le_exp]
  · have h2 : Real.log X ≤ X := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h3 : 0 ≤ (X : ℝ) * Real.log X := mul_nonneg (by linarith) (Real.log_nonneg hX1)
    nlinarith
  · linarith
  · have h2 : (ρ : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 14 := pow_le_pow_right₀ hρ1 (by norm_num)
    linarith

theorem readyBranch_mono {L : ℕ} [NeZero L] {k d ρ r r' Cr Cr' F D T : ℕ} {η δ : ℝ} {B : Op (Site L) q}
    (h : ReadyBranch k d ρ r η δ Cr F D T B) (hr : r ≤ r') (hCr : Cr ≤ Cr') :
    ReadyBranch k d ρ r' η δ Cr' F D T B := by
  obtain ⟨Z, i, c, ϱ, Ds, ws, us, R, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨Z, i, c, ϱ, Ds, ws, us, R, h1, h2, fun z => ⟨weakProduct_mono (h3 z).1
    (Nat.mul_le_mul_right _ hCr) le_rfl le_rfl, (h3 z).2⟩, h4, h5, fun z x => ?_, h7⟩
  obtain ⟨y, hy, hxy⟩ := h6 z x
  exact ⟨y, hy, hxy.trans hr⟩

end Assembly

end CircuitStep

open CircuitStep in
/-- **One change of scale with circuits, from its parts.** -/
theorem circuitStep_of {q r₀ : ℕ} [NeZero q] (hq : 2 ≤ q) (hroom : RoomStatement q r₀)
    (hvisits : VisitsStatement q) (hframes : PhysicalFramesStatement q)
    (hrepair : ExactRepairStatement q r₀) : CircuitStepStatement q r₀ := by
  intro k C₁ c₁ hC₁ hc₁
  -- the constants, in their order
  obtain ⟨CR, cR, C0R, pR, YR, PR, hCR, hcR, hC0R, hroom⟩ := hroom k C₁ c₁ hC₁ hc₁
  obtain ⟨Cs, Ks, hround⟩ := exists_rounded_list q hq
  obtain ⟨KV, PV, pV, XV, cV, hKV, hcV, hvis⟩ := hvisits CR cR (2 * PR + 3) hCR hcR
  obtain ⟨CP, hCP, hphy⟩ := hframes (k + 74)
  obtain ⟨C0E, PE, XE, hC0E, hrep⟩ := hrepair C₁ c₁ (768 * C₁ + 7) hC₁ hc₁ (by omega)
  let K : Consts := ⟨k, ⌈CR * (CR + 1)⌉₊, PR, Cs, Ks, KV, PV, CP⟩
  obtain ⟨c, hc⟩ : ∃ c, c = min (min cR (cV / 2)) 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact lt_min (lt_min hcR (by linarith)) one_pos
  have hccR : c ≤ cR := by rw [hc]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hccV : c ≤ cV / 2 := by rw [hc]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hc1 : c ≤ 1 := by rw [hc]; exact min_le_right _ _
  obtain ⟨X₁, hgood⟩ := K.exists_good hcV hc0.le hccV
  obtain ⟨ρ₁, hscales⟩ := exists_scales (Cr := 768 * C₁ + 7) (by omega) hc1
  obtain ⟨P, hP⟩ := K.exists_poly (768 * C₁ + 7) PE
  obtain ⟨p₁, hp₁⟩ : ∃ p, p = pR + pV + PV + 6 := ⟨_, rfl⟩
  obtain ⟨Y₀, hY₀⟩ : ∃ Y, Y = YR + XV + XE + X₁ + ρ₁ + k + CP + 1 := ⟨_, rfl⟩
  refine ⟨442 + (Consts.kw + (k + 74) + CP), 6000 * KV, P, p₁, Y₀, c, max C0R C0E, hc0,
    hC0R.trans (le_max_left _ _), ?_⟩
  intro L _ b G H hM hfacts hlogs y X s n n' ρ F D T η hy hyρ hρX hXL hGs hb hn hn' hlen hlen' hs1 hsX hsn
    hexp hη hF hD hT hres
  have hb0 : 0 ≤ 1 + b := by have := H.strength_nonneg; linarith
  have hy1 : 1 ≤ y := by omega
  have hρ1 : 1 ≤ ρ := hy1.trans hyρ
  have hpow : ∀ {a m : ℕ}, 1 ≤ a → m ≤ p₁ → a ^ m ≤ a ^ p₁ := fun h hm => Nat.pow_le_pow_right h hm
  have hρX' : ∀ {m : ℕ}, m ≤ p₁ → ρ ^ m ≤ X := fun hm => (hpow hρ1 hm).trans hρX
  have hρX1 : ρ ≤ X := by simpa using hρX' (m := 1) (by omega)
  have hYX : Y₀ ≤ X := hy.trans (hyρ.trans hρX1)
  have hX1 : 1 ≤ X := by omega
  have hXL' : ∀ {m : ℕ}, m ≤ p₁ → X ^ m ≤ L := fun hm => (hpow hX1 hm).trans hXL
  have hXL1 : X ≤ L := by simpa using hXL' (m := 1) (by omega)
  have hF1 : 1 ≤ F := (Nat.one_le_iff_ne_zero.mpr (by unfold synthDepth; positivity)).trans hF
  have hFs : synthDepth q 1 ≤ F := (synthDepth_mono (by omega)).trans hF
  have hsl : 0 ≤ (s : ℝ) * Real.log s :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hs1))
  -- making room
  obtain ⟨Z, _, γ, w, R, us, l, hγ, hR, hus, hsum, hpre, hdata⟩ := hroom hM hfacts
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hb0).trans hlogs) (by omega) hyρ (hρX' (by omega)) hXL1
    hGs hb hn hn' hlen hlen' hs1 hsX hsn ((Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_right hccR hsl; linarith)).trans hexp) hη hF hD hT hres
  -- every branch is ready for the repair
  have hg : K.Good X cV c := hgood X (by omega)
  have hXρ : X ≤ K.rho X := by simpa using K.le_rho hX1 1 (by omega)
  obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := hP X
  have hCPL : K.CP * K.rho X ≤ L := by
    refine le_trans ?_ (hXL' (m := PV + 4) (by omega))
    rw [show PV + 4 = (PV + 3) + 1 by ring, pow_succ']
    exact Nat.mul_le_mul_right _ (show CP ≤ X by omega)
  have hready : ∀ z, ReadyBranch (Consts.kw + (k + 74) + CP) (6000 * KV * X) (K.rho X) (P * X)
      (Real.exp (-(c * (X * Real.log X)))) (Real.exp (-(K.rho X : ℝ) ^ 14)) (768 * C₁ + 7) F (P * (X + 1) ^ P)
      (P * (X + 1) ^ P) (gprod (us z).flatten * wprod (l z) *
        productOp (noisyDens (Real.exp (-(X : ℝ) ^ (1 / 20 : ℝ))) (w z) (R z)) * (wprod (l z))ᴴ *
          (gprod (us z).flatten)ᴴ) := fun z => by
    refine readyBranch_mono (readyBranch_of_room hq (K := K) (CR := CR) (cR := cR) hg hKV hphy hround hFs
      hF1 hCPL (hus z) hD ?_ hρX1 hCR hcR.le (Nat.le_ceil _) (hpre z) (hdata z) (fun l' h1 h2 h3 => ?_) hP1
      hP2 (by omega) ?_ ?_) hP5 (by omega)
    · calc K.k * ρ ≤ ρ * ρ := Nat.mul_le_mul_right _ (show k ≤ ρ by omega)
        _ = ρ ^ 2 := by ring
        _ ≤ X := hρX' (by omega)
    · exact hvis l' (w z) (R z) (by omega) hy1 ((Nat.pow_le_pow_left hyρ _).trans (hρX' (by omega)))
        (hXL' (by omega)) (Nat.mul_pos hF1 (Nat.succ_pos _)) h1 h2 h3 (hR z)
    · change k + 74 ≤ _; omega
    · change CP ≤ _; omega
  -- the repair
  obtain ⟨hs2, hs3, hs4⟩ := hscales (K.rho X) (by omega) X hX1 hXρ
  have hle : K.rho X ≤ 6 * ((768 * C₁ + 7) * K.rho X) :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  refine ⟨6 * ((768 * C₁ + 7) * K.rho X), hXρ.trans hle, hP4, ?_⟩
  exact scaleResolutionI_of_ready hq hF1 hγ hsum hready (fun hD hs => hrep hM hfacts
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hb0).trans hlogs) (by omega) hXρ hn'
    (hGs.trans (hyρ.trans hρX1)) hlen' (hb.trans (by exact_mod_cast hyρ.trans hρX1)) hF hD hs) (by omega)
    (((Nat.le_mul_of_pos_left _ (by rw [Consts.kw_eq]; norm_num)).trans hg.radius).trans hle) hP3 hs2 hs3 hs4

end GibbsDepth
