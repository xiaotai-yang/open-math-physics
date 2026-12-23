import GibbsDepth.LineLocality
import GibbsDepth.OrdinaryReferenceAux
import GibbsDepth.OrientedBase

/-!
# The ordinary reference density at a prescribed margin (Section 12.5)

For a region `C` with an arbitrary set of ordinary terms, a margin `M ⊆ C` and a protected part `J ⊆ M` at
distance more than `Cm s` from `C \ M`, there is a faithful density `τ` on `C` with the log bound (276), a
channel from `M` to `C` that takes `τ_M` to `τ` and nearly preserves `J` for every input, Eq. (285), and the
bounds (286) for `log τ_M`. This is the data `Reg.StripReference` of `FieldsToPressure.lean`.

**Main results**
* `exists_ordinary_reference_uniform`: the constants depend only on the range `r₀`, on the ratio of the
  lengths and on the exponent `r`. All bounds are explicit in the number `q` of levels.
* `exists_ordinary_reference`: the version for fixed `q` and the ratio `10⁴`.

**The proof.** The density is `A A† / Tr A A†` for the oriented amplitude `A = G.tiltAmp H` of the terms in
`C`. The matrix part is in `OrdinaryReferenceAux.lean`, see `stripReference_of_amplitude`. This file verifies
its hypotheses.
* `exists_regularForm`: `A = Z e^{-K/2} E` with small errors, Eq. (249).
* `SiteCut`, `exists_siteCut`: the cut along the boundary of a square of whole cells around a protected site.
  By Eq. (251) and Lemma 17, `A = U e^{-K/2} A_o G (1 + E)`. Here `K` is ordinary, `A_o` is the exterior
  factor, the ratio `G` of the cut has log cost `O((1 + b) s)`, and the similarity by `G` hardly moves the
  evolution of the operators at the site. The exterior is arbitrary. It contains the complement of the margin.
* `SiteCut.polar`: Lemma 18 for the amplitude and for its row of partial matrix elements, Eq. (287).
* `exists_cone_bound`: Eq. (289). The similarity by `A` costs `O((1 + b) s²)` for each site of the support.
* `exists_params`: the choice of the time `T = (r + 3) s^{1/3}` in Lemma 18.

**The size of the errors.** The errors of the amplitude are of order `e^{-c s log s}`. The error of Lemma 18
is `e^{-T}`, and Lemma 17 allows times `T` up to a multiple of `√s / (1 + b)`. So the bound for the channel
is `e^{-r s^{1/3}}`, for any prescribed `r`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth
namespace OrdinaryReference
open OrientedBase Restoration Schedule LinkedOperations PolarLog

/-! ### Unions of cells -/

section Cells
variable {L r₀ : ℕ} [NeZero L] (G : Scales L r₀)

/-- The union of the cells that meet a set. For a ball this is a square of whole cells. -/
def cellsOf (W : Finset (Site L)) : Finset (Site L) := {z | G.idx 0 z ∈ W.image (G.idx 0)}

variable {G}

theorem mem_cellsOf {W : Finset (Site L)} {z : Site L} :
    z ∈ cellsOf G W ↔ ∃ y ∈ W, G.idx 0 y = G.idx 0 z := by
  rw [cellsOf, mem_filter_univ, mem_image]

theorem subset_cellsOf (W : Finset (Site L)) : W ⊆ cellsOf G W := fun z hz => mem_cellsOf.mpr ⟨z, hz, rfl⟩

theorem cellsOf_subset (W : Finset (Site L)) : cellsOf G W ⊆ thicken W (2 * G.side 0) := fun z hz => by
  obtain ⟨y, hy, h⟩ := mem_cellsOf.mp hz
  exact mem_thicken.mpr ⟨y, hy, G.dist_le_of_idx_eq h.symm⟩

/-- A term that crosses the boundary of a union of cells does not fit in a cell. -/
theorem lev_pos_of_crosses {W Z : Finset (Site L)} (h₁ : ¬ Z ⊆ cellsOf G W)
    (h₂ : ¬ Disjoint Z (cellsOf G W)) : 0 < G.lev Z := by
  by_contra h
  have h₃ : G.Inside 0 Z := G.lev_le_iff.mp (not_lt.mp h)
  obtain ⟨z, hz, hzQ⟩ := not_disjoint_iff.mp h₂
  obtain ⟨y, hy, h₄⟩ := mem_cellsOf.mp hzQ
  exact h₁ fun z' hz' => mem_cellsOf.mpr ⟨y, hy, h₄.trans (h₃ z hz z' hz')⟩

/-- The number of cells near a set. -/
theorem card_cells_near_le (G : Scales L r₀) (W : Finset (Site L)) (R : ℕ) :
    #((thicken W (R * G.s)).image (G.idx 0)) ≤ #W * (9 * (1 + R) ^ 2) := by
  have h₁ : (thicken W (R * G.s)).image (G.idx 0) ⊆
      W.biUnion fun y => (thicken {y} (R * G.s)).image (G.idx 0) := fun k hk => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
    obtain ⟨y, hy, h⟩ := mem_thicken.mp hz
    exact mem_biUnion.mpr ⟨y, hy, mem_image_of_mem _ (Scales.mem_ball.mpr h)⟩
  refine (card_le_card h₁).trans (card_biUnion_le_card_mul _ _ _ fun y _ => ?_)
  have h₃ := card_tileIdx_thicken_le (G.num_pos 0) G.s_pos (G.s_le_side 0) (Z := {y}) (d := 0)
    (fun a ha b hb => by
      rw [mem_singleton.mp ha, mem_singleton.mp hb, Site.dist_self]) (R * G.s)
  rwa [Nat.add_zero, Nat.mul_div_cancel _ G.s_pos] at h₃

end Cells

/-! ### The ratio of a cut -/

section Ratio
variable {L r₀ : ℕ} [NeZero L] {q : ℕ} {b : ℝ}

/-- The gates of the ratio of a cut lie within distance `O(s)` of the deleted terms. -/
theorem supp_ratioList (G : Scales L r₀) {H' H : Interaction L q r₀ b} {D : Finset (Finset (Site L))}
    (hD : ∀ Z ∈ D, 0 < G.lev Z) {g : Gate (Site L) q} (hg : g ∈ G.ratioList H' H D) :
    g.supp ⊆ nbhd (D.biUnion id) (769 * G.M ^ 2 * G.s) := by
  have key : ∀ (H : Interaction L q r₀ b), ∀ Z ∈ (G.tiltRule (q := q)).reach D,
      (G.tiltRule.gate (G.ops H) Z).supp ⊆ nbhd (D.biUnion id) (769 * G.M ^ 2 * G.s) := fun H Z hZ =>
    ((G.tiltRule.gate_supp (G.ops H) Z (Layout.mem_order_of_mem_reach hZ)).trans
      (Layout.region_subset_zone hZ)).trans (G.zone_subset (q := q) hD rapid_A).2
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp h
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg')
    exact key H' Z hZ
  · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp h
    exact key H Z hZ

/-- **The total cost of the ratio of a cut** is at most `O((1 + b) s)` for each cell near the deleted
terms. -/
theorem exists_ratio_cost (r₀ M : ℕ) : ∃ (C₀ K : ℝ), 1 ≤ C₀ ∧ 0 ≤ K ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H' H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {D : Finset (Finset (Site L))}, (∀ Z ∈ D, 0 < G.lev Z) →
        ((G.ratioList H' H D).map logCost).sum ≤ K * (1 + b) * G.s *
          #((nbhd (D.biUnion id) (769 * M ^ 2 * G.s)).image (G.idx 0)) := by
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := exists_cell_cost r₀ M
  refine ⟨C₀, 2 * K, hC₀, by positivity, ?_⟩
  intro L q _ b H' H G hM hs D hD
  set r := (G.tiltRule (q := q)).reach D with hr
  have hr' : r.Sublist G.order := Layout.reach_sublist _ _
  set T := (nbhd (D.biUnion id) (769 * M ^ 2 * G.s)).image (G.idx 0) with hT
  have hcell : ∀ Z ∈ r, G.idx 0 (Scales.anchor Z) ∈ T := fun Z hZ => by
    have h₃ := (G.zone_subset (q := q) hD rapid_A).2
    rw [hM] at h₃
    refine mem_image_of_mem _ (h₃ (Layout.region_subset_zone hZ ?_))
    rw [G.tiltRule_region (hr'.subset hZ)]
    exact G.anchor_mem_patch _
  have hsum : ∀ H : Interaction L q r₀ b,
      (r.map fun Z => logCost (G.tiltRule.gate (G.ops H) Z)).sum ≤ #T * (K * (1 + b) * G.s) := fun H => by
    rw [sum_eq_sum_cells (fun Z => G.idx 0 (Scales.anchor Z)) _ hcell, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun k _ => (h₁ H G hM hs).2 hr' k
  have e : ((G.ratioList H' H D).map logCost).sum =
      (r.map fun Z => logCost (G.tiltRule.gate (G.ops H') Z)).sum +
        (r.map fun Z => logCost (G.tiltRule.gate (G.ops H) Z)).sum := by
    rw [Scales.ratioList, List.map_append, List.sum_append, List.map_map, List.map_map]
    congr 1
    have e1 : (logCost ∘ Gate.symm : Gate (Site L) q → ℝ) = logCost := funext logCost_symm
    rw [e1, List.map_reverse, List.sum_reverse, List.map_map]
    rfl
  rw [e]
  refine (add_le_add (hsum H') (hsum H)).trans (le_of_eq ?_)
  ring

end Ratio

/-! ### The regular form of an oriented amplitude -/

section Regular

theorem alongLines_nil {L q : ℕ} [NeZero L] (X : Finset (Site L)) {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) :
    AlongLines ([] : List (Gate (Site L) q)) X K s := fun W _ d _ => by
  change (0 : ℝ) ≤ _
  positivity

/-- A bound for the total cost gives `AlongLines`. -/
theorem alongLines_of_total {L q : ℕ} [NeZero L] {N : List (Gate (Site L) q)} (X : Finset (Site L)) {K s : ℝ}
    (hK : 0 ≤ K) (h : (N.map logCost).sum ≤ K * s) : AlongLines N X K s := fun W _ d _ => by
  have h₁ : ((hit N W).map logCost).sum ≤ (N.map logCost).sum :=
    ((hit_sublist N W).map _).sum_le_sum fun c hc => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hc
      exact logCost_nonneg g
  refine h₁.trans (h.trans (mul_le_mul_of_nonneg_left ?_ hK))
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

theorem supportedOn_gatesOf {L q r₀ k C : ℕ} [NeZero L] {G : Scales L r₀} {c : ℝ} {X : Finset (Site L)}
    {ls : List (ℕ × List (Gate (Site L) q))} (h : GradedLayers G k C c X ls) :
    SupportedOn X (gprod (gatesOf ls)) := SupportedOn.list_prod fun M hM => by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hM
  obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  exact h.inside m hm g hgl

/-- The size of the errors of an amplitude on the set `X`. -/
def errSize {L r₀ : ℕ} (G : Scales L r₀) (c : ℝ) (X : Finset (Site L)) : ℝ :=
  Real.exp (#(X.image (G.idx 0)) * Real.exp (-c * (G.s * Real.log G.s))) - 1

/-- The factors of the regular form `A = Z e^{-K/2} E` of an oriented amplitude, Eq. (249). -/
structure RegularForm {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀)
    (X : Finset (Site L)) (ν : ℝ) (Z E Ei : Op (Site L) q) : Prop where
  factor : G.tiltAmp H = Z * gibbsRoot H.energy * E
  unitary_Z : Z ∈ unitary (Op (Site L) q)
  supp_Z : SupportedOn X Z
  supp_E : SupportedOn X E
  inv : E * Ei = 1
  near_Z : ‖Z - 1‖ ≤ ν
  near_E : ‖E - 1‖ ≤ ν
  near_Ei : ‖Ei - 1‖ ≤ ν

/-- **The oriented amplitude is regular**, with small errors, also after the similarity by a list of gates of
total cost `O((1 + b) s)`. -/
theorem exists_regularForm (r₀ M : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ (C₀ c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {X : Finset (Site L)}, (∀ Z, H.term Z ≠ 0 → Z ⊆ X) →
        ∃ Z E Ei : Op (Site L) q, RegularForm H G X (errSize G c X) Z E Ei ∧
          ∀ {N : List (Gate (Site L) q)}, (N.map logCost).sum ≤ κ * (1 + b) * G.s →
            ‖ginv N * (E - 1) * gprod N‖ ≤ errSize G c X := by
  obtain ⟨C₁, C, c₁, hC₁, -, h₁⟩ := oriented_regular r₀ M
  obtain ⟨C₂, c, hC₂, hc, h₂⟩ := oriented_errors r₀ M hκ
  refine ⟨max C₁ C₂, c, hC₁.trans (le_max_left _ _), hc, ?_⟩
  intro L q _ b H G hM hs X hX
  have hb := strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs
  obtain ⟨e₁, hu, hg⟩ := h₁ H G hM hs₁
  obtain ⟨gZ, gE⟩ := hg hX
  have hs0 : (0 : ℝ) ≤ G.s := Nat.cast_nonneg _
  have hk : 0 ≤ κ * (1 + b) := mul_nonneg hκ (by linarith)
  have key := h₂ H G hM hs₂ hX (alongLines_nil (q := q) X hk hs0)
  have h3 : ∀ Y : Op (Site L) q, ginv ([] : List (Gate (Site L) q)) * (Y - 1) *
      gprod ([] : List (Gate (Site L) q)) = Y - 1 := fun Y => by
    rw [ginv_nil, gprod_nil, Matrix.one_mul, Matrix.mul_one]
  simp only [h3] at key
  refine ⟨gprod (gatesOf (G.leftErr H)), gprod (gatesOf (G.rightErr H)), ginv (gatesOf (G.rightErr H)),
    ⟨e₁, gprod_mem_unitary hu, supportedOn_gatesOf gZ, supportedOn_gatesOf gE, gprod_mul_ginv _,
      key _ (by simp), key _ (by simp), key _ (by simp)⟩, fun {N} hN => ?_⟩
  exact h₂ H G hM hs₂ hX (alongLines_of_total X hk hN) _ (by simp)

variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q r₀ b} {G : Scales L r₀}
  {X : Finset (Site L)} {ν : ℝ} {Z E Ei : Op (Site L) q}

theorem energy_isHermitian (H : Interaction L q r₀ b) : H.energy.IsHermitian :=
  EvoAux.isHermitian_sum fun Z _ => H.hermitian Z

theorem supportedOn_energy (hX : ∀ Z, H.term Z ≠ 0 → Z ⊆ X) : SupportedOn X H.energy :=
  SupportedOn.sum fun Z _ => by
    by_cases h₀ : H.term Z = 0
    · rw [h₀]; exact supportedOn_zero _
    · exact (H.support Z).mono (hX Z h₀)

/-- The norm of a Hamiltonian without a constant term. -/
theorem norm_energy_le (h₀ : H.term ∅ = 0) (hX : ∀ Z, H.term Z ≠ 0 → Z ⊆ X) : ‖H.energy‖ ≤ b * #X := by
  classical
  have h₁ := EvoAux.sum_touching_le (J := univ) (w := fun Z => ‖H.term Z‖) (S := id) (X := X)
    (b := b) (fun Z _ => norm_nonneg _) fun x _ => H.strength x
  refine (norm_sum_le _ _).trans (le_trans ?_ (h₁.trans_eq (mul_comm _ _)))
  rw [← sum_filter_of_ne (s := univ) (p := fun Z => (id Z ∩ X).Nonempty) fun Z _ h => ?_]
  have h₂ : H.term Z ≠ 0 := norm_ne_zero_iff.mp h
  have h₃ : Z.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact h₂ h₀
  change (Z ∩ X).Nonempty
  rwa [inter_eq_left.mpr (hX Z h₂)]

namespace RegularForm

theorem supp_amp (h : RegularForm H G X ν Z E Ei) (hX : ∀ Z, H.term Z ≠ 0 → Z ⊆ X) :
    SupportedOn X (G.tiltAmp H) := by
  rw [h.factor]
  exact (h.supp_Z.mul ((supportedOn_energy hX).smul _).exp).mul h.supp_E

/-- The inverse of the amplitude. -/
theorem amp_inv (h : RegularForm H G X ν Z E Ei) :
    G.tiltAmp H * (Ei * (gibbsRoot H.energy)⁻¹ * Zᴴ) = 1 := by
  rw [h.factor]
  calc Z * gibbsRoot H.energy * E * (Ei * (gibbsRoot H.energy)⁻¹ * Zᴴ) =
        Z * gibbsRoot H.energy * (E * Ei) * (gibbsRoot H.energy)⁻¹ * Zᴴ := by simp only [Matrix.mul_assoc]
    _ = Z * (gibbsRoot H.energy * (gibbsRoot H.energy)⁻¹) * Zᴴ := by
        rw [h.inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [unit_mul_inv (isUnit_gibbsRoot _), Matrix.mul_one, unitary_mul_adj h.unitary_Z]

theorem inv_eq (h : RegularForm H G X ν Z E Ei) :
    (G.tiltAmp H)⁻¹ = Ei * (gibbsRoot H.energy)⁻¹ * Zᴴ := inv_eq_right_inv h.amp_inv

theorem norm_errors (h : RegularForm H G X ν Z E Ei) : ‖E‖ ≤ Real.exp ν ∧ ‖Ei‖ ≤ Real.exp ν := by
  have key : ∀ Y : Op (Site L) q, ‖Y - 1‖ ≤ ν → ‖Y‖ ≤ Real.exp ν := fun Y hY => by
    calc ‖Y‖ = ‖(Y - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ν + 1 := (norm_add_le _ _).trans (add_le_add hY norm_one_matrix_le)
      _ ≤ _ := Real.add_one_le_exp ν
  exact ⟨key E h.near_E, key Ei h.near_Ei⟩

/-- The norm of the amplitude and of its inverse. -/
theorem norm_amp (h : RegularForm H G X ν Z E Ei) {a : ℝ} (hK : ‖H.energy‖ ≤ a) :
    ‖G.tiltAmp H‖ ≤ Real.exp (a / 2 + ν) ∧ ‖(G.tiltAmp H)⁻¹‖ ≤ Real.exp (a / 2 + ν) := by
  obtain ⟨h₁, h₂⟩ := h.norm_errors
  obtain ⟨h₃, h₄⟩ := norm_gibbsRoot_le (energy_isHermitian H)
  have h₅ : Real.exp (‖H.energy‖ / 2) ≤ Real.exp (a / 2) := Real.exp_le_exp.mpr (by linarith)
  have hZ := norm_unitary_le h.unitary_Z
  have hZ' := norm_adj_unitary_le h.unitary_Z
  rw [h.inv_eq, h.factor, Real.exp_add]
  constructor
  · calc _ ≤ ‖Z‖ * ‖gibbsRoot H.energy‖ * ‖E‖ := norm_mul_three_le _ _ _
      _ ≤ 1 * Real.exp (a / 2) * Real.exp ν := by gcongr; exact h₃.trans h₅
      _ = _ := by rw [one_mul]
  · calc _ ≤ ‖Ei‖ * ‖(gibbsRoot H.energy)⁻¹‖ * ‖Zᴴ‖ := norm_mul_three_le _ _ _
      _ ≤ Real.exp ν * Real.exp (a / 2) * 1 := by gcongr; exact h₄.trans h₅
      _ = _ := by ring

end RegularForm
end Regular

/-! ### The cut around a protected site -/

section SiteCut
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ}

/-- **The cut around the site `x`**, Eqs. (251) and (287). The amplitude is `U e^{-K/2} A_o G (1 + E)` with a
unitary `U` and an ordinary Hamiltonian `K` near `x`, an exterior factor `A_o`, the ratio `G` of the cut and
an error `E`. The similarity by `G` hardly moves the evolution under `K` of the operators at `x`. -/
structure SiteCut (H : Interaction L q r₀ b) (G : Scales L r₀) (x : Site L) (R : ℕ) (ν Λ a δ T : ℝ)
    (U K Ao Gx Gi E : Op (Site L) q) : Prop where
  factor : G.tiltAmp H = U * (gibbsRoot K * Ao * Gx) * (1 + E)
  unitary_U : U ∈ unitary (Op (Site L) q)
  herm : K.IsHermitian
  inv : Gx * Gi = 1
  isUnit : IsUnit Ao
  supp_U : SupportedOn (thicken {x} (R * G.s)) U
  supp_K : SupportedOn (thicken {x} (R * G.s)) K
  supp_Ao : SupportedOn {x}ᶜ Ao
  supp_G : SupportedOn {x}ᶜ Gx
  comm : Commute Ao K
  near_U : ∀ P : Op (Site L) q, SupportedOn {x} P → ‖P‖ ≤ 1 → ‖P * U - U * P‖ ≤ 2 * ν
  near_E : ‖E‖ ≤ ν
  norm_G : ‖Gx‖ ≤ Real.exp Λ
  norm_Gi : ‖Gi‖ ≤ Real.exp Λ
  norm_K : ‖K‖ ≤ a
  norm_Ao : ‖Ao‖ ≤ Real.exp (a / 2 + 1)
  norm_Aoi : ‖Ao⁻¹‖ ≤ Real.exp (a / 2 + 1)
  quiet : ∀ P : Op (Site L) q, SupportedOn {x} P → ‖P‖ ≤ 1 → ∀ t, |t| ≤ T →
    ‖Gi * evo K t P * Gx - evo K t P‖ ≤ δ

/-- The terms that cross the boundary of the square. -/
def crossers (H : Interaction L q r₀ b) (Q : Finset (Site L)) : Finset (Finset (Site L)) := by
  classical exact {Z | H.term Z ≠ 0 ∧ ¬ Z ⊆ Q ∧ ¬ Disjoint Z Q}

theorem mem_crossers {H : Interaction L q r₀ b} {Q Z : Finset (Site L)} :
    Z ∈ crossers H Q ↔ H.term Z ≠ 0 ∧ ¬ Z ⊆ Q ∧ ¬ Disjoint Z Q := by
  classical
  rw [crossers, mem_filter_univ]

/-- The neighborhood of the crossing terms is an annulus around the site. -/
theorem nbhd_crossers {H : Interaction L q r₀ b} {G : Scales L r₀} {x z : Site L} {ρ r₁ : ℕ}
    (hz : z ∈ nbhd ((crossers H (cellsOf G (thicken {x} ρ))).biUnion id) r₁) :
    ρ < Site.dist z x + r₀ + r₁ ∧ Site.dist z x ≤ ρ + 2 * G.side 0 + r₀ + r₁ := by
  obtain ⟨y, hy, hyz⟩ := mem_nbhd.mp hz
  obtain ⟨Z, hZ, hyZ⟩ := mem_biUnion.mp hy
  obtain ⟨h₀, h₁, h₂⟩ := mem_crossers.mp hZ
  obtain ⟨u, hu, huQ⟩ := not_subset.mp h₁
  obtain ⟨v, hv, hvQ⟩ := not_disjoint_iff.mp h₂
  have hyZ : y ∈ Z := hyZ
  have d₁ : ρ < Site.dist u x := by
    by_contra h
    exact huQ (subset_cellsOf _ (Scales.mem_ball.mpr (not_lt.mp h)))
  have d₂ : Site.dist v x ≤ ρ + 2 * G.side 0 :=
    Scales.mem_ball.mp (thicken_thicken_subset _ _ _ (cellsOf_subset _ hvQ))
  have d₃ := H.range Z h₀ u hu y hyZ
  have d₄ := H.range Z h₀ y hyZ v hv
  have t₁ := Site.dist_triangle u y x
  have t₂ := Site.dist_triangle y z x
  have t₃ := Site.dist_triangle z y x
  have t₄ := Site.dist_triangle y v x
  rw [Site.dist_comm z y] at t₃
  constructor <;> omega

theorem log_card_le {R s n : ℕ} (hn : n ≤ (2 * (R * s) + 1) ^ 2) (hs : 0 < s) (h₁ : 8 ≤ Real.log s)
    (h₂ : Real.log (2 * R + 3 : ℕ) ≤ Real.log s) : Real.log (n + 2) ≤ s := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hR : (0 : ℝ) < (2 * R + 3 : ℕ) := by positivity
  have h₃ : ((n : ℝ) + 2) ≤ (((2 * R + 3 : ℕ) : ℝ) * s) ^ 2 := by
    have h₄ : (n : ℝ) ≤ (2 * (R * s) + 1) ^ 2 := by exact_mod_cast hn
    push_cast
    have h₅ : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have h₆ : (0 : ℝ) ≤ R * s := by positivity
    nlinarith
  have h₄ : Real.log (n + 2) ≤ 2 * (Real.log (2 * R + 3 : ℕ) + Real.log s) := by
    refine (Real.log_le_log (by positivity) h₃).trans_eq ?_
    rw [Real.log_pow, Real.log_mul hR.ne' (by linarith)]
    norm_num
  have h₅ := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ Real.log s)
  rw [Real.exp_log (by linarith)] at h₅
  nlinarith

end SiteCut

/-- **The cut around a protected site.** The constants depend only on the range and on the ratio `M` of the
lengths. The Hamiltonian has no constant term, and its terms lie in `C`. -/
theorem exists_siteCut (r₀ M : ℕ) : ∃ (C₀ c K₀ : ℝ), 1 ≤ C₀ ∧ 0 < c ∧ 0 ≤ K₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → H.term ∅ = 0 → ∀ {C : Finset (Site L)},
        (∀ Z, H.term Z ≠ 0 → Z ⊆ C) → errSize G c C ≤ 1 → ∀ (x : Site L) {T : ℝ}, 1 ≤ T →
          (lineConst r₀ * (1 + b) * T) ^ 2 ≤ G.s → ∃ U K Ao Gx Gi E : Op (Site L) q,
            SiteCut H G x (1539 * M ^ 2)
              (Real.exp ((9 * (1 + 1539 * M ^ 2) ^ 2 : ℕ) * Real.exp (-c * (G.s * Real.log G.s))) - 1)
              (K₀ * (1 + b) * G.s) (b * #C) (2 * Real.exp (-(lineRate r₀ * G.s * Real.log G.s))) T
              U K Ao Gx Gi E := by
  classical
  obtain ⟨C₁, K₁, hC₁, hK₁, h₁⟩ := exists_ratio_cost r₀ M
  set n₀ : ℕ := 9 * (1 + 1539 * M ^ 2) ^ 2 with hn₀
  set κ : ℝ := K₁ * n₀ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  obtain ⟨C₂, c, hC₂, hc, h₂⟩ := exists_regularForm r₀ M hκ0
  have hl := lineConst_pos r₀
  refine ⟨C₁ + C₂ + lineConst r₀ * (1 + κ) + 8 + Real.log (2 * (1539 * M ^ 2) + 3 : ℕ), c, κ, ?_, hc, hκ0, ?_⟩
  · have : 0 ≤ Real.log (2 * (1539 * M ^ 2) + 3 : ℕ) := Real.log_natCast_nonneg _
    have : 0 ≤ lineConst r₀ * (1 + κ) := by positivity
    linarith
  intro L q _ b H G hM hs h₀ C hC hν x T hT hT'
  have hb := strength_nonneg H
  have hlog0 : 0 ≤ Real.log (2 * (1539 * M ^ 2) + 3 : ℕ) := Real.log_natCast_nonneg _
  have hq0 : 0 ≤ lineConst r₀ * (1 + κ) := by positivity
  have hs' : ∀ C' : ℝ, 0 ≤ C' → C' ≤ C₁ + C₂ + lineConst r₀ * (1 + κ) + 8 +
      Real.log (2 * (1539 * M ^ 2) + 3 : ℕ) → C' * (1 + b) ≤ Real.log G.s := fun C' _ h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hs₁ := hs' C₁ (by linarith) (by linarith)
  have hs₂ := hs' C₂ (by linarith) (by linarith)
  have hs₃ := hs' _ hq0 (by linarith)
  have hs₄ : 8 ≤ Real.log G.s := by
    have := hs' 8 (by norm_num) (by linarith)
    linarith
  have hs₅ : Real.log (2 * (1539 * M ^ 2) + 3 : ℕ) ≤ Real.log G.s := by
    have := hs' _ hlog0 (by linarith)
    nlinarith
  have hspos := G.s_pos
  have hsr : (0 : ℝ) < G.s := by exact_mod_cast hspos
  have hMM : 10000 ≤ M := hM ▸ G.hM
  -- lengths
  set r₁ : ℕ := 769 * M ^ 2 * G.s with hr₁
  set ρ : ℕ := 769 * M ^ 2 * G.s + 2 * G.s with hρ
  have hr : r₀ < G.s := by have := G.hs; omega
  have hside : G.side 0 ≤ M * G.s := by have := G.side_zero_succ_le; rw [hM] at this; omega
  have hR : ρ + 2 * G.side 0 + r₀ + r₁ ≤ 1539 * M ^ 2 * G.s := by
    have e₁ : 2 * M * G.s + 3 * G.s ≤ M ^ 2 * G.s := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    have e₂ : 1539 * M ^ 2 * G.s = 769 * M ^ 2 * G.s + 769 * M ^ 2 * G.s + M ^ 2 * G.s := by ring
    have e₃ : 2 * (M * G.s) = 2 * M * G.s := by ring
    omega
  -- the square and the cut
  set Q := cellsOf G (thicken {x} ρ) with hQ
  set D := crossers H Q with hD
  have hDpos : ∀ Z ∈ D, 0 < G.lev Z := fun Z hZ => by
    obtain ⟨-, h₃, h₄⟩ := mem_crossers.mp hZ
    exact lev_pos_of_crosses h₃ h₄
  set Nb := nbhd (D.biUnion id) (769 * M ^ 2 * G.s) with hNb
  have hNb₁ : ∀ z ∈ Nb, G.s < Site.dist z x := fun z hz => by
    have h₃ := (nbhd_crossers hz).1
    omega
  have hNb₂ : Nb ⊆ thicken {x} (1539 * M ^ 2 * G.s) := fun z hz =>
    Scales.mem_ball.mpr ((nbhd_crossers hz).2.trans hR)
  have hQ₂ : Q ⊆ thicken {x} (1539 * M ^ 2 * G.s) :=
    ((cellsOf_subset _).trans (thicken_thicken_subset _ _ _)).trans (thicken_mono Subset.rfl (by omega))
  have hxQ : x ∈ Q := subset_cellsOf _ (Scales.mem_ball.mpr ((Site.dist_self x).trans_le (Nat.zero_le _)))
  have hcells : ∀ Y : Finset (Site L), Y ⊆ thicken {x} (1539 * M ^ 2 * G.s) →
      #(Y.image (G.idx 0)) ≤ n₀ := fun Y hY => by
    have h₃ := card_cells_near_le G {x} (1539 * M ^ 2)
    rw [card_singleton, one_mul] at h₃
    exact (card_le_card (image_subset_image hY)).trans h₃
  -- the cut
  set H' := H.only fun Z => Z ∉ D with hH'
  have hH'D : ∀ Z, Z ∉ D → H'.term Z = H.term Z := fun Z hZ =>
    Interaction.only_term_of_pos (H := H) (A := fun Z => Z ∉ D) hZ
  obtain ⟨cut, hUc, sUc, sGc, -⟩ := G.tiltAmp_cut H hDpos
  rw [hM] at sUc sGc
  set Uc := (G.stepRule rapid_A).ratio ((G.ops H).cut D) (G.ops H) with hUcdef
  set N := G.ratioList H' H D with hN
  have eN : gprod N = G.tiltRule.ratio ((G.ops H).cut D) (G.ops H) := by
    rw [hN, G.gprod_ratioList hH'D, G.ops_cut]
  rw [← eN] at cut sGc
  have hNsupp : ∀ g ∈ N, g.supp ⊆ Nb := fun g hg => by
    have h₃ := supp_ratioList G hDpos hg
    rwa [hM] at h₃
  have hNcost : (N.map logCost).sum ≤ κ * (1 + b) * G.s := by
    refine (h₁ H' H G hM hs₁ hDpos).trans ?_
    have h₃ : ((#(Nb.image (G.idx 0)) : ℕ) : ℝ) ≤ n₀ := by exact_mod_cast hcells Nb hNb₂
    have h₄ : 0 ≤ K₁ * (1 + b) * G.s := by positivity
    calc _ ≤ K₁ * (1 + b) * G.s * n₀ := mul_le_mul_of_nonneg_left h₃ h₄
      _ = _ := by rw [hκ]; ring
  -- the two sides
  have hsides : ∀ Z, H'.term Z ≠ 0 → Z ⊆ Q ∨ Z ⊆ Qᶜ := fun Z hZ => by
    have h₃ : Z ∉ D := fun h => hZ (Interaction.only_term_of_neg (H := H) (A := fun Z => Z ∉ D)
      (not_not.mpr h))
    rw [hH'D Z h₃] at hZ
    rw [subset_compl_iff_disjoint_right]
    by_contra h₄
    push Not at h₄
    exact h₃ (mem_crossers.mpr ⟨hZ, h₄.1, h₄.2⟩)
  obtain ⟨split, -, sAo⟩ := G.tiltAmp_split H' (disjoint_compl_right (a := Q)) hsides
  set Hi := H'.only fun Z => Z ⊆ Q with hHi
  set Ho := H'.only fun Z => ¬ Z ⊆ Q with hHo
  have term_le : ∀ {A : Finset (Site L) → Prop} [DecidablePred A] {H₁ : Interaction L q r₀ b}
      {Z : Finset (Site L)}, (H₁.only A).term Z ≠ 0 → A Z ∧ H₁.term Z ≠ 0 := by
    intro A _ H₁ Z hZ
    by_cases h₃ : A Z
    · rw [Interaction.only_term_of_pos h₃] at hZ; exact ⟨h₃, hZ⟩
    · exact absurd (Interaction.only_term_of_neg h₃) hZ
  have hiQ : ∀ Z, Hi.term Z ≠ 0 → Z ⊆ Q := fun Z hZ => (term_le hZ).1
  have hiC : ∀ Z, Hi.term Z ≠ 0 → Z ⊆ C := fun Z hZ => hC Z (term_le (term_le hZ).2).2
  have hoC : ∀ Z, Ho.term Z ≠ 0 → Z ⊆ C := fun Z hZ => hC Z (term_le (term_le hZ).2).2
  have hi0 : Hi.term ∅ = 0 := by
    by_contra h; exact (term_le (term_le h).2).2 h₀
  have ho0 : Ho.term ∅ = 0 := by
    by_contra h; exact (term_le (term_le h).2).2 h₀
  obtain ⟨Zi, Ei, Fi, rI, sim⟩ := h₂ Hi G hM hs₂ hiQ
  obtain ⟨Zo, Eo, Fo, rO, -⟩ := h₂ Ho G hM hs₂ hoC
  have hsmall : errSize G c Q ≤ Real.exp (n₀ * Real.exp (-c * (G.s * Real.log G.s))) - 1 := by
    refine sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) 1
    exact_mod_cast hcells Q hQ₂
  set ν := Real.exp (n₀ * Real.exp (-c * (G.s * Real.log G.s))) - 1 with hνdef
  set Ao := G.tiltAmp Ho with hAo
  set E := ginv N * (Ei - 1) * gprod N with hE
  have hGG : gprod N * ginv N = 1 := gprod_mul_ginv N
  have cAE : Commute Ao Ei := sAo.commute rI.supp_E disjoint_compl_left
  have eGE : gprod N * (1 + E) = Ei * gprod N := by
    calc gprod N * (1 + E) = gprod N + (gprod N * ginv N) * (Ei - 1) * gprod N := by
          rw [Matrix.mul_add, Matrix.mul_one, hE]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hGG, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have hsQ : ∀ z ∈ thicken {x} G.s, z ∉ Nb := fun z hz h => by
    have := hNb₁ z h
    have := Scales.mem_ball.mp hz
    omega
  refine ⟨Ucᴴ * Zi, Hi.energy, Ao, gprod N, ginv N, E, ⟨?_, mul_mem (unitary_adj hUc) rI.unitary_Z,
    energy_isHermitian Hi, hGG, ?_, (sUc.conjTranspose.mono hNb₂).mul (rI.supp_Z.mono hQ₂),
    (supportedOn_energy hiQ).mono hQ₂, sAo.mono ?_, sGc.mono ?_,
    sAo.commute (supportedOn_energy hiQ) disjoint_compl_left, fun P sP hP => ?_,
    (sim hNcost).trans hsmall, ?_, ?_, norm_energy_le hi0 hiC, ?_, ?_, fun P sP hP t ht => ?_⟩⟩
  · -- the factorization
    calc G.tiltAmp H = (Ucᴴ * Uc) * G.tiltAmp H := by rw [unitary_adj_mul hUc, Matrix.one_mul]
      _ = Ucᴴ * (G.tiltAmp Hi * Ao * gprod N) := by rw [Matrix.mul_assoc, cut, split]
      _ = Ucᴴ * (Zi * gibbsRoot Hi.energy * (Ei * Ao) * gprod N) := by
          rw [rI.factor]; simp only [Matrix.mul_assoc]
      _ = Ucᴴ * (Zi * gibbsRoot Hi.energy * Ao * (Ei * gprod N)) := by
          rw [← cAE.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← eGE]; simp only [Matrix.mul_assoc]
  · exact isUnit_of_mul rO.amp_inv
  · exact fun z hz => by
      rw [mem_compl, mem_singleton]
      rintro rfl
      exact (mem_compl.mp hz) hxQ
  · exact fun z hz => by
      rw [mem_compl, mem_singleton]
      rintro rfl
      exact hsQ z (Scales.mem_ball.mpr ((Site.dist_self z).trans_le (Nat.zero_le _))) hz
  · -- the unitary
    have c₁ : Commute P Ucᴴ := sP.commute sUc.conjTranspose (disjoint_left.mpr fun z hz h => by
      rw [mem_singleton.mp hz] at h
      exact hsQ x (Scales.mem_ball.mpr ((Site.dist_self x).trans_le (Nat.zero_le _))) h)
    have e : P * (Ucᴴ * Zi) - Ucᴴ * Zi * P = Ucᴴ * (P * (Zi - 1) - (Zi - 1) * P) := by
      calc P * (Ucᴴ * Zi) - Ucᴴ * Zi * P = Ucᴴ * P * Zi - Ucᴴ * Zi * P := by
            rw [← Matrix.mul_assoc, c₁.eq]
        _ = _ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
            abel
    rw [e]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_adj_unitary_le hUc)).trans ((EvoAux.norm_commutator_le _ _).trans ?_))
    have h₃ := rI.near_Z.trans hsmall
    calc 2 * ‖P‖ * ‖Zi - 1‖ ≤ 2 * 1 * ν := by gcongr
      _ = _ := by ring
  · exact (norm_gprod_le_exp fun g _ => costLE_logCost g).trans (Real.exp_le_exp.mpr hNcost)
  · exact (norm_ginv_le_exp fun g _ => costLE_logCost g).trans (Real.exp_le_exp.mpr hNcost)
  · exact (rO.norm_amp (norm_energy_le ho0 hoC)).1.trans (Real.exp_le_exp.mpr (by linarith))
  · exact (rO.norm_amp (norm_energy_le ho0 hoC)).2.trans (Real.exp_le_exp.mpr (by linarith))
  · -- locality, Lemma 17
    let P₀ : CoreHam L q r₀ b Empty :=
      ⟨Hi, univ, fun e => e.elim, fun e => e.elim, fun e => e.elim, fun e => e.elim⟩
    have hcores : P₀.cores = ∅ := by simp [CoreHam.cores]
    have etot : P₀.total + 0 = Hi.energy := by
      rw [add_zero, CoreHam.total, Finset.univ_eq_empty, sum_empty, add_zero]; rfl
    have hκ' : 0 ≤ κ * (1 + b) := by positivity
    have hcost : ∀ Y : Finset (Site L), ((hit N Y).map logCost).sum ≤ κ * (1 + b) * G.s := fun Y =>
      (((hit_sublist N Y).map _).sum_le_sum fun c hc => by
        obtain ⟨g, -, rfl⟩ := List.mem_map.mp hc
        exact logCost_nonneg g).trans hNcost
    have hcone : ConeCost (P₀.near {x}) Q N logCost (κ * (1 + b)) G.s G.s :=
      ⟨le_rfl, fun g _ => costLE_logCost g, fun l h₃ _ => (hcost _).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast h₃) hκ'), Or.inl hNcost⟩
    have hscale : LineScale (lineConst r₀) b T (κ * (1 + b)) G.s #Q := by
      refine ⟨hT, hκ', hT', ?_, ?_⟩
      · have h₃ : 1 + κ * (1 + b) ≤ (1 + κ) * (1 + b) := by nlinarith
        calc lineConst r₀ * (1 + κ * (1 + b)) ≤ lineConst r₀ * ((1 + κ) * (1 + b)) :=
              mul_le_mul_of_nonneg_left h₃ hl.le
          _ = lineConst r₀ * (1 + κ) * (1 + b) := by ring
          _ ≤ _ := hs₃
      · refine log_card_le (R := 1539 * M ^ 2) ?_ hspos hs₄ hs₅
        refine (card_le_card hQ₂).trans ((card_thicken_le {x} _).trans ?_)
        rw [card_singleton, one_mul]
    have h₃ := P₀.line_locality_self (W := Q) (fun Z _ hZ => hiQ Z hZ) hscale hcone
      (P₀.isCut_thicken _ T hr.le fun y _ z hz => by rw [hcores] at hz; exact absurd hz (notMem_empty z))
      (fun g hg => disjoint_left.mpr fun z hz hz' => hsQ z hz' (hNsupp g hg hz))
      isHermitian_zero (supportedOn_zero {x}) sP ht
    rw [etot] at h₃
    refine h₃.trans ?_
    have h₄ := Real.exp_pos (-(lineRate r₀ * G.s * Real.log G.s))
    nlinarith

/-! ### The effect of a few sites -/

section Cone
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀)

variable {G}

variable {H}

/-- **The similarity by the roots of the cells.** Only the terms in the cells that meet the support enter. -/
theorem norm_cellRoot_conj_le (h₀ : H.term ∅ = 0) {W : Finset (Site L)} {X : Op (Site L) q}
    (hX : SupportedOn W X) : SupportedOn (cellsOf G W) ((G.cellRoot H)⁻¹ * X * G.cellRoot H) ∧
      ‖(G.cellRoot H)⁻¹ * X * G.cellRoot H‖ ≤ ‖X‖ * Real.exp (b * #(cellsOf G W)) := by
  classical
  set W₂ := cellsOf G W with hW₂
  set Kn := ∑ Z ∈ G.internal with Z ⊆ W₂, H.term Z with hKn
  set Kf := ∑ Z ∈ G.internal with ¬ Z ⊆ W₂, H.term Z with hKf
  have hsum : G.cellHam H = Kn + Kf := (sum_filter_add_sum_filter_not _ _ _).symm
  have sn : SupportedOn W₂ Kn := SupportedOn.sum fun Z hZ => (H.support Z).mono (mem_filter.mp hZ).2
  have sf : SupportedOn W₂ᶜ Kf := SupportedOn.sum fun Z hZ => (H.support Z).mono fun z hz => by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hZ
    refine mem_compl.mpr fun h₃ => h₂ fun z' hz' => ?_
    obtain ⟨y, hy, h₄⟩ := mem_cellsOf.mp h₃
    have h₅ : G.Inside 0 Z := G.lev_le_iff.mp (G.mem_internal.mp h₁).le
    exact mem_cellsOf.mpr ⟨y, hy, h₄.trans (h₅ z hz z' hz')⟩
  have hn : Kn.IsHermitian := EvoAux.isHermitian_sum fun Z _ => H.hermitian Z
  have c₁ : Commute Kn Kf := sn.commute sf disjoint_compl_right
  have c₂ : Commute X Kf := (hX.mono (subset_cellsOf W)).commute sf disjoint_compl_right
  have eS : G.cellRoot H = gibbsRoot Kn * gibbsRoot Kf := by
    rw [Scales.cellRoot, hsum]; exact ex_add_of_commute c₁ _
  have un := isUnit_gibbsRoot Kn
  have uf := isUnit_gibbsRoot Kf
  have eSi : (G.cellRoot H)⁻¹ = (gibbsRoot Kf)⁻¹ * (gibbsRoot Kn)⁻¹ := by rw [eS, Matrix.mul_inv_rev]
  have c₃ : Commute (gibbsRoot Kn)⁻¹ (gibbsRoot Kf) :=
    (commute_inv (commute_ex (commute_ex c₁ (-(1 / 2))).symm (-(1 / 2)))).symm
  have c₄ : Commute X (gibbsRoot Kf) := commute_ex c₂ _
  have c₅ : Commute (gibbsRoot Kn) (gibbsRoot Kf) :=
    (commute_ex (commute_ex c₁ (-(1 / 2))).symm (-(1 / 2))).symm
  have e : (G.cellRoot H)⁻¹ * X * G.cellRoot H = (gibbsRoot Kn)⁻¹ * X * gibbsRoot Kn := by
    have c₆ : Commute ((gibbsRoot Kn)⁻¹ * X * gibbsRoot Kn) (gibbsRoot Kf) := (c₃.mul_left c₄).mul_left c₅
    rw [eSi, eS]
    calc (gibbsRoot Kf)⁻¹ * (gibbsRoot Kn)⁻¹ * X * (gibbsRoot Kn * gibbsRoot Kf) =
          (gibbsRoot Kf)⁻¹ * ((gibbsRoot Kn)⁻¹ * X * gibbsRoot Kn * gibbsRoot Kf) := by
          simp only [Matrix.mul_assoc]
      _ = (gibbsRoot Kf)⁻¹ * gibbsRoot Kf * ((gibbsRoot Kn)⁻¹ * X * gibbsRoot Kn) := by
          rw [c₆.eq, ← Matrix.mul_assoc]
      _ = _ := by rw [unit_inv_mul uf, Matrix.one_mul]
  have s₁ : SupportedOn W₂ (gibbsRoot Kn) := (sn.smul _).exp
  have s₂ : SupportedOn W₂ (gibbsRoot Kn)⁻¹ := s₁.of_mul_eq_one (unit_mul_inv un)
  rw [e]
  refine ⟨(s₂.mul (hX.mono (subset_cellsOf W))).mul s₁, ?_⟩
  -- the norm
  have nK : ‖Kn‖ ≤ b * #W₂ := by
    have h₁ := EvoAux.sum_touching_le (J := univ) (w := fun Z => ‖H.term Z‖) (S := id) (X := W₂)
      (b := b) (fun Z _ => norm_nonneg _) fun x _ => H.strength x
    refine (norm_sum_le _ _).trans (le_trans ?_ (h₁.trans_eq (mul_comm _ _)))
    rw [← sum_filter_of_ne (s := filter (fun Z => Z ⊆ W₂) G.internal) (p := fun Z => ‖H.term Z‖ ≠ 0)
      fun Z _ h => h]
    refine sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _
    obtain ⟨h₂, h₃⟩ := mem_filter.mp hZ
    have h₄ := (mem_filter.mp h₂).2
    refine (mem_filter_univ _).mpr ?_
    change (Z ∩ W₂).Nonempty
    rw [inter_eq_left.mpr h₄, nonempty_iff_ne_empty]
    rintro rfl
    exact h₃ (by rw [h₀, norm_zero])
  obtain ⟨n₁, n₂⟩ := norm_gibbsRoot_le hn
  calc _ ≤ ‖(gibbsRoot Kn)⁻¹‖ * ‖X‖ * ‖gibbsRoot Kn‖ := norm_mul_three_le _ _ _
    _ ≤ Real.exp (‖Kn‖ / 2) * ‖X‖ * Real.exp (‖Kn‖ / 2) := by gcongr
    _ = ‖X‖ * Real.exp ‖Kn‖ := by
        have : Real.exp ‖Kn‖ = Real.exp (‖Kn‖ / 2) * Real.exp (‖Kn‖ / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr nK) (norm_nonneg _)

end Cone

/-- **Eq. (289): the similarity by the amplitude for operators on a few sites.** Only the gates and the cells
in the cone of the support enter. -/
theorem exists_cone_bound (r₀ M : ℕ) : ∃ (C₀ K₁ : ℝ), 1 ≤ C₀ ∧ 0 ≤ K₁ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → H.term ∅ = 0 → ∀ {D₀ : Finset (Site L)} {P Ai : Op (Site L) q},
        SupportedOn D₀ P → ‖P‖ ≤ 1 → G.tiltAmp H * Ai = 1 →
          ‖Ai * P * G.tiltAmp H‖ ≤ Real.exp (K₁ * (1 + b) * G.s ^ 2 * #D₀) := by
  classical
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := exists_cell_cost r₀ M
  set R := 769 * M ^ 2 with hR
  refine ⟨C₀, 9 * R ^ 2 + 2 * (9 * (1 + R) ^ 2 * K), hC₀, by positivity, ?_⟩
  intro L q _ b H G hM hs h₀ D₀ P Ai sP hP hAi
  have hb := strength_nonneg H
  have hMM : 10000 ≤ M := hM ▸ G.hM
  have hspos := G.s_pos
  have hside : G.side 0 ≤ M * G.s := by have := G.side_zero_succ_le; rw [hM] at this; omega
  have hR' : 390 * G.side 0 + 768 * M ^ 2 * G.s ≤ R * G.s := by
    have e₁ : 390 * (M * G.s) ≤ M ^ 2 * G.s := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    have e₂ : R * G.s = 768 * M ^ 2 * G.s + M ^ 2 * G.s := by rw [hR]; ring
    omega
  -- the unitary steps
  set l := G.order.map (G.tiltRule.gate (G.ops H)) with hl
  set U := G.Uamp H 0 with hU
  have hUu : U ∈ unitary (Op (Site L) q) := G.Uamp_mem_unitary H 0
  have eA : G.tiltAmp H = Uᴴ * G.cellRoot H * gprod l := G.tiltAmp_eq H
  have uS : IsUnit (G.cellRoot H) := isUnit_gibbsRoot _
  have eAi : Ai = ginv l * (G.cellRoot H)⁻¹ * U := by
    have h₂ : G.tiltAmp H * (ginv l * (G.cellRoot H)⁻¹ * U) = 1 := by
      rw [eA]
      calc Uᴴ * G.cellRoot H * gprod l * (ginv l * (G.cellRoot H)⁻¹ * U) =
            Uᴴ * G.cellRoot H * (gprod l * ginv l) * (G.cellRoot H)⁻¹ * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (G.cellRoot H * (G.cellRoot H)⁻¹) * U := by
            rw [gprod_mul_ginv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [unit_mul_inv uS, Matrix.mul_one, unitary_adj_mul hUu]
    rw [← inv_eq_right_inv hAi, inv_eq_right_inv h₂]
  set W₁ := thicken D₀ (388 * G.side 0) with hW₁
  have s₁ : SupportedOn W₁ (U * P * Uᴴ) := by
    have e₁ : U = gprod (G.order.map (G.stepGate H rapid_A 0)) := G.Uamp_eq H 0
    have e₂ : Uᴴ = ginv (G.order.map (G.stepGate H rapid_A 0)) := by
      rw [e₁]
      refine (ginv_eq_conjTranspose fun g hg => ?_).symm
      obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hg
      exact G.stepGate_isUnitary H 0 Z
    have h₂ := supportedOn_conj_reverse (G.order.map (G.stepGate H rapid_A 0)) sP
    rw [← e₁, ← e₂] at h₂
    exact h₂.mono (G.cone_region_subset (List.Sublist.refl _) (fun Z _ => Subset.rfl) D₀).2
  have n₁ : ‖U * P * Uᴴ‖ ≤ 1 := (norm_conj_unitary_le hUu P).trans hP
  -- the cells
  obtain ⟨s₂, n₂⟩ := norm_cellRoot_conj_le (G := G) h₀ s₁
  set W₂ := cellsOf G W₁ with hW₂
  set X₂ := (G.cellRoot H)⁻¹ * (U * P * Uᴴ) * G.cellRoot H with hX₂
  have n₂' : ‖X₂‖ ≤ Real.exp (b * #W₂) :=
    n₂.trans (mul_le_of_le_one_left (Real.exp_pos _).le n₁)
  have hW₂' : thicken W₂ (768 * M ^ 2 * G.s) ⊆ thicken D₀ (R * G.s) := by
    refine (thicken_mono (cellsOf_subset W₁) le_rfl).trans ?_
    refine (thicken_thicken_subset _ _ _).trans ((thicken_thicken_subset _ _ _).trans ?_)
    exact thicken_mono Subset.rfl (by omega)
  -- the right gates
  have e : Ai * P * G.tiltAmp H = ginv l * X₂ * gprod l := by
    rw [eAi, eA, hX₂]; simp only [Matrix.mul_assoc]
  have n₃ := norm_conj_le (l := l) s₂ (c := logCost) fun g _ => costLE_logCost g
  -- the cost of the gates in the cone
  have hcost : ((hit l W₂).map logCost).sum ≤ #D₀ * (9 * (1 + R) ^ 2) * (K * (1 + b) * G.s) := by
    rw [hl, hit_map, List.map_map]
    set m := reached (fun Z => (G.tiltRule.gate (G.ops H) Z).supp) (fun _ => False) G.order W₂ with hm
    have hm₁ : m.Sublist (reached G.patch (fun _ => False) G.order W₂) :=
      reached_sublist_reached (List.Sublist.refl _) Subset.rfl (fun Z hZ =>
        (G.tiltRule.gate_supp (G.ops H) Z hZ).trans (G.tiltRule_region hZ).subset) fun _ _ => id
    have hm₂ : m.Sublist G.order := reached_sublist _ _ _ _
    set T := (thicken D₀ (R * G.s)).image (G.idx 0) with hT
    have hcell : ∀ Z ∈ m, G.idx 0 (Scales.anchor Z) ∈ T := fun Z hZ => by
      have h₂ := (G.reached_patch_subset (List.Sublist.refl _) W₂).1
      rw [hM] at h₂
      exact mem_image_of_mem _ (hW₂' (h₂ (mem_union_right _
        (subset_suppUnion (hm₁.subset hZ) (G.anchor_mem_patch Z)))))
    have h₃ : (m.map fun Z => logCost (G.tiltRule.gate (G.ops H) Z)).sum ≤ #T * (K * (1 + b) * G.s) := by
      rw [sum_eq_sum_cells (fun Z => G.idx 0 (Scales.anchor Z)) _ hcell, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun k _ => (h₁ H G hM hs).2 hm₂ k
    refine (show _ ≤ _ from h₃).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast card_cells_near_le G D₀ R
  -- the number of sites in the cells
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast hspos
  have hcard : (#W₂ : ℝ) ≤ #D₀ * (9 * R ^ 2 * G.s ^ 2) := by
    have h₂ : #W₂ ≤ #D₀ * (2 * (R * G.s) + 1) ^ 2 :=
      (card_le_card ((subset_thicken _ _).trans hW₂')).trans (card_thicken_le _ _)
    have h₃ : 1 ≤ R * G.s := Nat.mul_pos (by rw [hR]; positivity) hspos
    have h₄ : (2 * (R * G.s) + 1) ^ 2 ≤ 9 * R ^ 2 * G.s ^ 2 := by
      calc (2 * (R * G.s) + 1) ^ 2 ≤ (3 * (R * G.s)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = _ := by ring
    exact_mod_cast h₂.trans (Nat.mul_le_mul_left _ h₄)
  rw [e]
  refine n₃.trans ?_
  calc ‖X₂‖ * Real.exp (2 * ((hit l W₂).map logCost).sum)
      ≤ Real.exp (b * #W₂) * Real.exp (2 * ((hit l W₂).map logCost).sum) :=
        mul_le_mul_of_nonneg_right n₂' (Real.exp_pos _).le
    _ = Real.exp (b * #W₂ + 2 * ((hit l W₂).map logCost).sum) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h₂ : b * #W₂ ≤ (1 + b) * (#D₀ * (9 * R ^ 2 * G.s ^ 2)) :=
          mul_le_mul (by linarith) hcard (Nat.cast_nonneg _) (by linarith)
        have h₃ : (#D₀ : ℝ) * (9 * (1 + R) ^ 2) * (K * (1 + b) * G.s) ≤
            #D₀ * (9 * (1 + R) ^ 2) * (K * (1 + b) * G.s ^ 2) := by
          have h₄ : (G.s : ℝ) ≤ G.s ^ 2 := by nlinarith
          gcongr
        calc _ ≤ (1 + b) * (#D₀ * (9 * R ^ 2 * G.s ^ 2)) +
              2 * (#D₀ * (9 * (1 + R) ^ 2) * (K * (1 + b) * G.s ^ 2)) := by linarith
          _ = _ := by ring

/-! ### The polar comparison for the amplitude -/

section Site
variable {L q r₀ : ℕ} [NeZero L] [NeZero q] {b : ℝ} {H : Interaction L q r₀ b} {G : Scales L r₀} {x : Site L}
  {R : ℕ} {ν Λ a δ T L₀ : ℝ} {U K Ao Gx Gi E P D : Op (Site L) q} {B : Finset (Site L)}

omit [NeZero q] in
/-- **The polar comparison (287)** at the site `x`, for the partial trace over a set `B` at distance more than
`R s` from `x`. For `B = ∅` this is the statement for the amplitude itself. -/
theorem SiteCut.polar (h : SiteCut H G x R ν Λ a δ T U K Ao Gx Gi E) (hB : Disjoint B (thicken {x} (R * G.s)))
    (hP : P ∈ unitary (Op (Site L) q)) (sP : SupportedOn {x} P) (hD : D.PosDef)
    (hDD : D * D = expect B (G.tiltAmp H * (G.tiltAmp H)ᴴ)) (hν : ν ≤ 1 / 2) (hT : 1 ≤ T) (hΛ : 0 ≤ Λ)
    (hΛT : 4 * Λ ≤ Real.cosh T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : 0 ≤ a) (hL : 1 ≤ L₀)
    (hL' : 4 * Real.exp (2 * Λ) * (a + 2 * (a / 2 + 1)) ≤ 2 * δ * Real.exp L₀) :
    ‖row fun w : B → Fin q × Fin q => P * (D⁻¹ * (weylKr B w * G.tiltAmp H)) -
      D⁻¹ * (weylKr B w * G.tiltAmp H) * P‖ ≤
        2 * ν + 40 * (ν * (1 + 2 * (a / 2 + (a / 2 + 1) + Λ))) +
          polarConst * (2 * δ * L₀ + 2 * Λ / Real.cosh T + Real.exp (-T)) := by
  have hxb : x ∈ thicken {x} (R * G.s) := subset_thicken _ _ (mem_singleton_self x)
  have hxB : Disjoint {x} B := disjoint_left.mpr fun z hz hzB => by
    rw [mem_singleton.mp hz] at hzB
    exact disjoint_left.mp hB hzB hxb
  have hP1 := norm_unitary_le hP
  have hP1' := norm_adj_unitary_le hP
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans h.near_E
  have k := one_site (Nf := weylKr B) (D := D) (δ := 2 * δ) (sum_weylKr_one B) h.herm h.unitary_U h.inv
    h.isUnit h.factor hD (by rw [hDD, sum_weylKr]) (fun w => (supportedOn_weylKr w).commute h.supp_U hB)
    (fun w => (supportedOn_weylKr w).commute h.supp_K hB) h.comm hP
    (fun w => sP.commute (supportedOn_weylKr w) hxB) (sP.commute h.supp_Ao disjoint_compl_right)
    (sP.commute h.supp_G disjoint_compl_right) (h.near_E.trans hν) hT hΛ hΛT (by linarith) (by linarith)
    h.norm_G h.norm_Gi (by linarith : 0 ≤ a / 2 + 1) h.norm_Ao h.norm_Aoi
    (fun t ht => (h.quiet P sP hP1 t ht).trans (by linarith))
    (fun t ht => (h.quiet Pᴴ sP.conjTranspose hP1' t ht).trans (by linarith)) hL (by
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hL'
      linarith [h.norm_K])
  refine k.trans (add_le_add (add_le_add (h.near_U P sP hP1) ?_) le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine mul_le_mul h.near_E (by linarith [h.norm_K]) ?_ hν0
  have := norm_nonneg K
  linarith

end Site

/-! ### The choice of the parameters -/

/-- **The inequalities between the parameters**, for `y = s^{1/3}`. -/
theorem exists_scalars (c A l p : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hl : 0 ≤ l) (hp : 0 ≤ p) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {b : ℝ} {s : ℕ}, 0 ≤ b → 0 < s → C₀ * (1 + b) ≤ Real.log s →
      1 ≤ (s : ℝ) ^ (1 / 3 : ℝ) ∧ 1 + b ≤ Real.log s ∧ (l * (1 + b) * (p * (s : ℝ) ^ (1 / 3 : ℝ))) ^ 2 ≤ s ∧
        p * (s : ℝ) ^ (1 / 3 : ℝ) ≤ c * (s * Real.log s) ∧
          A * (s * Real.log s) ≤ Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) := by
  refine ⟨1 + p / c + 5 * (l * p) + 276480 * A, ?_, ?_⟩
  · have : 0 ≤ p / c := div_nonneg hp hc.le
    have : 0 ≤ l * p := mul_nonneg hl hp
    linarith
  intro b s hb hs hC
  have hpc : 0 ≤ p / c := div_nonneg hp hc.le
  have hlp : 0 ≤ l * p := mul_nonneg hl hp
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  set w := Real.log s with hw
  set y := (s : ℝ) ^ (1 / 3 : ℝ) with hy
  have k : ∀ C' : ℝ, 0 ≤ C' → C' ≤ 1 + p / c + 5 * (l * p) + 276480 * A → C' * (1 + b) ≤ w := fun C' _ h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hC
  have k₁ : 1 + b ≤ w := by have := k 1 (by norm_num) (by linarith); linarith
  have k₂ : p / c ≤ w := by have := k _ hpc (by linarith); nlinarith
  have k₃ := k (5 * (l * p)) (by positivity) (by linarith)
  have k₄ : 276480 * A ≤ w := by have := k (276480 * A) (by positivity) (by linarith); nlinarith
  have hw1 : 1 ≤ w := by linarith
  -- `y = e^{w/3}`
  have ey : y = Real.exp (w / 3) := by
    rw [hy, Real.rpow_def_of_pos hs0]; congr 1; ring
  have y3 : y ^ 3 = s := by
    rw [ey, ← Real.exp_nat_mul]
    rw [show ((3 : ℕ) : ℝ) * (w / 3) = w by push_cast; ring, hw, Real.exp_log hs0]
  have y1 : 1 ≤ y := by rw [ey]; exact Real.one_le_exp (by linarith)
  have y2 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ w / 3)
  rw [← ey] at y2
  refine ⟨y1, k₁, ?_, ?_, ?_⟩
  · have h₁ : (l * (1 + b) * p) ^ 2 ≤ y := by
      have h₂ : 0 ≤ l * (1 + b) * p := by have := hlp; nlinarith
      have h₃ : l * (1 + b) * p ≤ w / 5 := by linarith
      have h₄ := pow_le_pow_left₀ h₂ h₃ 2
      nlinarith
    calc (l * (1 + b) * (p * y)) ^ 2 = (l * (1 + b) * p) ^ 2 * y ^ 2 := by ring
      _ ≤ y * y ^ 2 := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = s := by rw [← y3]; ring
  · have h₁ : y ≤ s := by
      rw [← y3]
      nlinarith [mul_nonneg (by linarith : 0 ≤ y) (by linarith : 0 ≤ y - 1)]
    have h₂ : p ≤ c * w := by rwa [div_le_iff₀ hc, mul_comm] at k₂
    calc p * y ≤ c * w * s := mul_le_mul h₂ h₁ (by linarith) (by positivity)
      _ = _ := by ring
  · -- the exponential beats a power
    have h₁ : s * w ≤ y ^ 6 := by
      have h₂ : w ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
      calc s * w ≤ s * s := mul_le_mul_of_nonneg_left h₂ hs0.le
        _ = y ^ 6 := by rw [← y3]; ring
    have h₃ := Real.pow_div_factorial_le_exp (y / 2) (by linarith) 6
    have h₄ : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [h₄, div_le_iff₀ (by norm_num)] at h₃
    have h₅ : 46080 * A ≤ Real.exp (y / 2) := by
      have h₆ := Real.add_one_le_exp (y / 2)
      have h₇ : w / 3 ≤ y := by nlinarith [sq_nonneg (w / 3)]
      linarith
    have h₆ : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by rw [← Real.exp_add]; congr 1; ring
    calc A * (s * w) ≤ A * y ^ 6 := mul_le_mul_of_nonneg_left h₁ hA
      _ = 64 * A * (y / 2) ^ 6 := by ring
      _ ≤ 64 * A * (Real.exp (y / 2) * 720) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = 46080 * A * Real.exp (y / 2) := by ring
      _ ≤ _ := by rw [h₆]; exact mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le

/-- The constant in `error_budget`. -/
def budget (n₀ K₀ c₁ p : ℝ) : ℝ := n₀ * (404 + 160 * K₀) + p * (12 * K₀ + 4 * c₁ + 17)

/-- **The sum of all errors.** The errors of the amplitude are at most `g = e^{-c s log s}`, up to the number
of cells, and the error of Lemma 18 is `e^{-T}`. -/
theorem error_budget {n₀ K₀ c₁ p r y x g a N j νC ν Λ δ T : ℝ} (hy : 1 ≤ y) (hx : 1 ≤ x)
    (hn₀ : 0 ≤ n₀) (hK₀ : 0 ≤ K₀) (hc₁ : 0 ≤ c₁) (hp : 0 ≤ p) (hg0 : 0 ≤ g)
    (hg : g ≤ Real.exp (-((r + 4) * y))) (hN : N ≤ Real.exp y) (hj0 : 0 ≤ j) (hj : j ≤ N)
    (ha0 : 0 ≤ a) (ha : a ≤ x * Real.exp y) (hνC : νC ≤ 2 * N * g) 
    (hν : ν ≤ 2 * n₀ * g) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ K₀ * x) (hδ : δ ≤ 2 * g)
    (hT : T = (r + 3) * y) (hA : (12 + 4 * budget n₀ K₀ c₁ p) * x ≤ Real.exp y) :
    4 * νC + 2 * νC * a + 4 * (j * (2 * ν + 40 * (ν * (1 + 2 * (a / 2 + (a / 2 + 1) + Λ))) +
      p * (2 * δ * (2 * Λ + c₁ * x + 2 * a + 2) + 2 * Λ / Real.cosh T + Real.exp (-T)))) ≤
        Real.exp (-(r * y)) := by
  set e := Real.exp y with he
  set t := Real.exp (-T) with ht
  have e1 : 1 ≤ e := Real.one_le_exp (by linarith)
  have t0 : 0 < t := Real.exp_pos _
  have hgt : e * g ≤ t := by
    refine (mul_le_mul_of_nonneg_left hg (by linarith)).trans (le_of_eq ?_)
    rw [he, ht, ← Real.exp_add, hT]; congr 1; ring
  have hgt' : g ≤ t := le_trans (le_mul_of_one_le_left hg0 e1) hgt
  have hxe : 1 ≤ x * e := one_le_mul_of_one_le_of_one_le hx e1
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ x * e := le_mul_of_one_le_right hx0 e1
  have hxt : t ≤ x * t := le_mul_of_one_le_left t0.le hx
  have hK0x : 0 ≤ K₀ * x := mul_nonneg hK₀ hx0
  have hK1 : K₀ * x ≤ K₀ * (x * e) := mul_le_mul_of_nonneg_left hx2 hK₀
  have hc1 : c₁ * x ≤ c₁ * (x * e) := mul_le_mul_of_nonneg_left hx2 hc₁
  have hget : g * (x * e) ≤ x * t := by
    calc g * (x * e) = x * (e * g) := by ring
      _ ≤ x * t := mul_le_mul_of_nonneg_left hgt hx0
  -- the error of the amplitude
  have b₁ : ν * (1 + 2 * (a / 2 + (a / 2 + 1) + Λ)) ≤ 2 * n₀ * (5 + 2 * K₀) * (x * t) := by
    have h₁ : 1 + 2 * (a / 2 + (a / 2 + 1) + Λ) ≤ (5 + 2 * K₀) * (x * e) := by nlinarith
    calc _ ≤ 2 * n₀ * g * ((5 + 2 * K₀) * (x * e)) :=
          mul_le_mul hν h₁ (by linarith) (by positivity)
      _ = 2 * n₀ * (5 + 2 * K₀) * (g * (x * e)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hget (by positivity)
  have b₂ : ν ≤ 2 * n₀ * (x * t) :=
    hν.trans (mul_le_mul_of_nonneg_left (hgt'.trans hxt) (by positivity))
  -- the error of Lemma 18
  have b₃ : 2 * δ * (2 * Λ + c₁ * x + 2 * a + 2) ≤ 4 * (2 * K₀ + c₁ + 4) * (x * t) := by
    have h₁ : 2 * Λ + c₁ * x + 2 * a + 2 ≤ (2 * K₀ + c₁ + 4) * (x * e) := by nlinarith
    calc _ ≤ 2 * (2 * g) * ((2 * K₀ + c₁ + 4) * (x * e)) :=
          mul_le_mul (by linarith) h₁ (by positivity) (by positivity)
      _ = 4 * (2 * K₀ + c₁ + 4) * (g * (x * e)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hget (by positivity)
  have b₄ : 2 * Λ / Real.cosh T ≤ 4 * K₀ * (x * t) := by
    refine (LinkedCutAux.sech_le hΛ0 T).trans ?_
    calc 4 * Λ * t ≤ 4 * (K₀ * x) * t := by gcongr
      _ = _ := by ring
  have hbud : 0 ≤ budget n₀ K₀ c₁ p := by unfold budget; positivity
  have b₅ : 2 * ν + 40 * (ν * (1 + 2 * (a / 2 + (a / 2 + 1) + Λ))) +
      p * (2 * δ * (2 * Λ + c₁ * x + 2 * a + 2) + 2 * Λ / Real.cosh T + t) ≤
        budget n₀ K₀ c₁ p * (x * t) := by
    have h₁ : p * (2 * δ * (2 * Λ + c₁ * x + 2 * a + 2) + 2 * Λ / Real.cosh T + t) ≤
        p * ((12 * K₀ + 4 * c₁ + 17) * (x * t)) := mul_le_mul_of_nonneg_left (by linarith) hp
    calc _ ≤ 2 * (2 * n₀ * (x * t)) + 40 * (2 * n₀ * (5 + 2 * K₀) * (x * t)) +
          p * ((12 * K₀ + 4 * c₁ + 17) * (x * t)) := by linarith
      _ = _ := by rw [budget]; ring
  have hxt0 : 0 ≤ x * t := mul_nonneg hx0 t0.le
  have b₆ : j * (2 * ν + 40 * (ν * (1 + 2 * (a / 2 + (a / 2 + 1) + Λ))) +
      p * (2 * δ * (2 * Λ + c₁ * x + 2 * a + 2) + 2 * Λ / Real.cosh T + t)) ≤
        e * (budget n₀ K₀ c₁ p * (x * t)) :=
    (mul_le_mul_of_nonneg_left b₅ hj0).trans
      (mul_le_mul_of_nonneg_right (hj.trans hN) (mul_nonneg hbud hxt0))
  have b₇ : νC ≤ 2 * t := by
    refine hνC.trans ?_
    calc 2 * N * g ≤ 2 * e * g := by gcongr
      _ = 2 * (e * g) := by ring
      _ ≤ _ := by linarith
  have b₈ : νC * a ≤ 2 * (e * (x * t)) := by
    calc νC * a ≤ 2 * t * (x * e) := mul_le_mul b₇ ha ha0 (by positivity)
      _ = _ := by ring
  have b₉ : t ≤ e * (x * t) := hxt.trans (le_mul_of_one_le_left hxt0 e1)
  calc _ ≤ 8 * (e * (x * t)) + 4 * (e * (x * t)) + 4 * (e * (budget n₀ K₀ c₁ p * (x * t))) := by linarith
    _ = (12 + 4 * budget n₀ K₀ c₁ p) * x * (e * t) := by ring
    _ ≤ e * (e * t) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = Real.exp (-((r + 1) * y)) := by
        rw [he, ht, ← Real.exp_add, ← Real.exp_add, hT]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

/-- The error of the polar comparison at one site, see `SiteCut.polar`. -/
def siteErr (ν a Λ δ L₀ T : ℝ) : ℝ := 2 * ν + 40 * (ν * (1 + 2 * (a / 2 + (a / 2 + 1) + Λ))) +
  polarConst * (2 * δ * L₀ + 2 * Λ / Real.cosh T + Real.exp (-T))

/-- **The choice of the time `T`** and of the other parameters, for `y = s^{1/3}` and a region of at most
`e^y` sites. All errors together are at most `e^{-r y}`, and the errors of the amplitude alone are of order
`e^{-c s log s}`. -/
theorem exists_params (r₀ n₀ : ℕ) {c c' K₀ r : ℝ} (hc : 0 < c) (hc' : 0 < c') (hK₀ : 0 ≤ K₀) (hr : 0 ≤ r) :
    ∃ C₀ c₃ : ℝ, 1 ≤ C₀ ∧ 0 < c₃ ∧ ∀ {b : ℝ} {s : ℕ} {N : ℝ}, 0 ≤ b → 0 < s →
      C₀ * (1 + b) ≤ Real.log s → 0 ≤ N → N ≤ Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) →
        ∃ T L₀ : ℝ, 1 ≤ T ∧ (lineConst r₀ * (1 + b) * T) ^ 2 ≤ s ∧
        4 * (K₀ * (1 + b) * s) ≤ Real.cosh T ∧ 1 ≤ L₀ ∧
        Real.exp (n₀ * Real.exp (-c * (s * Real.log s))) - 1 ≤ 1 / 2 ∧
        2 * Real.exp (-(lineRate r₀ * s * Real.log s)) ≤ 1 ∧
        4 * Real.exp (2 * (K₀ * (1 + b) * s)) * (b * N + 2 * (b * N / 2 + 1)) ≤
          2 * (2 * Real.exp (-(lineRate r₀ * s * Real.log s))) * Real.exp L₀ ∧
        ∀ m j : ℕ, (m : ℝ) ≤ N → (j : ℝ) ≤ N →
          Real.exp (m * Real.exp (-c * (s * Real.log s))) - 1 ≤ 1 ∧
          Real.exp (m * Real.exp (-c' * (s * Real.log s))) - 1 ≤ 1 ∧
          4 * (Real.exp (m * Real.exp (-c' * (s * Real.log s))) - 1) +
            2 * (Real.exp (m * Real.exp (-c' * (s * Real.log s))) - 1) * (b * N) ≤
              Real.exp (-c₃ * (s * Real.log s)) ∧
          4 * (Real.exp (m * Real.exp (-c' * (s * Real.log s))) - 1) +
            2 * (Real.exp (m * Real.exp (-c' * (s * Real.log s))) - 1) * (b * N) +
            4 * (j * siteErr (Real.exp (n₀ * Real.exp (-c * (s * Real.log s))) - 1) (b * N)
              (K₀ * (1 + b) * s) (2 * Real.exp (-(lineRate r₀ * s * Real.log s))) L₀ T) ≤
                Real.exp (-(r * (s : ℝ) ^ (1 / 3 : ℝ))) := by
  have hc₁ := lineRate_pos r₀
  set c₁ := lineRate r₀
  set c₂ := min c (min c' c₁)
  have hc₂ : 0 < c₂ := lt_min hc (lt_min hc' hc₁)
  have hp := polarConst_pos
  have hbud : 0 ≤ budget n₀ K₀ c₁ polarConst := by unfold budget; positivity
  obtain ⟨C₀, hC₀, sc⟩ := exists_scalars c₂ (n₀ + 8 * K₀ + (12 + 4 * budget n₀ K₀ c₁ polarConst))
    (lineConst r₀) (r + 6) hc₂ (by positivity) (lineConst_pos r₀).le (by linarith)
  refine ⟨C₀, c₂ / 2, hC₀, half_pos hc₂, fun {b s N} hb hs hC hN0 hN => ?_⟩
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨y1, hw, hT₂, hpy, hAx⟩ := sc hb hs hC
  set w := Real.log s
  set y := (s : ℝ) ^ (1 / 3 : ℝ)
  set x := (s : ℝ) * w with hx
  have hw1 : 1 ≤ w := by linarith
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le hs1 hw1
  have hwx : w ≤ x := le_mul_of_one_le_left (by linarith) hs1
  -- the size of the exponentially small errors
  set g := Real.exp (-(c₂ * x))
  have hg0 : 0 < g := Real.exp_pos _
  have hgy : g ≤ Real.exp (-((r + 4) * y)) := Real.exp_le_exp.mpr (by linarith)
  have hcg : ∀ c' : ℝ, c₂ ≤ c' → Real.exp (-c' * x) ≤ g := fun c' h => Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ x)
    linarith)
  have hcc : c₂ ≤ c := min_le_left _ _
  have hcc' : c₂ ≤ c' := (min_le_right _ _).trans (min_le_left _ _)
  have hcc₁ : c₂ ≤ c₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hyg : Real.exp y * g ≤ 1 / 8 := by
    have h₁ : Real.exp y * g ≤ Real.exp (-3) := by
      refine (mul_le_mul_of_nonneg_left hgy (Real.exp_pos y).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    refine h₁.trans ?_
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have h₂ := Real.add_one_le_exp (1 : ℝ)
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hexpy : 1 ≤ Real.exp y := Real.one_le_exp (by linarith)
  have hg8 : g ≤ 1 / 8 := (le_mul_of_one_le_left hg0.le hexpy).trans hyg
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hA : ∀ A' : ℝ, A' ≤ n₀ + 8 * K₀ + (12 + 4 * budget n₀ K₀ c₁ polarConst) → A' * x ≤ Real.exp y :=
    fun A' h => (mul_le_mul_of_nonneg_right h (by linarith)).trans hAx
  have hn₀y : (n₀ : ℝ) ≤ Real.exp y := (le_mul_of_one_le_right hn0 hx1).trans (hA n₀ (by linarith))
  -- an error that is multiplied by a number of cells
  have herr : ∀ (c' m m' : ℝ), c₂ ≤ c' → 0 ≤ m → m ≤ m' → m' ≤ Real.exp y →
      Real.exp (m * Real.exp (-c' * x)) - 1 ≤ 2 * m' * g ∧ 2 * m' * g ≤ 1 / 4 := by
    intro c' m m' h h₀ h₁ h₂
    have h₃ : m * Real.exp (-c' * x) ≤ m' * g := mul_le_mul h₁ (hcg c' h) (Real.exp_pos _).le (h₀.trans h₁)
    have h₄ : m' * g ≤ 1 / 8 := (mul_le_mul_of_nonneg_right h₂ hg0.le).trans hyg
    have h₅ := GateCalculus.exp_sub_one_le_two_mul (x := m * Real.exp (-c' * x))
      (mul_nonneg h₀ (Real.exp_pos _).le) (by linarith)
    constructor <;> linarith
  have hexp1 : ∀ z : ℝ, 0 ≤ z → 0 ≤ Real.exp z - 1 := fun z hz => sub_nonneg.mpr (Real.one_le_exp hz)
  obtain ⟨hνg, hν4⟩ := herr c n₀ n₀ hcc hn0 le_rfl hn₀y
  set ν := Real.exp (n₀ * Real.exp (-c * x)) - 1
  set Λ := K₀ * (1 + b) * s with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛx : Λ ≤ K₀ * x := by
    calc Λ = K₀ * (s * (1 + b)) := by rw [hΛ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by linarith)) hK₀
  set a := b * N
  have ha0 : 0 ≤ a := mul_nonneg hb hN0
  have hax : a ≤ x * Real.exp y := mul_le_mul (by linarith) hN hN0 (by linarith)
  have eδ : Real.exp (-(c₁ * s * w)) = Real.exp (-c₁ * x) := by congr 1; rw [hx]; ring
  rw [eδ]
  set δ := 2 * Real.exp (-c₁ * x) with hδ
  have hδg : δ ≤ 2 * g := mul_le_mul_of_nonneg_left (hcg c₁ hcc₁) zero_le_two
  have hl := lineConst_pos r₀
  have hy0 : 0 ≤ r * y := mul_nonneg hr (by linarith)
  have hcx : 0 ≤ c₁ * x := mul_nonneg hc₁.le (by linarith)
  refine ⟨(r + 3) * y, 2 * Λ + c₁ * x + 2 * a + 2, by linarith, ?_, ?_, by linarith, by linarith, by linarith,
    ?_, fun m j hm hj => ?_⟩
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) hT₂
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h₁ : 8 * K₀ * x ≤ Real.exp y := hA (8 * K₀) (by linarith)
    have h₂ : Real.exp y ≤ Real.exp ((r + 3) * y) := Real.exp_le_exp.mpr (by linarith)
    have h₃ := Real.exp_pos (-((r + 3) * y))
    rw [Real.cosh_eq]
    linarith
  · have h₁ : 2 * δ * Real.exp (2 * Λ + c₁ * x + 2 * a + 2) =
        4 * Real.exp (2 * Λ) * Real.exp (2 * a + 2) := by
      have h₂ : Real.exp (2 * Λ + c₁ * x + 2 * a + 2) =
          Real.exp (2 * Λ) * Real.exp (c₁ * x) * Real.exp (2 * a + 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h₃ : Real.exp (-c₁ * x) * Real.exp (c₁ * x) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      rw [hδ, h₂]
      calc _ = 4 * Real.exp (2 * Λ) * Real.exp (2 * a + 2) *
            (Real.exp (-c₁ * x) * Real.exp (c₁ * x)) := by ring
        _ = _ := by rw [h₃, mul_one]
    rw [h₁]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [Real.add_one_le_exp (2 * a + 2)]
  · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    obtain ⟨e₁, e₂⟩ := herr c m N hcc hm0 hm hN
    obtain ⟨e₃, -⟩ := herr c' m N hcc' hm0 hm hN
    refine ⟨by linarith, by linarith, ?_, error_budget (r := r) (N := N) y1 hx1 hn0 hK₀ hc₁.le hp.le hg0.le
      hgy hN (Nat.cast_nonneg _) hj ha0 hax e₃ hνg hΛ0 hΛx hδg rfl (hA _ (by linarith))⟩
    -- the errors of the amplitude
    have f₁ : Real.exp (m * Real.exp (-c' * x)) - 1 ≤ 2 * Real.exp y * g :=
      e₃.trans (mul_le_mul_of_nonneg_right (by linarith) hg0.le)
    have f₂ : (Real.exp (m * Real.exp (-c' * x)) - 1) * a ≤ 2 * Real.exp y * g * (x * Real.exp y) :=
      mul_le_mul f₁ hax ha0 (by positivity)
    have f₃ : 12 * x ≤ Real.exp y := hA 12 (by linarith)
    have f₄ : Real.exp y * g ≤ x * (Real.exp y * g * Real.exp y) := by
      have h₁ : 1 ≤ x * Real.exp y := one_le_mul_of_one_le_of_one_le hx1 hexpy
      calc Real.exp y * g ≤ Real.exp y * g * (x * Real.exp y) :=
            le_mul_of_one_le_right (by positivity) h₁
        _ = _ := by ring
    calc _ ≤ 12 * x * (Real.exp y * g * Real.exp y) := by linarith
      _ ≤ Real.exp y * (Real.exp y * g * Real.exp y) := mul_le_mul_of_nonneg_right f₃ (by positivity)
      _ = Real.exp (3 * y - c₂ * x) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-! ### The reference -/

/-- Weaker bounds. -/
theorem stripReference_mono {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {C M J D₀ : Finset ι} {hMC : M ⊆ C} {hJM : J ⊆ M}
    {Kc ℓ : Matrix (Reg.Part R C) (Reg.Part R C) ℂ} {ℓM : Matrix (Reg.Part R M) (Reg.Part R M) ℂ} {κ : Type*}
    [Fintype κ] {T : κ → Matrix (Reg.Part R C) (Reg.Part R M) ℂ} {ε ε' Λ Λ' Λ₀ Λ₀' : ℝ}
    (h : Reg.StripReference hMC hJM D₀ Kc ℓ ℓM T ε Λ Λ₀) (hε : ε ≤ ε') (hΛ : Λ ≤ Λ') (hΛ₀ : Λ₀ ≤ Λ₀') :
    Reg.StripReference hMC hJM D₀ Kc ℓ ℓM T ε' Λ' Λ₀' :=
  { h with
    log_le := h.log_le.trans hε
    keep := fun X hX => (h.keep X hX).trans hε
    log_marg_le := h.log_marg_le.trans hΛ
    log_average_le := h.log_average_le.trans hΛ₀
    dim_le := h.dim_le.trans hΛ₀ }

/-- **The reference for an interaction without a constant term.** -/
theorem exists_reference_aux (r₀ M : ℕ) {r : ℝ} (hr : 0 ≤ r) : ∃ (C₀ K₁ c₃ : ℝ), 1 ≤ C₀ ∧ 0 ≤ K₁ ∧ 0 < c₃ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → H.term ∅ = 0 → ∀ {C Mg J D₀ : Finset (Site L)} (hMC : Mg ⊆ C)
        (hJM : J ⊆ Mg), D₀ ⊆ Mg → (∀ Z, H.term Z ≠ 0 → Z ⊆ C) →
          (∀ x ∈ J, ∀ y ∈ C \ Mg, 1539 * M ^ 2 * G.s < Site.dist x y) →
            (#C : ℝ) ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) → ∀ {Kc : Op C q},
              Reg.place (R := fun _ : Site L => Fin q) C Kc = H.energy →
                ∃ (ℓ : Op C q) (ℓM : Op Mg q) (T : ((C \ Mg : Finset (Site L)) → Fin q × Fin q) ×
                    (Wd Cᶜ q × Wd Mgᶜ q) → Matrix (Wd C q) (Wd Mg q) ℂ),
                  Reg.StripReference (R := fun _ : Site L => Fin q) hMC hJM D₀ Kc ℓ ℓM T
                    (Real.exp (-(r * (G.s : ℝ) ^ (1 / 3 : ℝ)))) (2 * (b * #C) + 4 + #Mg * Real.log q)
                    (2 * (K₁ * (1 + b) * G.s ^ 2 * #D₀) + #D₀ * Real.log q) ∧
                  ‖ℓ + Kc + (Reg.pressure Kc : ℂ) • 1‖ ≤ Real.exp (-c₃ * (G.s * Real.log G.s)) := by
  obtain ⟨C₁, c, K₀, hC₁, hc, hK₀, cut⟩ := exists_siteCut r₀ M
  obtain ⟨C₂, c', hC₂, hc', reg⟩ := exists_regularForm r₀ M (κ := 0) le_rfl
  obtain ⟨C₃, K₁, hC₃, hK₁, cone⟩ := exists_cone_bound r₀ M
  obtain ⟨C₄, c₃, hC₄, hc₃, par⟩ := exists_params r₀ (9 * (1 + 1539 * M ^ 2) ^ 2) hc hc' hK₀ hr
  refine ⟨C₁ + C₂ + C₃ + C₄, K₁, c₃, by linarith, hK₁, hc₃, ?_⟩
  intro L q _ _ b H G hM hs h₀ C Mg J D₀ hMC hJM hD₀ hC hdist hcard Kc hKc
  have hb := Restoration.strength_nonneg H
  have hs' : ∀ C' : ℝ, 0 ≤ C' → C' ≤ C₁ + C₂ + C₃ + C₄ → C' * (1 + b) ≤ Real.log G.s := fun C' _ h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hs₁ := hs' C₁ (by linarith) (by linarith)
  have hs₂ := hs' C₂ (by linarith) (by linarith)
  have hs₃ := hs' C₃ (by linarith) (by linarith)
  obtain ⟨T, L₀, hT1, hTs, hΛT, hL1, hν, hδ1, hL₀, errs⟩ :=
    par hb G.s_pos (hs' C₄ (by linarith) (by linarith)) (Nat.cast_nonneg #C) hcard
  have hJ : (#J : ℝ) ≤ #C := by exact_mod_cast card_le_card (hJM.trans hMC)
  have hcells : (#(C.image (G.idx 0)) : ℝ) ≤ #C := by exact_mod_cast card_image_le
  obtain ⟨err₁, err₂, err₃, total⟩ := errs _ _ hcells hJ
  -- the regular form
  obtain ⟨Z, E, Ei, rf, -⟩ := reg H G hM hs₂ hC
  have nK : ‖H.energy‖ ≤ b * #C := norm_energy_le h₀ hC
  obtain ⟨nE, nEi⟩ := rf.norm_errors
  obtain ⟨nA, nAi⟩ := rf.norm_amp nK
  have hi : G.tiltAmp H * (G.tiltAmp H)⁻¹ = 1 := unit_mul_inv (isUnit_of_mul rf.amp_inv)
  have ha0 : 0 ≤ b * #C := mul_nonneg hb (Nat.cast_nonneg _)
  have hΛ0 : 0 ≤ K₀ * (1 + b) * G.s := by positivity
  have err0 : 0 ≤ errSize G c' C := (norm_nonneg _).trans rf.near_Z
  obtain ⟨ℓ, ℓM, T', ref, hlog⟩ := stripReference_of_amplitude (a := b * #C / 2 + 1)
    (lam := K₁ * (1 + b) * G.s ^ 2 * #D₀) 
    (ε₁ := siteErr (Real.exp ((9 * (1 + 1539 * M ^ 2) ^ 2 : ℕ) * Real.exp (-c * (G.s * Real.log G.s))) - 1)
      (b * #C) (K₀ * (1 + b) * G.s) (2 * Real.exp (-(lineRate r₀ * G.s * Real.log G.s))) L₀ T)
    hMC hJM hD₀ (energy_isHermitian H) rf.factor rf.unitary_Z
    (rf.supp_amp hC) rf.supp_Z rf.supp_E rf.inv err0 nE nEi rf.near_Z hi
    (nA.trans (Real.exp_le_exp.mpr (add_le_add le_rfl err₂)))
    (nAi.trans (Real.exp_le_exp.mpr (add_le_add le_rfl err₂)))
    (by
      have h₁ := Real.cosh_pos T
      have h₂ := polarConst_pos
      have h₃ : 0 ≤ Real.exp ((9 * (1 + 1539 * M ^ 2) ^ 2 : ℕ) *
        Real.exp (-c * (G.s * Real.log G.s))) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
      unfold siteErr
      positivity)
    (fun z hz P hP sP B hB D hD hDD => by
      obtain ⟨U, Kx, Ao, Gx, Gi, Ez, sq⟩ := cut H G hM hs₁ h₀ hC err₁ z hT1 hTs
      refine sq.polar ?_ hP sP hD hDD hν hT1 hΛ0 hΛT (by positivity) hδ1 ha0 hL1 hL₀
      rcases hB with rfl | rfl
      · exact disjoint_empty_left _
      · refine disjoint_left.mpr fun u hu hu' => ?_
        have h₁ := hdist z hz u hu
        have h₂ := Scales.mem_ball.mp hu'
        rw [Site.dist_comm] at h₂
        omega)
    (by positivity) (fun P hP sP => cone H G hM hs₃ h₀ sP (norm_unitary_le hP) hi) hKc
  have hK : 2 * errSize G c' C * ‖H.energy‖ ≤ 2 * errSize G c' C * (b * #C) :=
    mul_le_mul_of_nonneg_left nK (mul_nonneg zero_le_two err0)
  exact ⟨ℓ, ℓM, T', stripReference_mono ref ((add_le_add (add_le_add le_rfl hK) le_rfl).trans total)
    (le_of_eq (by ring)) le_rfl, hlog.trans ((add_le_add le_rfl hK).trans err₃)⟩

/-- A constant term shifts the pressure. -/
theorem pressure_add_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (c : ℝ) : Reg.pressure (K + (c : ℂ) • 1) = Reg.pressure K - c := by
  have h₁ : -(K + (c : ℂ) • (1 : Matrix n n ℂ)) = -K + ((-c : ℝ) : ℂ) • 1 := by
    rw [neg_add]; push_cast; rw [neg_smul]
  have h₂ : 0 < (NormedSpace.exp (-K)).trace.re :=
    (Complex.lt_def.mp (posSemidef_exp hK.neg).trace_pos).1
  rw [Reg.pressure, Reg.pressure, h₁, exp_add_smul_one, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Real.log_mul (Real.exp_pos _).ne' h₂.ne', Real.log_exp]
  ring

/-- The terms of a set `F`, without the constant term. -/
theorem exists_const_term {L q r₀ : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q r₀ b)
    (F : Finset (Finset (Site L))) : ∃ c : ℝ, ∑ Z ∈ F, H.term Z =
      (H.only fun Z => Z ∈ F ∧ Z ≠ ∅).energy + (c : ℂ) • 1 := by
  classical
  haveI : Nonempty (Word (Site L) q) := ⟨fun _ => 0⟩
  -- the constant term is a real number
  obtain ⟨z, hz⟩ : ∃ z : ℝ, H.term ∅ = (z : ℂ) • 1 := by
    have h₁ := (H.support ∅).eq_smul_one
    set w := ((q : ℂ) ^ Fintype.card (Site L))⁻¹ * trace (H.term ∅)
    refine ⟨w.re, ?_⟩
    have h₂ := (H.hermitian ∅).eq
    rw [h₁, conjTranspose_smul, conjTranspose_one] at h₂
    obtain ⟨i⟩ := ‹Nonempty (Word (Site L) q)›
    have h₃ := congrFun (congrFun h₂ i) i
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one] at h₃
    rw [h₁, Complex.conj_eq_iff_re.mp h₃]
  have h₁ : (H.only fun Z => Z ∈ F ∧ Z ≠ ∅).energy = ∑ Z ∈ F.erase ∅, H.term Z := by
    rw [Interaction.energy, ← sum_subset (subset_univ (F.erase ∅)) fun Z _ hZ => ?_]
    · refine sum_congr rfl fun Z hZ => ?_
      exact Interaction.only_term_of_pos (H := H) (A := fun Z => Z ∈ F ∧ Z ≠ ∅)
        ⟨(mem_erase.mp hZ).2, (mem_erase.mp hZ).1⟩
    · exact Interaction.only_term_of_neg (H := H) (A := fun Z => Z ∈ F ∧ Z ≠ ∅)
        fun h => hZ (mem_erase.mpr ⟨h.2, h.1⟩)
  rw [h₁]
  by_cases hF : ∅ ∈ F
  · exact ⟨z, by rw [← hz, sum_erase_add _ _ hF]⟩
  · exact ⟨0, by rw [Complex.ofReal_zero, zero_smul, add_zero, erase_eq_of_notMem hF]⟩

end OrdinaryReference

open OrdinaryReference

/-- **The ordinary reference density at a prescribed margin** (Section 12.5, Eqs. (285) and (286)), with
constants that depend only on the range `r₀`, on the ratio `M` of the lengths and on the exponent `r`.

The region `C` has at most `exp (s^{1/3})` sites. It carries the terms `H.term Z`, `Z ∈ F`, of an interaction
of strength `b`, where `F` is any set of ordinary terms in `C`, and `Kc` is their sum as an operator on `C`.
Every site of `J` has distance more than `Cm s` from the complement of `M'` in `C`. Then there are a faithful
density `τ = e^ℓ` on `C` and a channel from `M'` to `C` with Kraus matrices `T_i` that satisfy
`Reg.StripReference`:

* `ℓ = log τ` is close to `-Kc - P(Kc)`, Eq. (276). The channel takes the reduction `τ_M` to `τ`, and for
  every input it preserves the registers in `J`, Eq. (285). Both errors are at most `exp (-r s^{1/3})`.
* `log τ_M` is bounded by a multiple of the size of `C`. It depends on the sites in `D₀` only up to an error
  of order `(1 + b) s²` for each of these sites, Eq. (286).

The error in Eq. (276) alone is at most `exp (-c s log s)`. The proof does not give this bound for the
recovery, because of the error `e^{-T}` in Lemma 18, and one should not expect it: it would force the
conditional information of a Gibbs state across a distance `s` to be of this order as well. In a numerical
check for a free fermion chain, that quantity decays only exponentially. -/
theorem exists_ordinary_reference_uniform (r₀ M : ℕ) (r : ℝ) :
    ∃ (C₀ : ℝ) (Cm : ℕ) (CΛ c : ℝ), 1 ≤ C₀ ∧ 1 ≤ CΛ ∧ 0 < c ∧
      ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
        C₀ * (1 + b) ≤ Real.log G.s →
          ∀ (F : Finset (Finset (Site L))) {C M' J D₀ : Finset (Site L)} (hMC : M' ⊆ C) (hJM : J ⊆ M'),
            (∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ C) → (∀ x ∈ J, ∀ y ∈ C \ M', Cm * G.s < Site.dist x y) →
              D₀ ⊆ M' → (#C : ℝ) ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) → ∀ {Kc : Op C q},
                Reg.place (R := fun _ : Site L => Fin q) C Kc = ∑ Z ∈ F, H.term Z →
                  ∃ (κ : Type) (_ : Fintype κ) (ℓ : Op C q) (ℓM : Op M' q)
                    (T : κ → Matrix (Word C q) (Word M' q) ℂ),
                    Reg.StripReference (R := fun _ : Site L => Fin q) hMC hJM D₀ Kc ℓ ℓM T
                      (Real.exp (-(r * (G.s : ℝ) ^ (1 / 3 : ℝ))))
                      (CΛ * (1 + b) * (#C + 1) + #C * Real.log q)
                      (CΛ * (1 + b) * G.s ^ 2 * (#D₀ + 1) + #D₀ * Real.log q) ∧
                    ‖ℓ + Kc + (Reg.pressure Kc : ℂ) • 1‖ ≤ Real.exp (-c * (G.s * Real.log G.s)) := by
  classical
  obtain ⟨C₀, K₁, c, hC₀, hK₁, hc, key⟩ := exists_reference_aux r₀ M (le_max_left 0 r)
  refine ⟨C₀, 1539 * M ^ 2, 4 + 2 * K₁, c, hC₀, by linarith, hc, ?_⟩
  intro L q _ _ b H G hM hs F C M' J D₀ hMC hJM hF hdist hD₀ hcard Kc hKc
  have hb := Restoration.strength_nonneg H
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  haveI : Nonempty (Word C q) := ⟨fun _ => 0⟩
  -- the terms without the constant term
  set H' := H.only fun Z => Z ∈ F ∧ Z ≠ ∅ with hH'
  obtain ⟨z, hz⟩ := exists_const_term H F
  set Kc' : Op C q := Kc - (z : ℂ) • (1 : Op C q) with hKc'
  have e₁ : Kc = Kc' + (z : ℂ) • (1 : Op C q) := (sub_add_cancel _ _).symm
  have e₂ : Reg.place (R := fun _ : Site L => Fin q) C Kc' = H'.energy := by
    rw [hKc', map_sub, map_smul, map_one, hKc, hz, add_sub_cancel_right]
  have hKh : Kc'.IsHermitian := by
    rw [← Reg.restrict_place Kc', e₂]; exact Reg.restrict_isHermitian C (energy_isHermitian H')
  have hH0 : H'.term ∅ = 0 := Interaction.only_term_of_neg (H := H) (A := fun Z => Z ∈ F ∧ Z ≠ ∅)
    fun h => h.2 rfl
  have hHC : ∀ Z, H'.term Z ≠ 0 → Z ⊆ C := fun Z hZ => by
    by_cases h : Z ∈ F ∧ Z ≠ ∅
    · rw [hH', Interaction.only_term_of_pos (H := H) (A := fun Z => Z ∈ F ∧ Z ≠ ∅) h] at hZ
      exact hF Z h.1 hZ
    · exact absurd (Interaction.only_term_of_neg (H := H) (A := fun Z => Z ∈ F ∧ Z ≠ ∅) h) hZ
  obtain ⟨ℓ, ℓM, T, ref, hlog⟩ := key H' G hM hs hH0 hMC hJM hD₀ hHC hdist hcard e₂
  -- the constant term drops out of the logarithm
  have e₃ : ℓ + Kc + (Reg.pressure Kc : ℂ) • (1 : Op C q) = ℓ + Kc' + (Reg.pressure Kc' : ℂ) • 1 := by
    have h₁ : Reg.pressure Kc = Reg.pressure Kc' - z := by rw [e₁]; exact pressure_add_smul_one hKh z
    rw [h₁]
    conv_lhs => rw [e₁]
    push_cast
    rw [sub_smul]
    abel
  refine ⟨_, inferInstance, ℓ, ℓM, T, stripReference_mono (ε := Real.exp (-(max 0 r *
    (G.s : ℝ) ^ (1 / 3 : ℝ)))) (Λ := 2 * (b * #C) + 4 + #M' * Real.log q)
    (Λ₀ := 2 * (K₁ * (1 + b) * G.s ^ 2 * #D₀) + #D₀ * Real.log q)
    { ref with log_le := by rw [e₃]; exact ref.log_le } ?_ ?_ ?_, by rw [e₃]; exact hlog⟩
  · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right 0 r) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have h₁ : (#M' : ℝ) ≤ #C := by exact_mod_cast card_le_card hMC
    have h₂ : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
    have h₃ := mul_le_mul_of_nonneg_right h₁ hlq
    have h₄ : 0 ≤ b * (#C : ℝ) := mul_nonneg hb h₂
    have h₅ : 0 ≤ K₁ * ((1 + b) * (#C + 1)) := mul_nonneg hK₁ (mul_nonneg (by linarith) (by linarith))
    have h₆ : (4 + 2 * K₁) * (1 + b) * ((#C : ℝ) + 1) =
        4 + 4 * b + 4 * #C + 4 * (b * #C) + 2 * (K₁ * ((1 + b) * (#C + 1))) := by ring
    rw [h₆]
    linarith
  · have h₂ : (0 : ℝ) ≤ #D₀ := Nat.cast_nonneg _
    have h₃ : 0 ≤ (1 + b) * (G.s : ℝ) ^ 2 * #D₀ := mul_nonneg (by positivity) h₂
    have h₄ : 0 ≤ (4 + 2 * K₁) * ((1 + b) * (G.s : ℝ) ^ 2) := by positivity
    have h₅ : (4 + 2 * K₁) * (1 + b) * (G.s : ℝ) ^ 2 * ((#D₀ : ℝ) + 1) =
        4 * ((1 + b) * (G.s : ℝ) ^ 2 * #D₀) + 2 * (K₁ * (1 + b) * G.s ^ 2 * #D₀) +
          (4 + 2 * K₁) * ((1 + b) * (G.s : ℝ) ^ 2) := by ring
    rw [h₅]
    linarith

/-- **The ordinary reference density at a prescribed margin**, for a fixed number `q` of levels and the ratio
`10⁴` of the lengths. The constants depend on the range `r₀`, on `q` and on the exponent `r`. This is the form
of `exists_ordinary_reference_uniform` that is used for a fixed model. -/
theorem exists_ordinary_reference (r₀ q : ℕ) [NeZero q] (r : ℝ) : ∃ (C₀ : ℝ) (Cm : ℕ) (CΛ : ℝ),
    1 ≤ C₀ ∧ 1 ≤ CΛ ∧
      ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = 10000 →
        C₀ * (1 + b) ≤ Real.log G.s →
          ∀ (F : Finset (Finset (Site L))) {C M J D₀ : Finset (Site L)} (hMC : M ⊆ C) (hJM : J ⊆ M),
            (∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ C) → (∀ x ∈ J, ∀ y ∈ C \ M, Cm * G.s < Site.dist x y) →
              D₀ ⊆ M → (#C : ℝ) ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) → ∀ {Kc : Op C q},
                Reg.place (R := fun _ : Site L => Fin q) C Kc = ∑ Z ∈ F, H.term Z →
                  ∃ (κ : Type) (_ : Fintype κ) (ℓ : Op C q) (ℓM : Op M q)
                    (T : κ → Matrix (Word C q) (Word M q) ℂ),
                    Reg.StripReference (R := fun _ : Site L => Fin q) hMC hJM D₀ Kc ℓ ℓM T
                      (Real.exp (-(r * (G.s : ℝ) ^ (1 / 3 : ℝ)))) (CΛ * (1 + b) * G.s ^ 2 * (#C + 1))
                      (CΛ * (1 + b) * G.s ^ 2 * (#D₀ + 1)) := by
  obtain ⟨C₀, Cm, CΛ, c, hC₀, hCΛ, -, key⟩ := exists_ordinary_reference_uniform r₀ 10000 r
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨C₀, Cm, CΛ + Real.log q, hC₀, by linarith, ?_⟩
  intro L _ b H G hM hs F C M J D₀ hMC hJM hF hdist hD₀ hcard Kc hKc
  have hb := Restoration.strength_nonneg H
  obtain ⟨κ, hκ, ℓ, ℓM, T, ref, -⟩ := key H G hM hs F hMC hJM hF hdist hD₀ hcard hKc
  have hs1 : (1 : ℝ) ≤ (G.s : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast G.s_pos)
  have hbs : 1 ≤ (1 + b) * (G.s : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) hs1
  -- the logarithm of the dimension
  have h₁ : ∀ N : ℝ, 0 ≤ N → N * Real.log q ≤ Real.log q * ((1 + b) * G.s ^ 2 * (N + 1)) := fun N hN => by
    have h₂ : N ≤ (1 + b) * G.s ^ 2 * (N + 1) := by nlinarith
    calc N * Real.log q = Real.log q * N := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hlq
  refine ⟨κ, hκ, ℓ, ℓM, T, stripReference_mono ref le_rfl ?_ ?_⟩
  · have h₂ := h₁ #C (Nat.cast_nonneg _)
    have h₃ : CΛ * (1 + b) * ((#C : ℝ) + 1) ≤ CΛ * ((1 + b) * G.s ^ 2 * (#C + 1)) := by
      have h₄ : (1 + b) * ((#C : ℝ) + 1) ≤ (1 + b) * G.s ^ 2 * (#C + 1) := by
        have : 0 ≤ (1 + b) * ((#C : ℝ) + 1) :=
          mul_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) #C])
        nlinarith
      calc _ = CΛ * ((1 + b) * ((#C : ℝ) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by linarith)
    calc _ ≤ CΛ * ((1 + b) * G.s ^ 2 * ((#C : ℝ) + 1)) + Real.log q * ((1 + b) * G.s ^ 2 * (#C + 1)) :=
          add_le_add h₃ h₂
      _ = _ := by ring
  · have h₂ := h₁ #D₀ (Nat.cast_nonneg _)
    calc _ ≤ CΛ * (1 + b) * G.s ^ 2 * ((#D₀ : ℝ) + 1) + Real.log q * ((1 + b) * G.s ^ 2 * (#D₀ + 1)) :=
          add_le_add le_rfl h₂
      _ = _ := by ring

end GibbsDepth
