import LocalExpectations.MeasurementBranches

/-!
# The measurement of Section 4.3 as a local instrument

**The main theorem** is `exists_instrument`. For two passes with uniform bounds and for the random choices of
Lemma 3 there is a local instrument with the following properties.
* Every step acts on a region of bounded diameter, every outcome has a weight of at least `κ`, and there are
  `stepRounds D₁ D₂` rounds.
* Let `X₀` be a set of at most two sites. If the steps near `X₀` are left out, then for every word `z` of the
  digits the operator `⟨z| (product of the other steps) |blank⟩` is a positive multiple of the adjoint of the
  operations of a label pattern. For `X₀ = ∅` all steps are made.

All constants are uniform in the volume. The number of rounds, the diameter `stepRadius D₁ D₂ r₀` and the
number `groupReach D₁ D₂` in the condition for `ρ` depend only on the sizes of the boxes and on the mesh.

**The design of two passes.** `Design.ofPasses` makes the data of the measurement from two passes `P`, a
geometry `Γ`, a numbering `ι` of the replacements, and random choices. `Design.realizes_ofPasses` is the link
to the patterns of `P`.

**Locality in the data.** The operations are read from tables, so they may depend only on data near their
place.
* `Design.flagStep_congr`, `Design.ofPasses_flagStep_congr`: two designs with the same geometry and the same
  choices, whose data agree near a step, have the same step.
* `Design.pattern_congr₁`, `Design.pattern_congr₂`: the fields of the pattern at a junction or at a corridor
  depend only on the digits near this place and on the data there. `Design.patLab_local` is the same for the
  labels.

**The number of registers.** `card_wirePos_le` and `card_digits_le` bound the number of registers at one site
and the number of all digits.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

open LocalMeasurement

/-- **The data agree near the junction `v`**: at all junctions and corridors within mesh distance `R`. -/
structure PassData.AgreeNear {q L n : ℕ} {Γ : MeshRegions L n} {N₁ N₂ : ℕ} (F F' : PassData q Γ N₁ N₂)
    (v : Vtx n) (R : ℕ) : Prop where
  K₁ : ∀ u, supDist u v ≤ R → F.K₁ u = F'.K₁ u
  g : ∀ u, supDist u v ≤ R → F.g u = F'.g u
  a : ∀ u, supDist u v ≤ R → F.a u = F'.a u
  M : ∀ u, supDist u v ≤ R → F.M u = F'.M u
  K₂ : ∀ e : Edg n, supDist e.1 v ≤ R → ∀ ξ, F.K₂ ξ e = F'.K₂ ξ e
  PA : ∀ e : Edg n, supDist e.1 v ≤ R → ∀ ξ, F.PA ξ e = F'.PA ξ e
  PB : ∀ e : Edg n, supDist e.1 v ≤ R → ∀ ξ, F.PB ξ e = F'.PB ξ e

namespace PassData.AgreeNear
variable {q L n : ℕ} [NeZero L] [NeZero n] {Γ : MeshRegions L n} {N₁ N₂ : ℕ} {F F' : PassData q Γ N₁ N₂}
  {v : Vtx n} {R : ℕ} (h : F.AgreeNear F' v R)
include h

omit [NeZero n] in
theorem S₁ {u : Vtx n} (hu : supDist u v ≤ R) : F.S₁ u = F'.S₁ u := by
  rw [PassData.S₁, PassData.S₁]
  refine sum_congr rfl fun j _ => ?_
  rw [PassData.term₁, PassData.term₁, h.a u hu, h.M u hu, h.g u hu]

omit [NeZero n] in
theorem S₂ {e : Edg n} (he : supDist e.1 v ≤ R) (ξ : Vtx n → Fin N₁) : F.S₂ ξ e = F'.S₂ ξ e := by
  rw [PassData.S₂, PassData.S₂, h.PA e he, h.PB e he]

end PassData.AgreeNear

namespace StepChoices

open SeparatedSigns (supDist_comm supDist_triangle)

variable {q n : ℕ} [NeZero q] [NeZero n] {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ}
  {D₁ D₂ k Nc N₁ N₂ : ℕ} (ch : StepChoices q n p₁ p₂ D₁ D₂ k Nc N₁ N₂)
  {y y' : Step n → Fin k → Fin q} {Q Q' : Finset (Step n)}

/-- **The digits agree near the junction `v`**, and the same steps are made there. -/
def DigitsAgree (D₁ D₂ : ℕ) (y y' : Step n → Fin k → Fin q) (Q Q' : Finset (Step n)) (v : Vtx n) : Prop :=
  ∀ p : Step n, supDist p.loc v ≤ stepReach D₁ D₂ → y p = y' p ∧ (p ∈ Q ↔ p ∈ Q')

/-! ### The places depend only on near digits -/

theorem value₁_near {v : Vtx n} (h : DigitsAgree D₁ D₂ y y' Q Q' v) {u : Vtx n} (hu : supDist u v ≤ 1) :
    ch.C₁.value (made₁ Q) (ch.ω₁ y) u = ch.C₁.value (made₁ Q') (ch.ω₁ y') u ∧ ch.b₁ y u = ch.b₁ y' u := by
  have key : ∀ w, u ∈ ch.C₁.members w →
      y (.box₁ w) = y' (.box₁ w) ∧ ((.box₁ w : Step n) ∈ Q ↔ .box₁ w ∈ Q') :=
    fun w hw => h (.box₁ w) (by
      have h₁ := ch.C₁.near w u hw
      have h₂ := supDist_triangle w (id u) v
      change supDist w v ≤ _
      simp only [id] at h₁ h₂
      rw [stepReach]
      omega)
  constructor
  · rw [value_set_congr ch.C₁ (R := made₁ Q) (R' := made₁ Q') fun w hw => by
      rw [mem_made₁, mem_made₁]; exact (key w hw).2]
    exact ch.C₁.value_congr fun w _ hw => congrArg ch.s₁ (key w hw).1
  · exact ch.C₁.value_congr fun w _ hw => congrArg ch.s₁ (key w hw).1

theorem ξ_near {v : Vtx n} (h : DigitsAgree D₁ D₂ y y' Q Q' v) {u : Vtx n} (hu : supDist u v ≤ 1) :
    ch.ξ y u = ch.ξ y' u := congrArg ch.sd (h (.disk u) (hu.trans (by rw [stepReach]; omega))).1

theorem left₁_near {v : Vtx n} (h : DigitsAgree D₁ D₂ y y' Q Q' v) {u : Vtx n} (hu : supDist u v ≤ 1) :
    u ∈ ch.left₁ y Q ↔ u ∈ ch.left₁ y' Q' := by
  rw [ch.mem_left₁, ch.mem_left₁, (ch.value₁_near h hu).2,
    (h (.disk u) (hu.trans (by rw [stepReach]; omega))).2]

theorem value₂_near {e : Edg n} (h : DigitsAgree D₁ D₂ y y' Q Q' e.1) :
    ch.C₂.value (made₂ Q) (ch.ω₂ y) e = ch.C₂.value (made₂ Q') (ch.ω₂ y') e ∧ ch.b₂ y e = ch.b₂ y' e := by
  have key : ∀ w, e ∈ ch.C₂.members w →
      y (.box₂ w) = y' (.box₂ w) ∧ ((.box₂ w : Step n) ∈ Q ↔ .box₂ w ∈ Q') :=
    fun w hw => h (.box₂ w) ((ch.C₂.near w e hw).trans (by rw [stepReach]; omega))
  constructor
  · rw [value_set_congr ch.C₂ (R := made₂ Q) (R' := made₂ Q') fun w hw => by
      rw [mem_made₂, mem_made₂]; exact (key w hw).2]
    exact ch.C₂.value_congr fun w _ hw => congrArg ch.s₂ (key w hw).1
  · exact ch.C₂.value_congr fun w _ hw => congrArg ch.s₂ (key w hw).1

theorem tested₂_near {e : Edg n} (h : DigitsAgree D₁ D₂ y y' Q Q' e.1) :
    e ∈ ch.tested₂ y Q ↔ e ∈ ch.tested₂ y' Q' := by
  rw [ch.mem_tested₂, ch.mem_tested₂, ch.left₁_near h (by rw [supDist_self]; exact Nat.zero_le _),
    ch.left₁_near h (Design.dist_tip e)]

theorem good₂_near {e : Edg n} (h : DigitsAgree D₁ D₂ y y' Q Q' e.1) :
    e ∈ ch.good₂ y Q ↔ e ∈ ch.good₂ y' Q' := by
  rw [ch.mem_good₂, ch.mem_good₂, ch.tested₂_near h, (ch.value₂_near h).2,
    (h (.corridor e) (by change supDist e.1 e.1 ≤ _; rw [supDist_self]; exact Nat.zero_le _)).2]

end StepChoices

theorem LocalMeasurement.smul_extendOp_cprod_congr {V W I : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {q : ℕ} {c : ℂ} {e : V ↪ W} {s : Finset I} {f g : I → Op V q} (h : ∀ i ∈ s, f i = g i) :
    c • (extendOp e (cprod s f) : Op W q) = c • extendOp e (cprod s g) := by rw [cprod_congr h]

theorem LocalMeasurement.familyStep_congr {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S]
    [DecidableEq S] {q k : ℕ} [NeZero q] {p : S} {T T' : (S → Fin k → Fin q) → Op A q} {Q Bl : Finset A}
    {R : Finset S} {κ : ℝ} (e : T = T') (h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆') :
    familyStep (κ := κ) p T Q Bl R h₁ h₂ h₃ h₄ h₅ h₆ =
      familyStep p T' Q Bl R h₁' h₂' h₃' h₄' h₅' h₆' := by
  subst e; rfl

namespace Design

open StepChoices (made₁ made₂ DigitsAgree)
open SeparatedSigns (supDist_comm supDist_triangle)

variable {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] [NeZero n] {Γ : MeshRegions L n} {M₁ M₂ : ℕ}
  {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ k Nc N₁ N₂ : ℕ} {t t' : ℝ}
  {d : Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ t} {d' : Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ t'}
  (hch : d.toStepChoices = d'.toStepChoices)

/-! ### The steps depend only on near data -/

include hch

/-- **Equal data near a step give the same operator.** -/
theorem op_data_congr (p : Step n) (h : d.toPassData.AgreeNear d'.toPassData p.loc (stepReach D₁ D₂)) :
    d.op p = d'.op p := by
  obtain ⟨ch, F⟩ := d
  obtain ⟨ch', F'⟩ := d'
  obtain rfl : ch = ch' := hch
  change F.AgreeNear F' p.loc (stepReach D₁ D₂) at h
  funext y
  rcases p with v | v | v | e
  · change opBox₁ _ v y = opBox₁ _ v y
    unfold opBox₁
    refine smul_extendOp_cprod_congr fun i hi => ?_
    have hd : supDist i v ≤ stepReach D₁ D₂ := by
      rw [supDist_comm]; exact (ch.C₁.near v i hi).trans (by rw [stepReach]; omega)
    dsimp only
    rw [ratio, ratio, h.K₁ i hd, h.S₁ hd]
  · change opDisk _ v y = opDisk _ v y
    have hd : supDist v v ≤ stepReach D₁ D₂ := by rw [supDist_self]; exact Nat.zero_le _
    unfold opDisk
    dsimp only
    rw [h.K₁ v hd, h.S₁ hd, h.a v hd, h.M v hd, h.g v hd]
  · change opBox₂ _ v y = opBox₂ _ v y
    unfold opBox₂
    refine smul_extendOp_cprod_congr fun e he => ?_
    have hd : supDist e.1 v ≤ stepReach D₁ D₂ := by
      rw [supDist_comm]; exact (ch.C₂.near v e (mem_filter.mp he).1).trans (by rw [stepReach]; omega)
    dsimp only
    rw [ratio, ratio, h.K₂ e hd, h.S₂ hd]
  · change opCorridor _ e y = opCorridor _ e y
    have hd : supDist e.1 e.1 ≤ stepReach D₁ D₂ := by rw [supDist_self]; exact Nat.zero_le _
    unfold opCorridor EA EB
    dsimp only
    rw [h.K₂ e hd, h.S₂ hd, h.PA e hd, h.PB e hd]

/-- **Equal data near a step give the same step.** Its region, its blank registers and its digits depend only
on the choices and on the geometry. -/
theorem flagStep_congr {κ : ℝ} (hκ : d.Lower κ) (hκ' : d'.Lower κ) (p : Step n)
    (h : d.toPassData.AgreeNear d'.toPassData p.loc (stepReach D₁ D₂)) :
    d.flagStep hκ p = d'.flagStep hκ' p := by
  have e := op_data_congr hch p h
  obtain ⟨ch, F⟩ := d
  obtain ⟨ch', F'⟩ := d'
  obtain rfl : ch = ch' := hch
  exact familyStep_congr e _ _ _ _ _ _ _ _ _ _ _ _

/-! ### The fields of the pattern depend only on near digits and data -/

variable {y y' : Step n → Fin k → Fin q} {Q Q' : Finset (Step n)}

/-- **The fields at a junction.** -/
theorem pattern_congr₁ {v : Vtx n} (hF : d.toPassData.AgreeNear d'.toPassData v 0)
    (h : DigitsAgree D₁ D₂ y y' Q Q' v) :
    (v ∈ d.left₁ y Q ↔ v ∈ d'.left₁ y' Q') ∧ d.ξ y v = d'.ξ y' v ∧ d.patO y Q v = d'.patO y' Q' v ∧
      d.H₁ y v = d'.H₁ y' v := by
  obtain ⟨ch, F⟩ := d
  obtain ⟨ch', F'⟩ := d'
  obtain rfl : ch = ch' := hch
  change F.AgreeNear F' v 0 at hF
  have h0 : supDist v v ≤ 0 := by rw [supDist_self]
  have h1 : supDist v v ≤ 1 := h0.trans (Nat.zero_le 1)
  obtain ⟨e₁, e₂⟩ := ch.value₁_near h h1
  refine ⟨ch.left₁_near h h1, ch.ξ_near h h1, ?_, ?_⟩
  · unfold patO G₁
    dsimp only
    rw [hF.K₁ v h0, hF.S₁ h0, e₁]
  · unfold H₁
    dsimp only
    rw [hF.K₁ v h0, hF.S₁ h0, e₂]

/-- **The fields at a corridor.** -/
theorem pattern_congr₂ {e : Edg n} (hF : d.toPassData.AgreeNear d'.toPassData e.1 0)
    (h : DigitsAgree D₁ D₂ y y' Q Q' e.1) :
    (e ∈ d.tested₂ y Q ↔ e ∈ d'.tested₂ y' Q') ∧ (e ∈ d.good₂ y Q ↔ e ∈ d'.good₂ y' Q') ∧
      d.patO₂ y Q e = d'.patO₂ y' Q' e ∧ d.H₂ y e = d'.H₂ y' e ∧ d.patE₁ y e = d'.patE₁ y' e ∧
        d.patE₂ y e = d'.patE₂ y' e := by
  have hc := fun e => d'.congr₂ (ξ := d.ξ y) (ξ' := d'.ξ y') (e := e)
  obtain ⟨ch, F⟩ := d
  obtain ⟨ch', F'⟩ := d'
  obtain rfl : ch = ch' := hch
  change F.AgreeNear F' e.1 0 at hF
  have h0 : supDist e.1 e.1 ≤ 0 := by rw [supDist_self]
  obtain ⟨e₁, e₂⟩ := ch.value₂_near h
  obtain ⟨g₁, g₂, g₃, g₄⟩ := hc e (ch.ξ_near h (h0.trans (Nat.zero_le 1))) (ch.ξ_near h (dist_tip e))
  dsimp only at g₁ g₂ g₃ g₄
  have hl : y (.corridor e) = y' (.corridor e) := (h (.corridor e) (h0.trans (Nat.zero_le _))).1
  refine ⟨ch.tested₂_near h, ch.good₂_near h, ?_, ?_, ?_, ?_⟩
  · unfold patO₂ G₂
    dsimp only
    rw [hF.K₂ e h0, hF.S₂ h0, e₁, g₁, g₂]
  · unfold H₂
    dsimp only
    rw [hF.K₂ e h0, hF.S₂ h0, e₂, g₁, g₂]
  · unfold patE₁ EA
    dsimp only
    rw [hF.PA e h0, g₃, hl]
  · unfold patE₂ EB
    dsimp only
    rw [hF.PB e h0, g₄, hl]

/-- **The label of a square** depends only on the digits near its group. -/
theorem patLab_congr {S : Vtx n}
    (h : ∀ v, (∃ T ∈ squareGroup (d.left₁ y Q) (d.bad₂ y Q) S, supDist T v ≤ 1) →
      DigitsAgree D₁ D₂ y y' Q Q' v) : d'.patLab y' Q' S = d.patLab y Q S := by
  have hr : ∀ e : Edg n, (side1 e ∈ squareGroup (d.left₁ y Q) (d.bad₂ y Q) S ∨
      side2 e ∈ squareGroup (d.left₁ y Q) (d.bad₂ y Q) S) → DigitsAgree D₁ D₂ y y' Q Q' e.1 := fun e he => by
    rcases he with he | he
    · exact h e.1 ⟨_, he, dist_of_around (side1_mem_around e)⟩
    · exact h e.1 ⟨_, he, dist_of_around (side2_mem_around e)⟩
  have hch' := hch
  refine (meshLab_congr (fun v hv => ?_) fun e he => ?_).2
  · obtain ⟨T, hT, hv⟩ := hv
    have h1 := d.left₁_near (h v ⟨T, hT, dist_of_around hv⟩) (u := v) (by
      rw [supDist_self]; exact Nat.zero_le _)
    rw [h1, hch']
  · have h1 := hr e he
    rw [bad₂, bad₂, mem_sdiff, mem_sdiff, d.tested₂_near h1, d.good₂_near h1, hch']

/-- **The label at a site `x` depends only on the digits near `x`**, if the groups are small. The digits of
the step `p` stand at the site `x₀ p.loc`. -/
theorem patLab_local {r₀ ρ : ℕ} (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀)
    (hs : d.SmallGroups y Q ρ) (x : Site L)
    (h : ∀ p : Step n, Site.dist (Γ.x₀ p.loc) x ≤ ρ + (stepReach D₁ D₂ + 4) * r₀ →
      y p = y' p ∧ (p ∈ Q ↔ p ∈ Q')) : d'.patLab y' Q' (Γ.sq x) = d.patLab y Q (Γ.sq x) := by
  refine patLab_congr hch fun v hv p hp => h p ?_
  obtain ⟨T, hT, hTv⟩ := hv
  -- the site `x₀ T` is near `x`, since `T` is in the group of the square of `x`
  have h₁ : Site.dist (Γ.x₀ T) x ≤ ρ := hs T (Γ.sq x) (meshLab_eq_iff.mpr hT).symm _ _
    (dist_of_around (d.square_x₀ T)) (by rw [supDist_self]; exact Nat.zero_le 1)
  -- the step `p` is near `T`
  have h₂ : supDist (Γ.sq (Γ.x₀ p.loc)) (Γ.sq (Γ.x₀ T)) ≤ stepReach D₁ D₂ + 3 := by
    have e₁ := dist_of_around (d.square_x₀ p.loc)
    have e₂ := dist_of_around (d.square_x₀ T)
    have e₃ := supDist_triangle (Γ.sq (Γ.x₀ p.loc)) p.loc (Γ.sq (Γ.x₀ T))
    have e₄ := supDist_triangle p.loc v (Γ.sq (Γ.x₀ T))
    have e₅ := supDist_triangle v T (Γ.sq (Γ.x₀ T))
    rw [supDist_comm v T, supDist_comm T (Γ.sq (Γ.x₀ T))] at e₅
    omega
  have h₃ := (hsq (Γ.x₀ p.loc) (Γ.x₀ T)).trans (Nat.mul_le_mul_right r₀ (Nat.add_le_add_right h₂ 1))
  exact (Site.dist_triangle _ (Γ.x₀ T) _).trans ((Nat.add_le_add h₃ h₁).trans_eq (Nat.add_comm _ _))

end Design

/-- The number of colors of the steps. -/
def stepColors (D₁ D₂ : ℕ) : ℕ := 5 * (2 * (2 * stepReach D₁ D₂) + 1) ^ 2 + 1

/-- The number of rounds of the measurement. -/
def stepRounds (D₁ D₂ : ℕ) : ℕ := 4 * stepColors D₁ D₂

/-- A bound for the number of positions in a box. -/
def boxSize (D₁ D₂ : ℕ) : ℕ := (2 * D₁ + 1) ^ 2 + 2 * (2 * D₂ + 1) ^ 2

/-- **The lower bound for the weight of an outcome.** Here `m` is a lower bound for the laws of the boxes, and
every term of a reference is at least `t` times the reference. -/
def stepWeight (q k : ℕ) (m : ℝ) (D₁ D₂ : ℕ) (t : ℝ) : ℝ :=
  m * (Fintype.card (Fin k → Fin q) : ℝ)⁻¹ * ((1 / 3) ^ boxSize D₁ D₂ * t)

theorem stepWeight_pos {q k D₁ D₂ : ℕ} [NeZero q] {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    0 < stepWeight q k m D₁ D₂ t := by
  have h : (0 : ℝ) < Fintype.card (Fin k → Fin q) := Nat.cast_pos.mpr Fintype.card_pos
  unfold stepWeight
  positivity

theorem stepWeight_le_one {q k D₁ D₂ : ℕ} [NeZero q] {m t : ℝ} (hm1 : m ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    stepWeight q k m D₁ D₂ t ≤ 1 := by
  have h : (Fintype.card (Fin k → Fin q) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
  exact mul_le_one₀ (mul_le_one₀ hm1 (by positivity) h) (by positivity)
    (mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) ht.le ht1)

/-! ### The number of registers -/

section Counting
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ η : ℝ}
  {c₁ ρ : ℕ} (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ)

omit [NeZero q] in
/-- The free sites of different disks are different. -/
theorem x₀_injective : Function.Injective D.x₀ := fun v v' h => by
  by_contra hne
  refine disjoint_left.mp (D.disjoint v v' hne) (mem_union_right _ (mem_sdiff.mp (D.x₀_mem v)).1) ?_
  rw [h]
  exact mem_union_right _ (mem_sdiff.mp (D.x₀_mem v')).1

omit [NeZero q] in
/-- **The number of registers at a site is bounded**: three for the copy, and the digits of at most five
steps. -/
theorem card_wirePos_le (k : ℕ) (x : Site L) : #{w : Wires L n k | wirePos D k w = x} ≤ 5 * k + 3 := by
  classical
  set A : Finset (Wires L n k) := (univ : Finset (Fin 3)).image fun j => Sum.inl (x, j) with hA
  set G : Finset (Wires L n k) :=
    (({p : Step n | D.x₀ p.loc = x} : Finset (Step n)) ×ˢ univ).image Sum.inr with hG
  have h₁ : ({w : Wires L n k | wirePos D k w = x} : Finset (Wires L n k)) ⊆ G ∪ A := by
    intro w hw
    have hw : wirePos D k w = x := (mem_filter_univ w).mp hw
    rcases w with ⟨y, j⟩ | ⟨p, a⟩
    · have hw : y = x := hw
      subst hw
      exact mem_union_right _ (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
    · exact mem_union_left _ (mem_image.mpr
        ⟨(p, a), mem_product.mpr ⟨(mem_filter_univ p).mpr hw, mem_univ a⟩, rfl⟩)
  have h₂ : #({p : Step n | D.x₀ p.loc = x} : Finset (Step n)) ≤ 5 := by
    rcases ({p : Step n | D.x₀ p.loc = x} : Finset (Step n)).eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
    · rw [h, card_empty]; exact Nat.zero_le 5
    · refine (card_le_card fun p hp => ?_).trans (Step.card_loc_le p₀.loc)
      have e₁ : D.x₀ p.loc = x := (mem_filter_univ p).mp hp
      have e₂ : D.x₀ p₀.loc = x := (mem_filter_univ p₀).mp hp₀
      exact (mem_filter_univ p).mpr (x₀_injective D (e₁.trans e₂.symm))
  have h₃ : #G ≤ 5 * k := by
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right k h₂
  have h₄ : #A ≤ 3 := card_image_le.trans (by simp)
  exact (card_le_card h₁).trans ((card_union_le _ _).trans (Nat.add_le_add h₃ h₄))

omit [NeZero q] in
include D in
/-- **The number of digits** is at most proportional to the number of sites. -/
theorem card_digits_le (k : ℕ) : Fintype.card (Step n × Fin k) ≤ (5 * k + 3) * L ^ 2 := by
  have h₁ := Fintype.card_le_of_injective _ (x₀_injective D)
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ← pow_two, ← pow_two] at h₁
  rw [Fintype.card_prod, Step.card_eq, Fintype.card_fin]
  calc 5 * n ^ 2 * k = 5 * k * n ^ 2 := by ring
    _ ≤ (5 * k + 3) * L ^ 2 := Nat.mul_le_mul (Nat.le_add_right _ _) h₁

end Counting

namespace LocalMeasurement

section Bounds
variable {q : ℕ} {B : ℝ}

theorem le_norm_smul_one {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {B : ℝ} (hB : 0 < B) (h : ‖A‖ ≤ B) : A ≤ (B : ℂ) • 1 := by
  have h₁ : (((B⁻¹ : ℝ) : ℂ) • A) ∈ OrderCriterion.contractions m := by
    refine ⟨Insertion.isHermitian_real_smul hA _, ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hB.le)).trans_eq (inv_mul_cancel₀ hB.ne')
  have h₂ := (OrderCriterion.one_sub_posSemidef h₁).smul (Complex.zero_le_real.mpr hB.le)
  rw [Matrix.le_iff]
  convert h₂ using 1
  rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hB.ne', Complex.ofReal_one, one_smul]

/-- The cuts of a pass with uniform bounds. -/
theorem isCut_of_pass {V : Type*} [Fintype V] [DecidableEq V] {I : Type*} [Fintype I] {δ Λ : ℝ} {c : ℕ}
    {P : CutPass V q I δ Λ c} (h : PassBounds P B) (hB : 0 < B) {μ : ℝ} (hμ : 0 < μ) (hδ : δ ≤ μ) (i : I) :
    IsCut (P.zone i) (P.K i) (P.S i) μ := by
  have hS : (P.S i).PosDef := by
    have h₁ : (((B⁻¹ : ℝ) : ℂ) • (1 : Op V q)).PosDef :=
      PosDef.one.smul (Complex.zero_lt_real.mpr (inv_pos.mpr hB))
    have h₂ := h₁.add_posSemidef (Matrix.le_iff.mp (h.S_ge i))
    rwa [add_sub_cancel] at h₂
  have key : ∀ {s t : ℝ}, s ≤ t → (s : ℂ) • P.S i ≤ (t : ℂ) • P.S i := fun {s t} hst => by
    rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    exact hS.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hst))
  exact ⟨P.supp_K i, (P.supp_S i).mono sdiff_subset, h.isUnit_K i, hS, hμ,
    (key (by linarith)).trans (P.order_le i), (P.le_order i).trans (key (by linarith))⟩

end Bounds

theorem dup_of_injective {α β : Type*} [Fintype α] {s : α → β} (hs : Function.Injective s) (a : α) :
    dup s a = 1 := by
  classical
  rw [dup, inv_eq_one, Nat.cast_eq_one, card_eq_one]
  refine ⟨a, ?_⟩
  ext a'
  rw [mem_filter_univ, mem_singleton]
  exact ⟨fun h => hs h, fun h => h ▸ rfl⟩

/-- A finite family of positive numbers is bounded below. -/
theorem exists_lower {M : ℕ} {p : Fin M → ℝ} (hp : ∀ c, 0 < p c) (h : ∑ c, p c = 1) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ c, m ≤ p c := by
  haveI := nonempty_choices h
  obtain ⟨c₀, h₀⟩ := Finite.exists_min p
  exact ⟨min (p c₀) 1, lt_min (hp c₀) one_pos, min_le_right _ _, fun c => (min_le_left _ _).trans (h₀ c)⟩

/-- A coloring of the steps such that near steps have different colors. -/
theorem exists_step_coloring (n R : ℕ) [NeZero n] : ∃ color : Step n → Fin (5 * (2 * R + 1) ^ 2 + 1),
    ∀ p p' : Step n, p ≠ p' → supDist p.loc p'.loc ≤ R → color p ≠ color p' := by
  refine exists_coloring (fun p p' : Step n => supDist p.loc p'.loc ≤ R)
    (fun p p' h => (SeparatedSigns.supDist_comm p'.loc p.loc).trans_le h) fun p => ?_
  have h₁ : ({p' : Step n | p' ≠ p ∧ supDist p.loc p'.loc ≤ R} : Finset (Step n)) ⊆
      ({v | supDist p.loc v ≤ R} : Finset (Vtx n)).biUnion fun v => {p' | p'.loc = v} := fun p' hp' =>
    mem_biUnion.mpr ⟨p'.loc, (mem_filter_univ _).mpr ((mem_filter_univ p').mp hp').2,
      (mem_filter_univ p').mpr rfl⟩
  refine (card_le_card h₁).trans ((card_biUnion_le_card_mul _ _ 5 fun v _ => Step.card_loc_le v).trans ?_)
  rw [mul_comm]
  exact Nat.mul_le_mul_left 5 (SeparatedSigns.card_supDist_le p.loc R)

end LocalMeasurement

/-! ### The random choices from boxes -/

section Choices
variable {q n : ℕ} [NeZero q] [NeZero n] {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ : ℕ}

/-- **The random choices of the measurement for given boxes.** The letters and the coloring depend only on the
numbers. -/
def StepChoices.ofBoxes (hq : 2 ≤ q) (hp₁ : ∀ c, 0 < p₁ c) (hp₁' : ∑ c, p₁ c = 1) (hp₂ : ∀ c, 0 < p₂ c)
    (hp₂' : ∑ c, p₂ c = 1) {k N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hk : M₁ + M₂ + N₁ + N₂ ≤ k)
    {lam₁ lam₂ : ℝ} (C₁ : BoxChoices (id : Vtx n → Vtx n) p₁ lam₁ D₁)
    (C₂ : BoxChoices (Prod.fst : Edg n → Vtx n) p₂ lam₂ D₂) (hn : 2 ≤ n) (hl₁ : 0 < lam₁)
    (hl₁' : lam₁ ≤ 1 / 2) (hl₂ : 0 < lam₂) (hl₂' : lam₂ ≤ 1 / 2) {ζ₁ ζ₂ : ℝ} (hζ₁ : 0 ≤ ζ₁)
    (hζ₁' : ζ₁ ≤ 1 / 2) (hζ₂ : 0 ≤ ζ₂) (hζ₂' : ζ₂ ≤ 1 / 2) :
    StepChoices q n p₁ p₂ D₁ D₂ k (stepColors D₁ D₂) N₁ N₂ :=
  have e₁ := @exists_letters (Fin M₁) _ q k hq (nonempty_choices hp₁') (by rw [Fintype.card_fin]; omega)
  have e₂ := @exists_letters (Fin M₂) _ q k hq (nonempty_choices hp₂') (by rw [Fintype.card_fin]; omega)
  have e₃ := @exists_letters (Fin N₁) _ q k hq ⟨⟨0, hN₁⟩⟩ (by rw [Fintype.card_fin]; omega)
  have e₄ := @exists_letters (Fin N₂) _ q k hq ⟨⟨0, hN₂⟩⟩ (by rw [Fintype.card_fin]; omega)
  { lam₁ := lam₁, lam₂ := lam₂, ζ₁ := ζ₁, ζ₂ := ζ₂, C₁ := C₁, C₂ := C₂
    s₁ := e₁.choose, s₂ := e₂.choose, sd := e₃.choose, sc := e₄.choose
    color := (exists_step_coloring n (2 * stepReach D₁ D₂)).choose
    surj_s₁ := e₁.choose_spec, surj_s₂ := e₂.choose_spec, surj_sd := e₃.choose_spec, surj_sc := e₄.choose_spec
    color_ne := (exists_step_coloring n (2 * stepReach D₁ D₂)).choose_spec
    two_le := hn
    k_pos := by omega
    p₁_pos := hp₁, sum_p₁ := hp₁', p₂_pos := hp₂, sum_p₂ := hp₂'
    lam₁_pos := hl₁, lam₁_le := hl₁', lam₂_pos := hl₂, lam₂_le := hl₂'
    ζ₁_nonneg := hζ₁, ζ₁_le := hζ₁', ζ₂_nonneg := hζ₂, ζ₂_le := hζ₂' }

end Choices

namespace Design

variable {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] [NeZero n] {Γ : MeshRegions L n} {M₁ M₂ : ℕ}
  {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ k Nc N₁ N₂ : ℕ} {t : ℝ}
  (d : Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ t)

/-- **Every outcome of every step has a weight of at least `stepWeight`.** -/
theorem lower {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hm₁ : ∀ c, m ≤ p₁ c) (hm₂ : ∀ c, m ≤ p₂ c) :
    d.Lower (stepWeight q k m D₁ D₂ t) := by
  refine d.lower_op (nb := boxSize D₁ D₂) hm hm1 hm₁ hm₂ (fun v => ?_) fun v => ?_
  · exact (card_le_card fun i hi => (mem_filter_univ i).mpr (d.C₁.near v i hi)).trans
      ((SeparatedSigns.card_supDist_le v D₁).trans (Nat.le_add_right _ _))
  · have a₁ : d.C₂.members v ⊆ ({u | supDist v u ≤ D₂} : Finset (Vtx n)) ×ˢ (univ : Finset Bool) :=
      fun e he => mem_product.mpr ⟨(mem_filter_univ _).mpr (d.C₂.near v e he), mem_univ _⟩
    refine (card_le_card a₁).trans ?_
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
    exact (Nat.mul_le_mul_left 2 (SeparatedSigns.card_supDist_le v D₂)).trans (Nat.le_add_left _ _)

end Design

/-! ### The design of two passes -/

section Passes
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {B : ℝ} {N N₁ N₂ : ℕ}

/-- An edge as a tested edge if all disks are replaced. -/
def testedAll (e : Edg n) : Tested (∅ : Finset (Vtx n)) := ⟨e, notMem_empty _, notMem_empty _⟩

/-- **The sets of a geometry are those of two passes.** -/
structure IsGeometry (Γ : MeshRegions L n) (P : UniformPasses q sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N N₂) : Prop where
  sq_eq : Γ.sq = sq
  zone₁_eq : Γ.zone₁ = P.D.zone
  used_eq : Γ.used = P.D.used
  x₀_eq : Γ.x₀ = P.D.x₀
  zone₂_eq : ∀ exc ξ (e : Tested exc), (P.C exc ξ).zone e = Γ.zone₂ e.1
  sideA_eq : ∀ exc ξ (e : Tested exc),
    ({x ∈ (P.C exc ξ).zone e \ (P.C exc ξ).N e | sq x = side1 e.1} : Finset (Site L)) = Γ.sideA e.1
  sideB_eq : ∀ exc ξ (e : Tested exc),
    ({x ∈ (P.C exc ξ).zone e \ (P.C exc ξ).N e | sq x = side2 e.1} : Finset (Site L)) = Γ.sideB e.1

variable (P : UniformPasses q sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N N₂)

/-- The geometry of two passes. -/
def geometryOf : MeshRegions L n where
  sq := sq
  zone₁ := P.D.zone
  used := P.D.used
  x₀ := P.D.x₀
  zone₂ e := (P.C ∅ fun v => Classical.choice (P.nonempty_Ξ v)).zone (testedAll e)
  sideA e := {x ∈ (P.C ∅ fun v => Classical.choice (P.nonempty_Ξ v)).zone (testedAll e) \
    (P.C ∅ fun v => Classical.choice (P.nonempty_Ξ v)).N (testedAll e) | sq x = side1 e}
  sideB e := {x ∈ (P.C ∅ fun v => Classical.choice (P.nonempty_Ξ v)).zone (testedAll e) \
    (P.C ∅ fun v => Classical.choice (P.nonempty_Ξ v)).N (testedAll e) | sq x = side2 e}

theorem isGeometry_geometryOf : IsGeometry (geometryOf P) P where
  sq_eq := rfl
  zone₁_eq := rfl
  used_eq := rfl
  x₀_eq := rfl
  zone₂_eq exc ξ e := (P.local_region exc ξ ∅ _ e.1 e.2 (testedAll e.1).2).1
  sideA_eq exc ξ e := by
    obtain ⟨h₁, h₂⟩ :=
      P.local_region exc ξ ∅ (fun v => Classical.choice (P.nonempty_Ξ v)) e.1 e.2 (testedAll e.1).2
    exact congrArg₂ (fun A C : Finset (Site L) => ({x ∈ A \ C | sq x = side1 e.1} : Finset (Site L))) h₁ h₂
  sideB_eq exc ξ e := by
    obtain ⟨h₁, h₂⟩ :=
      P.local_region exc ξ ∅ (fun v => Classical.choice (P.nonempty_Ξ v)) e.1 e.2 (testedAll e.1).2
    exact congrArg₂ (fun A C : Finset (Site L) => ({x ∈ A \ C | sq x = side2 e.1} : Finset (Site L))) h₁ h₂

/-- **The matrices of two passes**, if `ι v j` is the replacement of the disk `v` with the number `j`. If a
replacement has several numbers, they share its weight. -/
def dataOf (Γ : MeshRegions L n) (ι : ∀ v, Fin N₁ → P.D.Ξ v) : PassData q Γ N₁ N₂ where
  K₁ := P.D.K
  g := P.D.g
  a v j := P.D.a v (ι v j) * dup (ι v) j
  M v j := P.D.M v (ι v j)
  K₂ ξ e := (P.C ∅ fun v => ι v (ξ v)).K (testedAll e)
  PA ξ e j := P.P₁ ∅ (fun v => ι v (ξ v)) (testedAll e) j
  PB ξ e j := P.P₂ ∅ (fun v => ι v (ξ v)) (testedAll e) j

variable {P} {Γ : MeshRegions L n} (hΓ : IsGeometry Γ P) {ι : ∀ v, Fin N₁ → P.D.Ξ v}
  (hι : ∀ v, Function.Surjective (ι v))

theorem weight_pos (hB : 1 ≤ B) (v : Vtx n) (x : P.D.Ξ v) : 0 < P.D.a v x := by
  refine lt_of_le_of_ne (P.D.a_nonneg v x) fun h0 => ?_
  have h₁ : (((B⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q)).PosDef :=
    PosDef.one.smul (Complex.zero_lt_real.mpr (inv_pos.mpr (zero_lt_one.trans_le hB)))
  have h₂ := h₁.add_posSemidef (Matrix.le_iff.mp (P.term_ge v x))
  rw [add_sub_cancel, diskTerm, ← h0, Complex.ofReal_zero, zero_smul] at h₂
  exact not_isUnit_zero h₂.isUnit

include hΓ in
theorem term₁_dataOf (v : Vtx n) (j : Fin N₁) :
    (dataOf P Γ ι).term₁ v j = (dup (ι v) j : ℂ) • diskTerm P.D v (ι v j) := by
  rw [PassData.term₁, diskTerm, hΓ.used_eq, smul_smul]
  change ((P.D.a v (ι v j) * dup (ι v) j : ℝ) : ℂ) • _ = _
  rw [Complex.ofReal_mul, mul_comm]
  rfl

include hΓ hι in
theorem S₁_dataOf (v : Vtx n) : (dataOf P Γ ι).S₁ v = P.D.S v := by
  rw [PassData.S₁, sum_congr rfl fun j _ => term₁_dataOf hΓ v j, sum_dup (hι v) fun x => diskTerm P.D v x]
  exact (P.D.S_eq v).symm

theorem S₂_dataOf (ξ : Vtx n → Fin N₁) (e : Edg n) :
    (dataOf P Γ ι).S₂ ξ e = (P.C ∅ fun v => ι v (ξ v)).S (testedAll e) := (P.S_eq₂ ∅ _ (testedAll e)).symm

omit [NeZero q] in
theorem posDef_of_ge {V : Type*} [Fintype V] [DecidableEq V] {A : Op V q} (hB : 0 < B)
    (h : ((B⁻¹ : ℝ) : ℂ) • (1 : Op V q) ≤ A) : A.PosDef := by
  have h₁ : (((B⁻¹ : ℝ) : ℂ) • (1 : Op V q)).PosDef :=
    PosDef.one.smul (Complex.zero_lt_real.mpr (inv_pos.mpr hB))
  have h₂ := h₁.add_posSemidef (Matrix.le_iff.mp h)
  rwa [add_sub_cancel] at h₂

omit [NeZero q] in
theorem ref_le {V : Type*} [Fintype V] [DecidableEq V] {S : Op V q} (hB : 0 < B) (hS : S.PosDef)
    (h : ‖S‖ ≤ B) {s : ℝ} (hs : 0 ≤ s) : ((s * B⁻¹ : ℝ) : ℂ) • S ≤ (s : ℂ) • 1 := by
  have h₁ := smul_mono (mul_nonneg hs (inv_pos.mpr hB).le) (le_norm_smul_one hS.1 hB h)
  rwa [smul_smul, ← Complex.ofReal_mul, mul_assoc, inv_mul_cancel₀ hB.ne', mul_one] at h₁

variable {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ k Nc : ℕ}
  (ch : StepChoices q n p₁ p₂ D₁ D₂ k Nc N₁ N₂)

include hι in
theorem number_pos : 0 < N₁ := by
  haveI := P.nonempty_Ξ 0
  exact Fin.pos_iff_nonempty.mpr (hι 0).nonempty

/-- **The design of two passes** with the geometry `Γ`, the numbering `ι` of the replacements, and the random
choices `ch`. -/
def Design.ofPasses (hδ₁ : δ₁ ≤ ch.lam₁ ^ 4) (hδ₂ : δ₂ ≤ ch.lam₂ ^ 4) (hB : 1 ≤ B) :
    Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ ((N₁ : ℝ)⁻¹ * B⁻¹ ^ 3) :=
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hB1 : 0 < B⁻¹ := inv_pos.mpr hB0
  have hN : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (number_pos (P := P) hι)
  have hN1 : (N₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (number_pos (P := P) hι))
  have hz : ∀ (ξ : ∀ v, P.D.Ξ v) (e : Edg n), (P.C ∅ ξ).zone (testedAll e) = Γ.zone₂ e := fun ξ e =>
    hΓ.zone₂_eq ∅ ξ (testedAll e)
  have hA : ∀ (ξ : ∀ v, P.D.Ξ v) (e : Edg n), ({x ∈ (P.C ∅ ξ).zone (testedAll e) \
      (P.C ∅ ξ).N (testedAll e) | sq x = side1 e} : Finset (Site L)) = Γ.sideA e := fun ξ e =>
    hΓ.sideA_eq ∅ ξ (testedAll e)
  have hB' : ∀ (ξ : ∀ v, P.D.Ξ v) (e : Edg n), ({x ∈ (P.C ∅ ξ).zone (testedAll e) \
      (P.C ∅ ξ).N (testedAll e) | sq x = side2 e} : Finset (Site L)) = Γ.sideB e := fun ξ e =>
    hΓ.sideB_eq ∅ ξ (testedAll e)
  { toStepChoices := ch
    toPassData := dataOf P Γ ι
    t_pos := mul_pos (inv_pos.mpr hN) (pow_pos hB1 3)
    t_le := mul_le_one₀ hN1 (pow_pos hB1 3).le (pow_le_one₀ hB1.le (inv_le_one_of_one_le₀ hB))
    disjoint₁ := fun v v' h => by
      rw [hΓ.zone₁_eq, hΓ.used_eq]
      exact (P.D.disjoint v v' h).mono (union_subset_union_right (P.D.used_subset v))
        (union_subset_union_right (P.D.used_subset v'))
    square₁ := fun v x hx => by
      rw [hΓ.zone₁_eq, hΓ.used_eq] at hx
      rw [hΓ.sq_eq]
      exact P.D.squares v x (union_subset_union_right (P.D.used_subset v) hx)
    square_x₀ := fun v => by
      rw [hΓ.sq_eq, hΓ.x₀_eq]
      exact P.D.squares v _ (mem_union_right _ (mem_sdiff.mp (P.D.x₀_mem v)).1)
    supp_M := fun v j => by rw [hΓ.used_eq]; exact P.D.supp_M v (ι v j)
    supp_g := fun v => by rw [hΓ.zone₁_eq]; exact P.D.supp_g v
    a_pos := fun v j => mul_pos (weight_pos hB v _) (dup_pos _ _)
    cut₁ := fun v => by
      rw [S₁_dataOf hΓ hι, hΓ.zone₁_eq]
      exact isCut_of_pass P.bounds₁ hB0 (pow_pos ch.lam₁_pos 4) hδ₁ v
    term₁_ge := fun v j => by
      rw [S₁_dataOf hΓ hι, term₁_dataOf hΓ]
      have hS := (isCut_of_pass P.bounds₁ hB0 (pow_pos ch.lam₁_pos 4) hδ₁ v).posDef_S
      have h₁ := (ref_le hB0 hS (P.bounds₁.norm_S v) hB1.le).trans (P.term_ge v (ι v j))
      have h₂ := smul_mono (dup_pos (ι v) j).le h₁
      rw [smul_smul, ← Complex.ofReal_mul] at h₂
      refine le_trans ?_ h₂
      rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
      refine hS.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ?_))
      have h₃ := dup_ge (ι v) j
      rw [Fintype.card_fin] at h₃
      have h₄ : B⁻¹ ^ 3 ≤ B⁻¹ * B⁻¹ := by
        rw [← pow_two]; exact pow_le_pow_of_le_one hB1.le (inv_le_one_of_one_le₀ hB) (by norm_num)
      exact mul_le_mul h₃ h₄ (pow_pos hB1 3).le (dup_pos _ _).le
    disjoint₂ := fun e e' h => by
      rw [← hz (fun v => Classical.choice (P.nonempty_Ξ v)),
        ← hz (fun v => Classical.choice (P.nonempty_Ξ v))]
      exact CutPass.disjoint_zone (P := (P.C ∅ fun v => Classical.choice (P.nonempty_Ξ v)).toCutPass) _ _
        fun h' => h (congrArg Subtype.val h')
    square₂ := fun e x hx => by
      rw [← hz (fun v => Classical.choice (P.nonempty_Ξ v))] at hx
      rw [hΓ.sq_eq]
      rcases (P.C ∅ fun v => Classical.choice (P.nonempty_Ξ v)).squares _ x (mem_union_left _ hx) with h | h
      · rw [h]; exact side1_mem_around e
      · rw [h]; exact side2_mem_around e
    sideA_subset := fun e => by
      rw [← hz (fun v => Classical.choice (P.nonempty_Ξ v)),
        ← hA (fun v => Classical.choice (P.nonempty_Ξ v)) e]
      exact (filter_subset _ _).trans sdiff_subset
    sideB_subset := fun e => by
      rw [← hz (fun v => Classical.choice (P.nonempty_Ξ v)),
        ← hB' (fun v => Classical.choice (P.nonempty_Ξ v)) e]
      exact (filter_subset _ _).trans sdiff_subset
    disjoint_sides := fun e => by
      rw [← hA (fun v => Classical.choice (P.nonempty_Ξ v)) e,
        ← hB' (fun v => Classical.choice (P.nonempty_Ξ v)) e]
      exact disjoint_left.mpr fun _ hx hx' =>
        side2_ne_side1 ch.two_le e ((mem_filter.mp hx').2.symm.trans (mem_filter.mp hx).2)
    supp_PA := fun ξ e j => by
      rw [← hA (fun v => ι v (ξ v)) e]; exact P.supp_P₁ ∅ _ (testedAll e) j
    supp_PB := fun ξ e j => by
      rw [← hB' (fun v => ι v (ξ v)) e]; exact P.supp_P₂ ∅ _ (testedAll e) j
    posDef_PA := fun ξ e j => posDef_of_ge hB0 (P.P₁_ge ∅ _ (testedAll e) j)
    posDef_PB := fun ξ e j => posDef_of_ge hB0 (P.P₂_ge ∅ _ (testedAll e) j)
    cut₂ := fun ξ e => by
      rw [S₂_dataOf, ← hz fun v => ι v (ξ v)]
      exact isCut_of_pass (P.bounds₂ ∅ _) hB0 (pow_pos ch.lam₂_pos 4) hδ₂ (testedAll e)
    term₂_ge := fun ξ e j => by
      rw [S₂_dataOf]
      have hS := (isCut_of_pass (P.bounds₂ ∅ fun v => ι v (ξ v)) hB0 (pow_pos ch.lam₂_pos 4) hδ₂
        (testedAll e)).posDef_S
      have hd : Disjoint (Γ.sideA e) (Γ.sideB e) := by
        rw [← hA (fun v => ι v (ξ v)) e, ← hB' (fun v => ι v (ξ v)) e]
        exact disjoint_left.mpr fun _ hx hx' =>
          side2_ne_side1 ch.two_le e ((mem_filter.mp hx').2.symm.trans (mem_filter.mp hx).2)
      have h₁ := (ref_le hB0 hS ((P.bounds₂ ∅ _).norm_S _) (mul_pos hB1 hB1).le).trans
        (smul_one_le_mul hd (by
          rw [← hA (fun v => ι v (ξ v)) e]; exact P.supp_P₁ ∅ _ (testedAll e) j) (by
          rw [← hB' (fun v => ι v (ξ v)) e]; exact P.supp_P₂ ∅ _ (testedAll e) j)
          hB1.le hB1.le (P.P₁_ge ∅ _ (testedAll e) j) (P.P₂_ge ∅ _ (testedAll e) j))
      refine le_trans ?_ h₁
      rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
      refine hS.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ?_))
      calc (N₁ : ℝ)⁻¹ * B⁻¹ ^ 3 ≤ 1 * B⁻¹ ^ 3 := mul_le_mul_of_nonneg_right hN1 (pow_pos hB1 3).le
        _ = B⁻¹ * B⁻¹ * B⁻¹ := by ring
    local₂ := fun ξ ξ' e h₁ h₂ => P.local_data ∅ _ ∅ _ e (testedAll e).2 (testedAll e).2 (congrArg (ι e.1) h₁)
      (congrArg (ι (tip e)) h₂) }

theorem Design.ofPasses_toStepChoices (hδ₁ : δ₁ ≤ ch.lam₁ ^ 4) (hδ₂ : δ₂ ≤ ch.lam₂ ^ 4) (hB : 1 ≤ B) :
    (Design.ofPasses hΓ hι ch hδ₁ hδ₂ hB).toStepChoices = ch := rfl

theorem Design.ofPasses_toPassData (hδ₁ : δ₁ ≤ ch.lam₁ ^ 4) (hδ₂ : δ₂ ≤ ch.lam₂ ^ 4) (hB : 1 ≤ B) :
    (Design.ofPasses hΓ hι ch hδ₁ hδ₂ hB).toPassData = dataOf P Γ ι := rfl

/-- The design of two passes has their data. -/
theorem Design.realizes_ofPasses (hδ₁ : δ₁ ≤ ch.lam₁ ^ 4) (hδ₂ : δ₂ ≤ ch.lam₂ ^ 4) (hB : 1 ≤ B) :
    (Design.ofPasses hΓ hι ch hδ₁ hδ₂ hB).Realizes P ι where
  sq_eq := hΓ.sq_eq
  zone₁_eq v := (congrFun hΓ.zone₁_eq v).symm
  used_eq v := (congrFun hΓ.used_eq v).symm
  K₁_eq _ := rfl
  g_eq _ := rfl
  M_eq _ _ := rfl
  zone₂_eq := hΓ.zone₂_eq
  sideA_eq := hΓ.sideA_eq
  sideB_eq := hΓ.sideB_eq
  K₂_eq exc _ e := (P.local_data exc _ ∅ _ e.1 e.2 (testedAll e.1).2 rfl rfl).1

/-- **Two passes with equal data near a junction** give data that agree near this junction. The replacements
are compared through the numberings `ι` and `ι'`. -/
theorem dataOf_agreeNear {P P' : UniformPasses q sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N N₂} (Γ : MeshRegions L n)
    (ι : ∀ v, Fin N₁ ≃ P.D.Ξ v) (ι' : ∀ v, Fin N₁ ≃ P'.D.Ξ v) {v₀ : Vtx n} {R : ℕ}
    (h₁ : ∀ v, supDist v v₀ ≤ R → P.D.K v = P'.D.K v ∧ P.D.g v = P'.D.g v ∧
      ∀ j, P.D.a v (ι v j) = P'.D.a v (ι' v j) ∧ P.D.M v (ι v j) = P'.D.M v (ι' v j))
    (h₂ : ∀ e : Edg n, supDist e.1 v₀ ≤ R → ∀ ξ : Vtx n → Fin N₁,
      (P.C ∅ fun v => ι v (ξ v)).K (testedAll e) = (P'.C ∅ fun v => ι' v (ξ v)).K (testedAll e) ∧
        P.P₁ ∅ (fun v => ι v (ξ v)) (testedAll e) = P'.P₁ ∅ (fun v => ι' v (ξ v)) (testedAll e) ∧
          P.P₂ ∅ (fun v => ι v (ξ v)) (testedAll e) = P'.P₂ ∅ (fun v => ι' v (ξ v)) (testedAll e)) :
    (dataOf P Γ fun v => ι v).AgreeNear (dataOf P' Γ fun v => ι' v) v₀ R where
  K₁ v hv := (h₁ v hv).1
  g v hv := (h₁ v hv).2.1
  a v hv := by
    funext j
    change P.D.a v (ι v j) * dup (ι v) j = P'.D.a v (ι' v j) * dup (ι' v) j
    rw [dup_of_injective (ι v).injective, dup_of_injective (ι' v).injective, ((h₁ v hv).2.2 j).1]
  M v hv := funext fun j => ((h₁ v hv).2.2 j).2
  K₂ e he ξ := (h₂ e he ξ).1
  PA e he ξ := (h₂ e he ξ).2.1
  PB e he ξ := (h₂ e he ξ).2.2

/-- **Two passes with one geometry and equal data near the step `p` have the same step `p`.** -/
theorem Design.ofPasses_flagStep_congr {P P' : UniformPasses q sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N N₂}
    (hΓ : IsGeometry Γ P) (hΓ' : IsGeometry Γ P') {ι : ∀ v, Fin N₁ → P.D.Ξ v} {ι' : ∀ v, Fin N₁ → P'.D.Ξ v}
    (hι : ∀ v, Function.Surjective (ι v)) (hι' : ∀ v, Function.Surjective (ι' v)) (hδ₁ : δ₁ ≤ ch.lam₁ ^ 4)
    (hδ₂ : δ₂ ≤ ch.lam₂ ^ 4) (hB : 1 ≤ B) {κ : ℝ} (hκ : (Design.ofPasses hΓ hι ch hδ₁ hδ₂ hB).Lower κ)
    (hκ' : (Design.ofPasses hΓ' hι' ch hδ₁ hδ₂ hB).Lower κ) (p : Step n)
    (h : (dataOf P Γ ι).AgreeNear (dataOf P' Γ ι') p.loc (stepReach D₁ D₂)) :
    (Design.ofPasses hΓ hι ch hδ₁ hδ₂ hB).flagStep hκ p =
      (Design.ofPasses hΓ' hι' ch hδ₁ hδ₂ hB).flagStep hκ' p :=
  Design.flagStep_congr ((Design.ofPasses_toStepChoices hΓ hι ch hδ₁ hδ₂ hB).trans
    (Design.ofPasses_toStepChoices hΓ' hι' ch hδ₁ hδ₂ hB).symm) hκ hκ' p h

end Passes

/-! ### The measurement of two passes -/

variable {q : ℕ} [NeZero q]

/-- **The measurement of Section 4.3 as a local instrument.** The number of rounds and the diameter of the
regions depend only on `D₁, D₂, r₀`. The numbers `κ` and `k` depend also on the laws of the boxes and on
`N₁, N₂, B`.

If the steps near a set `X₀` of at most two sites are left out, then for every word `z` of the digits the
operator `⟨z| (product of the other steps) |blank⟩` is a positive multiple of the adjoint of the operations of
a pattern. For `X₀ = ∅` no step is left out. -/
theorem exists_instrument (hq : 2 ≤ q) {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} (hp₁ : ∀ c, 0 < p₁ c)
    (hp₁' : ∑ c, p₁ c = 1) (hp₂ : ∀ c, 0 < p₂ c) (hp₂' : ∑ c, p₂ c = 1) (D₁ D₂ N₁ N₂ r₀ : ℕ) {B : ℝ}
    (hB : 1 ≤ B) :
    ∃ (κ : ℝ) (k : ℕ), 0 < κ ∧ κ ≤ 1 ∧ ∀ {L n : ℕ} [NeZero L] [NeZero n] {sq : Site L → Vtx n}
      {δ₁ Λ₁ δ₂ Λ₂ η : ℝ} {c₁ c₂ ρ : ℕ} (P : UniformPasses q sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N₁ N₂)
      {lam₁ lam₂ ζ₁ ζ₂ : ℝ} (C₁ : BoxChoices (id : Vtx n → Vtx n) p₁ lam₁ D₁)
      (C₂ : BoxChoices (Prod.fst : Edg n → Vtx n) p₂ lam₂ D₂) {d₁ w₁ d₂ w₂ : ℕ}, 2 ≤ n →
      (∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * r₀) →
      0 < lam₁ → lam₁ ≤ 1 / 2 → δ₁ ≤ lam₁ ^ 4 → 0 < lam₂ → lam₂ ≤ 1 / 2 → δ₂ ≤ lam₂ ^ 4 →
      0 ≤ ζ₁ → ζ₁ ≤ 1 / 2 → 0 ≤ ζ₂ → ζ₂ ≤ 1 / 2 →
      (∀ ω, Clustered id {v | ζ₁ < |C₁.number ω v|} d₁ w₁) → 2 ≤ w₁ →
      (∀ ω, Clustered Prod.fst {e | ζ₂ < |C₂.number ω e|} d₂ w₂) → d₁ + 4 ≤ w₂ →
      4 * (stepRounds D₁ D₂ * stepRadius D₁ D₂ r₀) + (3 * (2 * d₁ + d₂ + 6) + groupReach D₁ D₂) * r₀ ≤ ρ →
      ∃ 𝒮 : Instrument (Wires L n k) q (wirePos P.D k) (flags L n k) κ (stepRadius D₁ D₂ r₀),
        𝒮.rounds.length = stepRounds D₁ D₂ ∧ (∀ p ∈ 𝒮.rounds.flatten, ∀ x, Sum.inl (x, 0) ∉ p.blank) ∧
        ∀ (X₀ : Finset (Site L)), #X₀ ≤ 2 → ∀ z : Word (Step n × Fin k) q,
          ((∃ f, Sum.inr f ∉ stepDigits (farPart (wirePos P.D k) (stepRadius D₁ D₂ r₀) X₀ 𝒮.rounds) ∧
              z f ≠ 0) →
            branchMat (stepProd (farPart (wirePos P.D k) (stepRadius D₁ D₂ r₀) X₀ 𝒮.rounds)) z = 0) ∧
          ((∀ f, Sum.inr f ∉ stepDigits (farPart (wirePos P.D k) (stepRadius D₁ D₂ r₀) X₀ 𝒮.rounds) →
              z f = 0) →
            ∃ (exc : Finset (Vtx n)) (ξ : ∀ v, P.D.Ξ v) (𝒬 : Pattern (P.C exc ξ) (2 * ζ₁) (2 * ζ₂)) (c : ℝ),
              0 < c ∧ branchMat (stepProd (farPart (wirePos P.D k) (stepRadius D₁ D₂ r₀) X₀ 𝒮.rounds)) z =
                (c : ℂ) • 𝒬.operationsᴴ) := by
  obtain ⟨m₁, h₁, h₁', h₁''⟩ := exists_lower hp₁ hp₁'
  obtain ⟨m₂, h₂, -, h₂''⟩ := exists_lower hp₂ hp₂'
  set m := min m₁ m₂ with hm
  have hm0 : 0 < m := lt_min h₁ h₂
  have hm1 : m ≤ 1 := (min_le_left _ _).trans h₁'
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  -- without replacements there is nothing to prove
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
  · refine ⟨1, 0, one_pos, le_rfl, fun {L n} _ _ {sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ} P => ?_⟩
    haveI := P.nonempty_Ξ 0
    exfalso
    exact not_le.mpr Fintype.card_pos (P.card_Ξ 0)
  rcases Nat.eq_zero_or_pos N₂ with rfl | hN₂
  · refine ⟨1, 0, one_pos, le_rfl, fun {L n} _ _ {sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ} P => ?_⟩
    have a₁ := posDef_of_ge hB0
      ((P.bounds₂ ∅ fun v => Classical.choice (P.nonempty_Ξ v)).S_ge (testedAll (0, false)))
    exfalso
    exact ((nonempty_of_posDef a₁ (P.S_eq₂ ∅ _ (testedAll (0, false)))).some).elim0
  have ht0 : (0 : ℝ) < (N₁ : ℝ)⁻¹ * B⁻¹ ^ 3 := by positivity
  have ht1 : (N₁ : ℝ)⁻¹ * B⁻¹ ^ 3 ≤ 1 := mul_le_one₀ (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN₁))
    (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hB))
  refine ⟨stepWeight q (M₁ + M₂ + N₁ + N₂) m D₁ D₂ ((N₁ : ℝ)⁻¹ * B⁻¹ ^ 3), M₁ + M₂ + N₁ + N₂,
    stepWeight_pos hm0 ht0, stepWeight_le_one hm1 ht0 ht1, ?_⟩
  intro L n _ _ sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ P lam₁ lam₂ ζ₁ ζ₂ C₁ C₂ d₁ w₁ d₂ w₂ hn hsq hl₁ hl₁' hδ₁ hl₂ hl₂' hδ₂
    hζ₁ hζ₁' hζ₂ hζ₂' hc₁ hw₁ hc₂ hw₂ hρ
  -- a numbering of the replacements
  have hι : ∀ v, ∃ s : Fin N₁ → P.D.Ξ v, Function.Surjective s := fun v => by
    haveI := P.nonempty_Ξ v
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := P.D.Ξ v) (β := Fin N₁) (by
      rw [Fintype.card_fin]; exact P.card_Ξ v)
    exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩
  choose ι hι using hι
  let ch := StepChoices.ofBoxes hq hp₁ hp₁' hp₂ hp₂' hN₁ hN₂ le_rfl C₁ C₂ hn hl₁ hl₁' hl₂ hl₂' hζ₁ hζ₁'
    hζ₂ hζ₂'
  let d := Design.ofPasses (isGeometry_geometryOf P) hι ch hδ₁ hδ₂ hB
  have hR : d.Realizes P ι := Design.realizes_ofPasses (isGeometry_geometryOf P) hι ch hδ₁ hδ₂ hB
  have hκ := d.lower hm0 hm1 (fun c => (min_le_left _ _).trans (h₁'' c))
    fun c => (min_le_right _ _).trans (h₂'' c)
  refine ⟨d.instrument hκ hsq, ?_, ?_, fun X₀ hX₀ z => ⟨d.branch_eq_zero hκ hsq X₀ z, fun hz => ?_⟩⟩
  · change ((List.range (4 * stepColors D₁ D₂)).reverse.map _).length = _
    rw [List.length_map, List.length_reverse, List.length_range, stepRounds]
  · intro s hs x hx
    obtain ⟨l, hl, hs⟩ := List.mem_flatten.mp hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hs
    have a₁ := inl_mem_stepSupport.mp hx
    rcases p with v | v | v | e
    · exact notMem_empty _ a₁
    · exact (mem_both_reg.mp a₁).2 rfl
    · exact notMem_empty _ a₁
    · exact notMem_empty _ a₁
  · obtain ⟨c, hc, h⟩ := d.branch_eq_pattern hκ hR hsq X₀ z hz
      (d.smallGroups hsq hc₁ hw₁ hc₂ hw₂ hρ hX₀ fun p a => z (p, a)).diam
    exact ⟨_, _, _, c, hc, h⟩

end LocalExpectations
