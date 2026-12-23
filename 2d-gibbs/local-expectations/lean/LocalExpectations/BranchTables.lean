import LocalExpectations.BranchLayers
import LocalExpectations.BranchLists
import LocalExpectations.MeasurementFamily
import LocalExpectations.ThermalFamilies

/-!
# The gates of the branches of the measurement as tables

`BranchLayers.lean` shows that the gates of a branch vector are local functions of the data. This file applies
it to the passes of all Hamiltonians on one torus (`PassFamily`) and to the explicit pattern of the
measurement (`Design.pattern`). The Hamiltonian and the digits of the label are functions of the input bits.

* `PassFamily.tableSites H₀ C p`: the ball of radius `C` around the site `x₀` of the place `p`. A site lies in
  at most `3 (2 C + 1)²` of these balls, `PassFamily.card_tableSites_le`.
* `PassFamily.sameNear_pattern`: if two Hamiltonians have the same terms in the ball of radius `tableRadius`,
  and two labels have the same digits there, then the two branches have the same data near `p`. So they have
  the same gates at `p`, `PassFamily.slot_pattern_congr`.
* `PassFamily.exists_branchTables`: the layers `Pattern.slotLayers` of the patterns are families of gates on
  these balls that are read from tables.
* `PassFamily.patternLayers_pattern`: the layers satisfy the conditions of Lemma 4.
  `PassFamily.exists_asVector_pattern`: together with the thermal corrections they prepare the vector of the
  branch, up to a number.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations
open BranchVector BranchLayers

/-! ### The gates of a pattern in the list of a branch -/

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {r₀ : ℕ} {b b' : ℝ} {n : ℕ} [NeZero n] {sq : Site L → Vtx n}
  {δ₁ Λ₁ δ₂ Λ₂ η : ℝ} {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}
  {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ}

/-- The gates at the places satisfy the conditions for the layers of a pattern. -/
theorem Pattern.patternLayers (P : Pattern C ζ₁ ζ₂) (hr₁ : ∀ v, DiamLE (D.region v) ρ)
    (hr₂ : ∀ e, DiamLE (C.region e) ρ) {ρ' : ℕ} (hρ : ρ ≤ ρ') {η' : ℝ} (hη : 6 * η ≤ η')
    (hζ₁ : ζ₁ * Real.exp Λ₁ ≤ η') (hζ₂ : ζ₂ * Real.exp Λ₂ ≤ η') :
    PatternLayers (c₁ + c₂ + 6) ρ' η' P.slotLayers where
  length_le := P.length_slotLayers.le
  disjoint l hl := by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
    exact P.disjoint_slotLayer l
  diam l hl g hg := by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
    exact fun a ha b hb => (P.slot_diam hr₁ hr₂ l p a ha b hb).trans hρ
  gates l hl g hg := by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
    exact P.slot_unitary_or_small hη hζ₁ hζ₂ l p

/-- **The vector of a branch.** Let the pattern belong to the oriented amplitude of the rounded interaction
`H'`. Then the vector of the branch of the exact interaction `H` is prepared by the list `branchOps` with the
gates at the places, up to a number. The hypothesis `h` is `root_mul_frame_rounded`. -/
theorem Pattern.exists_asVector_branchMatrix {G : Scales L r₀} {H : Interaction L q r₀ b}
    {H' : Interaction L q r₀ b'} (h : GibbsDepth.gibbsRoot H.energy * (frame G H)ᴴ =
      gprod ((branchCorrections G H H').map Prod.snd).flatten * G.tiltAmp H') (P : Pattern C ζ₁ ζ₂)
    (hA : D.A = G.tiltAmp H') : ∃ c : ℂ, c ≠ 0 ∧ asVector (branchMatrix G H P.operations) =
      c • (gprod (branchOps G H H' P.slotLayers) *ᵥ Pi.single 0 1) := by
  obtain ⟨c, hc, hv⟩ := P.exists_vector_eq_slotLayers
  refine ⟨c, hc, ?_⟩
  rw [branchMatrix, h, Matrix.mul_assoc, ← hA, ← P.matrix_eq, P.vector_gprod_mul, hv, branchOps, branchGates,
    gprod_append, flatten_liftCorrections, mulVec_smul, mulVec_mulVec]

end Pattern

namespace PassFamily

open StepChoices (DigitsAgree)
open SeparatedSigns (supDist_comm supDist_triangle)

variable {q R : ℕ} [NeZero q] {b : ℝ} {L n : ℕ} [NeZero L] [NeZero n] {sq : Site L → Vtx n}
  {δ₁ Λ₁ δ₂ Λ₂ η : ℝ} {c₁ c₂ ρ : ℕ} {B : ℝ} {N₁ N₂ : ℕ}
  (F : PassFamily q R b sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N₁ N₂)

/-! ### The regions of the passes and of the groups -/

/-- The regions and the colors of the passes, and the sets that contain the exceptional groups. They are the
same for all Hamiltonians. -/
def regions (H₀ : Interaction L q R b) : PassRegions L n c₁ c₂ where
  zone₁ := (F.P H₀).D.zone
  N₁ := (F.P H₀).D.N
  used := (F.P H₀).D.used
  color₁ := (F.P H₀).D.color
  home := home (geometryOf (F.P H₀)) ρ
  zone₂ e := ((F.P H₀).C ∅ fun v => Classical.choice ((F.P H₀).nonempty_Ξ v)).zone (testedAll e)
  N₂ e := ((F.P H₀).C ∅ fun v => Classical.choice ((F.P H₀).nonempty_Ξ v)).N (testedAll e)
  color₂ := F.color₂

/-- The vertex of the mesh at which a place lies. -/
def placeLoc {n : ℕ} : Vtx n ⊕ Edg n → Vtx n := Sum.elim id Prod.fst

/-- **The sites of the table for the place `p`**: a ball around the site `x₀` at this place. -/
def tableSites (H₀ : Interaction L q R b) (C : ℕ) (p : Vtx n ⊕ Edg n) : Finset (Site L) :=
  {x | Site.dist x ((F.P H₀).D.x₀ (placeLoc p)) ≤ C}

variable {F}

theorem mem_tableSites {H₀ : Interaction L q R b} {C : ℕ} {p : Vtx n ⊕ Edg n} {x : Site L} :
    x ∈ F.tableSites H₀ C p ↔ Site.dist x ((F.P H₀).D.x₀ (placeLoc p)) ≤ C := mem_filter_univ x

theorem x₀_mem_near₁ (H₀ : Interaction L q R b) (v : Vtx n) : (F.P H₀).D.x₀ v ∈ F.near₁ v :=
  F.subset_near₁ H₀ v (mem_union_right _ (mem_sdiff.mp ((F.P H₀).D.x₀_mem v)).1)

theorem x₀_mem_near₂ (H₀ : Interaction L q R b) (e : Edg n) : (F.P H₀).D.x₀ e.1 ∈ F.near₂ e :=
  (F.near₁_subset e).1 (F.x₀_mem_near₁ H₀ e.1)

theorem sites_subset (H₀ : Interaction L q R b) (p : Vtx n ⊕ Edg n) :
    (F.regions H₀).sites p ⊆ F.tableSites H₀ ρ p := by
  rcases p with v | e
  · refine union_subset (fun x hx => mem_tableSites.mpr ?_) fun x hx => mem_tableSites.mpr (mem_home.mp hx)
    exact F.diam_near₁ v x (F.subset_near₁ H₀ v hx) _ (F.x₀_mem_near₁ H₀ v)
  · refine fun x hx => mem_tableSites.mpr ?_
    exact F.diam_near₂ e x (F.subset_near₂ H₀ ∅ _ (testedAll e) hx) _ (F.x₀_mem_near₂ H₀ e)

variable {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ k Nc : ℕ}
  {ch : StepChoices q n p₁ p₂ D₁ D₂ k Nc N₁ N₂} {hδ₁ : δ₁ ≤ ch.lam₁ ^ 4} {hδ₂ : δ₂ ≤ ch.lam₂ ^ 4} {hB : 1 ≤ B}
  {H₀ H H' : Interaction L q R b} {y y' : Step n → Fin k → Fin q} {Q : Finset (Step n)}

/-- The pattern of the digits `y` for the Hamiltonian `H` has these regions. -/
theorem hasRegions_pattern (hs : (F.design ch hδ₁ hδ₂ hB H₀ H).SmallGroups y Q ρ) :
    (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ H) y Q hs.diam).HasRegions (F.regions H₀) := by
  obtain ⟨g₁, g₂, -, g₃, g₄, -⟩ := F.geom₁ H H₀
  have key : ∀ exc ξ (e : Tested exc), ((F.P H).C exc ξ).zone e = (F.regions H₀).zone₂ e.1 ∧
      ((F.P H).C exc ξ).N e = (F.regions H₀).N₂ e.1 := fun exc ξ e => by
    obtain ⟨h₁, h₂⟩ := (F.P H).local_region exc ξ ∅ (fun v => Classical.choice ((F.P H).nonempty_Ξ v)) e.1
      e.2 (testedAll e.1).2
    obtain ⟨h₃, h₄, -⟩ := F.geom₂ H H₀ ∅ (fun v => Classical.choice ((F.P H).nonempty_Ξ v))
      fun v => Classical.choice ((F.P H₀).nonempty_Ξ v)
    exact ⟨h₁.trans (congrFun h₄ _), h₂.trans (congrFun h₃ _)⟩
  exact ⟨g₂, g₁, g₄, g₃, fun e => (key _ _ e).1, fun e => (key _ _ e).2, fun e => F.color_eq H _ _ e,
    fun x => hs.mem_home x⟩

/-- **The branches of two Hamiltonians with the same terms and digits near a place have the same data there.**
-/
theorem sameNear_pattern {G : Scales L R} (hA : ∀ H, (F.P H).D.A = G.tiltAmp H) {r₀ : ℕ}
    (hsq : ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * r₀)
    (hs : (F.design ch hδ₁ hδ₂ hB H₀ H).SmallGroups y Q ρ)
    (hs' : (F.design ch hδ₁ hδ₂ hB H₀ H').SmallGroups y' Q ρ) {C : ℕ}
    (hC : 9 * ρ + G.zw + (stepReach D₁ D₂ + 4) * r₀ ≤ C) (p : Vtx n ⊕ Edg n)
    (hT : ∀ Z ⊆ F.tableSites H₀ C p, H.term Z = H'.term Z)
    (hy : ∀ s : Step n, (F.P H₀).D.x₀ s.loc ∈ F.tableSites H₀ C p → y s = y' s) :
    (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ H) y Q hs.diam).SameNear
      (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ H') y' Q hs'.diam) (F.regions H₀) G.zw p
        (thicken ((F.regions H₀).sites p) (6 * ρ + G.zw)) := by
  set x₀ := (F.P H₀).D.x₀ with hx₀
  set c := x₀ (placeLoc p) with hc
  set S := thicken ((F.regions H₀).sites p) (6 * ρ + G.zw) with hS
  have hball : ∀ {x : Site L}, x ∈ S → Site.dist x c ≤ 7 * ρ + G.zw := fun {x} hx => by
    obtain ⟨x', hx', h⟩ := mem_thicken.mp hx
    have h₁ : Site.dist x' c ≤ ρ := mem_tableSites.mp (sites_subset H₀ p hx')
    have h₂ := Site.dist_triangle x x' c
    omega
  have hsub : S ⊆ F.tableSites H₀ C p := fun x hx => mem_tableSites.mpr ((hball hx).trans (by omega))
  -- a place near `p` has the same terms and digits
  have key : ∀ v, Site.dist (x₀ v) c ≤ 8 * ρ + G.zw →
      F.SameTerms H H' v 0 ∧ DigitsAgree D₁ D₂ y y' Q Q v := by
    intro v hv
    have hz : ∀ v', supDist v' v ≤ 0 → v' = v := fun v' h => by
      have h₁ := Nat.le_zero.mp h
      rw [supDist, Nat.max_eq_zero_iff, cyc_eq_zero, cyc_eq_zero, sub_eq_zero, sub_eq_zero] at h₁
      exact Prod.ext h₁.1 h₁.2
    refine ⟨⟨fun v' h Z hZ => hT Z fun x hx => mem_tableSites.mpr ?_, fun e h Z hZ => hT Z fun x hx =>
      mem_tableSites.mpr ?_⟩, fun s hs => ⟨hy s (mem_tableSites.mpr ?_), Iff.rfl⟩⟩
    · obtain rfl := hz v' h
      have h₁ := F.diam_near₁ v' x (hZ hx) (x₀ v') (F.x₀_mem_near₁ H₀ v')
      have h₂ := Site.dist_triangle x (x₀ v') c
      change Site.dist x c ≤ C
      omega
    · obtain rfl := hz e.1 h
      have h₁ := F.diam_near₂ e x (hZ hx) (x₀ e.1) (F.x₀_mem_near₂ H₀ e)
      have h₂ := Site.dist_triangle x (x₀ e.1) c
      change Site.dist x c ≤ C
      omega
    · have hq : ∀ v, supDist (sq (x₀ v)) v ≤ 1 := fun v => by
        rw [supDist_comm]
        exact supDist_of_mem_around ((F.P H₀).D.squares v _
          (mem_union_right _ (mem_sdiff.mp ((F.P H₀).D.x₀_mem v)).1))
      have h₁ : supDist (sq (x₀ s.loc)) (sq (x₀ v)) ≤ stepReach D₁ D₂ + 2 := by
        have e₁ := hq s.loc
        have e₂ := hq v
        have e₃ := supDist_triangle (sq (x₀ s.loc)) s.loc (sq (x₀ v))
        have e₄ := supDist_triangle s.loc v (sq (x₀ v))
        rw [supDist_comm v] at e₄
        omega
      have h₂ := (hsq (x₀ s.loc) (x₀ v)).trans (Nat.mul_le_mul_right r₀ (Nat.succ_le_succ h₁))
      have h₃ := Site.dist_triangle (x₀ s.loc) (x₀ v) c
      have h₄ : (stepReach D₁ D₂ + 2 + 1) * r₀ ≤ (stepReach D₁ D₂ + 4) * r₀ :=
        Nat.mul_le_mul_right r₀ (by omega)
      change Site.dist (x₀ s.loc) c ≤ C
      change Site.dist (x₀ s.loc) (x₀ v) ≤ (stepReach D₁ D₂ + 2 + 1) * r₀ at h₂
      omega
  constructor
  · -- the junctions
    intro v hv
    have h₁ : Site.dist (x₀ v) c ≤ 8 * ρ + G.zw := by
      rcases hv with rfl | hv
      · change Site.dist (x₀ v) (x₀ v) ≤ _
        rw [Site.dist_self]; exact Nat.zero_le _
      · obtain ⟨x, hx, hxS⟩ := not_disjoint_iff.mp hv
        have e₁ := F.diam_near₁ v (x₀ v) (F.x₀_mem_near₁ H₀ v) x (F.subset_near₁ H₀ v hx)
        have e₂ := hball hxS
        have e₃ := Site.dist_triangle (x₀ v) x c
        omega
    obtain ⟨t, d⟩ := key v h₁
    obtain ⟨a₁, a₂, a₃, a₄⟩ := F.pattern_congr₁ ch hδ₁ hδ₂ hB (H₀ := H₀) t d
    obtain ⟨b₁, b₂, b₃, b₄, -, b₅, b₆⟩ := F.local₁ H H' v (t.1 v (by rw [supDist_self]))
    refine ⟨a₁, b₁, b₂, b₃, b₄, b₅, ?_, a₃, a₄⟩
    change (F.P H).D.M v (F.ι H v (ch.ξ y v)) = (F.P H').D.M v (F.ι H' v (ch.ξ y' v))
    rw [← a₂]
    exact (b₆ _).2
  · -- the edges
    intro e he
    have h₁ : Site.dist (x₀ e.1) c ≤ 8 * ρ + G.zw := by
      rcases he with rfl | he
      · change Site.dist (x₀ e.1) (x₀ e.1) ≤ _
        rw [Site.dist_self]; exact Nat.zero_le _
      · obtain ⟨x, hx, hxS⟩ := not_disjoint_iff.mp he
        have e₁ := F.diam_near₂ e (x₀ e.1) (F.x₀_mem_near₂ H₀ e) x (F.subset_near₂ H₀ ∅ _ (testedAll e) hx)
        have e₂ := hball hxS
        have e₃ := Site.dist_triangle (x₀ e.1) x c
        omega
    obtain ⟨t, d⟩ := key e.1 h₁
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := F.pattern_congr₂ ch hδ₁ hδ₂ hB (H₀ := H₀) (e := e) t d
    have l := fun h h' => F.local₂ H H' (ch.left₁ y Q) (ch.left₁ y' Q) (ch.ξ y) (ch.ξ y') e h h'
      (t.2 e (by rw [supDist_self])) (ch.ξ_near d (by rw [supDist_self]; exact Nat.zero_le _))
      (ch.ξ_near d (Design.dist_tip e))
    refine ⟨?_, fun h h' => ?_, fun h h' => (l h h').1, fun h h' => (l h h').2.1, fun h h' => (l h h').2.2.1,
      fun h h' => (l h h').2.2.2.1, fun h h' => (l h h').2.2.2.2.2.1, fun _ _ => a₃, fun _ _ => a₄,
      fun _ _ => a₅, fun _ _ => a₆⟩
    · rw [ch.mem_tested₂, ch.mem_tested₂] at a₁; exact a₁
    · change (⟨e, h⟩ : Tested _) ∈ ({e | e.1 ∉ ch.good₂ y Q} : Finset (Tested _)) ↔
        (⟨e, h'⟩ : Tested _) ∈ ({e | e.1 ∉ ch.good₂ y' Q} : Finset (Tested _))
      rw [mem_filter_univ, mem_filter_univ]
      exact not_congr a₂
  · -- the labels
    intro x hx
    refine (Design.patLab_local (d := F.design ch hδ₁ hδ₂ hB H₀ H) (d' := F.design ch hδ₁ hδ₂ hB H₀ H')
      ((F.design_toStepChoices ch hδ₁ hδ₂ hB H₀ H).trans (F.design_toStepChoices ch hδ₁ hδ₂ hB H₀ H').symm)
      hsq hs x fun s h => ⟨hy s (mem_tableSites.mpr ?_), Iff.rfl⟩).symm
    have e₁ := hball hx
    have e₂ := Site.dist_triangle (x₀ s.loc) x c
    change Site.dist (x₀ s.loc) x ≤ _ at h
    change Site.dist (x₀ s.loc) c ≤ C
    omega
  · -- the amplitudes
    intro W hW
    rw [hA, hA]
    exact sameOn_tiltAmp G H H' W fun Z hZ => hT Z (hZ.trans (hW.trans hsub))

/-- The gates at a place depend only on the terms and on the digits in the ball. -/
theorem slot_pattern_congr {G : Scales L R} (hA : ∀ H, (F.P H).D.A = G.tiltAmp H) {r₀ : ℕ}
    (hsq : ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * r₀)
    (hs : (F.design ch hδ₁ hδ₂ hB H₀ H).SmallGroups y Q ρ)
    (hs' : (F.design ch hδ₁ hδ₂ hB H₀ H').SmallGroups y' Q ρ) {C : ℕ}
    (hC : 9 * ρ + G.zw + (stepReach D₁ D₂ + 4) * r₀ ≤ C) (p : Vtx n ⊕ Edg n)
    (hT : ∀ Z ⊆ F.tableSites H₀ C p, H.term Z = H'.term Z)
    (hy : ∀ s : Step n, (F.P H₀).D.x₀ s.loc ∈ F.tableSites H₀ C p → y s = y' s) (l : BranchLayer c₁ c₂) :
    (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ H) y Q hs.diam).slot l p =
      (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ H') y' Q hs'.diam).slot l p :=
  Pattern.slot_congr (hasRegions_pattern hs) (hasRegions_pattern hs') (fun v => (F.P H₀).diam_region₁ v)
    (fun e => (F.P H₀).diam_region₂ ∅ _ (testedAll e)) (sameNear_pattern hA hsq hs hs' hC p hT hy)
      Subset.rfl l

/-! ### The number of the tables that contain a site -/

/-- At most three places lie at one vertex of the mesh. -/
theorem card_placeLoc_le (v : Vtx n) : #{p : Vtx n ⊕ Edg n | placeLoc p = v} ≤ 3 := by
  have h : ({p : Vtx n ⊕ Edg n | placeLoc p = v} : Finset _) ⊆ {.inl v, .inr (v, false), .inr (v, true)} := by
    intro p hp
    have hp : placeLoc p = v := (mem_filter_univ p).mp hp
    subst hp
    rcases p with v | ⟨v, b⟩
    · simp [placeLoc]
    · cases b <;> simp [placeLoc]
  exact (card_le_card h).trans card_le_three

/-- A site lies in at most `3 (2 C + 1)²` of the balls of radius `C`. -/
theorem card_tableSites_le (F : PassFamily q R b sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N₁ N₂) (H₀ : Interaction L q R b)
    (C : ℕ) (x : Site L) : #{p | x ∈ F.tableSites H₀ C p} ≤ 3 * (2 * C + 1) ^ 2 := by
  refine (card_le_mul_card_image (f := placeLoc) _ 3 fun v _ => (card_le_card fun p hp => ?_).trans
    (card_placeLoc_le v)).trans (Nat.mul_le_mul_left 3 ?_)
  · exact (mem_filter_univ p).mpr (mem_filter.mp hp).2
  · refine (card_le_card_of_injOn (F.P H₀).D.x₀ (fun v hv => ?_)
      (x₀_injective (F.P H₀).D).injOn).trans (Site.card_ball_le x C)
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    exact (mem_filter_univ _).mpr (mem_tableSites.mp ((mem_filter_univ p).mp hp))

/-! ### The families of gates -/

/-- The radius of the tables. Here `ρ` bounds the diameters of the regions of the passes and of the
exceptional groups, `z` is the reach of the amplitude, and `r₀` is the size of a square of the mesh. -/
def tableRadius (ρ z D₁ D₂ r₀ : ℕ) : ℕ := 9 * ρ + z + (stepReach D₁ D₂ + 4) * r₀

/-- **The gates of the branches are read from tables.** Let the Hamiltonian `H' x` and the digits `y x` be
functions of the bits `I` of the input: the terms on a set `Z` depend only on the bits in `Z`, and the digits
of the step `s` only on the bits at the site `x₀ s.loc`. Then the layers of the patterns are families of gates
on balls of a fixed radius, which depend only on the bits there. In one layer a site lies in a bounded number
of balls. -/
theorem exists_branchTables (F : PassFamily q R b sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N₁ N₂) {G : Scales L R}
    (hA : ∀ H, (F.P H).D.A = G.tiltAmp H) {r₀ : ℕ}
    (hsq : ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * r₀)
    (ch : StepChoices q n p₁ p₂ D₁ D₂ k Nc N₁ N₂) (hδ₁ : δ₁ ≤ ch.lam₁ ^ 4) (hδ₂ : δ₂ ≤ ch.lam₂ ^ 4)
    (hB : 1 ≤ B) (H₀ : Interaction L q R b) {𝒳 : Bits L} (H' : 𝒳.Cfg → Interaction L q R b)
    (y : 𝒳.Cfg → Step n → Fin k → Fin q)
    (hH : ∀ x x' Z, (∀ i, 𝒳.posI i ∈ Z → x.1 i = x'.1 i) → (H' x).term Z = (H' x').term Z)
    (hy : ∀ x x' s, (∀ i, 𝒳.posI i = (F.P H₀).D.x₀ s.loc → x.1 i = x'.1 i) → y x s = y x' s)
    (Q : Finset (Step n)) (hs : ∀ x, (F.design ch hδ₁ hδ₂ hB H₀ (H' x)).SmallGroups (y x) Q ρ)
    (hη : 6 * η ≤ 1) (hζ₁ : 2 * ch.ζ₁ * Real.exp Λ₁ ≤ 1) (hζ₂ : 2 * ch.ζ₂ * Real.exp Λ₂ ≤ 1) :
    ∃ Bf : List (List (GateFam 𝒳 Spins.pos q (2 * tableRadius ρ G.zw D₁ D₂ r₀) 2 0)),
      (∀ x, layersAt Bf x = (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ (H' x)) (y x) Q
        (hs x).diam).slotLayers) ∧
      ∀ l ∈ Bf, (∀ g ∈ l, DiamLE g.sites (2 * tableRadius ρ G.zw D₁ D₂ r₀)) ∧
        ∀ z, (l.filter fun g => z ∈ g.sites).length ≤ 3 * (2 * tableRadius ρ G.zw D₁ D₂ r₀ + 1) ^ 2 := by
  set C := tableRadius ρ G.zw D₁ D₂ r₀ with hC
  -- the bits `I` determine the pattern
  let e : (𝒳.I → Bool) → 𝒳.Cfg := fun u => (u, fun _ => false)
  let 𝒬 : ∀ u, Pattern ((F.P (H' (e u))).C (ch.left₁ (y (e u)) Q)
      fun v => F.ι (H' (e u)) v (ch.ξ (y (e u)) v)) (2 * ch.ζ₁) (2 * ch.ζ₂) := fun u =>
      Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ (H' (e u))) (y (e u)) Q (hs (e u)).diam
  have h₁ : ∀ u, (𝒬 u).HasRegions (F.regions H₀) := fun u => hasRegions_pattern (hs (e u))
  have h₂ : ∀ u u' p, (∀ i, 𝒳.posI i ∈ F.tableSites H₀ C p → u i = u' i) → (𝒬 u).SameNear (𝒬 u')
      (F.regions H₀) G.zw p (thicken ((F.regions H₀).sites p) (6 * ρ + G.zw)) := fun u u' p h =>
    sameNear_pattern hA hsq (hs (e u)) (hs (e u')) le_rfl p
      (fun Z hZ => hH (e u) (e u') Z fun i hi => h i (hZ hi))
        fun s hs => hy (e u) (e u') s fun i hi => h i (hi ▸ hs)
  have h₃ : ∀ p, DiamLE (F.tableSites H₀ C p) (2 * C) := fun p x hx y hy => by
    have e₁ := mem_tableSites.mp hx
    have e₂ := mem_tableSites.mp hy
    have e₃ := Site.dist_triangle x ((F.P H₀).D.x₀ (placeLoc p)) y
    rw [Site.dist_comm ((F.P H₀).D.x₀ (placeLoc p)) y] at e₃
    omega
  have h₄ : ∀ p, thicken ((F.regions H₀).sites p) (6 * ρ + G.zw) ⊆ F.tableSites H₀ C p := fun p x hx => by
    obtain ⟨x', hx', h⟩ := mem_thicken.mp hx
    have e₁ := mem_tableSites.mp (sites_subset H₀ p hx')
    have e₂ := Site.dist_triangle x x' ((F.P H₀).D.x₀ (placeLoc p))
    rw [tableRadius] at hC
    exact mem_tableSites.mpr (by omega)
  obtain ⟨fam, hfam, hsites⟩ := exists_gateFams 𝒬 h₁ (fun v => (F.P H₀).diam_region₁ v)
    (fun e => (F.P H₀).diam_region₂ ∅ _ (testedAll e)) hη hζ₁ hζ₂ h₃ h₄ h₂
  refine ⟨(BranchLayer.all c₁ c₂).map fun l => (univ : Finset (Vtx n ⊕ Edg n)).toList.map (fam l),
    fun x => ?_, fun l hl => ?_⟩
  · rw [layersAt, Pattern.slotLayers, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    rw [Function.comp_apply, gatesAt, List.map_map, Pattern.slotLayer]
    refine List.map_congr_left fun p _ => (hfam l p x).trans ?_
    exact slot_pattern_congr hA hsq (hs (e x.1)) (hs x) le_rfl p (fun Z _ => hH (e x.1) x Z fun _ _ => rfl)
      (fun s _ => hy (e x.1) x s fun _ _ => rfl) l
  · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
    refine ⟨fun g hg => ?_, fun z => ?_⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      rw [hsites]; exact h₃ p
    · rw [List.filter_map, List.length_map]
      refine le_trans ?_ (F.card_tableSites_le H₀ C z)
      rw [← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
      refine card_le_card fun p hp => (mem_filter_univ p).mpr ?_
      have h₅ := (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
      rw [Function.comp_apply, hsites] at h₅
      exact of_decide_eq_true h₅

/-- The layers of the explicit pattern satisfy the conditions of Lemma 4 with the constants of the passes. -/
theorem patternLayers_pattern (hs : (F.design ch hδ₁ hδ₂ hB H₀ H).SmallGroups y Q ρ) {ρ' : ℕ} (hρ : ρ ≤ ρ')
    {η' : ℝ} (hη : 6 * η ≤ η') (hζ₁ : 2 * ch.ζ₁ * Real.exp Λ₁ ≤ η') (hζ₂ : 2 * ch.ζ₂ * Real.exp Λ₂ ≤ η') :
    PatternLayers (c₁ + c₂ + 6) ρ' η'
      (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ H) y Q hs.diam).slotLayers :=
  Pattern.patternLayers _ (fun v => (F.P H).diam_region₁ v) (fun e => (F.P H).diam_region₂ _ _ e) hρ
    hη hζ₁ hζ₂

theorem le_tableRadius (ρ z D₁ D₂ r₀ : ℕ) : ρ ≤ 2 * tableRadius ρ z D₁ D₂ r₀ := by
  rw [tableRadius]; omega

/-- **The vector of a branch of the measurement**, up to a number, from the list `branchOps`. -/
theorem exists_asVector_pattern {G : Scales L R} (hA : ∀ H, (F.P H).D.A = G.tiltAmp H)
    (hs : (F.design ch hδ₁ hδ₂ hB H₀ H').SmallGroups y Q ρ) {b₁ : ℝ} {Hx : Interaction L q R b₁}
    (h : GibbsDepth.gibbsRoot Hx.energy * (frame G Hx)ᴴ =
      gprod ((branchCorrections G Hx H').map Prod.snd).flatten * G.tiltAmp H') :
    ∃ c : ℂ, c ≠ 0 ∧ asVector (branchMatrix G Hx
      (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ H') y Q hs.diam).operations) =
        c • (gprod (branchOps G Hx H' (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ H') y Q
          hs.diam).slotLayers) *ᵥ Pi.single 0 1) :=
  Pattern.exists_asVector_branchMatrix h _ (hA H')

end PassFamily

end LocalExpectations
