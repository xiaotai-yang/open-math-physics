import LocalExpectations.AmplitudeCut
import LocalExpectations.CutLemmas
import LocalExpectations.CutVariance
import LocalExpectations.InfluenceSized
import LocalExpectations.BranchMeans

/-!
# The labels on the two sides of a region are almost independent

This is the first half of the long proof of Lemma 6. Let `Ω` be a region at whose boundary the thermal
amplitude can be cut (`AmplitudeCut`). The cut changes norms by at most `e^v`, where `v` is linear in the
length of the boundary, with a coefficient of order `1 + b`.

**The argument.**
* Leave out all steps near the wall of `Ω`. Each other step lies on one side of the wall
  (`Instrument.partialOut_split`). The factor of the cut that sits at the wall commutes with these steps.
  So the squared norm of the vector without the near steps is a product of a function of the labels in `Ω` and
  a function of the labels off `Ω`, up to the factor `e^{± 4 v}` (`Instrument.sqNorm_partialOut_bounds`).
* This squared norm is the sum of the weights over the digits of the near steps. Hence the sum of the weights
  over any set of labels that contains these digits changes by at most the factor `e^{16 v}` for a pair of
  words, if the two words exchange their letters in `Ω` (`Instrument.blockSum_cross`).
* Now fix the labels off a set `S` of sites. The labels off `S` that are far from `S`, and those that are near
  the wall, can be summed out at a cost given by the influence of the labels
  (`almostIndependent_of_exterior`). This is the criterion `RegionCuts` (`Instrument.regionCuts`).
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

/-! ### Two groups of steps with disjoint regions -/

section Lists
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {Fl : Finset W} {κ : ℝ}

/-- **A list of steps in two groups.** If the steps with the property `S` have regions disjoint from those of
the other steps, then the product is the product of the two groups. -/
theorem stepProd_split {l : List (FlagStep W q Fl κ)} (S : FlagStep W q Fl κ → Prop) [DecidablePred S]
    (h : ∀ p ∈ l, ∀ p' ∈ l, S p → ¬ S p' → Disjoint p.region p'.region) :
    stepProd l = stepProd (l.filter S) * stepProd (l.filter fun p => ¬ S p) := by
  induction l with
  | nil => simp [stepProd_nil]
  | cons p l ih =>
    have ih' := ih fun a ha b hb => h a (List.mem_cons_of_mem p ha) b (List.mem_cons_of_mem p hb)
    by_cases hS : S p
    · rw [List.filter_cons_of_pos (by simpa using hS), List.filter_cons_of_neg (by simpa using hS),
        stepProd_cons, stepProd_cons, ih', Matrix.mul_assoc]
    · rw [List.filter_cons_of_neg (by simpa using hS), List.filter_cons_of_pos (by simpa using hS),
        stepProd_cons, stepProd_cons, ih', ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 1
      have h3 := stepProd_comm (l := [p]) (l' := l.filter S) fun a ha b hb => by
        rw [List.mem_singleton.mp ha]
        obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
        exact (h b (List.mem_cons_of_mem p hb1) p List.mem_cons_self (by simpa using hb2) hS).symm
      rwa [stepProd_cons, stepProd_nil, Matrix.mul_one] at h3

theorem stepDigits_split (l : List (FlagStep W q Fl κ)) (S : FlagStep W q Fl κ → Prop) [DecidablePred S] :
    stepDigits l = stepDigits (l.filter S) ∪ stepDigits (l.filter fun p => ¬ S p) := by
  ext w
  simp only [mem_stepDigits, mem_union, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, hw⟩
    by_cases hS : S p
    exacts [Or.inl ⟨p, ⟨hp, hS⟩, hw⟩, Or.inr ⟨p, ⟨hp, hS⟩, hw⟩]
  · rintro (⟨p, ⟨hp, -⟩, hw⟩ | ⟨p, ⟨hp, -⟩, hw⟩) <;> exact ⟨p, hp, hw⟩

/-- The outcomes of a list of steps, the operator that maps the input to the part of the output in which the
flags of these steps show the letters of `z`. -/
def outOp (l : List (FlagStep W q Fl κ)) (z : Word W q) : Op W q := letterProj (stepDigits l) z * stepProd l

theorem stepDigits_subset_region (l : List (FlagStep W q Fl κ)) : stepDigits l ⊆ stepRegion l :=
  fun w hw => by
    obtain ⟨p, hp, h⟩ := mem_stepDigits.mp hw
    exact mem_stepRegion.mpr ⟨p, hp, p.blank_subset (p.digits_subset h)⟩

theorem supportedOn_outOp (l : List (FlagStep W q Fl κ)) (z : Word W q) :
    SupportedOn (stepRegion l) (outOp l z) :=
  ((FreeCircuits.supportedOn_letterProj _ z).mono (stepDigits_subset_region l)).mul (supportedOn_stepProd l)

theorem outOp_congr {l : List (FlagStep W q Fl κ)} {z z' : Word W q} (h : ∀ w ∈ stepDigits l, z w = z' w) :
    outOp l z = outOp l z' := by rw [outOp, outOp, letterProj_congr h]

/-- The outcomes of two groups with disjoint regions. -/
theorem outOp_split {l : List (FlagStep W q Fl κ)} (S : FlagStep W q Fl κ → Prop) [DecidablePred S]
    (h : ∀ p ∈ l, ∀ p' ∈ l, S p → ¬ S p' → Disjoint p.region p'.region) (z : Word W q) :
    outOp l z = outOp (l.filter S) z * outOp (l.filter fun p => ¬ S p) z := by
  have hd : Disjoint (stepRegion (l.filter S)) (stepRegion (l.filter fun p => ¬ S p)) :=
    disjoint_stepRegion fun p hp p' hp' => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
      obtain ⟨h3, h4⟩ := List.mem_filter.mp hp'
      exact h p h1 p' h3 (by simpa using h2) (by simpa using h4)
  have hc := (supportedOn_stepProd (l.filter S)).mul_comm (FreeCircuits.supportedOn_letterProj
    (stepDigits (l.filter fun p => ¬ S p)) z) (hd.mono_right (stepDigits_subset_region _))
  rw [outOp, outOp, outOp, stepDigits_split l S, letterProj_union, stepProd_split S h]
  calc _ = letterProj (stepDigits (l.filter S)) z * (letterProj (stepDigits (l.filter fun p => ¬ S p)) z *
        stepProd (l.filter S)) * stepProd (l.filter fun p => ¬ S p) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hc]; simp only [Matrix.mul_assoc]

end Lists

/-! ### Norms under local changes -/

section Norms
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

/-- A factor on the left changes the squared norm by at most the square of its norm. -/
theorem sqNorm_mul_le {Ph : Type*} [Fintype Ph] (A : Op W q) (Φ : Matrix (Word W q) Ph ℂ) :
    sqNorm (A * Φ) ≤ ‖A‖ ^ 2 * sqNorm Φ := by
  rw [sqNorm_mul]
  refine (Complex.re_le_norm _).trans ((BranchLists.norm_expectOn_le Φ _).trans ?_)
  rw [l2_opNorm_conjTranspose_mul_self, sq]

/-- A factor on the right changes the squared norm by at most the square of its norm. -/
theorem sqNorm_mul_right_le {A : Type*} [Fintype A] [DecidableEq A] (Φ : Matrix (Word W q) (Word A q) ℂ)
    (B : Op A q) : sqNorm (Φ * B) ≤ ‖B‖ ^ 2 * sqNorm Φ := by
  rw [← BranchLists.sqNorm_conjTranspose, conjTranspose_mul, ← BranchLists.sqNorm_conjTranspose Φ,
    ← l2_opNorm_conjTranspose B]
  exact sqNorm_mul_le _ _

end Norms

section Far
variable {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ} {Ω X₀ : Finset (Site L)}

/-- A step lies on the side `Ω`. -/
def InsideStep (pos : W → Site L) (Ω : Finset (Site L)) (p : FlagStep W q Fl κ) : Prop :=
  ∀ w ∈ p.region, pos w ∈ Ω

instance (Ω : Finset (Site L)) : DecidablePred (InsideStep (q := q) (Fl := Fl) (κ := κ) pos Ω) := fun _ =>
  Classical.dec _

omit [NeZero L] in
theorem mem_rounds_of_mem_farPart {ls : List (List (FlagStep W q Fl κ))} {p : FlagStep W q Fl κ}
    (h : p ∈ farPart pos r X₀ ls) : ∃ l ∈ ls, p ∈ l := by
  obtain ⟨l, hl, hp⟩ := List.mem_flatten.mp ((farPart_sublist ls).subset h)
  exact ⟨l, hl, hp⟩

/-- **A step that is far from the wall lies on one side of it.** -/
theorem Instrument.notMem_of_not_inside (𝒮 : Instrument W q pos Fl κ r) (hX₀ : wall Ω r ⊆ X₀)
    {p : FlagStep W q Fl κ} (hp : p ∈ farPart pos r X₀ 𝒮.rounds) (h : ¬ InsideStep pos Ω p) :
    ∀ w ∈ p.region, pos w ∉ Ω := by
  intro w hw hwΩ
  simp only [InsideStep, not_forall] at h
  obtain ⟨w', hw', hw'Ω⟩ := h
  obtain ⟨l, hl, hpl⟩ := mem_rounds_of_mem_farPart hp
  exact farPart_notMem p hp w hw (hX₀ (mem_wall.mpr
    ⟨pos w', iff_of_true hwΩ hw'Ω, 𝒮.diam l hl p hpl w hw w' hw'⟩))

/-- The far steps on the side `Ω`. -/
def Instrument.farIn (𝒮 : Instrument W q pos Fl κ r) (X₀ Ω : Finset (Site L)) : List (FlagStep W q Fl κ) :=
  (farPart pos r X₀ 𝒮.rounds).filter fun p => InsideStep pos Ω p

/-- The far steps on the other side. -/
def Instrument.farOut (𝒮 : Instrument W q pos Fl κ r) (X₀ Ω : Finset (Site L)) : List (FlagStep W q Fl κ) :=
  (farPart pos r X₀ 𝒮.rounds).filter fun p => ¬ InsideStep pos Ω p

omit [NeZero L] in
theorem Instrument.farIn_region (𝒮 : Instrument W q pos Fl κ r) (X₀ Ω : Finset (Site L)) :
    ∀ w ∈ stepRegion (𝒮.farIn X₀ Ω), pos w ∈ Ω := fun w hw => by
  obtain ⟨p, hp, hwp⟩ := mem_stepRegion.mp hw
  exact (by simpa using (List.mem_filter.mp hp).2 : InsideStep pos Ω p) w hwp

theorem Instrument.farOut_region (𝒮 : Instrument W q pos Fl κ r) (hX₀ : wall Ω r ⊆ X₀) :
    ∀ w ∈ stepRegion (𝒮.farOut X₀ Ω), pos w ∉ Ω := fun w hw => by
  obtain ⟨p, hp, hwp⟩ := mem_stepRegion.mp hw
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
  exact 𝒮.notMem_of_not_inside hX₀ h1 (by simpa using h2) w hwp

/-- **The far steps in two groups.** -/
theorem Instrument.partialOut_split (𝒮 : Instrument W q pos Fl κ r) (hX₀ : wall Ω r ⊆ X₀) {Ph : Type*}
    [Fintype Ph] (M : Matrix (Word W q) Ph ℂ) (z : Fl → Fin q) :
    𝒮.partialOut M X₀ z = outOp (𝒮.farIn X₀ Ω) (flagWord z) * outOp (𝒮.farOut X₀ Ω) (flagWord z) * M := by
  have h : outOp (farPart pos r X₀ 𝒮.rounds) (flagWord z) =
      outOp (𝒮.farIn X₀ Ω) (flagWord z) * outOp (𝒮.farOut X₀ Ω) (flagWord z) :=
    outOp_split (fun p => InsideStep pos Ω p) (fun p _ p' hp' hS hS' =>
      disjoint_left.mpr fun w hw hw' => 𝒮.notMem_of_not_inside hX₀ hp' hS' w hw' (hS w hw)) (flagWord z)
  rw [partialOut, ← Matrix.mul_assoc, ← h, outOp]

omit [NeZero L] in
/-- The far steps do not act on registers at the sites of `X₀`. -/
theorem stepRegion_far_disjoint (𝒮 : Instrument W q pos Fl κ r) {Z : Finset W} (hZ : ∀ w ∈ Z, pos w ∈ X₀) :
    Disjoint Z (stepRegion (𝒮.farIn X₀ Ω) ∪ stepRegion (𝒮.farOut X₀ Ω)) :=
  disjoint_left.mpr fun w hw hw' => by
    rcases mem_union.mp hw' with h | h <;>
    · obtain ⟨p, hp, hwp⟩ := mem_stepRegion.mp h
      exact farPart_notMem p (List.mem_of_mem_filter hp) w hwp (hZ w hw)

end Far

/-! ### The cross inequality -/

section Cross
variable {L R : ℕ} [NeZero L] {b : ℝ} {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ} {Ω X₀ N : Finset (Site L)}

/-- The norm on one side, a function of the flags on that side. -/
def sideNorm (copy : Site L ↪ W) (l : List (FlagStep W 2 Fl κ)) (A : Op (Site L) 2) (z : Fl → Fin 2) : ℝ :=
  sqNorm (outOp l (flagWord z) * (blankEmb copy * Aᴴ))

theorem sideNorm_congr (copy : Site L ↪ W) {l : List (FlagStep W 2 Fl κ)} (A : Op (Site L) 2)
    {z z' : Fl → Fin 2} (h : ∀ i : Fl, (i : W) ∈ stepRegion l → z i = z' i) :
    sideNorm copy l A z = sideNorm copy l A z' := by
  rw [sideNorm, sideNorm, outOp_congr fun w hw => ?_]
  have hw' := stepDigits_subset_region l hw
  have hF := stepDigits_subset l hw
  rw [flagWord, flagWord, dif_pos hF, dif_pos hF]
  exact h ⟨w, hF⟩ hw'

/-- **The vector without the near steps is almost a product over the two sides of the wall.** -/
theorem Instrument.sqNorm_partialOut_bounds (𝒮 : Instrument W 2 pos Fl κ r) {copy : Site L ↪ W}
    (hc : ∀ x, pos (copy x) = x) (G : Scales L R) (H : Interaction L 2 R b) {v : ℝ}
    (cut : AmplitudeCut (rootAmp G H) Ω N v) (hN : N ⊆ X₀) (hX₀ : wall Ω r ⊆ X₀) :
    ∃ P : ℝ, 0 < P ∧ ∀ z, Real.exp (-(4 * v)) * (P * (sideNorm copy (𝒮.farIn X₀ Ω) cut.A₁ z *
        sideNorm copy (𝒮.farOut X₀ Ω) cut.A₂ z)) ≤ sqNorm (𝒮.partialOut (inputMat G H copy) X₀ z) ∧
      sqNorm (𝒮.partialOut (inputMat G H copy) X₀ z) ≤ Real.exp (4 * v) * (P *
        (sideNorm copy (𝒮.farIn X₀ Ω) cut.A₁ z * sideNorm copy (𝒮.farOut X₀ Ω) cut.A₂ z)) := by
  obtain ⟨c, hc0, g, gi, hg, hgi, hgg, ng, ngi, hM⟩ := inputMat_eq_of_cut G H copy cut
  refine ⟨c ^ 2 * ((2 : ℝ) ^ Fintype.card (Site L))⁻¹, by positivity, fun z => ?_⟩
  set T₁ := outOp (𝒮.farIn X₀ Ω) (flagWord z) with hT₁
  set T₂ := outOp (𝒮.farOut X₀ Ω) (flagWord z) with hT₂
  set Φ := T₁ * T₂ * (blankEmb copy * (cut.A₁ * cut.A₂)ᴴ) with hΦ
  have hfac : sqNorm Φ = ((2 : ℝ) ^ Fintype.card (Site L))⁻¹ * (sideNorm copy (𝒮.farIn X₀ Ω) cut.A₁ z *
      sideNorm copy (𝒮.farOut X₀ Ω) cut.A₂ z) :=
    sqNorm_two_sides hc (supportedOn_outOp _ _) (supportedOn_outOp _ _) (𝒮.farIn_region X₀ Ω)
      (𝒮.farOut_region hX₀) cut.supp₁ cut.supp₂
  -- the factor at the wall commutes with the far steps
  have hT : SupportedOn (stepRegion (𝒮.farIn X₀ Ω) ∪ stepRegion (𝒮.farOut X₀ Ω)) (T₁ * T₂) :=
    ((supportedOn_outOp _ _).mono subset_union_left).mul ((supportedOn_outOp _ _).mono subset_union_right)
  have hcomm : T₁ * T₂ * g = g * (T₁ * T₂) := hT.mul_comm hg (stepRegion_far_disjoint 𝒮 (fun w hw => by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hw
    rw [hc]; exact hN hx)).symm
  have hout : 𝒮.partialOut (inputMat G H copy) X₀ z = (c : ℂ) • (g * Φ * cut.Eᴴ) := by
    rw [𝒮.partialOut_split hX₀, hM, Matrix.mul_smul, hΦ]
    congr 1
    rw [← hT₁, ← hT₂]
    simp only [← Matrix.mul_assoc]
    rw [hcomm]
    simp only [Matrix.mul_assoc]
  have hexp : Real.exp (4 * v) = Real.exp v ^ 2 * Real.exp v ^ 2 := by
    rw [← pow_add, ← Real.exp_nat_mul]; norm_num
  have hsq : ∀ {x : ℝ}, 0 ≤ x → x ≤ Real.exp v → x ^ 2 ≤ Real.exp v ^ 2 := fun h0 h => pow_le_pow_left₀ h0 h 2
  have hE : ‖cut.Eᴴ‖ ≤ Real.exp v := by rw [l2_opNorm_conjTranspose]; exact cut.norm_E
  have hEi : ‖cut.Eiᴴ‖ ≤ Real.exp v := by rw [l2_opNorm_conjTranspose]; exact cut.norm_Ei
  have hEE : cut.Eᴴ * cut.Eiᴴ = 1 := by rw [← conjTranspose_mul, cut.inv_E, conjTranspose_one]
  -- the two bounds without the scalar
  have h1 : sqNorm (g * Φ * cut.Eᴴ) ≤ Real.exp (4 * v) * sqNorm Φ := by
    have e0 := sqNorm_nonneg Φ
    calc sqNorm (g * Φ * cut.Eᴴ) ≤ ‖cut.Eᴴ‖ ^ 2 * sqNorm (g * Φ) := sqNorm_mul_right_le _ _
      _ ≤ Real.exp v ^ 2 * (Real.exp v ^ 2 * sqNorm Φ) := mul_le_mul (hsq (norm_nonneg _) hE)
          ((sqNorm_mul_le g Φ).trans (mul_le_mul_of_nonneg_right (hsq (norm_nonneg _) ng) e0))
          (sqNorm_nonneg _) (by positivity)
      _ = _ := by rw [hexp]; ring
  have h2 : sqNorm Φ ≤ Real.exp (4 * v) * sqNorm (g * Φ * cut.Eᴴ) := by
    set Ψ := g * Φ * cut.Eᴴ with hΨ
    have e0 := sqNorm_nonneg Ψ
    have e1 : gi * (Ψ * cut.Eiᴴ) = Φ := by
      rw [hΨ]
      simp only [Matrix.mul_assoc]
      rw [hEE, Matrix.mul_one, ← Matrix.mul_assoc, hgg, Matrix.one_mul]
    calc sqNorm Φ = sqNorm (gi * (Ψ * cut.Eiᴴ)) := by rw [e1]
      _ ≤ ‖gi‖ ^ 2 * sqNorm (Ψ * cut.Eiᴴ) := sqNorm_mul_le _ _
      _ ≤ Real.exp v ^ 2 * (Real.exp v ^ 2 * sqNorm Ψ) := mul_le_mul (hsq (norm_nonneg _) ngi)
          ((sqNorm_mul_right_le Ψ _).trans (mul_le_mul_of_nonneg_right (hsq (norm_nonneg _) hEi) e0))
          (sqNorm_nonneg _) (by positivity)
      _ = _ := by rw [hexp]; ring
  rw [hout, BranchLists.sqNorm_smul]
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  constructor
  · rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc _ = c ^ 2 * sqNorm Φ := by rw [hfac]; ring
      _ ≤ c ^ 2 * (Real.exp (4 * v) * sqNorm (g * Φ * cut.Eᴴ)) := mul_le_mul_of_nonneg_left h2 hc2
      _ = _ := by ring
  · calc _ ≤ c ^ 2 * (Real.exp (4 * v) * sqNorm Φ) := mul_le_mul_of_nonneg_left h1 hc2
      _ = _ := by rw [hfac]; ring

end Cross

/-! ### Exchanging the letters of a region -/

section Exchange
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]

/-- **A cross inequality is stable under sums.** If the exchange of the letters on `Ω` between two words
changes the product of the values of `F` by at most the factor `K`, then the same holds for the sums of `F`
over the letters on a set `A`. -/
theorem sum_fiber_cross {F : (I → 𝒜) → ℝ} {Ω : Finset I} {K : ℝ}
    (h : ∀ u u', F u * F u' ≤ K * (F (splice Ω u' u) * F (splice Ω u u'))) (A : Finset I) (z y : I → 𝒜) :
    (∑ u ∈ fiber A z, F u) * ∑ u ∈ fiber A y, F u ≤
      K * ((∑ u ∈ fiber A (splice Ω y z), F u) * ∑ u ∈ fiber A (splice Ω z y), F u) := by
  have e : ∑ p ∈ fiber A z ×ˢ fiber A y, F (splice Ω p.2 p.1) * F (splice Ω p.1 p.2) =
      ∑ p ∈ fiber A (splice Ω y z) ×ˢ fiber A (splice Ω z y), F p.1 * F p.2 := by
    refine sum_equiv (exchange Ω) (fun p => ?_) fun p _ => rfl
    change p ∈ _ ↔ (splice Ω p.2 p.1, splice Ω p.1 p.2) ∈ _
    rw [mem_product, mem_product, mem_fiber, mem_fiber, mem_fiber, mem_fiber, ← forall₂_and, ← forall₂_and]
    refine forall₂_congr fun i _ => ?_
    by_cases hi : i ∈ Ω
    · simp only [splice_of_mem hi]
      exact and_comm
    · simp only [splice_of_notMem hi]
  rw [sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product', ← e, mul_sum]
  exact sum_le_sum fun p _ => h p.1 p.2

end Exchange

/-! ### The labels on the two sides of a region -/

section Regions
variable {L R : ℕ} [NeZero L] {b : ℝ} {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ} {Ω X₀ N : Finset (Site L)}

omit [NeZero L] in
/-- The near digits lie near the wall. -/
theorem Instrument.pos_nearDigits (𝒮 : Instrument W 2 pos Fl κ r) {i : Fl} (hi : i ∈ nearDigits 𝒮 X₀) :
    ∃ x ∈ X₀, Site.dist (pos i) x ≤ (𝒮.rounds.length + 1) * r := by
  obtain ⟨p, hp, h⟩ := mem_stepDigits.mp (mem_filter.mp hi).2
  exact 𝒮.goodRounds.near_region p hp i (p.blank_subset (p.digits_subset h))

/-- **The cross inequality for the vector without the near steps.** -/
theorem Instrument.sqNorm_partialOut_cross (𝒮 : Instrument W 2 pos Fl κ r) {copy : Site L ↪ W}
    (hc : ∀ x, pos (copy x) = x) (G : Scales L R) (H : Interaction L 2 R b) {v : ℝ}
    (cut : AmplitudeCut (rootAmp G H) Ω N v) (hN : N ⊆ X₀) (hX₀ : wall Ω r ⊆ X₀) (u u' : Fl → Fin 2) :
    sqNorm (𝒮.partialOut (inputMat G H copy) X₀ u) * sqNorm (𝒮.partialOut (inputMat G H copy) X₀ u') ≤
      Real.exp (16 * v) *
        (sqNorm (𝒮.partialOut (inputMat G H copy) X₀ (splice (labelsAt (fun i : Fl => pos i) Ω) u' u)) *
          sqNorm (𝒮.partialOut (inputMat G H copy) X₀ (splice (labelsAt (fun i : Fl => pos i) Ω) u u'))) := by
  obtain ⟨P, hP, h⟩ := 𝒮.sqNorm_partialOut_bounds hc G H cut hN hX₀
  set F₁ := sideNorm copy (𝒮.farIn X₀ Ω) cut.A₁ with hF₁
  set F₂ := sideNorm copy (𝒮.farOut X₀ Ω) cut.A₂ with hF₂
  set Λ := labelsAt (fun i : Fl => pos i) Ω with hΛ
  have h₁ : ∀ a a', F₁ (splice Λ a a') = F₁ a := fun a a' => sideNorm_congr copy cut.A₁ fun i hi =>
    splice_of_mem ((mem_labelsAt (pos := fun i : Fl => pos i)).mpr (𝒮.farIn_region X₀ Ω i hi))
  have h₂ : ∀ a a', F₂ (splice Λ a a') = F₂ a' := fun a a' => sideNorm_congr copy cut.A₂ fun i hi =>
    splice_of_notMem fun hi' => 𝒮.farOut_region hX₀ i hi ((mem_labelsAt (pos := fun i : Fl => pos i)).mp hi')
  have n₁ : ∀ a, 0 ≤ F₁ a := fun a => sqNorm_nonneg _
  have n₂ : ∀ a, 0 ≤ F₂ a := fun a => sqNorm_nonneg _
  have lo : ∀ a, P * (F₁ a * F₂ a) ≤ Real.exp (4 * v) * sqNorm (𝒮.partialOut (inputMat G H copy) X₀ a) :=
    fun a => by
      have h3 := (h a).1
      rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h3
  have e16 : Real.exp (16 * v) =
      (Real.exp (4 * v) * Real.exp (4 * v)) * (Real.exp (4 * v) * Real.exp (4 * v)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have pos4 := (Real.exp_pos (4 * v)).le
  have m1 := mul_le_mul (h u).2 (h u').2 (sqNorm_nonneg _)
    (mul_nonneg pos4 (mul_nonneg hP.le (mul_nonneg (n₁ u) (n₂ u))))
  have m2 := mul_le_mul (lo (splice Λ u' u)) (lo (splice Λ u u'))
    (mul_nonneg hP.le (mul_nonneg (n₁ _) (n₂ _))) (mul_nonneg pos4 (sqNorm_nonneg _))
  rw [h₁, h₂, h₁, h₂] at m2
  calc _ ≤ _ := m1
    _ = Real.exp (4 * v) * Real.exp (4 * v) * (P * (F₁ u' * F₂ u) * (P * (F₁ u * F₂ u'))) := by ring
    _ ≤ Real.exp (4 * v) * Real.exp (4 * v) * _ := mul_le_mul_of_nonneg_left m2 (mul_nonneg pos4 pos4)
    _ = _ := by rw [e16]; ring

/-- **The cross inequality for the weights**, after summation over a set of labels that contains the digits of
the near steps. -/
theorem Instrument.blockSum_cross (𝒮 : Instrument W 2 pos Fl κ r) {copy : Site L ↪ W}
    (hc : ∀ x, pos (copy x) = x) (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank) (G : Scales L R)
    (H : Interaction L 2 R b) {v : ℝ} (cut : AmplitudeCut (rootAmp G H) Ω N v) (hN : N ⊆ X₀)
    (hX₀ : wall Ω r ⊆ X₀) {O : Finset Fl} (hO : nearDigits 𝒮 X₀ ⊆ O) (z y : Fl → Fin 2) :
    blockSum (𝒮.weight (inputMat G H copy)) O z * blockSum (𝒮.weight (inputMat G H copy)) O y ≤
      Real.exp (16 * v) *
        (blockSum (𝒮.weight (inputMat G H copy)) O (splice (labelsAt (fun i : Fl => pos i) Ω) y z) *
          blockSum (𝒮.weight (inputMat G H copy)) O (splice (labelsAt (fun i : Fl => pos i) Ω) z y)) := by
  have hM := blankProj_mul_inputMat G H 𝒮 copy hcopy
  have hsum : ∀ z, blockSum (𝒮.weight (inputMat G H copy)) O z =
      ∑ u ∈ fiber (O \ nearDigits 𝒮 X₀) z, sqNorm (𝒮.partialOut (inputMat G H copy) X₀ u) := fun z => by
    have h := blockSum_union (X := O \ nearDigits 𝒮 X₀) (Y := nearDigits 𝒮 X₀) sdiff_disjoint
      (𝒮.weight (inputMat G H copy)) z
    rw [sdiff_union_of_subset hO] at h
    rw [h]
    exact sum_congr rfl fun u _ => sum_weight_near 𝒮 hM X₀ u
  rw [hsum, hsum, hsum, hsum]
  exact sum_fiber_cross (𝒮.sqNorm_partialOut_cross hc G H cut hN hX₀) _ z y

end Regions

section Criterion
variable {L R : ℕ} [NeZero L] {b : ℝ} {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ}

omit [NeZero L] in
/-- The number of labels at a set of sites. -/
theorem card_labelsAt_le {I : Type*} [Fintype I] {p : I → Site L} {N₀ : ℕ} (hN : ∀ x, #{i | p i = x} ≤ N₀)
    (S : Finset (Site L)) : #(labelsAt p S) ≤ N₀ * #S := by
  classical
  refine (card_le_mul_card_image (f := p) (labelsAt p S) N₀ fun x _ => (card_le_card fun i hi =>
    (mem_filter_univ i).mpr (mem_filter.mp hi).2).trans (hN x)).trans (Nat.mul_le_mul_left _ ?_)
  refine card_le_card fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  exact mem_labelsAt.mp hi

omit [NeZero L] in
/-- Words that are spliced along two regions with the same sites off `S` agree off the labels at `S`. -/
theorem splice_labelsAt_mem_fiber {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
    {p : I → Site L} {Ω Ω' : Finset (Site L)} {O : Finset I} (h : Ω' ⊆ Ω) (hO : labelsAt p (Ω \ Ω') ⊆ O)
    (y z : I → 𝒜) : splice (labelsAt p Ω) y z ∈ fiber O (splice (labelsAt p Ω') y z) :=
  mem_fiber.mpr fun i hi => by
    by_cases h' : p i ∈ Ω'
    · rw [splice_of_mem (mem_labelsAt.mpr h'), splice_of_mem (mem_labelsAt.mpr (h h'))]
    · have h1 : p i ∉ Ω := fun h1 => hi (hO (mem_labelsAt.mpr (mem_sdiff.mpr ⟨h1, h'⟩)))
      rw [splice_of_notMem fun h2 => h' (mem_labelsAt.mp h2),
        splice_of_notMem fun h2 => h1 (mem_labelsAt.mp h2)]

/-- **The criterion for the labels of an instrument.** Suppose that near every box there is a region at whose
boundary the thermal amplitude can be cut, with a cost that is linear in the sides, and that the labels
satisfy the bounds of Lemma 5. Then the labels on the two sides of every box are almost independent. -/
theorem Instrument.regionCuts (𝒮 : Instrument W 2 pos Fl κ r) {copy : Site L ↪ W} (hc : ∀ x, pos (copy x) = x)
    (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank) (G : Scales L R) (H : Interaction L 2 R b)
    {N₀ : ℕ} (hN₀ : ∀ x, #{i : Fl | pos i = x} ≤ N₀) {T C₁ C : ℝ} (hT : 0 ≤ T)
    (hinf : LocalInfluence₃ (fun i : Fl => pos i) T C₁ C (𝒮.weight (inputMat G H copy))) {ρ t h : ℕ} {a e : ℝ}
    (hcut : ∀ (x y : ZMod L) (n₁ n₂ : ℕ), 1 ≤ n₁ → n₁ ≤ L → 1 ≤ n₂ → n₂ ≤ L → ∃ Ω : Finset (Site L),
      box x y n₁ n₂ ⊆ Ω ∧ (∀ u ∈ Ω, ∃ v ∈ box x y n₁ n₂, Site.dist u v ≤ t) ∧
        Nonempty (AmplitudeCut (rootAmp G H) Ω (wall Ω ρ) (a * (n₁ + n₂) + e)))
    (hh : ρ + t + (𝒮.rounds.length + 2) * r ≤ h) :
    RegionCuts (fun i : Fl => pos i) (𝒮.weight (inputMat G H copy)) h (16 * a) (16 * e) (4 * T * N₀)
      (2 * C₁) C := by
  intro S x y n₁ n₂ h₁ h₁' h₂ h₂'
  set π := 𝒮.weight (inputMat G H copy) with hπdef
  have hπ : ∀ z, 0 < π z := hinf.weight_pos
  obtain ⟨Ω, hΩ, hΩ', ⟨cut⟩⟩ := hcut x y n₁ n₂ h₁ h₁' h₂ h₂'
  set Ω₀ := box x y n₁ n₂ with hΩ₀
  set p : Fl → Site L := fun i => pos i with hp
  -- the sets of labels
  set B := labelsAt p S with hB
  set X := labelsAt p ((S ∩ Ω₀) \ wall Ω₀ h) with hX
  set Y := labelsAt p ((S \ Ω₀) \ wall Ω₀ h) with hY
  set E := ({x ∈ wall Ω₀ h | x ∉ S ∧ ∃ y ∈ S, Site.dist x y ≤ h} : Finset (Site L)) with hE
  set N := labelsAt p E with hN
  set F := ({j | ∀ y ∈ S, h < Site.dist (p j) y} : Finset Fl) with hF
  set O := B \ (X ∪ Y) ∪ (N ∪ F) with hO
  have hwall : labelsAt p (wall Ω₀ h) ⊆ O := fun i hi => by
    have hi := mem_labelsAt.mp hi
    by_cases hS : p i ∈ S
    · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_labelsAt.mpr hS, fun hXY => ?_⟩)
      rcases mem_union.mp hXY with h' | h' <;> exact (mem_sdiff.mp (mem_labelsAt.mp h')).2 hi
    · refine mem_union_right _ ?_
      by_cases hn : ∃ y ∈ S, Site.dist (p i) y ≤ h
      · exact mem_union_left _ (mem_labelsAt.mpr (mem_filter.mpr ⟨hi, hS, hn⟩))
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ i, fun y hy => ?_⟩)
        by_contra h'
        exact hn ⟨y, hy, not_lt.mp h'⟩
  -- the near digits of the wall of the region
  have hnear : nearDigits 𝒮 (wall Ω (ρ + r)) ⊆ O := fun i hi => hwall (mem_labelsAt.mpr (by
    obtain ⟨u, hu, hd⟩ := 𝒮.pos_nearDigits hi
    refine wall_mono ?_ (wall_subset_of_near hΩ hΩ' (mem_wall_of_dist hu hd))
    calc (𝒮.rounds.length + 1) * r + (ρ + r) + t = ρ + t + (𝒮.rounds.length + 2) * r := by ring
      _ ≤ h := hh))
  have hdiff : labelsAt p (Ω \ Ω₀) ⊆ O := fun i hi => hwall (mem_labelsAt.mpr
    (wall_mono (le_trans (by omega) hh) (sdiff_subset_wall hΩ' (mem_labelsAt.mp hi))))
  have hcross : ∀ z y', blockSum π O z * blockSum π O y' ≤ Real.exp (16 * (a * (n₁ + n₂) + e)) *
      (blockSum π O (splice (labelsAt p Ω₀) y' z) * blockSum π O (splice (labelsAt p Ω₀) z y')) :=
    fun z y' => by
    have h3 := 𝒮.blockSum_cross hc hcopy G H cut (wall_mono (Nat.le_add_right ρ r))
      (wall_mono (Nat.le_add_left r ρ)) hnear z y'
    rwa [blockSum_congr (splice_labelsAt_mem_fiber hΩ hdiff y' z),
      blockSum_congr (splice_labelsAt_mem_fiber hΩ hdiff z y')] at h3
  have key := almostIndependent_of_exterior hπ (B := B) (X := X) (Y := Y) (N := N) (F := F)
    (Ω := labelsAt p Ω₀) (T := T) (η := fun i j => C₁ * Real.exp (-(Site.dist (p i) (p j) / C)))
    (fun i hi => mem_labelsAt.mpr (mem_inter.mp (mem_sdiff.mp (mem_labelsAt.mp hi)).1).1)
    (fun i hi => mem_labelsAt.mpr (mem_sdiff.mp (mem_sdiff.mp (mem_labelsAt.mp hi)).1).1)
    (fun i hi => mem_labelsAt.mpr (mem_inter.mp (mem_sdiff.mp (mem_labelsAt.mp hi)).1).2)
    (disjoint_left.mpr fun i hi hi' =>
      (mem_sdiff.mp (mem_sdiff.mp (mem_labelsAt.mp hi)).1).2 (mem_labelsAt.mp hi'))
    (disjoint_left.mpr fun i hi hi' => (mem_filter.mp (mem_labelsAt.mp hi')).2.1 (mem_labelsAt.mp hi))
    (disjoint_left.mpr fun i hi hi' => by
      have h3 := (mem_filter.mp hi').2 (p i) (mem_labelsAt.mp hi)
      rw [Site.dist_self] at h3
      exact Nat.not_lt_zero _ h3)
    (fun i _ z a => hinf.single i z a) hinf.mixed hcross
  refine key.mono hπ ?_
  have hcard : (#N : ℝ) ≤ N₀ * #E := by exact_mod_cast card_labelsAt_le hN₀ E
  have h4 : 4 * T * #N ≤ 4 * T * N₀ * #E := by
    rw [mul_assoc (4 * T) (N₀ : ℝ)]
    exact mul_le_mul_of_nonneg_left hcard (by linarith)
  have h5 : 2 * ∑ i ∈ B, ∑ j ∈ F, C₁ * Real.exp (-(Site.dist (p i) (p j) / C)) =
      ∑ i ∈ B, ∑ j ∈ F, 2 * C₁ * Real.exp (-(Site.dist (p i) (p j) / C)) := by
    simp only [mul_sum, mul_assoc]
  rw [h5]
  have h6 : 16 * (a * (n₁ + n₂) + e) = 16 * a * (n₁ + n₂) + 16 * e := by ring
  rw [h6]
  linarith

end Criterion

end LocalExpectations
