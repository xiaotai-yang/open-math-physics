import LocalExpectations.InstrumentMeasurement

/-!
# Proposition 1 for the measurement of a local instrument

The measurement of InstrumentMeasurement.lean reads its labels off the flags of a local instrument, after the
rotation `U = frame G H` of Lemma 8. This file proves the comparison (16) for it, with the abstract form of
Section 6.3 in LocalForms.lean (`comparison_of_local`).

**The circuit.** On the blank words every step of the instrument agrees with a unitary gate on its region
(`IsoStep.exists_gate`). The product of these gates, in the rounds of the instrument, is a unitary circuit
`J₀` of depth `T` and range `r` (`dilation`). With the rotation, the circuit `J = J₀ (U ⊗ 1)`
(`fullCircuit`) reads off the measurement (`readsOff_instrument`).

**Blindness.** If `U A U†` acts on the sites within `ℓ` of `x`, then `J (A ⊗ 1) J†` acts on the registers
within `ℓ + T r` of `x`. So `A ⊗ 1` is blind to the labels off the flags within `ℓ + T r` of `x`
(`blind_kron_one`). An operator on one blank register is blind off the flags within `T r` of it
(`blind_one_kron`).

**The three groups of hypotheses.** The parts of Lemma 8 give the hypotheses (K) for the energy terms
(`energyTerms`) and (A) for the filtered Pauli jumps (`jumpParts`). The projections and flips of the blank
registers give (R) (`blankParts`). The sums (51) follow from Lemma 6, in the weighted form
`sum_weighted_condVar_le`, and from `exists_sum_radius_le`: the cost `e^{C ℓ}` of a box of side `ℓ` is paid
by the decay `e^{-c ℓ log ℓ}` of the parts.

**The results.**
* `exists_instrument_comparison`: **Proposition 1** for a local instrument whose law of flags has local
  influence (Eq. (41)). The weights are at least `e^{-Λ' n}`, there are at most `Λ' n` flags, and the
  comparison (16) holds with `A_t = Λ' n² (1 + t) log (2 n)`, `n = L²`, for all `t ≥ 0`. The constant `Λ'`
  depends only on the range, the ratio `M` and a bound `s` for the size of the cells, `b`, the constant `Λ`
  of Eq. (41), the number of rounds and the range of the steps, and the number of registers at a site.
* `exists_goodMeasurement`: the same with the flags numbered, as `GoodMeasurement` of Implementation.lean.
* `hasComparison_of_good`: `HasComparison` of Statement.lean, once the branches have decaying correlations.
* `hasComparison_small`: the trivial case of small tori, with one label without effect
  (`trivialMeasurement`, whose branch is the Gibbs state itself, `branch_trivial`).

The lower bounds `LocalInfluence.exp_le_heatBath` and `LocalInfluence.exp_le_weight` give the conditional
probabilities of one label and the weights from Eq. (41).
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace LocalExpectations

/-! ### The unitary dilation of the steps -/

namespace InstrumentComparison

section Gates
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

/-- A unitary gate on the region of a step that agrees with the step on the blank words. -/
def stepGate (p : IsoStep W q) : Gate W q := Classical.choose p.exists_gate

theorem stepGate_supp (p : IsoStep W q) : (stepGate p).supp = p.region :=
  (Classical.choose_spec p.exists_gate).1

theorem stepGate_isUnitary (p : IsoStep W q) : (stepGate p).IsUnitary :=
  (Classical.choose_spec p.exists_gate).2.1

theorem stepGate_mul_blankProj (p : IsoStep W q) :
    (stepGate p).op * blankProj p.blank = p.X * blankProj p.blank :=
  (Classical.choose_spec p.exists_gate).2.2

/-- The gates of a fresh list of steps agree with the steps on the blank words. -/
theorem gprod_map_stepGate {B : Finset W} : ∀ (l : List (IsoStep W q)), Fresh l → (∀ p ∈ l, p.blank ⊆ B) →
    gprod (l.map stepGate) * blankProj B = isoProd l * blankProj B
  | [], _, _ => by simp [gprod, isoProd]
  | p :: l, hl, hB => by
    obtain ⟨hp, hl'⟩ := List.pairwise_cons.mp hl
    have h3 := gprod_map_stepGate l hl' fun p' hp' => hB p' (List.mem_cons_of_mem p hp')
    have h4 := isoProd_mul_blankProj hp (hB p List.mem_cons_self) (l := l)
    calc gprod ((p :: l).map stepGate) * blankProj B =
          (stepGate p).op * (gprod (l.map stepGate) * blankProj B) := by
          rw [List.map_cons, gprod_cons, Matrix.mul_assoc]
      _ = (stepGate p).op * blankProj p.blank * (isoProd l * blankProj B) := by
          rw [h3, Matrix.mul_assoc, h4]
      _ = p.X * (blankProj p.blank * (isoProd l * blankProj B)) := by
          rw [stepGate_mul_blankProj, Matrix.mul_assoc]
      _ = isoProd (p :: l) * blankProj B := by rw [h4, isoProd, Matrix.mul_assoc]

end Gates

section Rounds
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {L : ℕ} {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ} (𝒮 : Instrument W q pos Fl κ r)

/-- The rounds of unitary gates of the steps. -/
def gateRounds : List (List (Gate W q)) := 𝒮.rounds.map (List.map fun p => stepGate p.toIsoStep)

theorem flatten_gateRounds :
    (gateRounds 𝒮).flatten = (𝒮.rounds.flatten.map FlagStep.toIsoStep).map stepGate := by
  rw [gateRounds, ← List.map_flatten, List.map_map]
  rfl

theorem length_gateRounds : (gateRounds 𝒮).length = 𝒮.rounds.length := List.length_map _

theorem isRound_gateRounds : ∀ l ∈ gateRounds 𝒮, IsRound pos r l := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  refine ⟨List.pairwise_map.mpr ((𝒮.disjoint l' hl').imp fun h => ?_), fun g hg x hx y hy => ?_⟩
  · rwa [stepGate_supp, stepGate_supp]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    rw [stepGate_supp] at hx hy
    exact 𝒮.diam l' hl' p hp x hx y hy

theorem isUnitary_gateRounds : ∀ g ∈ (gateRounds 𝒮).flatten, g.IsUnitary := fun g hg => by
  rw [flatten_gateRounds] at hg
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
  exact stepGate_isUnitary p

end Rounds

end InstrumentComparison

open InstrumentComparison

/-! ### The circuit of Section 6.3 -/

section Circuit
variable {L R : ℕ} [NeZero L] {b : ℝ} {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ}

/-- The unitary dilation `J₀` of all steps: one unitary gate on the region of every step. -/
def dilation (𝒮 : Instrument W 2 pos Fl κ r) : Op W 2 := gprod (gateRounds 𝒮).flatten

/-- The circuit `J = J₀ (U ⊗ 1)` of Section 6.3. -/
def fullCircuit (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r)
    (copy : Site L ↪ W) : Gibbs.Op (Word (Site L) 2 × Blanks (OffCopy copy)) :=
  toPair copy (dilation 𝒮) * (frame G H ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy))))

/-- The flags within distance `ℓ` of the site `x`. -/
def nearFlags (pos : W → Site L) (Fl : Finset W) (x : Site L) (ℓ : ℕ) : Finset Fl :=
  univ.filter fun i => Site.dist x (pos i) ≤ ℓ

omit [NeZero L] [Fintype W] [DecidableEq W] in
theorem mem_nearFlags {x : Site L} {ℓ : ℕ} {i : Fl} : i ∈ nearFlags pos Fl x ℓ ↔ Site.dist x (pos i) ≤ ℓ := by
  simp [nearFlags]

variable (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r) (copy : Site L ↪ W)
  (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank)

namespace InstrumentComparison

omit [NeZero L] in
theorem dilation_mem_unitary : dilation 𝒮 ∈ unitary (Op W 2) := gprod_mem_unitary (isUnitary_gateRounds 𝒮)

include hcopy in
theorem dilation_mul_blankEmb : dilation 𝒮 * blankEmb copy = 𝒮.op * blankEmb copy := by
  set B : Finset W := (univ.map copy)ᶜ with hB
  have hB' : ∀ x, copy x ∉ B := fun x h => (mem_compl.mp h) (mem_map_of_mem _ (mem_univ x))
  have hsub : ∀ p ∈ 𝒮.rounds.flatten.map FlagStep.toIsoStep, p.blank ⊆ B := fun p hp w hw => by
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    refine mem_compl.mpr fun hm => ?_
    obtain ⟨x, -, rfl⟩ := mem_map.mp hm
    exact hcopy p' hp' x hw
  have h1 := gprod_map_stepGate _ 𝒮.fresh hsub
  rw [← flatten_gateRounds] at h1
  rw [← blankProj_mul_blankEmb copy hB', ← Matrix.mul_assoc, ← Matrix.mul_assoc, dilation, h1]
  rfl

theorem kron_one_mem_unitary {E : Type*} [Fintype E] [DecidableEq E] {U : Op (Site L) 2}
    (hU : U ∈ unitary (Op (Site L) 2)) :
    U ⊗ₖ (1 : Gibbs.Op (Blanks E)) ∈ unitary (Gibbs.Op (Word (Site L) 2 × Blanks E)) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU,
    Unitary.mul_star_self_of_mem hU, one_kronecker_one]
  exact ⟨rfl, rfl⟩

theorem labTest_indicator (z : Fl → Fin 2) :
    labTest (labOf copy Fl) (fun y => if y = z then 1 else 0) = toPair copy (letterProj Fl (flagWord z)) := by
  rw [labTest, toPair, letterProj, reindex_apply, submatrix_diagonal_equiv]
  congr 1
  funext p
  have h : AgreeOn Fl ((wordEquiv copy).symm p) (flagWord z) ↔ labOf copy Fl p = z :=
    agreeOn_flagWord_iff _ z
  simp only [Function.comp_apply]
  by_cases hp : labOf copy Fl p = z
  · rw [if_pos hp, if_pos (h.mpr hp), Complex.ofReal_one]
  · rw [if_neg hp, if_neg (mt h.mp hp), Complex.ofReal_zero]

theorem fullCircuit_conj (T : Gibbs.Op (Word (Site L) 2 × Blanks (OffCopy copy))) :
    fullCircuit G H 𝒮 copy * T * (fullCircuit G H 𝒮 copy)ᴴ =
      toPair copy (dilation 𝒮) * ((frame G H ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy)))) * T *
        (frame G H ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy))))ᴴ) * (toPair copy (dilation 𝒮))ᴴ := by
  rw [fullCircuit, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype W] in
theorem toPair_reindex_symm (M : Gibbs.Op (Word (Site L) 2 × Blanks (OffCopy copy))) :
    toPair copy (Matrix.reindex (wordEquiv copy).symm (wordEquiv copy).symm M) = M := by
  simp [toPair, reindex_apply, submatrix_submatrix]

/-- **Blindness from supports.** If `(U ⊗ 1) T (U ⊗ 1)†` acts on the registers `Z`, then `T` is blind to the
labels off the flags within `T' r` of `Z`. -/
theorem blind_of_support {T : Gibbs.Op (Word (Site L) 2 × Blanks (OffCopy copy))} {Z : Finset W}
    (hT : SupportedOn Z (Matrix.reindex (wordEquiv copy).symm (wordEquiv copy).symm
      ((frame G H ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy)))) * T *
        (frame G H ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy))))ᴴ)))
    {T' : ℕ} (hT' : 𝒮.rounds.length ≤ T') {B : Finset Fl}
    (hB : ∀ i : Fl, (∃ w ∈ Z, Site.dist (pos w) (pos i) ≤ T' * r) → i ∈ B) :
    Blind (fullCircuit G H 𝒮 copy) (labOf copy Fl) B T := by
  set K := Matrix.reindex (wordEquiv copy).symm (wordEquiv copy).symm
    ((frame G H ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy)))) * T *
      (frame G H ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy))))ᴴ) with hKdef
  have hJ : fullCircuit G H 𝒮 copy * T * (fullCircuit G H 𝒮 copy)ᴴ =
      toPair copy (dilation 𝒮 * K * (dilation 𝒮)ᴴ) := by
    rw [fullCircuit_conj, ← toPair_reindex_symm copy ((frame G H ⊗ₖ _) * T * (frame G H ⊗ₖ _)ᴴ), ← hKdef,
      ← toPair_conjTranspose, ← toPair_mul, ← toPair_mul]
  have hsupp := (supportedOn_circuit_conj (isRound_gateRounds 𝒮) (isUnitary_gateRounds 𝒮) hT).1
  rw [length_gateRounds] at hsupp
  refine blind_of_entries (labOf copy Fl) fun p p' hpp' i hi => ?_
  rw [hJ, toPair_apply] at hpp'
  have hagree : AgreeOff (around pos Z (𝒮.rounds.length * r)) ((wordEquiv copy).symm p)
      ((wordEquiv copy).symm p') := by
    by_contra h
    exact hpp' (hsupp.zero _ _ h)
  refine hagree i fun hmem => hi (hB i ?_)
  obtain ⟨w, hw, hd⟩ := mem_around.mp hmem
  exact ⟨w, hw, hd.trans (Nat.mul_le_mul_right r hT')⟩

end InstrumentComparison

theorem fullCircuit_mem_unitary : fullCircuit G H 𝒮 copy ∈ unitary _ :=
  mul_mem (toPair_mem_unitary copy (dilation_mem_unitary 𝒮)) (kron_one_mem_unitary (frame_mem_unitary G H))

theorem readsOff_instrument :
    ReadsOff (instrumentMeasurement G H 𝒮 copy hcopy) (fullCircuit G H 𝒮 copy) (labOf copy Fl) := by
  intro z
  have hc : circuitIn (fullCircuit G H 𝒮 copy) = rowPair copy (𝒮.op * blankEmb copy * frame G H) := by
    rw [circuitIn, fullCircuit, Matrix.mul_assoc, LocalForms.kron_one_mul_blankIn, ← rowPair_blankEmb,
      rowPair_mul, toPair_mul_rowPair, ← Matrix.mul_assoc, dilation_mul_blankEmb 𝒮 copy hcopy]
  rw [hc, labTest_indicator, rowPair_star_mul, instrumentMeasurement_M, effect]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **Blind energy terms and jumps**, with any set of sites. -/
theorem blind_kron_one_of_support (hpos : ∀ x, pos (copy x) = x) {T : ℕ} (hT : 𝒮.rounds.length ≤ T)
    {A : Op (Site L) 2} {S : Finset (Site L)} (hA : SupportedOn S (frame G H * A * (frame G H)ᴴ))
    {B : Finset Fl}
    (hB : ∀ i : Fl, (∃ y ∈ S, Site.dist y (pos i) ≤ T * r) → i ∈ B) :
    Blind (fullCircuit G H 𝒮 copy) (labOf copy Fl) B (A ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy)))) := by
  have e : (frame G H ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy)))) *
      (A ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy)))) * (frame G H ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy))))ᴴ =
        (frame G H * A * (frame G H)ᴴ) ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy))) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul]
  refine blind_of_support G H 𝒮 copy (Z := S.map copy ∪ (∅ : Finset (OffCopy copy)).map
    (Function.Embedding.subtype _)) ?_ hT fun i ⟨w, hw, hd⟩ => hB i ?_
  · rw [e]
    exact supportedOn_ofPair copy hA (SupportedOn.one ∅)
  · rcases mem_union.mp hw with hw | hw
    · obtain ⟨y, hy, rfl⟩ := mem_map.mp hw
      exact ⟨y, hy, by rwa [hpos] at hd⟩
    · simp at hw

/-- **Blind energy terms and jumps.** If `U A U†` acts on the sites within `ℓ` of `x`, then `A ⊗ 1` is blind
to the labels off the flags within `ℓ + T r` of `x`. -/
theorem blind_kron_one (hpos : ∀ x, pos (copy x) = x) {T : ℕ} (hT : 𝒮.rounds.length ≤ T) {A : Op (Site L) 2}
    {x : Site L} {ℓ : ℕ} (hA : SupportedOn (thicken {x} ℓ) (frame G H * A * (frame G H)ᴴ)) :
    Blind (fullCircuit G H 𝒮 copy) (labOf copy Fl) (nearFlags pos Fl x (ℓ + T * r))
      (A ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy)))) := by
  refine blind_kron_one_of_support G H 𝒮 copy hpos hT hA fun i ⟨y, hy, hd⟩ => mem_nearFlags.mpr ?_
  have h1 : Site.dist y x ≤ ℓ := Scales.mem_ball.mp hy
  have h2 := Site.dist_triangle x y (pos i)
  rw [Site.dist_comm x y] at h2
  omega

/-- **Blind operators on the blank registers.** An operator on one blank register `e` is blind to the labels
off the flags within `T r` of the position of `e`. -/
theorem blind_one_kron {T : ℕ} (hT : 𝒮.rounds.length ≤ T) {X : Gibbs.Op (Blanks (OffCopy copy))}
    {e : OffCopy copy} (hX : SupportedOn {e} (X : Op (OffCopy copy) 2)) :
    Blind (fullCircuit G H 𝒮 copy) (labOf copy Fl) (nearFlags pos Fl (pos e) (T * r))
      ((1 : Op (Site L) 2) ⊗ₖ X) := by
  have e' : (frame G H ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy)))) * ((1 : Op (Site L) 2) ⊗ₖ X) *
      (frame G H ⊗ₖ (1 : Gibbs.Op (Blanks (OffCopy copy))))ᴴ = (1 : Op (Site L) 2) ⊗ₖ X := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one, ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem (frame_mem_unitary G H)]
  refine blind_of_support G H 𝒮 copy (Z := (∅ : Finset (Site L)).map copy ∪ ({e} : Finset (OffCopy copy)).map
    (Function.Embedding.subtype _)) ?_ hT fun i ⟨w, hw, hd⟩ => mem_nearFlags.mpr ?_
  · rw [e']
    exact supportedOn_ofPair copy (SupportedOn.one ∅) hX
  · rcases mem_union.mp hw with hw | hw
    · simp at hw
    · obtain ⟨e₁, he₁, rfl⟩ := mem_map.mp hw
      rw [mem_singleton.mp he₁] at hd
      exact hd

end Circuit

/-! ### The blank bits as operators on one register -/

section Bits
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem InstrumentComparison.supportedOn_bitProj (e : E) : SupportedOn {e} (bitProj e : Op E 2) := by
  have h : (bitProj e : Op E 2) = letterProj {e} (fun _ => 1) := by
    rw [bitProj, letterProj]
    congr 1
    funext c
    simp [AgreeOn]
  rw [h]
  exact FreeCircuits.supportedOn_letterProj _ _

theorem InstrumentComparison.supportedOn_bitFlip (e : E) : SupportedOn {e} (bitFlip e : Op E 2) := by
  have key : ∀ {b c : Blanks E}, AgreeOff {e} b c → (b = flipAt e c ↔ b e = 1 - c e) := by
    intro b c h
    constructor
    · rintro rfl
      simp [flipAt]
    · intro he
      funext x
      by_cases hx : x = e
      · subst hx
        simp [flipAt, he]
      · rw [flipAt, Function.update_of_ne hx]
        exact h x (by simpa using hx)
  constructor
  · intro b c h
    rw [LocalForms.bitFlip_apply, if_neg]
    rintro rfl
    exact h fun x hx => by rw [flipAt, Function.update_of_ne (by simpa using hx)]
  · intro b c b' c' hbc hb'c' hbb' hcc'
    rw [LocalForms.bitFlip_apply, LocalForms.bitFlip_apply]
    simp only [key hbc, key hb'c', hbb' e (mem_singleton_self e), hcc' e (mem_singleton_self e)]

end Bits

/-! ### Lower bounds from the local influence -/

section Influence
variable {L : ℕ} [NeZero L] {I : Type*} [Fintype I] [DecidableEq I] {pos : I → Site L} {Λ : ℝ}
  {π : (I → Fin 2) → ℝ}

omit [NeZero L] [Fintype I] in
/-- Every conditional probability of one digit is at least `e^{-(Λ + log 2)}`. -/
theorem LocalInfluence.exp_le_heatBath (h : LocalInfluence pos Λ π) (i : I) (z : I → Fin 2) (a : Fin 2) :
    Real.exp (-(Λ + Real.log 2)) ≤ heatBath π i z a := by
  have h1 := h.one_le_heatBath i z a
  rw [Fintype.card_fin] at h1
  push_cast at h1
  have h3 : Real.exp (-(Λ + Real.log 2)) * (2 * Real.exp Λ) = 1 := by
    have e : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
    calc Real.exp (-(Λ + Real.log 2)) * (2 * Real.exp Λ) =
          Real.exp (-(Λ + Real.log 2)) * (Real.exp (Real.log 2) * Real.exp Λ) := by rw [e]
      _ = Real.exp (-(Λ + Real.log 2) + (Real.log 2 + Λ)) := by rw [Real.exp_add, Real.exp_add]
      _ = 1 := by rw [show -(Λ + Real.log 2) + (Real.log 2 + Λ) = 0 by ring, Real.exp_zero]
  calc Real.exp (-(Λ + Real.log 2)) = Real.exp (-(Λ + Real.log 2)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-(Λ + Real.log 2)) * (2 * Real.exp Λ * heatBath π i z a) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = heatBath π i z a := by rw [← mul_assoc, h3, one_mul]

omit [NeZero L] in
/-- Every word of labels has a weight at least `e^{-(Λ + log 2) d}`, where `d` is the number of labels. -/
theorem LocalInfluence.exp_le_weight (h : LocalInfluence pos Λ π) (hπ : ∑ z, π z = 1) (z : I → Fin 2) :
    Real.exp (-((Λ + Real.log 2) * Fintype.card I)) ≤ π z := by
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_max_image univ π univ_nonempty
  have h0 : 1 ≤ 2 ^ Fintype.card I * π z₀ := by
    calc (1 : ℝ) = ∑ y, π y := hπ.symm
      _ ≤ ∑ _y : I → Fin 2, π z₀ := Finset.sum_le_sum fun y _ => hz₀ y (mem_univ y)
      _ = 2 ^ Fintype.card I * π z₀ := by
          rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have key : ∀ S : Finset I, Real.log (π z₀) - Λ * #S ≤ Real.log (π (S.piecewise z z₀)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.piecewise_insert, card_insert_of_notMem ha]
      have h1 := (abs_le.mp (h.single a (S.piecewise z z₀) (z a))).1
      push_cast
      linarith
  have h1 := key univ
  rw [Finset.piecewise_univ, card_univ] at h1
  have h2 : -(Fintype.card I * Real.log 2) ≤ Real.log (π z₀) := by
    have h3 := Real.log_le_log one_pos h0
    rw [Real.log_one, Real.log_mul (by positivity) (h.weight_pos z₀).ne', Real.log_pow] at h3
    linarith
  rw [← Real.exp_log (h.weight_pos z)]
  exact Real.exp_le_exp.mpr (by nlinarith)

end Influence

namespace InstrumentComparison

/-! ### Lemma 6 with weights -/

section Sums
variable {L : ℕ} [NeZero L] {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]
  {pos : I → Site L} {Λ : ℝ} {π : (I → 𝒜) → ℝ} {N₀ : ℕ}

omit [NeZero L] in
theorem condVar_empty (hπ : ∀ z, 0 < π z) (f : (I → 𝒜) → ℝ) : condVar π ∅ f = 0 :=
  (condVar_eq_zero_iff hπ).mpr (by rw [coe_empty, Set.compl_empty]; exact dependsOn_univ f)

/-- **Eq. (51) with weights.** Lemma 6 for a weighted family of sets of labels within distance `ρ` of centers
`c t`. -/
theorem sum_weighted_condVar_le (h : LocalInfluence pos Λ π) (hΛ : 0 < Λ) (hN : ∀ x, #{i | pos i = x} ≤ N₀)
    {τ : Type*} [Fintype τ] (w : τ → ℝ) (hw : ∀ t, 0 ≤ w t) (c : τ → Site L) (B : τ → Finset I) (ρ : ℕ)
    (hB : ∀ t, ∀ i ∈ B t, Site.dist (c t) (pos i) ≤ ρ) {V : ℝ}
    (hV : ∀ i, ∑ t with Site.dist (c t) (pos i) ≤ ρ, w t ≤ V) (f : (I → 𝒜) → ℝ) :
    ∑ t, w t * condVar π (B t) f ≤
      V * Real.exp (boundaryConst Λ N₀ (Fintype.card 𝒜) * (2 * ρ + 2)) * ∑ i, condVar π {i} f := by
  have hπ := h.weight_pos
  set E := Real.exp (boundaryConst Λ N₀ (Fintype.card 𝒜) * (2 * ρ + 2)) with hE
  have hcv : ∀ i, 0 ≤ condVar π {i} f := fun i => condVar_nonneg hπ {i} f
  have h1 : ∀ t, condVar π (B t) f ≤ E * ∑ i, if Site.dist (c t) (pos i) ≤ ρ then condVar π {i} f else 0 := by
    intro t
    have h2 := h.condVar_le hΛ hN (B := B t) (fun i hi =>
      ball_subset_box (c t) ρ (Scales.mem_ball.mpr (by rw [Site.dist_comm]; exact hB t i hi))) f
    have h3 : ((2 * ρ + 1 : ℕ) : ℝ) + 1 = 2 * ρ + 2 := by push_cast; ring
    rw [h3] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.mpr ⟨mem_univ i, hB t i hi⟩)
      fun i _ _ => hcv i
  calc ∑ t, w t * condVar π (B t) f
      ≤ ∑ t, w t * (E * ∑ i, if Site.dist (c t) (pos i) ≤ ρ then condVar π {i} f else 0) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h1 t) (hw t)
    _ = E * ∑ i, condVar π {i} f * ∑ t with Site.dist (c t) (pos i) ≤ ρ, w t := by
        simp only [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> ring
    _ ≤ E * ∑ i, condVar π {i} f * V :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hV i) (hcv i))
          (Real.exp_pos _).le
    _ = V * E * ∑ i, condVar π {i} f := by rw [← Finset.sum_mul]; ring

end Sums

/-! ### Counting -/

section Counting
variable {L : ℕ} [NeZero L]

/-- The terms whose chosen point lies within `ρ` of `y` have total norm at most `b (2ρ + 1)²`. -/
theorem sum_term_le {R : ℕ} {b : ℝ} (H : Interaction L 2 R b) (x : Finset (Site L) → Site L)
    (hx : ∀ Z, Z.Nonempty → x Z ∈ Z) (y : Site L) (ρ : ℕ) :
    ∑ Z with Site.dist (x Z) y ≤ ρ, (if Z.Nonempty ∧ H.term Z ≠ 0 then ‖H.term Z‖ else 0) ≤
      b * (2 * ρ + 1) ^ 2 := by
  set ball : Finset (Site L) := {y' | Site.dist y y' ≤ ρ} with hball
  have hb := Restoration.strength_nonneg H
  calc ∑ Z with Site.dist (x Z) y ≤ ρ, (if Z.Nonempty ∧ H.term Z ≠ 0 then ‖H.term Z‖ else 0)
      ≤ ∑ Z, ∑ y' ∈ ball, (if y' ∈ Z then ‖H.term Z‖ else 0) := by
        refine (Finset.sum_le_sum fun Z hZ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun Z _ _ => Finset.sum_nonneg fun y' _ => ite_nonneg (norm_nonneg _) le_rfl)
        split_ifs with hg
        · have hxZ := hx Z hg.1
          have hxb : x Z ∈ ball := by
            rw [hball, mem_filter_univ, Site.dist_comm]
            exact (mem_filter.mp hZ).2
          refine le_trans ?_ (Finset.single_le_sum (f := fun y' => if y' ∈ Z then ‖H.term Z‖ else 0)
            (fun y' _ => ite_nonneg (norm_nonneg _) le_rfl) hxb)
          simp [hxZ]
        · exact Finset.sum_nonneg fun y' _ => ite_nonneg (norm_nonneg _) le_rfl
    _ = ∑ y' ∈ ball, ∑ Z with y' ∈ Z, ‖H.term Z‖ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
    _ ≤ ∑ _y' ∈ ball, b := Finset.sum_le_sum fun y' _ => H.strength y'
    _ = #ball * b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ρ + 1) ^ 2 * b := by
        refine mul_le_mul_of_nonneg_right ?_ hb
        have := Site.card_ball_le y ρ
        exact_mod_cast this
    _ = b * (2 * ρ + 1) ^ 2 := mul_comm _ _

/-- At most `3 (2ρ + 1)²` Pauli matrices sit within `ρ` of a site. -/
theorem sum_one_pauli_le (y : Site L) (ρ : ℕ) :
    ∑ k : Site L × Fin 3 with Site.dist k.1 y ≤ ρ, (1 : ℝ) ≤ 3 * (2 * ρ + 1) ^ 2 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : (univ.filter fun k : Site L × Fin 3 => Site.dist k.1 y ≤ ρ) =
      (univ.filter fun x : Site L => Site.dist y x ≤ ρ) ×ˢ univ := by
    ext k
    simp [Site.dist_comm]
  rw [h, card_product, card_univ, Fintype.card_fin]
  have := Site.card_ball_le y ρ
  have h2 : ((#(univ.filter fun x : Site L => Site.dist y x ≤ ρ) : ℕ) : ℝ) ≤ (2 * ρ + 1) ^ 2 := by
    exact_mod_cast this
  push_cast
  linarith

variable {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L} {N₀ : ℕ}

/-- At most `N₀ (2ρ + 1)²` registers of a set sit within `ρ` of a site. -/
theorem card_filter_le (hN : ∀ x, #{w | pos w = x} ≤ N₀) (S : Finset W) (y : Site L) (ρ : ℕ) :
    #(S.filter fun w => Site.dist y (pos w) ≤ ρ) ≤ N₀ * (2 * ρ + 1) ^ 2 := by
  refine (card_le_card fun w hw => ?_).trans (card_near_le hN y ρ)
  obtain ⟨-, hw⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_univ w, y, mem_singleton_self y, by rwa [Site.dist_comm]⟩

theorem card_nearFlags_le (hN : ∀ x, #{w | pos w = x} ≤ N₀) (Fl : Finset W) (y : Site L) (ρ : ℕ) :
    #(nearFlags pos Fl y ρ) ≤ N₀ * (2 * ρ + 1) ^ 2 := by
  refine le_trans ?_ (card_filter_le hN Fl y ρ)
  rw [← card_map (Function.Embedding.subtype (· ∈ Fl))]
  refine card_le_card fun w hw => ?_
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
  exact mem_filter.mpr ⟨i.2, mem_nearFlags.mp hi⟩

omit [NeZero L] [DecidableEq W] in
theorem card_flags_le (hN : ∀ x, #{w | pos w = x} ≤ N₀) (Fl : Finset W) (x : Site L) :
    #{i : Fl | pos i = x} ≤ N₀ := by
  refine le_trans ?_ (hN x)
  rw [← card_map (Function.Embedding.subtype (· ∈ Fl))]
  refine card_le_card fun w hw => ?_
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

theorem sum_one_off_le (hN : ∀ x, #{w | pos w = x} ≤ N₀) (copy : Site L ↪ W) (y : Site L) (ρ : ℕ) :
    ∑ e : OffCopy copy with Site.dist (pos e.1) y ≤ ρ, (1 : ℝ) ≤ N₀ * (2 * ρ + 1) ^ 2 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : #(univ.filter fun e : OffCopy copy => Site.dist (pos e.1) y ≤ ρ) ≤ N₀ * (2 * ρ + 1) ^ 2 := by
    refine le_trans ?_ (card_filter_le hN univ y ρ)
    rw [← card_map (Function.Embedding.subtype _)]
    refine card_le_card fun w hw => ?_
    obtain ⟨e, he, rfl⟩ := mem_map.mp hw
    exact mem_filter.mpr ⟨mem_univ _, by rw [Site.dist_comm]; exact (mem_filter.mp he).2⟩
  exact_mod_cast h

omit [DecidableEq W] in
theorem card_le_sites (hN : ∀ x, #{w | pos w = x} ≤ N₀) : Fintype.card W ≤ N₀ * L ^ 2 := by
  rw [← card_univ]
  refine (card_le_mul_card_image (f := pos) univ N₀ fun x _ => ?_).trans (Nat.mul_le_mul_left _ ?_)
  · exact (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2⟩).trans (hN x)
  · refine (card_le_univ _).trans_eq ?_
    rw [Fintype.card_prod, ZMod.card, sq]

end Counting

/-! ### The parts of Lemma 8 -/

/-- The weights of the levels in Lemma 8: `8` at level zero and `e^{-c ℓ_j log ℓ_j}` above. -/
def levelWeight {L R : ℕ} (G : Scales L R) (c : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 8 else Real.exp (-c * (partRadius G j * Real.log (partRadius G j)))

theorem levelWeight_nonneg {L R : ℕ} (G : Scales L R) (c : ℝ) (j : ℕ) : 0 ≤ levelWeight G c j := by
  unfold levelWeight
  split_ifs <;> positivity

section Parts
variable {L R : ℕ} [NeZero L] {b : ℝ} (H : Interaction L 2 R b) (G : Scales L R) {c : ℝ}

/-- The parts of the energy term of the set `Z`: those of Lemma 8 at a point of `Z`, or the term itself at
level zero if it is a multiple of the identity. -/
theorem exists_termParts (hterm : ∀ (x : Site L) (X : Finset (Site L)) (h : Op (Site L) 2), x ∈ X →
      DiamLE X R → SupportedOn X h → h.IsHermitian → ∃ D, LocalizedTerm H G x h c D) (Z : Finset (Site L)) :
    ∃ (x : Site L) (D : ℕ → Op (Site L) 2), (Z.Nonempty → x ∈ Z) ∧
      ∑ j ∈ range (G.p + 1), D j = energyPart (gibbsOf H) (H.term Z) ∧ (∀ j, (D j).IsHermitian) ∧
      (∀ j ≤ G.p, SupportedOn (if Z.Nonempty ∧ H.term Z ≠ 0 then thicken {x} (partRadius G j) else ∅)
        (frame G H * D j * (frame G H)ᴴ)) ∧
      ∀ j ≤ G.p, ‖D j‖ ≤ levelWeight G c j * ‖H.term Z‖ ∧
        ‖theta (gibbsOf H) (D j)‖ ≤ levelWeight G c j * ‖H.term Z‖ := by
  obtain ⟨x, hx⟩ : ∃ x : Site L, Z.Nonempty → x ∈ Z := by
    by_cases hZ : Z.Nonempty
    · obtain ⟨x, hx⟩ := hZ
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hZ⟩
  by_cases hg : Z.Nonempty ∧ H.term Z ≠ 0
  · obtain ⟨D, hD⟩ := hterm x Z (H.term Z) (hx hg.1) (H.range Z hg.2) (H.support Z) (H.hermitian Z)
    refine ⟨x, D, hx, hD.sum_eq.symm, hD.hermitian, fun j hj => ?_, fun j hj => ?_⟩
    · rw [if_pos hg]
      exact hD.supp j hj
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [levelWeight, if_pos rfl]
        exact hD.first
      · rw [levelWeight, if_neg hj0.ne']
        exact hD.later j hj0 hj
  · have hs : SupportedOn ∅ (H.term Z) := by
      by_cases hZ : Z.Nonempty
      · have h0 : H.term Z = 0 := by
          by_contra h
          exact hg ⟨hZ, h⟩
        rw [h0]
        exact supportedOn_zero ∅
      · rw [Finset.not_nonempty_iff_eq_empty.mp hZ]
        exact H.support ∅
    obtain ⟨z, hz⟩ : ∃ z : ℂ, H.term Z = z • 1 := ⟨_, hs.eq_smul_one⟩
    have hE := energyPart_smul_one (gibbsOf H) z
    have hU : frame G H * (z • (1 : Op (Site L) 2)) * (frame G H)ᴴ = z • 1 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← star_eq_conjTranspose,
        Unitary.mul_star_self_of_mem (frame_mem_unitary G H)]
    refine ⟨x, fun j => if j = 0 then H.term Z else 0, hx, ?_, fun j => ?_, fun j _ => ?_, fun j _ => ?_⟩
    · rw [Finset.sum_ite_eq' (range (G.p + 1)) 0, if_pos (mem_range.mpr (Nat.succ_pos _)), hz, hE.1]
    · dsimp only
      split_ifs
      · exact H.hermitian Z
      · exact isHermitian_zero
    · rw [if_neg hg]
      dsimp only
      split_ifs
      · rw [hz, hU]
        exact (SupportedOn.one ∅).smul z
      · rw [Matrix.mul_zero, Matrix.zero_mul]
        exact supportedOn_zero ∅
    · dsimp only
      split_ifs with hj
      · subst hj
        rw [levelWeight, if_pos rfl]
        have ht : theta (gibbsOf H) (H.term Z) = H.term Z := by rw [hz, hE.2]
        rw [ht]
        exact ⟨by linarith [norm_nonneg (H.term Z)], by linarith [norm_nonneg (H.term Z)]⟩
      · have ht : theta (gibbsOf H) (0 : Op (Site L) 2) = 0 := by simp [theta]
        rw [ht, norm_zero]
        exact ⟨mul_nonneg (levelWeight_nonneg G c j) (norm_nonneg _),
          mul_nonneg (levelWeight_nonneg G c j) (norm_nonneg _)⟩

end Parts

/-! ### The three groups of hypotheses of Section 6.3 -/

section Structures
variable {L R : ℕ} [NeZero L] {b : ℝ} {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ}
  (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r) (copy : Site L ↪ W)
  (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank) {T : ℕ} {Λ : ℝ} {N₀ : ℕ} {c : ℝ}

/-- **The hypotheses (K)** for the parts of the energy terms. -/
theorem energyTerms (hpos : ∀ x, pos (copy x) = x) (hT : 𝒮.rounds.length ≤ T) (hΛ : 0 < Λ)
    (hN : ∀ x, #{w | pos w = x} ≤ N₀)
    (hinf : LocalInfluence (fun i : Fl => pos i) Λ
      ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H)))
    (x : Finset (Site L) → Site L) (D : Finset (Site L) → ℕ → Op (Site L) 2)
    (hD : ∀ Z, (Z.Nonempty → x Z ∈ Z) ∧
      ∑ j ∈ range (G.p + 1), D Z j = energyPart (gibbsOf H) (H.term Z) ∧ (∀ j, (D Z j).IsHermitian) ∧
      (∀ j ≤ G.p, SupportedOn (if Z.Nonempty ∧ H.term Z ≠ 0 then thicken {x Z} (partRadius G j) else ∅)
        (frame G H * D Z j * (frame G H)ᴴ)) ∧
      ∀ j ≤ G.p, ‖D Z j‖ ≤ levelWeight G c j * ‖H.term Z‖ ∧
        ‖theta (gibbsOf H) (D Z j)‖ ≤ levelWeight G c j * ‖H.term Z‖) :
    EnergyTerms (gibbsOf H) (instrumentMeasurement G H 𝒮 copy hcopy) (fullCircuit G H 𝒮 copy) (labOf copy Fl)
      (fun t : Finset (Site L) × Fin (G.p + 1) => D t.1 t.2)
      (fun t => if t.1.Nonempty ∧ H.term t.1 ≠ 0 then nearFlags pos Fl (x t.1) (partRadius G t.2 + T * r)
        else ∅)
      (fun t => levelWeight G c t.2 * ‖H.term t.1‖)
      (∑ j : Fin (G.p + 1), levelWeight G c j * (b * (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 1) ^ 2 *
        Real.exp (boundaryConst Λ N₀ (Fintype.card (Fin 2)) *
          (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 2)))) where
  sum_eq := by
    show (Gibbs.Energy.ofHermitian H.energy (energy_isHermitian H)).mat = _
    rw [Gibbs.Energy.ofHermitian_mat, ← sum_energyPart_term H, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Z _ => ?_
    exact ((Fin.sum_univ_eq_sum_range (fun j => D Z j) (G.p + 1)).trans (hD Z).2.1).symm
  hermitian t := (hD t.1).2.2.1 t.2
  blind t := by
    have hs := (hD t.1).2.2.2.1 t.2 (Nat.lt_succ_iff.mp t.2.isLt)
    by_cases hg : t.1.Nonempty ∧ H.term t.1 ≠ 0
    · rw [if_pos hg] at hs ⊢
      exact blind_kron_one G H 𝒮 copy hpos hT hs
    · rw [if_neg hg] at hs ⊢
      exact blind_kron_one_of_support G H 𝒮 copy hpos hT hs fun i ⟨y, hy, _⟩ => absurd hy (notMem_empty y)
  norm_le t := ((hD t.1).2.2.2.2 t.2 (Nat.lt_succ_iff.mp t.2.isLt)).1
  theta_le t := ((hD t.1).2.2.2.2 t.2 (Nat.lt_succ_iff.mp t.2.isLt)).2
  sum_le f := by
    have hπ := hinf.weight_pos
    set π := (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H)
    have hNf := card_flags_le hN Fl
    have key : ∀ j : Fin (G.p + 1), ∑ Z, levelWeight G c j * ‖H.term Z‖ *
        condVar π (if Z.Nonempty ∧ H.term Z ≠ 0 then nearFlags pos Fl (x Z) (partRadius G j + T * r)
          else ∅) f ≤
          levelWeight G c j * (b * (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 1) ^ 2 *
            Real.exp (boundaryConst Λ N₀ (Fintype.card (Fin 2)) *
              (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 2)) * ∑ i, condVar π {i} f) := by
      intro j
      have hw := sum_weighted_condVar_le hinf hΛ hNf (τ := Finset (Site L))
        (fun Z => if Z.Nonempty ∧ H.term Z ≠ 0 then ‖H.term Z‖ else 0)
        (fun Z => ite_nonneg (norm_nonneg _) le_rfl) x
        (fun Z => nearFlags pos Fl (x Z) (partRadius G j + T * r)) (partRadius G j + T * r)
        (fun Z i hi => mem_nearFlags.mp hi) (fun i => sum_term_le H x (fun Z hZ => (hD Z).1 hZ) (pos i) _) f
      calc ∑ Z, levelWeight G c j * ‖H.term Z‖ *
            condVar π (if Z.Nonempty ∧ H.term Z ≠ 0 then nearFlags pos Fl (x Z) (partRadius G j + T * r)
              else ∅) f =
          levelWeight G c j * ∑ Z, (if Z.Nonempty ∧ H.term Z ≠ 0 then ‖H.term Z‖ else 0) *
            condVar π (nearFlags pos Fl (x Z) (partRadius G j + T * r)) f := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Z _ => ?_
            by_cases hg : Z.Nonempty ∧ H.term Z ≠ 0
            · simp only [if_pos hg]
              ring
            · simp only [if_neg hg, condVar_empty hπ, mul_zero, zero_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hw (levelWeight_nonneg G c j)
    calc ∑ t : Finset (Site L) × Fin (G.p + 1), levelWeight G c t.2 * ‖H.term t.1‖ *
          condVar π (if t.1.Nonempty ∧ H.term t.1 ≠ 0 then nearFlags pos Fl (x t.1) (partRadius G t.2 + T * r)
            else ∅) f =
        ∑ j : Fin (G.p + 1), ∑ Z, levelWeight G c j * ‖H.term Z‖ *
          condVar π (if Z.Nonempty ∧ H.term Z ≠ 0 then nearFlags pos Fl (x Z) (partRadius G j + T * r)
            else ∅) f := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ => key j
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring

/-- **The hypotheses (A)** for the parts of the filtered Pauli jumps. -/
theorem jumpParts (hpos : ∀ x, pos (copy x) = x) (hT : 𝒮.rounds.length ≤ T) (hΛ : 0 < Λ)
    (hN : ∀ x, #{w | pos w = x} ≤ N₀)
    (hinf : LocalInfluence (fun i : Fl => pos i) Λ
      ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H)))
    (Dj : Site L × Fin 3 → ℕ → ℝ → Op (Site L) 2) (hDj : ∀ k, LocalizedJump H G k.1 (pauliAt k) c (Dj k)) :
    JumpParts (gibbsOf H) (instrumentMeasurement G H 𝒮 copy hcopy) (fullCircuit G H 𝒮 copy) (labOf copy Fl)
      (fun k : Site L × Fin 3 => pauliAt k) (fun k (j : Fin (G.p + 1)) v => Dj k j v)
      (fun k j => nearFlags pos Fl k.1 (partRadius G j + T * r)) (fun j => levelWeight G c j)
      (fun j => 3 * (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 1) ^ 2 *
        Real.exp (boundaryConst Λ N₀ (Fintype.card (Fin 2)) *
          (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 2))) where
  sum_eq k v := ((hDj k).sum_eq v).trans (Fin.sum_univ_eq_sum_range (fun j => Dj k j v) (G.p + 1)).symm
  blind k j v := blind_kron_one G H 𝒮 copy hpos hT ((hDj k).supp j (Nat.lt_succ_iff.mp j.isLt) v)
  bound k j := by
    show FilterBound _ (Dj k (j : ℕ)) _
    by_cases hj : (j : ℕ) = 0
    · rw [levelWeight, if_pos hj]
      have e : Dj k (j : ℕ) = Dj k 0 := by rw [hj]
      rw [e]
      exact (hDj k).first
    · rw [levelWeight, if_neg hj]
      exact (hDj k).later j (Nat.one_le_iff_ne_zero.mpr hj) (Nat.lt_succ_iff.mp j.isLt)
  sum_le j f := by
    have hw := sum_weighted_condVar_le hinf hΛ (card_flags_le hN Fl) (τ := Site L × Fin 3) (fun _ => 1)
      (fun _ => zero_le_one) (fun k => k.1) (fun k => nearFlags pos Fl k.1 (partRadius G j + T * r))
      (partRadius G j + T * r) (fun k i hi => mem_nearFlags.mp hi) (fun i => sum_one_pauli_le (pos i) _) f
    simp only [one_mul] at hw
    exact hw

/-- **The hypotheses (R)** for the blank registers. -/
theorem blankParts (hT : 𝒮.rounds.length ≤ T) (hΛ : 0 < Λ) (hN : ∀ x, #{w | pos w = x} ≤ N₀)
    (hinf : LocalInfluence (fun i : Fl => pos i) Λ
      ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H))) :
    BlankParts (gibbsOf H) (instrumentMeasurement G H 𝒮 copy hcopy) (fullCircuit G H 𝒮 copy) (labOf copy Fl)
      (fun e : OffCopy copy => nearFlags pos Fl (pos e) (T * r)) (N₀ * (2 * (T * r) + 1) ^ 2) (Λ + Real.log 2)
      (N₀ * (2 * ((T * r : ℕ) : ℝ) + 1) ^ 2 *
        Real.exp (boundaryConst Λ N₀ (Fintype.card (Fin 2)) * (2 * ((T * r : ℕ) : ℝ) + 2))) where
  blind_proj e := blind_one_kron G H 𝒮 copy hT (supportedOn_bitProj e)
  blind_flip e := blind_one_kron G H 𝒮 copy hT (supportedOn_bitFlip e)
  card_le e := card_nearFlags_le hN Fl (pos e) (T * r)
  sum_le f := by
    have hw := sum_weighted_condVar_le hinf hΛ (card_flags_le hN Fl) (τ := OffCopy copy) (fun _ => 1)
      (fun _ => zero_le_one) (fun e => pos e.1) (fun e => nearFlags pos Fl (pos e) (T * r)) (T * r)
      (fun e i hi => mem_nearFlags.mp hi) (fun i => sum_one_off_le hN copy (pos i) _) f
    simp only [one_mul] at hw
    exact hw
  cond_ge i z a := hinf.exp_le_heatBath i z a

end Structures

/-! ### Numbers -/

theorem sq_mul_exp_le {C ℓ u : ℝ} (hℓ : 0 ≤ ℓ) (hu : 0 ≤ u) :
    (2 * (ℓ + u) + 1) ^ 2 * Real.exp (C * (2 * (ℓ + u) + 2)) ≤
      2 * Real.exp ((C + 1) * (2 * u + 2)) * Real.exp (2 * (C + 1) * ℓ) := by
  set x := 2 * (ℓ + u) + 1 with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : x ^ 2 ≤ 2 * Real.exp x := by linarith [Real.quadratic_le_exp_of_nonneg hx0]
  have h2 : Real.exp x ≤ Real.exp (2 * (ℓ + u) + 2) := Real.exp_le_exp.mpr (by linarith)
  calc x ^ 2 * Real.exp (C * (2 * (ℓ + u) + 2)) ≤
        2 * Real.exp (2 * (ℓ + u) + 2) * Real.exp (C * (2 * (ℓ + u) + 2)) :=
        mul_le_mul_of_nonneg_right (h1.trans (by linarith)) (Real.exp_pos _).le
    _ = 2 * Real.exp ((C + 1) * (2 * u + 2)) * Real.exp (2 * (C + 1) * ℓ) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- The sum over the levels, with the cost `Q e^{C' ℓ_j}` of a level. -/
theorem levelSum_le {L R : ℕ} (G : Scales L R) {c C' Q K : ℝ} (hQ : 0 ≤ Q)
    (hK : ∑ j ∈ range (G.p + 1), Real.exp (C' * partRadius G j) *
      Real.exp (-c * (partRadius G j * Real.log (partRadius G j))) ≤ K)
    (F : ℕ → ℝ) (hF : ∀ j, F j ≤ Q * Real.exp (C' * partRadius G j)) :
    ∑ j : Fin (G.p + 1), levelWeight G c j * F j ≤ Q * (8 * Real.exp (C' * partRadius G 0) + K) := by
  set g : ℕ → ℝ := fun j => Real.exp (C' * partRadius G j) *
    Real.exp (-c * (partRadius G j * Real.log (partRadius G j))) with hg
  have h1 : ∀ j : Fin (G.p + 1), levelWeight G c j * F j ≤
      Q * ((if (j : ℕ) = 0 then 8 * Real.exp (C' * partRadius G 0) else 0) + g j) := by
    intro j
    refine (mul_le_mul_of_nonneg_left (hF j) (levelWeight_nonneg G c j)).trans ?_
    by_cases hj : (j : ℕ) = 0
    · rw [levelWeight, if_pos hj, if_pos hj, hj]
      have hg0 : 0 ≤ g 0 := by rw [hg]; positivity
      nlinarith [mul_nonneg hQ hg0]
    · rw [levelWeight, if_neg hj, if_neg hj, zero_add, hg]
      dsimp only
      apply le_of_eq
      ring
  calc ∑ j : Fin (G.p + 1), levelWeight G c j * F j ≤
        ∑ j : Fin (G.p + 1), Q * ((if (j : ℕ) = 0 then 8 * Real.exp (C' * partRadius G 0) else 0) + g j) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = Q * (8 * Real.exp (C' * partRadius G 0) + ∑ j : Fin (G.p + 1), g j) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 2
        simp
    _ ≤ Q * (8 * Real.exp (C' * partRadius G 0) + K) := by
        refine mul_le_mul_of_nonneg_left ?_ hQ
        have := (Fin.sum_univ_eq_sum_range g (G.p + 1)).trans_le hK
        linarith

/-- The radius of level zero is bounded by the lengths. -/
theorem partRadius_zero_le {L R : ℕ} (G : Scales L R) {M s : ℕ} (hM : G.M = M) (hs : G.s ≤ s) :
    partRadius G 0 ≤ 2600 * (M * s) := by
  have h := G.side_lt (Nat.zero_le G.p)
  rw [G.len_zero, hM] at h
  rw [partRadius]
  have : G.side 0 ≤ M * s := h.le.trans (Nat.mul_le_mul_left M hs)
  omega

/-- The constant of the comparison as a power of the volume. -/
theorem final_le {n t NI NE GK GKb S Sb GR N' Λ₀ : ℝ} {N₀ : ℕ} (hn : 1 ≤ n) (ht : 0 ≤ t) (hNI : NI ≤ N₀ * n)
    (hNE0 : 0 ≤ NE) (hNE : NE ≤ N₀ * n) (hGK0 : 0 ≤ GK) (hGK : GK ≤ GKb) (hS0 : 0 ≤ S) (hS : S ≤ Sb)
    (hGR : 0 ≤ GR) (hN' : 0 ≤ N') (hΛ₀ : 0 ≤ Λ₀) :
    NI * ((1 + 4 * t * (3 * n)) * (4 * GK + (2 * (N' * Λ₀ + Real.log (2 * NE + 1)) + 4) * GR) +
        4 * t * S ^ 2) ≤
      N₀ * (12 * ((4 * GKb + (2 * (N' * Λ₀) + 4) * GR + 2 * GR * Real.log (N₀ + 1)) / Real.log 2 + 2 * GR) +
        4 * Sb ^ 2 / Real.log 2) * n ^ 2 * (1 + t) * Real.log (2 * n) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set ℓ₂ := Real.log (2 * n) with hℓ₂
  have hℓ : Real.log 2 ≤ ℓ₂ := Real.log_le_log two_pos (by linarith)
  have hℓ0 : 0 < ℓ₂ := hl2.trans_le hℓ
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hlogN : 0 ≤ Real.log (N₀ + 1) := Real.log_nonneg (by linarith)
  have hlogE : Real.log (2 * NE + 1) ≤ Real.log (N₀ + 1) + ℓ₂ := by
    rw [hℓ₂, ← Real.log_mul (by linarith) (by linarith)]
    refine Real.log_le_log (by linarith) ?_
    nlinarith
  have hlogE0 : 0 ≤ Real.log (2 * NE + 1) := Real.log_nonneg (by linarith)
  have hGKb : 0 ≤ GKb := hGK0.trans hGK
  have hNΛ : 0 ≤ N' * Λ₀ := mul_nonneg hN' hΛ₀
  set X₀ := 4 * GKb + (2 * (N' * Λ₀) + 4) * GR with hX₀
  set P := (X₀ + 2 * GR * Real.log (N₀ + 1)) / Real.log 2 + 2 * GR with hP
  have hX₀0 : 0 ≤ X₀ := add_nonneg (by linarith) (mul_nonneg (by linarith) hGR)
  have hX₁ : 0 ≤ X₀ + 2 * GR * Real.log (N₀ + 1) := add_nonneg hX₀0 (mul_nonneg (by linarith) hlogN)
  have hB0 : 0 ≤ 4 * GK + (2 * (N' * Λ₀ + Real.log (2 * NE + 1)) + 4) * GR :=
    add_nonneg (by linarith) (mul_nonneg (by linarith) hGR)
  have hB : 4 * GK + (2 * (N' * Λ₀ + Real.log (2 * NE + 1)) + 4) * GR ≤ P * ℓ₂ := by
    have h1 : 4 * GK + (2 * (N' * Λ₀ + Real.log (2 * NE + 1)) + 4) * GR ≤
        X₀ + 2 * GR * Real.log (N₀ + 1) + 2 * GR * ℓ₂ := by
      have h3 : Real.log (2 * NE + 1) * GR ≤ (Real.log (N₀ + 1) + ℓ₂) * GR :=
        mul_le_mul_of_nonneg_right hlogE hGR
      rw [hX₀]
      linarith
    have h2 : X₀ + 2 * GR * Real.log (N₀ + 1) ≤ (X₀ + 2 * GR * Real.log (N₀ + 1)) / Real.log 2 * ℓ₂ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hℓ hX₁
    calc _ ≤ X₀ + 2 * GR * Real.log (N₀ + 1) + 2 * GR * ℓ₂ := h1
      _ ≤ (X₀ + 2 * GR * Real.log (N₀ + 1)) / Real.log 2 * ℓ₂ + 2 * GR * ℓ₂ := by linarith
      _ = P * ℓ₂ := by rw [hP]; ring
  have hP0 : 0 ≤ P := add_nonneg (div_nonneg hX₁ hl2.le) (by linarith)
  have hT : 1 + 4 * t * (3 * n) ≤ 12 * n * (1 + t) := by nlinarith
  have hS2 : 4 * t * S ^ 2 ≤ 4 * Sb ^ 2 / Real.log 2 * (n * (1 + t) * ℓ₂) := by
    have h1 : S ^ 2 ≤ Sb ^ 2 := pow_le_pow_left₀ hS0 hS 2
    have h2 : 1 ≤ n * ℓ₂ / Real.log 2 := by
      rw [le_div_iff₀ hl2, one_mul]
      nlinarith
    have h3 : 0 ≤ 4 * (1 + t) * Sb ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    calc 4 * t * S ^ 2 ≤ 4 * (1 + t) * Sb ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h1 ht, sq_nonneg Sb]
      _ ≤ 4 * (1 + t) * Sb ^ 2 * (n * ℓ₂ / Real.log 2) := le_mul_of_one_le_right h3 h2
      _ = 4 * Sb ^ 2 / Real.log 2 * (n * (1 + t) * ℓ₂) := by ring
  have hinner : (1 + 4 * t * (3 * n)) * (4 * GK + (2 * (N' * Λ₀ + Real.log (2 * NE + 1)) + 4) * GR) +
      4 * t * S ^ 2 ≤ (12 * P + 4 * Sb ^ 2 / Real.log 2) * (n * (1 + t) * ℓ₂) := by
    have h1 : (1 + 4 * t * (3 * n)) * (4 * GK + (2 * (N' * Λ₀ + Real.log (2 * NE + 1)) + 4) * GR) ≤
        12 * n * (1 + t) * (P * ℓ₂) :=
      mul_le_mul hT hB hB0 (by nlinarith)
    have e : (12 * P + 4 * Sb ^ 2 / Real.log 2) * (n * (1 + t) * ℓ₂) =
        12 * n * (1 + t) * (P * ℓ₂) + 4 * Sb ^ 2 / Real.log 2 * (n * (1 + t) * ℓ₂) := by ring
    linarith
  have hinner0 : 0 ≤ (1 + 4 * t * (3 * n)) * (4 * GK + (2 * (N' * Λ₀ + Real.log (2 * NE + 1)) + 4) * GR) +
      4 * t * S ^ 2 :=
    add_nonneg (mul_nonneg (by nlinarith) hB0) (mul_nonneg (by linarith) (sq_nonneg _))
  calc _ ≤ (N₀ * n) * ((12 * P + 4 * Sb ^ 2 / Real.log 2) * (n * (1 + t) * ℓ₂)) :=
        mul_le_mul hNI hinner hinner0 (mul_nonneg hN0 (by linarith))
    _ = _ := by ring

end InstrumentComparison

/-- The comparison (16) is monotone in the constant. -/
theorem Measurement.Comparison.mono {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {I 𝒜 : Type*}
    [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] {ℳ : Measurement ι I 𝒜} {D : Gibbs.Energy ι}
    {Q : Gibbs.Generator ι} {A A' : ℝ} (h : ℳ.Comparison D Q A) (hA : A ≤ A') : ℳ.Comparison D Q A' :=
  fun f hf => (h f hf).trans (mul_le_mul_of_nonneg_right hA (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ => LocalForms.condVar_nonneg (fun z => ℳ.law_nonneg D z) {i} f)))

open InstrumentComparison

/-! ### The constants -/

namespace InstrumentComparison

/-- The cost `e^{(C + 1)(2 T r + 2)}` of the cone of the dilation, with `C` the constant of Lemma 6. -/
def coneCost (Λ : ℝ) (N₀ T r : ℕ) : ℝ :=
  Real.exp ((boundaryConst Λ N₀ (Fintype.card (Fin 2)) + 1) * (2 * ((T * r : ℕ) : ℝ) + 2))

/-- The cost of the level zero of Lemma 8, whose radius is at most `2600 M s`. -/
def levelZeroCost (Λ : ℝ) (N₀ M s : ℕ) : ℝ :=
  Real.exp (2 * (boundaryConst Λ N₀ (Fintype.card (Fin 2)) + 1) * ((2600 * (M * s) : ℕ) : ℝ))

/-- The constant `G_R` of the blank registers. -/
def blankConst (Λ : ℝ) (N₀ T r : ℕ) : ℝ :=
  N₀ * (2 * ((T * r : ℕ) : ℝ) + 1) ^ 2 *
    Real.exp (boundaryConst Λ N₀ (Fintype.card (Fin 2)) * (2 * ((T * r : ℕ) : ℝ) + 2))

/-- The bound for the constant `G_K` of the energy terms. -/
def termConst (b Λ : ℝ) (s N₀ T r M : ℕ) (K : ℝ) : ℝ :=
  max b 0 * (2 * coneCost Λ N₀ T r) * (8 * levelZeroCost Λ N₀ M s + max K 0)

/-- The bound for `∑_ℓ η_ℓ √G_ℓ` of the jumps. -/
def jumpConst (Λ : ℝ) (s N₀ T r M : ℕ) (K : ℝ) : ℝ :=
  3 * (2 * coneCost Λ N₀ T r) * (8 * levelZeroCost Λ N₀ M s + max K 0)

/-- **The constant of Proposition 1 for a local instrument.** `K₁` and `K₂` bound the sums over the levels of
Lemma 8 for the energy terms and for the jumps. -/
def compConst (b Λ : ℝ) (s N₀ T r M : ℕ) (K₁ K₂ : ℝ) : ℝ :=
  N₀ * (12 * ((4 * termConst b Λ s N₀ T r M K₁ +
    (2 * (((N₀ * (2 * (T * r) + 1) ^ 2 : ℕ) : ℝ) * (Λ + Real.log 2)) + 4) * blankConst Λ N₀ T r +
      2 * blankConst Λ N₀ T r * Real.log (N₀ + 1)) / Real.log 2 + 2 * blankConst Λ N₀ T r) +
    4 * jumpConst Λ s N₀ T r M K₂ ^ 2 / Real.log 2)

theorem coneCost_pos (Λ : ℝ) (N₀ T r : ℕ) : 0 < coneCost Λ N₀ T r := Real.exp_pos _

theorem levelZeroCost_pos (Λ : ℝ) (N₀ M s : ℕ) : 0 < levelZeroCost Λ N₀ M s := Real.exp_pos _

theorem blankConst_nonneg (Λ : ℝ) (N₀ T r : ℕ) : 0 ≤ blankConst Λ N₀ T r := by
  unfold blankConst
  positivity

theorem termConst_nonneg (b Λ : ℝ) (s N₀ T r M : ℕ) (K : ℝ) : 0 ≤ termConst b Λ s N₀ T r M K := by
  have h1 := coneCost_pos Λ N₀ T r
  have h2 := levelZeroCost_pos Λ N₀ M s
  unfold termConst
  exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (add_nonneg (by linarith) (le_max_right _ _))

theorem jumpConst_nonneg (Λ : ℝ) (s N₀ T r M : ℕ) (K : ℝ) : 0 ≤ jumpConst Λ s N₀ T r M K := by
  have h1 := coneCost_pos Λ N₀ T r
  have h2 := levelZeroCost_pos Λ N₀ M s
  unfold jumpConst
  exact mul_nonneg (by linarith) (add_nonneg (by linarith) (le_max_right _ _))

theorem compConst_nonneg (b Λ : ℝ) (s N₀ T r M : ℕ) (K₁ K₂ : ℝ) (hΛ : 0 ≤ Λ) :
    0 ≤ compConst b Λ s N₀ T r M K₁ K₂ := by
  have h1 := termConst_nonneg b Λ s N₀ T r M K₁
  have h2 := blankConst_nonneg Λ N₀ T r
  have h3 := jumpConst_nonneg Λ s N₀ T r M K₂
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 : 0 ≤ Real.log ((N₀ : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)])
  unfold compConst
  positivity

/-! ### The sums over the levels -/

/-- The weighted sum over the levels of the constants of the energy terms. -/
theorem termLevels_le {L R : ℕ} (G : Scales L R) {M s : ℕ} (hM : G.M = M) (hs : G.s ≤ s) {b Λ c K : ℝ}
    (N₀ T r : ℕ) (hb : 0 ≤ b) (hΛ : 0 ≤ Λ)
    (hK : ∑ j ∈ range (G.p + 1), Real.exp (2 * (boundaryConst Λ N₀ (Fintype.card (Fin 2)) + 1) *
      partRadius G j) * Real.exp (-c * (partRadius G j * Real.log (partRadius G j))) ≤ K) :
    ∑ j : Fin (G.p + 1), levelWeight G c j * (b * (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (boundaryConst Λ N₀ (Fintype.card (Fin 2)) * (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 2))) ≤
        termConst b Λ s N₀ T r M K := by
  set CB := boundaryConst Λ N₀ (Fintype.card (Fin 2)) with hCB
  have hCB0 : 0 ≤ CB := boundaryConst_nonneg hΛ N₀ _
  have hu0 : (0 : ℝ) ≤ ((T * r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc := coneCost_pos Λ N₀ T r
  have hF : ∀ j, b * (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (CB * (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 2)) ≤
        b * (2 * coneCost Λ N₀ T r) * Real.exp (2 * (CB + 1) * partRadius G j) := fun j => by
    have h2 := sq_mul_exp_le (C := CB) (Nat.cast_nonneg (partRadius G j)) hu0
    have e : ((partRadius G j + T * r : ℕ) : ℝ) = (partRadius G j : ℝ) + ((T * r : ℕ) : ℝ) := by
      push_cast; ring
    rw [e]
    calc b * (2 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + 1) ^ 2 *
          Real.exp (CB * (2 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + 2)) =
        b * ((2 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + 1) ^ 2 *
          Real.exp (CB * (2 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + 2))) := by ring
      _ ≤ b * (2 * Real.exp ((CB + 1) * (2 * ((T * r : ℕ) : ℝ) + 2)) *
          Real.exp (2 * (CB + 1) * partRadius G j)) := mul_le_mul_of_nonneg_left h2 hb
      _ = b * (2 * coneCost Λ N₀ T r) * Real.exp (2 * (CB + 1) * partRadius G j) := by
          rw [coneCost, ← hCB]
          ring
  have h1 := levelSum_le G (c := c) (Q := b * (2 * coneCost Λ N₀ T r)) (mul_nonneg hb (by linarith)) hK _ hF
  refine h1.trans ?_
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun j _ => by positivity) hK
  have he0 : Real.exp (2 * (CB + 1) * partRadius G 0) ≤ levelZeroCost Λ N₀ M s := by
    rw [levelZeroCost, ← hCB]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact_mod_cast partRadius_zero_le G hM hs
  rw [termConst]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    (by linarith [le_max_left K 0]) (add_nonneg (by positivity) hK0)
    (mul_nonneg (le_max_right _ _) (by linarith))

/-- The weighted sum over the levels of the square roots of the constants of the jumps. -/
theorem jumpLevels_le {L R : ℕ} (G : Scales L R) {M s : ℕ} (hM : G.M = M) (hs : G.s ≤ s) {Λ c K : ℝ}
    (N₀ T r : ℕ) (hΛ : 0 ≤ Λ)
    (hK : ∑ j ∈ range (G.p + 1), Real.exp (2 * (boundaryConst Λ N₀ (Fintype.card (Fin 2)) + 1) *
      partRadius G j) * Real.exp (-c * (partRadius G j * Real.log (partRadius G j))) ≤ K) :
    ∑ j : Fin (G.p + 1), levelWeight G c j * √(3 * (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (boundaryConst Λ N₀ (Fintype.card (Fin 2)) * (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 2))) ≤
        jumpConst Λ s N₀ T r M K := by
  set CB := boundaryConst Λ N₀ (Fintype.card (Fin 2)) with hCB
  have hCB0 : 0 ≤ CB := boundaryConst_nonneg hΛ N₀ _
  have hu0 : (0 : ℝ) ≤ ((T * r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc := coneCost_pos Λ N₀ T r
  have hF : ∀ j, √(3 * (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (CB * (2 * ((partRadius G j + T * r : ℕ) : ℝ) + 2))) ≤
        3 * (2 * coneCost Λ N₀ T r) * Real.exp (2 * (CB + 1) * partRadius G j) := fun j => by
    have h2 := sq_mul_exp_le (C := CB) (Nat.cast_nonneg (partRadius G j)) hu0
    have e : ((partRadius G j + T * r : ℕ) : ℝ) = (partRadius G j : ℝ) + ((T * r : ℕ) : ℝ) := by
      push_cast; ring
    rw [e]
    obtain ⟨y, hy⟩ : ∃ y, y = (2 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + 1) ^ 2 *
        Real.exp (CB * (2 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + 2)) := ⟨_, rfl⟩
    have hy1 : 1 ≤ y := by
      have hℓ := (Nat.cast_nonneg (partRadius G j) : (0 : ℝ) ≤ _)
      have h3 : (1 : ℝ) ≤ (2 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + 1) ^ 2 :=
        one_le_pow₀ (by linarith)
      have h4 : 1 ≤ Real.exp (CB * (2 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + 2)) :=
        Real.one_le_exp (mul_nonneg hCB0 (by linarith))
      rw [hy]
      nlinarith
    have h2' : y ≤ 2 * Real.exp ((CB + 1) * (2 * ((T * r : ℕ) : ℝ) + 2)) *
        Real.exp (2 * (CB + 1) * partRadius G j) := hy ▸ h2
    rw [mul_assoc, ← hy]
    calc √(3 * y) ≤ 3 * y := by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith
      _ ≤ 3 * (2 * Real.exp ((CB + 1) * (2 * ((T * r : ℕ) : ℝ) + 2)) *
          Real.exp (2 * (CB + 1) * partRadius G j)) :=
          mul_le_mul_of_nonneg_left h2' (by norm_num)
      _ = 3 * (2 * coneCost Λ N₀ T r) * Real.exp (2 * (CB + 1) * partRadius G j) := by
          rw [coneCost, ← hCB]
          ring
  have h1 := levelSum_le G (c := c) (Q := 3 * (2 * coneCost Λ N₀ T r)) (by linarith) hK _ hF
  refine h1.trans ?_
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun j _ => by positivity) hK
  have he0 : Real.exp (2 * (CB + 1) * partRadius G 0) ≤ levelZeroCost Λ N₀ M s := by
    rw [levelZeroCost, ← hCB]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact_mod_cast partRadius_zero_le G hM hs
  rw [jumpConst]
  exact mul_le_mul_of_nonneg_left (by linarith [le_max_left K 0]) (by linarith)

/-! ### The comparison for fixed parts -/

section Core
variable {L R : ℕ} [NeZero L] {b : ℝ} {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ}

/-- The sizes of the label, of the jumps and of the blank registers. -/
theorem card_bounds (copy : Site L ↪ W) {N₀ : ℕ} (hN : ∀ x, #{w | pos w = x} ≤ N₀) :
    (Fintype.card Fl : ℝ) ≤ N₀ * (L : ℝ) ^ 2 ∧ (Fintype.card (OffCopy copy) : ℝ) ≤ N₀ * (L : ℝ) ^ 2 ∧
      (Fintype.card (Site L × Fin 3) : ℝ) = 3 * (L : ℝ) ^ 2 := by
  have hW : (Fintype.card W : ℝ) ≤ N₀ * (L : ℝ) ^ 2 := by exact_mod_cast card_le_sites (L := L) hN
  refine ⟨le_trans (by exact_mod_cast Fintype.card_subtype_le _) hW,
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hW, ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  push_cast
  ring

/-- **The comparison (16)** for the measurement of a local instrument, given the parts of Lemma 8 and the
bounds of the sums over the levels. -/
theorem comparison_of_parts (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r)
    (copy : Site L ↪ W) (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank) {M s N₀ T : ℕ}
    {Λ c₁ c₂ K₁ K₂ : ℝ} (hΛ : 0 < Λ) (hM : G.M = M) (hs : G.s ≤ s) (hpos : ∀ x, pos (copy x) = x)
    (hT : 𝒮.rounds.length ≤ T) (hN : ∀ x, #{w | pos w = x} ≤ N₀)
    (hinf : LocalInfluence (fun i : Fl => pos i) Λ
      ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H)))
    (hterm : ∀ (x : Site L) (X : Finset (Site L)) (h : Op (Site L) 2), x ∈ X → DiamLE X R → SupportedOn X h →
      h.IsHermitian → ∃ D, LocalizedTerm H G x h c₁ D)
    (hjump : ∀ p : Site L × Fin 3, ∃ D, LocalizedJump H G p.1 (pauliAt p) c₂ D)
    (hK₁ : ∑ j ∈ range (G.p + 1), Real.exp (2 * (boundaryConst Λ N₀ (Fintype.card (Fin 2)) + 1) *
      partRadius G j) * Real.exp (-c₁ * (partRadius G j * Real.log (partRadius G j))) ≤ K₁)
    (hK₂ : ∑ j ∈ range (G.p + 1), Real.exp (2 * (boundaryConst Λ N₀ (Fintype.card (Fin 2)) + 1) *
      partRadius G j) * Real.exp (-c₂ * (partRadius G j * Real.log (partRadius G j))) ≤ K₂)
    {t : ℝ} (ht : 0 ≤ t) :
    (instrumentMeasurement G H 𝒮 copy hcopy).Comparison (gibbsOf H) (heis H.energy (energy_isHermitian H) t)
      (compConst b Λ s N₀ T r M K₁ K₂ * ((L : ℝ) ^ 2) ^ 2 * (1 + t) * Real.log (2 * (L : ℝ) ^ 2)) := by
  have hb : 0 ≤ b := Restoration.strength_nonneg H
  choose x D hD using exists_termParts H G (c := c₁) hterm
  choose Dj hDj using hjump
  have hK := energyTerms G H 𝒮 copy hcopy hpos hT hΛ hN hinf x D hD
  have hA := jumpParts G H 𝒮 copy hcopy hpos hT hΛ hN hinf Dj hDj
  have hR := blankParts G H 𝒮 copy hcopy hT hΛ hN hinf
  have hc := comparison_of_local (fullCircuit_mem_unitary G H 𝒮 copy) (readsOff_instrument G H 𝒮 copy hcopy)
    (fun k => BiasBound.pauliAt_isHermitian k) (fun k => BiasBound.pauliAt_mul_self k) hK hA
    (fun j => levelWeight_nonneg G c₂ j) (fun j => by positivity) hR
    (by linarith [Real.log_pos one_lt_two]) ht
  refine hc.mono ?_
  obtain ⟨hFl, hE, hκ⟩ := card_bounds (Fl := Fl) copy hN
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hn1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  rw [hκ]
  exact final_le hn1 ht hFl (Nat.cast_nonneg _) hE
    (Finset.sum_nonneg fun j _ => mul_nonneg (levelWeight_nonneg G c₁ j) (by positivity))
    (termLevels_le G hM hs N₀ T r hb hΛ.le hK₁)
    (Finset.sum_nonneg fun j _ => mul_nonneg (levelWeight_nonneg G c₂ j) (Real.sqrt_nonneg _))
    (jumpLevels_le G hM hs N₀ T r hΛ.le hK₂) (blankConst_nonneg Λ N₀ T r) (Nat.cast_nonneg _)
    (by linarith [Real.log_pos one_lt_two])

end Core

end InstrumentComparison

/-! ### Proposition 1 for a local instrument -/

/-- **Proposition 1 for a local instrument.** If the law of the flags has local influence, then the
measurement satisfies the comparison (16) with `A_t = Λ' n² (1 + t) log (2 n)`, `n = L²`, and its weights are
at least `e^{-Λ' n}`. The constant `Λ'` depends only on `R, M, b, Λ, s, N₀, T, r`. -/
theorem exists_instrument_comparison.{u} (R M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (b Λ : ℝ) (s N₀ T r : ℕ), 0 < Λ →
    ∃ Λ' : ℝ, 1 ≤ Λ' ∧ ∀ {L : ℕ} [NeZero L] (H : Interaction L 2 R b) (G : Scales L R), G.M = M → G.s ≤ s →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {W : Type u} [Fintype W] [DecidableEq W] {pos : W → Site L}
      {Fl : Finset W} {κ : ℝ} (𝒮 : Instrument W 2 pos Fl κ r) (copy : Site L ↪ W)
      (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank), (∀ x, pos (copy x) = x) →
      𝒮.rounds.length ≤ T → (∀ x, #{w | pos w = x} ≤ N₀) →
      LocalInfluence (fun i : Fl => pos i) Λ (𝒮.weight (inputMat G H copy)) →
        (#Fl : ℝ) ≤ Λ' * (L : ℝ) ^ 2 ∧
        (∀ z, Real.exp (-(Λ' * (L : ℝ) ^ 2)) ≤ (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) z) ∧
        ∀ t : ℝ, 0 ≤ t → (instrumentMeasurement G H 𝒮 copy hcopy).Comparison (gibbsOf H)
          (heis H.energy (energy_isHermitian H) t)
          (Λ' * ((L : ℝ) ^ 2) ^ 2 * (1 + t) * Real.log (2 * (L : ℝ) ^ 2)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hterm⟩ := exists_localizedTerm R M
  obtain ⟨C₂, c₂, hC₂, hc₂, hjump⟩ := exists_localizedJump_pauliAt R M
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun b Λ s N₀ T r hΛ => ?_⟩
  obtain ⟨K₁, hK₁⟩ := exists_sum_radius_le (2 * (boundaryConst Λ N₀ (Fintype.card (Fin 2)) + 1)) hc₁
  obtain ⟨K₂, hK₂⟩ := exists_sum_radius_le (2 * (boundaryConst Λ N₀ (Fintype.card (Fin 2)) + 1)) hc₂
  have hC := compConst_nonneg b Λ s N₀ T r M K₁ K₂ hΛ.le
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
  have hΛ₀ : 0 ≤ Λ + Real.log 2 := by linarith [Real.log_pos one_lt_two]
  refine ⟨1 + N₀ + (Λ + Real.log 2) * N₀ + compConst b Λ s N₀ T r M K₁ K₂, by nlinarith, ?_⟩
  intro L _ H G hM hs hlog W _ _ pos Fl κ 𝒮 copy hcopy hpos hT hN hinf
  have hb : 0 ≤ b := Restoration.strength_nonneg H
  have hlog₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hlog
  have hlog₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hlog
  have hlaw : (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) = 𝒮.weight (inputMat G H copy) :=
    funext (law_instrumentMeasurement G H 𝒮 copy hcopy)
  have hinf' : LocalInfluence (fun i : Fl => pos i) Λ
      ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H)) := by
    rw [hlaw]
    exact hinf
  obtain ⟨hFl, -, -⟩ := card_bounds (Fl := Fl) copy hN
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hn0 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  refine ⟨?_, fun z => ?_, fun t ht => ?_⟩
  · rw [← Fintype.card_coe Fl]
    refine hFl.trans (mul_le_mul_of_nonneg_right ?_ hn0)
    nlinarith
  · have h1 := hinf'.exp_le_weight ((instrumentMeasurement G H 𝒮 copy hcopy).sum_law (gibbsOf H)) z
    refine le_trans (Real.exp_le_exp.mpr ?_) h1
    have h2 : (Λ + Real.log 2) * Fintype.card Fl ≤ (Λ + Real.log 2) * (N₀ * (L : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hFl hΛ₀
    have h3 : (Λ + Real.log 2) * (N₀ * (L : ℝ) ^ 2) ≤
        (1 + N₀ + (Λ + Real.log 2) * N₀ + compConst b Λ s N₀ T r M K₁ K₂) * (L : ℝ) ^ 2 := by
      nlinarith
    linarith
  · refine (comparison_of_parts G H 𝒮 copy hcopy hΛ hM hs hpos hT hN hinf' (hterm H G hM hlog₁)
      (hjump H G hM hlog₂) (hK₁ G) (hK₂ G) ht).mono ?_
    have hl : 0 ≤ Real.log (2 * (L : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by linarith)) hl
    nlinarith

/-! ### The form of `Statement.lean` -/

/-- **The conclusion of Proposition 1 for the measurement of a local instrument**, with the flags numbered. -/
theorem exists_goodMeasurement.{u} (R M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (b Λ : ℝ) (s N₀ T r : ℕ), 0 < Λ →
    ∃ Λ' : ℝ, 1 ≤ Λ' ∧ ∀ {L : ℕ} [NeZero L] (H : Interaction L 2 R b) (G : Scales L R), G.M = M → G.s ≤ s →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {W : Type u} [Fintype W] [DecidableEq W] {pos : W → Site L}
      {Fl : Finset W} {κ : ℝ} (𝒮 : Instrument W 2 pos Fl κ r) (copy : Site L ↪ W)
      (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank), (∀ x, pos (copy x) = x) →
      𝒮.rounds.length ≤ T → (∀ x, #{w | pos w = x} ≤ N₀) →
      LocalInfluence (fun i : Fl => pos i) Λ (𝒮.weight (inputMat G H copy)) →
        (#Fl : ℝ) ≤ Λ' * (L : ℝ) ^ 2 ∧
          GoodMeasurement H Λ' ((instrumentMeasurement G H 𝒮 copy hcopy).relabel Fl.equivFin) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_instrument_comparison.{u} R M
  refine ⟨C₀, hC₀, fun b Λ s N₀ T r hΛ => ?_⟩
  obtain ⟨Λ', hΛ', h'⟩ := h b Λ s N₀ T r hΛ
  refine ⟨Λ', hΛ', ?_⟩
  intro L _ H G hM hs hlog W _ _ pos Fl κ 𝒮 copy hcopy hpos hT hN hinf
  obtain ⟨h1, h2, h3⟩ := h' H G hM hs hlog 𝒮 copy hcopy hpos hT hN hinf
  exact ⟨h1, ⟨fun z => h2 _, fun t ht => (h3 t ht).relabel _ _ _⟩⟩

/-- `HasComparison` from a good measurement whose branches have decaying correlations. -/
theorem hasComparison_of_good {L R d : ℕ} [NeZero L] {b Λ : ℝ} {H : Interaction L 2 R b}
    {ℳ : Measurement (Word (Site L) 2) (Fin d) (Fin 2)} (h : GoodMeasurement H Λ ℳ)
    (hd : (d : ℝ) ≤ Λ * (L : ℝ) ^ 2) (hdec : ∀ z, Decays (ℳ.branch (gibbsOf H) z) Λ) : HasComparison H Λ :=
  ⟨d, ℳ, hd, h.law_ge, hdec, h.comparison⟩

/-! ### Small tori -/

section Small
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One label without effect. -/
def trivialMeasurement (ι : Type*) [Fintype ι] [DecidableEq ι] : Measurement ι (Fin 1) (Fin 2) where
  M _ := (1 / 2 : ℂ) • 1
  psd _ := PosSemidef.one.smul (by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
  sum_eq := by
    rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num

variable [Nonempty ι] (D : Gibbs.Energy ι)

theorem law_trivial (z : Fin 1 → Fin 2) : (trivialMeasurement ι).law D z = 1 / 2 := by
  rw [Measurement.law]
  simp only [trivialMeasurement, Matrix.mul_smul, trace_smul, D.gibbs.trace_mat, smul_eq_mul,
    mul_one]
  norm_num

/-- The branch of the trivial measurement is the Gibbs state itself. -/
theorem branch_trivial (z : Fin 1 → Fin 2) : (trivialMeasurement ι).branch D z = D.gibbs.mat := by
  rw [Measurement.branch, law_trivial]
  simp only [trivialMeasurement, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
    BiasBound.root_mul_root]
  norm_num

/-- The trivial measurement satisfies the comparison for every unital map and every constant at least one. -/
theorem comparison_trivial {Q : Gibbs.Generator ι} (hQ : Q 1 = 1) {A : ℝ} (hA : 1 ≤ A) :
    (trivialMeasurement ι).Comparison D Q A := by
  intro f hf
  have hπ : ∀ z, (trivialMeasurement ι).law D z = 1 / 2 := law_trivial D
  have hsum : ∑ z, (trivialMeasurement ι).law D z = 1 := (trivialMeasurement ι).sum_law D
  obtain ⟨m, hm⟩ : ∃ m, m = mean ((trivialMeasurement ι).law D) f := ⟨_, rfl⟩
  have hM : ∀ z, (trivialMeasurement ι).M z = (1 / 2 : ℂ) • 1 := fun z => rfl
  have hobs : (trivialMeasurement ι).obs f = (m : ℂ) • 1 := by
    rw [Measurement.obs, hm, mean]
    simp only [hM, hπ, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    push_cast
    exact Finset.sum_congr rfl fun z _ => by ring
  have hov : overlap D Q ((m : ℂ) • 1) = m ^ 2 := by
    rw [overlap, map_smul, hQ]
    simp only [Matrix.mul_smul, Matrix.smul_mul, BiasBound.root_mul_root, smul_smul, trace_smul,
      D.gibbs.trace_mat, smul_eq_mul, mul_one]
    norm_cast
    ring
  have hfib : ∀ z : Fin 1 → Fin 2, fiber {0} z = univ := fun z => by
    ext y
    simp [fiber, Fin.eq_zero]
  have hcm : ∀ z, condMean ((trivialMeasurement ι).law D) {0} f z = m := fun z => by
    rw [condMean, hfib, hsum, div_one, hm, mean]
  have hdir : dirichlet ((trivialMeasurement ι).law D) f = 1 - m ^ 2 := by
    rw [dirichlet, Fintype.card_fin, Fin.sum_univ_one, condVar]
    simp only [hcm]
    have h1 : mean ((trivialMeasurement ι).law D) (fun z => (f z - m) ^ 2) =
        mean ((trivialMeasurement ι).law D) (fun z => f z ^ 2) -
          2 * m * mean ((trivialMeasurement ι).law D) f + m ^ 2 * ∑ z, (trivialMeasurement ι).law D z := by
      simp only [mean, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h1, hf, hsum, ← hm]
    push_cast
    ring
  have h0 : 0 ≤ 1 - m ^ 2 := by
    rw [← hdir, dirichlet]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      LocalForms.condVar_nonneg (fun z => (trivialMeasurement ι).law_nonneg D z) {i} f)
  rw [hobs, hov, hdir]
  nlinarith

end Small

/-- The trivial measurement is good on every torus, for `Λ ≥ 4`. -/
theorem goodMeasurement_trivial {L R : ℕ} [NeZero L] {b Λ : ℝ} (H : Interaction L 2 R b) (hΛ : 4 ≤ Λ) :
    GoodMeasurement H Λ (trivialMeasurement (Word (Site L) 2)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hn : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hlog2 : 1 / 4 ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le two_pos]
    exact LocalFilter.quarter_le
  refine ⟨fun z => ?_, fun t ht => ?_⟩
  · rw [law_trivial]
    have h1 : Real.exp (-(Λ * (L : ℝ) ^ 2)) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.log_le_sub_one_of_pos two_pos])
    rw [Real.exp_neg (Real.log 2), Real.exp_log two_pos] at h1
    linarith
  · refine comparison_trivial _ (Gibbs.flow_unital _ (Gibbs.CKG.unital _ _) t) ?_
    have hlog : 1 / 4 ≤ Real.log (2 * (L : ℝ) ^ 2) :=
      hlog2.trans (Real.log_le_log two_pos (by nlinarith))
    have h1 : 1 ≤ ((L : ℝ) ^ 2) ^ 2 := one_le_pow₀ hn
    have h2 : 4 ≤ Λ * ((L : ℝ) ^ 2) ^ 2 := by nlinarith
    have h3 : 4 ≤ Λ * ((L : ℝ) ^ 2) ^ 2 * (1 + t) := by nlinarith
    nlinarith

/-- On a small torus the Gibbs state has decaying correlations, with a constant of the order of the side. -/
theorem decays_gibbs_small {L : ℕ} [NeZero L] (D : Gibbs.Energy (Word (Site L) 2)) {Λ : ℝ}
    (hΛ : 2 * (L : ℝ) + 4 ≤ Λ) : Decays D.gibbs.mat Λ := by
  intro X Y A B l hA hB hA1 hB1 hl
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hΛ0 : 0 < Λ := by linarith
  have htr : ∀ O : Op (Site L) 2, ‖trace (D.gibbs.mat * O)‖ ≤ ‖O‖ := fun O => by
    rw [trace_mul_comm]
    refine (CkgGap.norm_trace_mul_le_opNorm_mul_trNorm O D.gibbs.mat).trans ?_
    rw [CkgGap.trNorm_of_posSemidef D.gibbs.psd, D.gibbs.trace_mat, Complex.one_re, mul_one]
    exact le_rfl
  have hrhs0 : 0 ≤ Λ * #X * #Y * Real.exp (-(l / Λ)) := by positivity
  by_cases hX : X = ∅
  · subst hX
    obtain ⟨c, hc⟩ : ∃ c : ℂ, A = c • 1 := ⟨_, hA.eq_smul_one⟩
    rw [hc]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, trace_smul, D.gibbs.trace_mat,
      smul_eq_mul, mul_one, sub_self, norm_zero]
    exact hrhs0
  by_cases hY : Y = ∅
  · subst hY
    obtain ⟨c, hc⟩ : ∃ c : ℂ, B = c • 1 := ⟨_, hB.eq_smul_one⟩
    rw [hc]
    simp only [Matrix.mul_smul, trace_smul, D.gibbs.trace_mat, smul_eq_mul, mul_one]
    rw [mul_comm c, sub_self, norm_zero]
    exact hrhs0
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hX
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hY
  have hlL : (l : ℝ) ≤ L := by exact_mod_cast (hl x hx y hy).trans (Site.dist_le x y)
  have hX1 : (1 : ℝ) ≤ #X := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
  have hY1 : (1 : ℝ) ≤ #Y := by exact_mod_cast card_pos.mpr ⟨y, hy⟩
  have hlhs : ‖trace (D.gibbs.mat * (A * B)) - trace (D.gibbs.mat * A) * trace (D.gibbs.mat * B)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h1 := (htr (A * B)).trans ((norm_mul_le A B).trans (mul_le_one₀ hA1 (norm_nonneg _) hB1))
    have h2 := (htr A).trans hA1
    have h3 := (htr B).trans hB1
    nlinarith [norm_nonneg (trace (D.gibbs.mat * A)), norm_nonneg (trace (D.gibbs.mat * B))]
  have hexp : 1 / 2 ≤ Real.exp (-(l / Λ)) := by
    have h1 : (l : ℝ) / Λ ≤ 1 / 2 := by
      rw [div_le_iff₀ hΛ0]
      linarith
    linarith [Real.add_one_le_exp (-(l / Λ))]
  have h4 : 2 ≤ Λ * #X * #Y * Real.exp (-(l / Λ)) := by
    have h5 : Λ ≤ Λ * #X * #Y := by
      calc Λ = Λ * 1 * 1 := by ring
        _ ≤ Λ * #X * #Y := mul_le_mul (mul_le_mul_of_nonneg_left hX1 hΛ0.le) hY1 zero_le_one (by positivity)
    calc (2 : ℝ) ≤ Λ * (1 / 2) := by linarith
      _ ≤ Λ * #X * #Y * Real.exp (-(l / Λ)) := mul_le_mul h5 hexp (by norm_num) (by positivity)
  linarith

/-- **Proposition 1 on small tori**, with one label without effect. -/
theorem hasComparison_small (R : ℕ) (b : ℝ) (L₀ : ℕ) : ∃ Λ : ℝ, 1 ≤ Λ ∧
    ∀ (L : ℕ) [NeZero L] (H : Interaction L 2 R b), L ≤ L₀ → HasComparison H Λ := by
  have hL₀ : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg L₀
  refine ⟨2 * L₀ + 4, by linarith, fun L _ H hL => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hLL : (L : ℝ) ≤ L₀ := by exact_mod_cast hL
  refine hasComparison_of_good (goodMeasurement_trivial H (by linarith)) ?_ fun z => ?_
  · push_cast
    nlinarith
  · rw [branch_trivial]
    exact decays_gibbs_small _ (by linarith)

end LocalExpectations
