import LocalExpectations.LocalForms
import LocalExpectations.LocalFilter
import LocalExpectations.LabelInfluence
import LocalExpectations.Implementation

/-!
# The measurement of a local instrument

The labels of Proposition 1 are the flags that a local instrument (Instrument.lean) writes on a copy of the
system and on blank registers. This file defines the measurement and computes its law, its branches and the
conditional law of one flag.

* `blankEmb copy` is the input `|w⟩ ↦ |w on the copy, 0 on all other registers⟩`. The other registers are
  `OffCopy copy`, and `wordEquiv copy` splits a word on all registers into the two parts.
* `effect G H 𝒮 copy z = U† ⟨blank| S† P_z S |blank⟩ U`, with the unitary `U = frame G H` of Lemma 8, the
  product `S` of all steps, and the projection `P_z` on the words whose flags show `z`.
  `instrumentMeasurement` is the measurement with these effects.
* `law_instrumentMeasurement`: the law of the labels in the Gibbs state is the law `𝒮.weight` of the flags of
  the instrument on the input `inputMat = |blank⟩ ⊗ U √ρ`. `law_smul_branch_instrument`: `π_z σ_z = Φ_z Φ_z†`.
* `pow_le_law`: every weight is at least `κ` to the number of steps.
* `heatBath_instrument`, `pow_le_digitWeight`: the conditional law of one flag is `q_a / (q_0 + q_1)`, where
  `q_a` is a mean in the vector in which the steps near the flag are left out.
* `Measurement.relabel` renames the labels. The law, the branches and the conditional laws are renamed with
  them, and the comparison (16) does not change (`Measurement.Comparison.relabel`).
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace LocalExpectations

/-! ### The registers off the copy -/

section Registers
variable {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W] (copy : Site L ↪ W)

/-- The registers off the copy. The measurement starts with zeros on them. -/
abbrev OffCopy := {w : W // w ∉ univ.map copy}

/-- The blank input `|w⟩ ↦ |w on the copy, 0 on all other registers⟩`. -/
def blankEmb : Matrix (Word W 2) (Word (Site L) 2) ℂ :=
  of fun u w => if (∀ x, u (copy x) = w x) ∧ ∀ y ∉ univ.map copy, u y = 0 then 1 else 0

namespace InstrumentComparison

/-- The word on the copy and the word on the other registers. -/
def split (u : Word W 2) : Word (Site L) 2 × Blanks (OffCopy copy) := (fun x => u (copy x), fun e => u e.1)

omit [Fintype W] in
theorem split_bijective : Function.Bijective (split copy) := by
  constructor
  · intro u v h
    funext y
    by_cases hy : y ∈ univ.map copy
    · obtain ⟨x, -, rfl⟩ := mem_map.mp hy
      exact congrFun (congrArg Prod.fst h) x
    · exact congrFun (congrArg Prod.snd h) ⟨y, hy⟩
  · rintro ⟨w, b⟩
    refine ⟨fun y => if h : y ∈ univ.map copy then w (mem_map.mp h).choose else b ⟨y, h⟩, ?_⟩
    refine Prod.ext (funext fun x => ?_) (funext fun e => ?_)
    · have h : copy x ∈ univ.map copy := mem_map_of_mem _ (mem_univ x)
      simp only [split, dif_pos h]
      exact congrArg w (copy.injective (mem_map.mp h).choose_spec.2)
    · simp only [split, dif_neg e.2]

end InstrumentComparison

/-- A word on the registers is a word on the copy and a word on the other registers. -/
def wordEquiv : Word W 2 ≃ Word (Site L) 2 × Blanks (OffCopy copy) :=
  Equiv.ofBijective (InstrumentComparison.split copy) (InstrumentComparison.split_bijective copy)

/-- An operator on the registers as an operator on the sites of the copy and the other registers. -/
def toPair (X : Op W 2) : Gibbs.Op (Word (Site L) 2 × Blanks (OffCopy copy)) :=
  Matrix.reindex (wordEquiv copy) (wordEquiv copy) X

/-- The labels: the letters of the flags. -/
def labOf (Fl : Finset W) : Word (Site L) 2 × Blanks (OffCopy copy) → Fl → Fin 2 :=
  fun p i => (wordEquiv copy).symm p i

namespace InstrumentComparison

omit [Fintype W] in
theorem wordEquiv_apply (u : Word W 2) : wordEquiv copy u = (fun x => u (copy x), fun e => u e.1) := rfl

omit [Fintype W] in
theorem wordEquiv_symm_copy (p : Word (Site L) 2 × Blanks (OffCopy copy)) (x : Site L) :
    (wordEquiv copy).symm p (copy x) = p.1 x :=
  congrFun (congrArg Prod.fst ((wordEquiv copy).apply_symm_apply p)) x

omit [Fintype W] in
theorem wordEquiv_symm_off (p : Word (Site L) 2 × Blanks (OffCopy copy)) (e : OffCopy copy) :
    (wordEquiv copy).symm p e.1 = p.2 e :=
  congrFun (congrArg Prod.snd ((wordEquiv copy).apply_symm_apply p)) e

omit [Fintype W] in
theorem toPair_apply (X : Op W 2) (p p' : Word (Site L) 2 × Blanks (OffCopy copy)) :
    toPair copy X p p' = X ((wordEquiv copy).symm p) ((wordEquiv copy).symm p') := rfl

theorem toPair_mul (X Y : Op W 2) : toPair copy (X * Y) = toPair copy X * toPair copy Y := by
  simp only [toPair, reindex_apply]
  exact (submatrix_mul_equiv X Y _ _ _).symm

theorem toPair_one : toPair copy (1 : Op W 2) = 1 := by
  simp only [toPair, reindex_apply]
  exact submatrix_one_equiv _

omit [Fintype W] in
theorem toPair_conjTranspose (X : Op W 2) : toPair copy Xᴴ = (toPair copy X)ᴴ := by
  simp only [toPair, reindex_apply]
  exact (conjTranspose_submatrix _ _ _).symm

theorem toPair_mem_unitary {X : Op W 2} (h : X ∈ unitary (Op W 2)) :
    toPair copy X ∈ unitary (Gibbs.Op (Word (Site L) 2 × Blanks (OffCopy copy))) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, ← toPair_conjTranspose, ← toPair_mul, ← toPair_mul,
    ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem h, Unitary.mul_star_self_of_mem h, toPair_one]
  exact ⟨rfl, rfl⟩

/-- A matrix with rows on the registers, with rows on the sites of the copy and the other registers. -/
def rowPair {n : Type*} (Y : Matrix (Word W 2) n ℂ) : Matrix (Word (Site L) 2 × Blanks (OffCopy copy)) n ℂ :=
  Y.submatrix (wordEquiv copy).symm id

theorem toPair_mul_rowPair {n : Type*} (X : Op W 2) (Y : Matrix (Word W 2) n ℂ) :
    toPair copy X * rowPair copy Y = rowPair copy (X * Y) := by
  simp only [toPair, rowPair, reindex_apply]
  exact submatrix_mul_equiv X Y _ _ _

omit [Fintype W] in
theorem rowPair_mul {n m : Type*} [Fintype n] (Y : Matrix (Word W 2) n ℂ) (Z : Matrix n m ℂ) :
    rowPair copy Y * Z = rowPair copy (Y * Z) := by
  ext p k
  simp [rowPair, mul_apply]

theorem rowPair_star_mul {n m : Type*} (Y : Matrix (Word W 2) n ℂ) (X : Op W 2) (Y' : Matrix (Word W 2) m ℂ) :
    (rowPair copy Y)ᴴ * toPair copy X * rowPair copy Y' = Yᴴ * X * Y' := by
  simp only [toPair, rowPair, reindex_apply, conjTranspose_submatrix]
  rw [submatrix_mul_equiv _ _ _ _ _, submatrix_mul_equiv _ _ _ _ _, submatrix_id_id]

theorem rowPair_blankEmb : rowPair copy (blankEmb copy) =
    (blankIn : Matrix (Word (Site L) 2 × Blanks (OffCopy copy)) (Word (Site L) 2) ℂ) := by
  ext p w
  simp only [rowPair, blankEmb, submatrix_apply, of_apply, id, LocalForms.blankIn_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun x => ?_, funext fun e => ?_⟩
    · rw [← h1 x, wordEquiv_symm_copy]
    · rw [← wordEquiv_symm_off, h2 e.1 e.2]; rfl
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => by rw [wordEquiv_symm_copy, h1], fun y hy => ?_⟩
    rw [wordEquiv_symm_off copy p ⟨y, hy⟩, h2]; rfl

theorem blankEmb_star_mul : (blankEmb copy)ᴴ * blankEmb copy = 1 := by
  have h := rowPair_star_mul copy (blankEmb copy) 1 (blankEmb copy)
  rw [toPair_one, Matrix.mul_one, Matrix.mul_one, rowPair_blankEmb] at h
  rw [← h, LocalForms.blankIn_star_mul]

/-- The blank registers are zero in the image of the blank input. -/
theorem blankProj_mul_blankEmb {B : Finset W} (hB : ∀ x, copy x ∉ B) :
    blankProj B * blankEmb copy = blankEmb copy := by
  refine blankProj_mul_eq_iff.mpr fun u w h y hy => ?_
  have h' : (∀ x, u (copy x) = w x) ∧ ∀ y ∉ univ.map copy, u y = 0 := by
    by_contra hc
    exact h (by simp only [blankEmb, of_apply, if_neg hc])
  refine h'.2 y fun hm => ?_
  obtain ⟨x, -, rfl⟩ := mem_map.mp hm
  exact hB x hy

omit [Fintype W] in
/-- **Supports of products.** An operator `A ⊗ X` on the sites of the copy and the other registers, as an
operator on the registers. -/
theorem supportedOn_ofPair {A : Op (Site L) 2} {X : Op (OffCopy copy) 2} {Z₁ : Finset (Site L)}
    {Z₂ : Finset (OffCopy copy)} (hA : SupportedOn Z₁ A) (hX : SupportedOn Z₂ X) :
    SupportedOn (Z₁.map copy ∪ Z₂.map (Function.Embedding.subtype _))
      (Matrix.reindex (wordEquiv copy).symm (wordEquiv copy).symm (A ⊗ₖ X)) := by
  set S := Z₁.map copy ∪ Z₂.map (Function.Embedding.subtype _) with hS
  have hc : ∀ x, copy x ∈ S ↔ x ∈ Z₁ := fun x => by
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨x', hx', e⟩ := mem_map.mp h
        rwa [← copy.injective e]
      · obtain ⟨e, -, he⟩ := mem_map.mp h
        exact absurd (mem_map_of_mem copy (mem_univ x)) (by rw [← he]; exact e.2)
    · exact fun h => mem_union_left _ (mem_map_of_mem _ h)
  have ho : ∀ e : OffCopy copy, e.1 ∈ S ↔ e ∈ Z₂ := fun e => by
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨x, -, hx⟩ := mem_map.mp h
        exact absurd (mem_map_of_mem copy (mem_univ x)) (by rw [hx]; exact e.2)
      · obtain ⟨e', he', h'⟩ := mem_map.mp h
        rwa [← Subtype.ext h']
    · exact fun h => mem_union_right _ (mem_map_of_mem (Function.Embedding.subtype _) h)
  have happ : ∀ u v : Word W 2, Matrix.reindex (wordEquiv copy).symm (wordEquiv copy).symm (A ⊗ₖ X) u v =
      A (fun x => u (copy x)) (fun x => v (copy x)) * X (fun e => u e.1) (fun e => v e.1) := fun u v => rfl
  constructor
  · intro u v huv
    rw [happ]
    simp only [AgreeOff, not_forall] at huv
    obtain ⟨y, hy, hne⟩ := huv
    by_cases hm : y ∈ univ.map copy
    · obtain ⟨x, -, rfl⟩ := mem_map.mp hm
      have : ¬ AgreeOff Z₁ (fun x => u (copy x)) (fun x => v (copy x)) := fun h =>
        hne (h x fun hx => hy ((hc x).mpr hx))
      rw [hA.zero _ _ this, zero_mul]
    · have : ¬ AgreeOff Z₂ (fun e : OffCopy copy => u e.1) (fun e => v e.1) := fun h =>
        hne (h ⟨y, hm⟩ fun hx => hy ((ho ⟨y, hm⟩).mpr hx))
      rw [hX.zero _ _ this, mul_zero]
  · intro u v u' v' huv hu'v' huu' hvv'
    rw [happ, happ]
    congr 1
    · exact hA.same _ _ _ _ (fun x hx => huv _ fun h => hx ((hc x).mp h))
        (fun x hx => hu'v' _ fun h => hx ((hc x).mp h)) (fun x hx => huu' _ ((hc x).mpr hx))
        (fun x hx => hvv' _ ((hc x).mpr hx))
    · exact hX.same _ _ _ _ (fun e he => huv _ fun h => he ((ho e).mp h))
        (fun e he => hu'v' _ fun h => he ((ho e).mp h)) (fun e he => huu' _ ((ho e).mpr he))
        (fun e he => hvv' _ ((ho e).mpr he))

end InstrumentComparison

end Registers

/-! ### The measurement -/

section Measurement
variable {L R : ℕ} [NeZero L] {b : ℝ} {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ}

/-- The Gibbs state of an interaction as an energy of the library `Gibbs`. -/
abbrev gibbsOf (H : Interaction L 2 R b) : Gibbs.Energy (Word (Site L) 2) :=
  gibbsEnergy H.energy (energy_isHermitian H)

/-- **The effect of the label `z`**: `M_z = U† ⟨blank| S† P_z S |blank⟩ U` with `U = frame G H`, the product
`S` of all steps, and the projection `P_z` on the words whose flags show `z`. -/
def effect (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r) (copy : Site L ↪ W)
    (z : Fl → Fin 2) : Op (Site L) 2 :=
  (frame G H)ᴴ * ((blankEmb copy)ᴴ * ((𝒮.op)ᴴ * letterProj Fl (flagWord z) * 𝒮.op) * blankEmb copy) *
    frame G H

namespace InstrumentComparison

/-- The output `P_z S |blank⟩` of the instrument on the blank registers. -/
def outCol (𝒮 : Instrument W 2 pos Fl κ r) (copy : Site L ↪ W) (z : Fl → Fin 2) :
    Matrix (Word W 2) (Word (Site L) 2) ℂ :=
  letterProj Fl (flagWord z) * (𝒮.op * blankEmb copy)

omit [Fintype W] in
theorem agreeOn_flagWord_iff (u : Word W 2) (z : Fl → Fin 2) :
    AgreeOn Fl u (flagWord z) ↔ (fun i : Fl => u i) = z := by
  constructor
  · intro h
    funext i
    have := h i.1 i.2
    simpa [flagWord, i.2] using this
  · intro h w hw
    rw [flagWord, dif_pos hw, ← h]

theorem sum_letterProj_flagWord : ∑ z : Fl → Fin 2, (letterProj Fl (flagWord z) : Op W 2) = 1 := by
  ext u v
  rw [Matrix.sum_apply]
  simp only [letterProj, diagonal_apply, one_apply]
  by_cases huv : u = v
  · subst huv
    simp only [if_true]
    rw [Finset.sum_eq_single (fun i : Fl => u i)]
    · rw [if_pos ((agreeOn_flagWord_iff u _).mpr rfl)]
    · intro z _ hz
      rw [if_neg fun h => hz ((agreeOn_flagWord_iff u z).mp h).symm]
    · simp
  · simp [huv]

theorem letterProj_gram (z : Fl → Fin 2) :
    (letterProj Fl (flagWord z) : Op W 2)ᴴ * letterProj Fl (flagWord z) = letterProj Fl (flagWord z) := by
  rw [(letterProj_isProj _ _).adj, (letterProj_isProj _ _).sq]

variable (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r) (copy : Site L ↪ W)

theorem effect_eq_gram (z : Fl → Fin 2) :
    effect G H 𝒮 copy z = (outCol 𝒮 copy z * frame G H)ᴴ * (outCol 𝒮 copy z * frame G H) := by
  rw [effect, outCol]
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (letterProj Fl (flagWord z) : Op W 2)ᴴ, letterProj_gram]

/-- The steps are isometric on the image of the blank input. -/
theorem op_blankEmb_gram (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank) :
    (𝒮.op * blankEmb copy)ᴴ * (𝒮.op * blankEmb copy) = 1 := by
  set B : Finset W := (univ.map copy)ᶜ with hB
  have hB' : ∀ x, copy x ∉ B := fun x h => (mem_compl.mp h) (mem_map_of_mem _ (mem_univ x))
  have hsub : ∀ p ∈ 𝒮.rounds.flatten.map FlagStep.toIsoStep, p.blank ⊆ B := fun p hp w hw => by
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    refine mem_compl.mpr fun hm => ?_
    obtain ⟨x, -, rfl⟩ := mem_map.mp hm
    exact hcopy p' hp' x hw
  have h1 := isoProd_iso _ 𝒮.fresh hsub
  have h2 := blankProj_mul_blankEmb copy hB'
  calc (𝒮.op * blankEmb copy)ᴴ * (𝒮.op * blankEmb copy)
      = (blankEmb copy)ᴴ * ((𝒮.op * blankProj B)ᴴ * (𝒮.op * blankProj B)) * blankEmb copy := by
        conv_lhs => rw [← h2]
        simp only [conjTranspose_mul, Matrix.mul_assoc, blankProj_conjTranspose]
    _ = 1 := by rw [Instrument.op, h1, ← blankProj_conjTranspose, ← conjTranspose_mul, h2,
        blankEmb_star_mul]

theorem sum_effect (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank) :
    ∑ z, effect G H 𝒮 copy z = 1 := by
  have h : ∑ z, effect G H 𝒮 copy z = (frame G H)ᴴ * ((blankEmb copy)ᴴ *
      ((𝒮.op)ᴴ * (∑ z : Fl → Fin 2, letterProj Fl (flagWord z)) * 𝒮.op) * blankEmb copy) * frame G H := by
    simp only [effect, Matrix.mul_sum, Matrix.sum_mul]
  rw [h, sum_letterProj_flagWord, Matrix.mul_one]
  have h2 : (blankEmb copy)ᴴ * ((𝒮.op)ᴴ * 𝒮.op) * blankEmb copy = 1 := by
    rw [← op_blankEmb_gram 𝒮 copy hcopy, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h2, Matrix.mul_one, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem (frame_mem_unitary G H)]

end InstrumentComparison

open InstrumentComparison

theorem effect_psd (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r)
    (copy : Site L ↪ W) (z : Fl → Fin 2) : (effect G H 𝒮 copy z).PosSemidef := by
  rw [effect_eq_gram]
  exact posSemidef_conjTranspose_mul_self _

/-- **The measurement of Section 4.3**, read off a local instrument after the rotation by `frame G H`. -/
def instrumentMeasurement (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r)
    (copy : Site L ↪ W) (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank) :
    Measurement (Word (Site L) 2) Fl (Fin 2) where
  M := effect G H 𝒮 copy
  psd := effect_psd G H 𝒮 copy
  sum_eq := sum_effect G H 𝒮 copy hcopy

/-- The input of the instrument: `|blank⟩ ⊗ U √ρ`, a matrix from the sites to the registers. -/
def inputMat (G : Scales L R) (H : Interaction L 2 R b) (copy : Site L ↪ W) :
    Matrix (Word W 2) (Word (Site L) 2) ℂ :=
  blankEmb copy * (frame G H * gibbsRoot (gibbsOf H))

/-- The factor `Φ_z = √ρ U† ⟨blank| S† P_z` of the branch of the label `z`. -/
def branchFactor (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r)
    (copy : Site L ↪ W) (z : Fl → Fin 2) : Matrix (Word (Site L) 2) (Word W 2) ℂ :=
  gibbsRoot (gibbsOf H) * (frame G H)ᴴ * (blankEmb copy)ᴴ * ((𝒮.op)ᴴ * letterProj Fl (flagWord z))

variable (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r) (copy : Site L ↪ W)
  (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank)

theorem instrumentMeasurement_M (z : Fl → Fin 2) :
    (instrumentMeasurement G H 𝒮 copy hcopy).M z = effect G H 𝒮 copy z := rfl

namespace InstrumentComparison

theorem trace_root_conj {m : Type*} [Fintype m] (X : Matrix m (Word (Site L) 2) ℂ) :
    trace ((gibbsOf H).gibbs.mat * (Xᴴ * X)) =
      trace ((X * gibbsRoot (gibbsOf H))ᴴ * (X * gibbsRoot (gibbsOf H))) := by
  rw [conjTranspose_mul, (BiasBound.root_isHermitian _).eq, ← BiasBound.root_mul_root]
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem inputMat_eq (z : Fl → Fin 2) :
    letterProj Fl (flagWord z) * (stepProd 𝒮.rounds.flatten * inputMat G H copy) =
      outCol 𝒮 copy z * frame G H * gibbsRoot (gibbsOf H) := by
  rw [outCol, inputMat]
  simp only [Matrix.mul_assoc]
  rfl

theorem sqNorm_inputMat : sqNorm (inputMat G H copy) = 1 := by
  have h : (inputMat G H copy)ᴴ * inputMat G H copy = (gibbsOf H).gibbs.mat := by
    rw [inputMat, conjTranspose_mul, conjTranspose_mul, (BiasBound.root_isHermitian _).eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blankEmb copy)ᴴ, blankEmb_star_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (frame G H)ᴴ, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem (frame_mem_unitary G H), Matrix.one_mul,
      BiasBound.root_mul_root]
  rw [sqNorm, h, Gibbs.State.trace_mat, Complex.one_re]

end InstrumentComparison

/-- **The law of the labels** is the law of the flags of the instrument on the input `|blank⟩ ⊗ U √ρ`. -/
theorem law_instrumentMeasurement (z : Fl → Fin 2) :
    (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) z = 𝒮.weight (inputMat G H copy) z := by
  rw [Measurement.law, Instrument.weight, sqNorm, instrumentMeasurement_M, effect_eq_gram,
    trace_root_conj, inputMat_eq]

theorem branchFactor_eq (z : Fl → Fin 2) :
    branchFactor G H 𝒮 copy z = gibbsRoot (gibbsOf H) * (outCol 𝒮 copy z * frame G H)ᴴ := by
  rw [branchFactor, outCol, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    (letterProj_isProj _ _).adj]
  simp only [Matrix.mul_assoc]

/-- **The branches**: `π_z σ_z = Φ_z Φ_z†`. -/
theorem law_smul_branch_instrument (z : Fl → Fin 2) :
    ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) z : ℂ) •
        (instrumentMeasurement G H 𝒮 copy hcopy).branch (gibbsOf H) z =
      branchFactor G H 𝒮 copy z * (branchFactor G H 𝒮 copy z)ᴴ := by
  have h : (gibbsRoot (gibbsOf H) * (outCol 𝒮 copy z * frame G H)ᴴ)ᴴ =
      outCol 𝒮 copy z * frame G H * gibbsRoot (gibbsOf H) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, (BiasBound.root_isHermitian _).eq]
  rw [Measurement.law_smul_branch, instrumentMeasurement_M, effect_eq_gram, branchFactor_eq, h]
  simp only [Matrix.mul_assoc]

include hcopy in
theorem blankProj_mul_inputMat : ∀ p ∈ 𝒮.rounds.flatten,
    blankProj p.blank * inputMat G H copy = inputMat G H copy := fun p hp => by
  rw [inputMat, ← Matrix.mul_assoc, blankProj_mul_blankEmb copy (hcopy p hp)]

theorem inputMat_ne_zero : inputMat G H copy ≠ 0 := by
  intro h
  have h1 := InstrumentComparison.sqNorm_inputMat G H copy
  rw [h, sqNorm, conjTranspose_zero, Matrix.zero_mul, trace_zero, Complex.zero_re] at h1
  exact zero_ne_one h1

/-- Every label has a weight at least `κ` to the number of steps. -/
theorem pow_le_law (hκ : 0 ≤ κ) (z : Fl → Fin 2) :
    κ ^ 𝒮.rounds.flatten.length ≤ (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) z := by
  have h := (sqNorm_outcome_bounds hκ 𝒮.fresh_pairwise 𝒮.digits_disjoint
    (blankProj_mul_inputMat G H 𝒮 copy hcopy) (flagWord z)).1
  have e : stepDigits 𝒮.rounds.flatten = Fl := Subset.antisymm (stepDigits_subset _) fun f hf => by
    obtain ⟨p, hp, h1⟩ := 𝒮.cover f hf
    exact mem_stepDigits.mpr ⟨p, hp, h1⟩
  rw [e, InstrumentComparison.sqNorm_inputMat, mul_one] at h
  rw [law_instrumentMeasurement]
  exact h

/-! #### The conditional law of one digit -/

/-- The vector without the steps near the flag `i`, with the letters of `z` at the other flags. -/
abbrev digitVec (i : Fl) (z : Fl → Fin 2) : Matrix (Word W 2) (Word (Site L) 2) ℂ :=
  𝒮.partialOut (inputMat G H copy) {pos i} z

/-- The test of the letter `a` at the flag `i` by the steps near `i`. -/
abbrev digitTest (i : Fl) (z : Fl → Fin 2) (a : Fin 2) : Op W 2 :=
  stepTest (nearPart pos r {pos i} 𝒮.rounds) (flagWord (Function.update z i a))

/-- The conditional weight `q_a` of the letter `a` at the flag `i`, a mean in the vector without the near
steps. -/
def digitWeight (i : Fl) (z : Fl → Fin 2) (a : Fin 2) : ℝ :=
  (expectOn (digitVec G H 𝒮 copy i z) ((digitTest 𝒮 i z a)ᴴ * digitTest 𝒮 i z a)).re /
    sqNorm (digitVec G H 𝒮 copy i z)

namespace InstrumentComparison

include hcopy in
/-- The weight of a word with the letter `a` at `i`, as a mean in the vector without the near steps. -/
theorem weight_update (i : Fl) (z : Fl → Fin 2) (a : Fin 2) :
    𝒮.weight (inputMat G H copy) (Function.update z i a) =
      (expectOn (digitVec G H 𝒮 copy i z) ((digitTest 𝒮 i z a)ᴴ * digitTest 𝒮 i z a)).re := by
  have hM := blankProj_mul_inputMat G H 𝒮 copy hcopy
  rw [Instrument.weight, 𝒮.outcome_eq (inputMat G H copy) {pos i} (Function.update z i a),
    𝒮.partialOut_update (mem_singleton_self _), ← stepTest_mul (𝒮.blank_partialOut hM {pos i} z), sqNorm_mul]

end InstrumentComparison

/-- **The conditional law of one digit**: `P(z_i = a | z_{-i}) = q_a / (q_0 + q_1)`. -/
theorem heatBath_instrument (i : Fl) (z : Fl → Fin 2) (a : Fin 2) :
    heatBath ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H)) i z a =
      digitWeight G H 𝒮 copy i z a / (digitWeight G H 𝒮 copy i z 0 + digitWeight G H 𝒮 copy i z 1) := by
  have hw : ∀ c, (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) (Function.update z i c) =
      (expectOn (digitVec G H 𝒮 copy i z) ((digitTest 𝒮 i z c)ᴴ * digitTest 𝒮 i z c)).re := fun c => by
    rw [law_instrumentMeasurement, InstrumentComparison.weight_update G H 𝒮 copy hcopy]
  rw [heatBath, Fin.sum_univ_two, hw, hw, hw]
  simp only [digitWeight]
  set N := sqNorm (digitVec G H 𝒮 copy i z)
  rcases eq_or_ne N 0 with hN | hN
  · have hΦ : digitVec G H 𝒮 copy i z = 0 := by
      by_contra h
      exact (sqNorm_pos h).ne' hN
    simp [hΦ, expectOn, hN]
  · rw [← add_div, div_div_div_cancel_right₀ hN]

include hcopy in
/-- The normalization of the conditional law of one digit is at least `κ` to the number of near steps. -/
theorem pow_le_digitWeight (hκ : 0 < κ) (i : Fl) (z : Fl → Fin 2) :
    κ ^ (nearPart pos r {pos i} 𝒮.rounds).length ≤
      digitWeight G H 𝒮 copy i z 0 + digitWeight G H 𝒮 copy i z 1 := by
  have hM := blankProj_mul_inputMat G H 𝒮 copy hcopy
  set N := sqNorm (digitVec G H 𝒮 copy i z) with hNdef
  have hb := 𝒮.weight_bounds hκ.le hM {pos i} z
  have hpos := 𝒮.weight_pos hκ hM (inputMat_ne_zero G H copy) z
  have hN : 0 < N := hpos.trans_le hb.2
  have hq : ∀ c, 0 ≤ digitWeight G H 𝒮 copy i z c := fun c => by
    refine div_nonneg ?_ hN.le
    rw [← InstrumentComparison.weight_update G H 𝒮 copy hcopy]
    rw [← law_instrumentMeasurement G H 𝒮 copy hcopy]
    exact Measurement.law_nonneg _ _ _
  have hzi : κ ^ (nearPart pos r {pos i} 𝒮.rounds).length ≤ digitWeight G H 𝒮 copy i z (z i) := by
    rw [digitWeight, ← InstrumentComparison.weight_update G H 𝒮 copy hcopy, Function.update_eq_self,
      le_div_iff₀ hN]
    exact hb.1
  have key : ∀ c : Fin 2, κ ^ (nearPart pos r {pos i} 𝒮.rounds).length ≤ digitWeight G H 𝒮 copy i z c →
      κ ^ (nearPart pos r {pos i} 𝒮.rounds).length ≤
        digitWeight G H 𝒮 copy i z 0 + digitWeight G H 𝒮 copy i z 1 := by
    intro c hc
    fin_cases c
    · have := hq 1; simp only [Fin.zero_eta] at hc; linarith
    · have := hq 0; simp only [Fin.mk_one] at hc; linarith
  exact key _ hzi

end Measurement

/-! ### Relabelling -/

open InstrumentComparison

section Relabel
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {I I' 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype I']
  [DecidableEq I'] [Fintype 𝒜] [DecidableEq 𝒜]

/-- The words with the coordinates renamed by `e`: `z ↦ z ∘ e`. -/
def InstrumentComparison.rename (e : I ≃ I') : (I' → 𝒜) ≃ (I → 𝒜) := e.symm.arrowCongr (Equiv.refl 𝒜)

omit [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem InstrumentComparison.rename_apply (e : I ≃ I') (z : I' → 𝒜) : rename e z = z ∘ e := rfl

/-- The measurement with the coordinates of the labels renamed by `e`. -/
def Measurement.relabel (ℳ : Measurement ι I 𝒜) (e : I ≃ I') : Measurement ι I' 𝒜 where
  M z := ℳ.M (z ∘ e)
  psd z := ℳ.psd _
  sum_eq := by
    rw [← ℳ.sum_eq]
    exact Fintype.sum_equiv (rename e) _ _ fun z => rfl

variable [Nonempty ι] (ℳ : Measurement ι I 𝒜) (e : I ≃ I') (D : Gibbs.Energy ι)

theorem Measurement.law_relabel (z : I' → 𝒜) : (ℳ.relabel e).law D z = ℳ.law D (z ∘ e) := rfl

theorem Measurement.branch_relabel (z : I' → 𝒜) : (ℳ.relabel e).branch D z = ℳ.branch D (z ∘ e) := rfl

theorem Measurement.heatBath_relabel (i : I') (z : I' → 𝒜) (a : 𝒜) :
    heatBath ((ℳ.relabel e).law D) i z a = heatBath (ℳ.law D) (e.symm i) (z ∘ e) a := by
  simp only [heatBath, Measurement.law_relabel, Function.update_comp_equiv]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- The conditional variances do not depend on the names of the coordinates. -/
theorem InstrumentComparison.condVar_rename (π : (I → 𝒜) → ℝ) (B : Finset I') (f : (I → 𝒜) → ℝ) :
    condVar (fun z : I' → 𝒜 => π (z ∘ e)) B (fun z => f (z ∘ e)) =
      condVar π (B.map e.symm.toEmbedding) f := by
  have hB : ∀ i : I, i ∈ B.map e.symm.toEmbedding ↔ e i ∈ B := fun i => by
    rw [mem_map]
    constructor
    · rintro ⟨i', hi', rfl⟩
      simpa using hi'
    · intro h
      exact ⟨e i, h, by simp⟩
  have hfib : ∀ z y : I' → 𝒜, y ∈ fiber B z ↔ rename e y ∈ fiber (B.map e.symm.toEmbedding) (rename e z) := by
    intro z y
    rw [mem_fiber, mem_fiber]
    constructor
    · intro h i hi
      exact h (e i) fun h' => hi ((hB i).mpr h')
    · intro h i' hi'
      have h1 := h (e.symm i') fun h' => hi' (by simpa using (hB (e.symm i')).mp h')
      simpa [rename_apply] using h1
  have hmean : ∀ z, condMean (fun z : I' → 𝒜 => π (z ∘ e)) B (fun z => f (z ∘ e)) z =
      condMean π (B.map e.symm.toEmbedding) f (rename e z) := by
    intro z
    rw [condMean, condMean]
    congr 1
    · exact Finset.sum_equiv (rename e) (fun y => hfib z y) fun y _ => rfl
    · exact Finset.sum_equiv (rename e) (fun y => hfib z y) fun y _ => rfl
  rw [condVar, condVar, mean, mean]
  exact Fintype.sum_equiv (rename e) _ _ fun z => by rw [hmean]; rfl

/-- **The comparison does not depend on the names of the labels.** -/
theorem Measurement.Comparison.relabel {Q : Gibbs.Generator ι} {A : ℝ} (h : ℳ.Comparison D Q A) :
    (ℳ.relabel e).Comparison D Q A := by
  intro f hf
  set g : (I → 𝒜) → ℝ := fun y => f (y ∘ e.symm) with hg
  have hfg : ∀ z : I' → 𝒜, f z = g (z ∘ e) := fun z => by
    simp only [hg, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hf' : f = fun z => g (z ∘ e) := funext hfg
  have hobs : (ℳ.relabel e).obs f = ℳ.obs g := by
    rw [Measurement.obs, Measurement.obs]
    exact Fintype.sum_equiv (rename e) _ _ fun z => by rw [hfg z]; rfl
  have hmean : mean (ℳ.law D) (fun z => g z ^ 2) = 1 := by
    rw [← hf, mean, mean]
    refine (Fintype.sum_equiv (rename e) _ _ fun z => ?_).symm
    rw [hfg z]
    rfl
  have hdir : dirichlet ((ℳ.relabel e).law D) f = dirichlet (ℳ.law D) g := by
    rw [dirichlet, dirichlet, ← Fintype.card_congr e]
    congr 1
    have h1 : ∀ i : I', condVar ((ℳ.relabel e).law D) {i} f = condVar (ℳ.law D) {e.symm i} g := fun i => by
      have h2 := condVar_rename e (ℳ.law D) {i} g
      rw [Finset.map_singleton] at h2
      rw [hf']
      exact h2
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    exact Fintype.sum_equiv e.symm _ _ fun i => rfl
  rw [hobs, hdir]
  exact h g hmean

end Relabel

end LocalExpectations
