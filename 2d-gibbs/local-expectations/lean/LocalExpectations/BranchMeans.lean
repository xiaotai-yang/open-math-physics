import LocalExpectations.BranchLists
import LocalExpectations.InstrumentMeasurement
import LocalExpectations.MeasurementBranches

/-!
# The labels and the queries as means in branch vectors

The programs compute two kinds of numbers: the conditional probability of one digit of the label, and the mean
of an operator on the sites in the state of the current branch. This file writes both as means of local
operators in the vector `branchMatrix G H N` of a branch, where `N` are the operations of a label pattern.
These vectors are prepared by the lists of gates of BranchLists.lean.

**The setting.** `𝒮` is a local instrument on the registers `Wires L n k`: three registers at every site and
`k` digits for every step. `wireCopy` is the measured copy. If the steps near a set `X₀` of places are left
out, then the product of the other steps, applied to the blank registers, is at fixed digits a multiple of
`N†` for the operations `N` of a pattern. This is the last statement of `exists_instrument`, and here it is
the hypothesis `HasOperations 𝒮 X₀ z N` (`exists_hasOperations`). The digits are the letters of `z` at the
steps that are made, and zeros elsewhere (`farDigits`).

**Results.**
* `HasOperations.partialOut`: the vector without the steps near `X₀` is a positive multiple of the vector of a
  branch, with fixed letters at the digits. So its correlations decay (`HasOperations.clusters`), and this is
  the hypothesis of `Instrument.exists_localInfluence`.
* `HasOperations.effect_eq`, `HasOperations.trace_branch`, `HasOperations.decays`: for `X₀ = ∅` the effect of
  the label is `a U† N N† U`. The means in the state of the branch are means in the vector of the branch.
* `HasOperations.heatBath_eq`: the conditional probability of a digit `i`, given all other digits, is a
  quotient of two means in the vector of the branch without the steps near `i`. The operators are
  `digitOp 𝒮 i z a` for the letter `a`, and the sum of the two.
* `digitOp`: it acts on the registers near `i` (`supportedOn_digitOp`, `dist_nearRegisters`), it has norm at
  most one, also for the sum of the two letters (`norm_digitOp_le`, `norm_digitOp_add_le`), and it depends
  only on the near steps and on the digits that they use (`digitOp_congr`). The normalization is at least `κ`
  to the number of near steps (`HasOperations.le_mean_digitOp_add`).
* The names with `relabel` are the same statements for numbered labels.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
open BranchVector BranchLists

/-! ### Means on the sites -/

section Query
variable {L R : ℕ} [NeZero L] {b : ℝ} {G : Scales L R} {H : Interaction L 2 R b}
  {N : Matrix (Word (Site L) 2) (Word (Reg L) 2) ℂ} {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜]
  [DecidableEq 𝒜]

/-- **Means in the state of a branch.** If the effect of the label `z` is `a U† N N† U`, then the mean of an
operator `O` on the sites is its mean in the vector of the branch. -/
theorem trace_branch_mul (ℳ : Measurement (Word (Site L) 2) I 𝒜) (z : I → 𝒜) {a : ℝ} (ha : a ≠ 0)
    (hz : ℳ.M z = (a : ℂ) • ((frame G H)ᴴ * (N * Nᴴ) * frame G H)) (O : Op (Site L) 2) :
    trace (ℳ.branch (gibbsOf H) z * O) =
      vecMean (asVector (branchMatrix G H N)) (extendOp Function.Embedding.inl O) := by
  obtain ⟨t, ht, hroot⟩ := exists_gibbsRoot_eq H.energy (energy_isHermitian H)
  set S := gibbsRoot (gibbsOf H) with hS
  set Φ := branchMatrix G H N with hΦ
  have hR : (GibbsDepth.gibbsRoot H.energy)ᴴ = GibbsDepth.gibbsRoot H.energy :=
    Restoration.gibbsRoot_isHermitian (energy_isHermitian H)
  have hSS : S * S = (gibbsOf H).gibbs.mat := BiasBound.root_mul_root _
  have e₁ : S * ℳ.M z * S = ((t * a * t : ℝ) : ℂ) • (Φ * Φᴴ) := by
    rw [hz, hroot, hΦ, branchMatrix, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hR]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    push_cast
    congr 1
    ring
  have hT : trace (Φ * Φᴴ) = (sqNorm Φ : ℂ) := by rw [trace_mul_comm, trace_gram]
  have e₂ : ℳ.law (gibbsOf H) z = t * a * t * sqNorm Φ := by
    rw [Measurement.law, ← hSS, Matrix.mul_assoc, trace_mul_comm, e₁, trace_smul, hT, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have c₁ : ((t * a * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero (mul_ne_zero ht.ne' ha) ht.ne'
  rw [vecMean_rows, Measurement.branch, e₂, e₁, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, expectOn, trace_mul_comm (Φ * Φᴴ), ← Matrix.mul_assoc O, trace_mul_comm (O * Φ),
    ← Matrix.mul_assoc, Complex.ofReal_mul, mul_inv, mul_comm _ (sqNorm Φ : ℂ)⁻¹, mul_assoc,
    inv_mul_cancel_left₀ c₁, div_eq_inv_mul]

end Query

/-! ### The registers of the measurement -/

section Wires
variable {L n k : ℕ} [NeZero L] [NeZero n]

/-- The measured copy among all registers of the measurement. -/
def wireCopy (L n k : ℕ) : Site L ↪ Wires L n k :=
  ⟨fun x => Sum.inl (x, 0), fun _ _ h => (Prod.ext_iff.mp (Sum.inl.inj h)).1⟩

omit [NeZero L] in
theorem mem_flags (f : Step n × Fin k) : (Sum.inr f : Wires L n k) ∈ flags L n k :=
  mem_map.mpr ⟨f, mem_univ f, rfl⟩

/-- The letters of the flags as a word on the digits of the steps. -/
def digitWord (z : flags L n k → Fin 2) : Word (Step n × Fin k) 2 := fun f => z ⟨Sum.inr f, mem_flags f⟩

omit [NeZero L] in
theorem flagWord_inr (z : flags L n k → Fin 2) (f : Step n × Fin k) :
    (flagWord z : Word (Wires L n k) 2) (Sum.inr f) = digitWord z f := by
  rw [flagWord, dif_pos (mem_flags f)]; rfl

omit [NeZero L] [NeZero n] in
theorem startWord_copy (w : Word (Site L) 2) (x : Site L) :
    (startWord k w : Word (Wires L n k) 2) (Sum.inl (x, 0)) = w x :=
  show (if (0 : Fin 3) = 0 then w x else 0) = w x from if_pos rfl

theorem blankEmb_wireCopy (v : Word (Wires L n k) 2) (w : Word (Site L) 2) :
    blankEmb (wireCopy L n k) v w = if v = startWord k w then 1 else 0 := by
  rw [blankEmb, of_apply]
  refine if_congr ⟨fun h => funext fun y => ?_, ?_⟩ rfl rfl
  · rcases y with ⟨x, j⟩ | f
    · by_cases hj : j = 0
      · subst hj
        exact (h.1 x).trans (startWord_copy w x).symm
      · refine (h.2 _ fun hm => ?_).trans (if_neg hj).symm
        obtain ⟨x', -, e⟩ := mem_map.mp hm
        exact hj (Prod.ext_iff.mp (Sum.inl.inj e)).2.symm
    · refine h.2 _ fun hm => ?_
      obtain ⟨x', -, e⟩ := mem_map.mp hm
      cases e
  · rintro rfl
    refine ⟨fun x => startWord_copy w x, fun y hy => ?_⟩
    rcases y with ⟨x, j⟩ | f
    · refine if_neg fun hj => hy (mem_map.mpr ⟨x, mem_univ x, ?_⟩)
      change j = 0 at hj
      subst hj
      rfl
    · rfl

/-- An operator on the blank input, at fixed letters of the digits. -/
theorem mul_blankEmb_apply (X : Op (Wires L n k) 2) (i : Word (Wires L n k) 2) (w : Word (Site L) 2) :
    (X * blankEmb (wireCopy L n k)) i w = branchMat X (i ∘ Sum.inr) (i ∘ Sum.inl) w := by
  rw [Matrix.mul_apply, sum_eq_single (startWord k w)]
  · rw [blankEmb_wireCopy, if_pos rfl, mul_one, branchMat, submatrix_apply, Sum.elim_comp_inl_inr]
  · intro v _ hv
    rw [blankEmb_wireCopy, if_neg hv, mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- **The rows of a projection on digits.** Let `A` be a set of digits, and let the rows of `X |blank⟩` with a
letter other than `0` at a digit off `A` vanish. Then the projection on the letters of `z` in `A` leaves one
word of digits. -/
theorem letterProj_mul_blankEmb (X : Op (Wires L n k) 2) {A : Finset (Wires L n k)} (hA : A ⊆ flags L n k)
    (z : flags L n k → Fin 2) {z₀ : Word (Step n × Fin k) 2} (h₁ : ∀ f, Sum.inr f ∈ A → z₀ f = digitWord z f)
    (h₂ : ∀ f, Sum.inr f ∉ A → z₀ f = 0)
    (h : ∀ z' : Word (Step n × Fin k) 2, (∃ f, Sum.inr f ∉ A ∧ z' f ≠ 0) → branchMat X z' = 0) :
    letterProj A (flagWord z) * (X * blankEmb (wireCopy L n k)) = withLetters z₀ (branchMat X z₀) := by
  ext i w
  rw [letterProj, diagonal_mul, mul_blankEmb_apply, withLetters, of_apply]
  by_cases hi : i ∘ Sum.inr = z₀
  · rw [if_pos hi, if_pos, one_mul, hi]
    intro y hy
    obtain ⟨f, -, rfl⟩ := mem_map.mp (hA hy)
    change i (Sum.inr f) = flagWord z (Sum.inr f)
    rw [flagWord_inr, ← h₁ f hy]
    exact congrFun hi f
  · rw [if_neg hi]
    split_ifs with ha
    · obtain ⟨f, hf⟩ : ∃ f, (i ∘ Sum.inr) f ≠ z₀ f := Function.ne_iff.mp hi
      have hfA : Sum.inr f ∉ A := fun hfA => hf (by
        rw [h₁ f hfA, ← flagWord_inr]; exact ha _ hfA)
      rw [h _ ⟨f, hfA, by rw [← h₂ f hfA]; exact hf⟩, Matrix.zero_apply, mul_zero]
    · rw [zero_mul]

end Wires

namespace BranchLists

section Letters
variable {W F Ph : Type*} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] [Fintype Ph] {q : ℕ}

omit [Fintype W] [DecidableEq W] [DecidableEq F] [Fintype Ph] in
theorem withLetters_apply (z : Word F q) (Φ : Matrix (Word W q) Ph ℂ) (i : Word (W ⊕ F) q) (x : Ph) :
    withLetters z Φ i x = if i ∘ Sum.inr = z then Φ (i ∘ Sum.inl) x else 0 := rfl

omit [Fintype W] [DecidableEq W] [DecidableEq F] in
theorem withLetters_mul {Ph' : Type*} (z : Word F q) (Φ : Matrix (Word W q) Ph ℂ) (Ψ : Matrix Ph Ph' ℂ) :
    withLetters z Φ * Ψ = withLetters z (Φ * Ψ) := by
  ext i x
  rw [Matrix.mul_apply, withLetters_apply]
  split_ifs with h
  · rw [Matrix.mul_apply]
    exact sum_congr rfl fun y _ => by rw [withLetters_apply, if_pos h]
  · exact sum_eq_zero fun y _ => by rw [withLetters_apply, if_neg h, zero_mul]

omit [Fintype Ph] in
theorem gram_withLetters (z : Word F q) (Φ : Matrix (Word W q) Ph ℂ) :
    (withLetters z Φ)ᴴ * withLetters z Φ = Φᴴ * Φ := by
  ext x y
  rw [Matrix.mul_apply, sum_words, Matrix.mul_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single z]
  · rw [conjTranspose_apply, withLetters, of_apply, of_apply, if_pos (Sum.elim_comp_inr u z),
      Sum.elim_comp_inl, if_pos (Sum.elim_comp_inr u z), conjTranspose_apply]
  · intro z' _ hz
    rw [withLetters, of_apply, if_neg (by rwa [Sum.elim_comp_inr]), mul_zero]
  · exact fun h => absurd (mem_univ _) h

theorem expectOn_smul (s : ℝ) (Φ : Matrix (Word W q) Ph ℂ) (A : Op W q) :
    expectOn ((s : ℂ) • Φ) A = ((s ^ 2 : ℝ) : ℂ) * expectOn Φ A := by
  rw [expectOn, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    smul_eq_mul, expectOn, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]

theorem sqNorm_smul [NeZero q] (s : ℝ) (Φ : Matrix (Word W q) Ph ℂ) :
    sqNorm ((s : ℂ) • Φ) = s ^ 2 * sqNorm Φ := by
  rw [sqNorm_eq_expectOn, sqNorm_eq_expectOn, expectOn_smul, Complex.re_ofReal_mul]

/-- The decay does not depend on the normalization. -/
theorem _root_.LocalExpectations.Clusters.smul [NeZero q] {L : ℕ} {pos : W → Site L} {Λ : ℝ}
    {Φ : Matrix (Word W q) Ph ℂ} (h : Clusters pos Λ Φ) (s : ℝ) : Clusters pos Λ ((s : ℂ) • Φ) := by
  intro X Y A B d hA hB hA1 hB1 hd
  have h₁ := h X Y A B d hA hB hA1 hB1 hd
  rw [expectOn_smul, expectOn_smul, expectOn_smul, sqNorm_smul]
  have e : ((s ^ 2 : ℝ) : ℂ) * expectOn Φ (A * B) * ((s ^ 2 * sqNorm Φ : ℝ) : ℂ) -
      ((s ^ 2 : ℝ) : ℂ) * expectOn Φ A * (((s ^ 2 : ℝ) : ℂ) * expectOn Φ B) =
        (((s ^ 2) ^ 2 : ℝ) : ℂ) * (expectOn Φ (A * B) * sqNorm Φ - expectOn Φ A * expectOn Φ B) := by
    push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (s ^ 2) ^ 2 * ‖expectOn Φ (A * B) * sqNorm Φ - expectOn Φ A * expectOn Φ B‖
      ≤ (s ^ 2) ^ 2 * (Λ * #X * #Y * Real.exp (-(d / Λ)) * sqNorm Φ ^ 2) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

end Letters

end BranchLists

/-! ### The vectors of a local instrument -/

section Instrument
variable {L R n k : ℕ} [NeZero L] [NeZero n] {b : ℝ} (G : Scales L R) (H : Interaction L 2 R b)
  {pos : Wires L n k → Site L} {κ : ℝ} {r : ℕ} (𝒮 : Instrument (Wires L n k) 2 pos (flags L n k) κ r)

/-- **The digits of a branch without the steps near `X₀`**: the letters of `z` at the digits of the other
steps, and zeros at the digits of the near steps. -/
def farDigits (X₀ : Finset (Site L)) (z : flags L n k → Fin 2) : Word (Step n × Fin k) 2 := fun f =>
  if Sum.inr f ∈ stepDigits (farPart pos r X₀ 𝒮.rounds) then digitWord z f else 0

/-- **The operations of a branch.** The product of the steps that are not near `X₀`, applied to the blank
registers, is a positive multiple of the adjoint of `N` at the digits `farDigits 𝒮 X₀ z`. It vanishes if a
digit of a near step is not blank. This is the last statement of `exists_instrument`. -/
structure HasOperations (X₀ : Finset (Site L)) (z : flags L n k → Fin 2)
    (N : Matrix (Word (Site L) 2) (Word (Reg L) 2) ℂ) : Prop where
  other : ∀ z' : Word (Step n × Fin k) 2,
    (∃ f, Sum.inr f ∉ stepDigits (farPart pos r X₀ 𝒮.rounds) ∧ z' f ≠ 0) →
      branchMat (stepProd (farPart pos r X₀ 𝒮.rounds)) z' = 0
  eq : ∃ c : ℝ, 0 < c ∧ branchMat (stepProd (farPart pos r X₀ 𝒮.rounds)) (farDigits 𝒮 X₀ z) = (c : ℂ) • Nᴴ

variable {𝒮} {X₀ : Finset (Site L)} {z : flags L n k → Fin 2}
  {N : Matrix (Word (Site L) 2) (Word (Reg L) 2) ℂ}

/-- The part of the output of the steps at fixed digits. -/
theorem HasOperations.letterProj_mul (h : HasOperations 𝒮 X₀ z N) : ∃ c : ℝ, 0 < c ∧
    letterProj (stepDigits (farPart pos r X₀ 𝒮.rounds)) (flagWord z) *
        (stepProd (farPart pos r X₀ 𝒮.rounds) * blankEmb (wireCopy L n k)) =
      withLetters (farDigits 𝒮 X₀ z) ((c : ℂ) • Nᴴ) := by
  obtain ⟨c, hc, h₁⟩ := h.eq
  refine ⟨c, hc, ?_⟩
  rw [← h₁]
  exact letterProj_mul_blankEmb _ (stepDigits_subset _) z (fun f hf => if_pos hf)
    (fun f hf => if_neg hf) h.other

/-- The matrix of a branch, as the operations of the pattern after the frame. -/
theorem exists_conjTranspose_branchMatrix (N : Matrix (Word (Site L) 2) (Word (Reg L) 2) ℂ) :
    ∃ t : ℝ, 0 < t ∧
      Nᴴ * (frame G H * gibbsRoot (gibbsOf H)) = (t : ℂ) • (branchMatrix G H N)ᴴ := by
  obtain ⟨t, ht, hroot⟩ := exists_gibbsRoot_eq H.energy (energy_isHermitian H)
  refine ⟨t, ht, ?_⟩
  have hR : (GibbsDepth.gibbsRoot H.energy)ᴴ = GibbsDepth.gibbsRoot H.energy :=
    Restoration.gibbsRoot_isHermitian (energy_isHermitian H)
  have e : gibbsRoot (gibbsOf H) = (t : ℂ) • GibbsDepth.gibbsRoot H.energy := hroot
  rw [e, branchMatrix, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hR]
  simp only [Matrix.mul_smul]

/-- **The vector without the near steps** is the vector of a branch, with fixed letters at the digits. -/
theorem HasOperations.partialOut (h : HasOperations 𝒮 X₀ z N) : ∃ s : ℝ, 0 < s ∧
    𝒮.partialOut (inputMat G H (wireCopy L n k)) X₀ z =
      withLetters (farDigits 𝒮 X₀ z) ((s : ℂ) • (branchMatrix G H N)ᴴ) := by
  obtain ⟨c, hc, h₁⟩ := h.letterProj_mul
  obtain ⟨t, ht, h₂⟩ := exists_conjTranspose_branchMatrix G H N
  refine ⟨c * t, mul_pos hc ht, ?_⟩
  rw [Instrument.partialOut, inputMat, ← Matrix.mul_assoc (stepProd _), ← Matrix.mul_assoc (letterProj _ _),
    h₁, withLetters_mul, Matrix.smul_mul, h₂, smul_smul, ← Complex.ofReal_mul]

/-- **The decay in the vectors without the near steps**, in the form that the influence of the labels
needs. -/
theorem HasOperations.clusters (h : HasOperations 𝒮 X₀ z N) (hpos : ∀ w, pos (Sum.inl w) = w.1) {Λ : ℝ}
    (hΛ : 2 ≤ Λ) (hc : Clusters (Prod.fst : Reg L → Site L) Λ (branchMatrix G H N)ᴴ) :
    Clusters pos Λ (𝒮.partialOut (inputMat G H (wireCopy L n k)) X₀ z) := by
  obtain ⟨s, -, h₁⟩ := h.partialOut G H
  rw [h₁]
  refine Clusters.withLetters ?_ hΛ _
  have e : pos ∘ Sum.inl = (Prod.fst : Reg L → Site L) := funext hpos
  rw [e]
  exact hc.smul s

/-! ### The weights of one digit -/

section Digit
variable {i : flags L n k}

/-- **The operator of one digit**: the test of the letter `a` at the digit `i` by the steps near `i`, as an
operator on the registers. Here `T` is the test and `z₀` are the letters of the other digits. The transpose
appears because the registers are the columns of `branchMatrix`. -/
def digitOp (𝒮 : Instrument (Wires L n k) 2 pos (flags L n k) κ r) (i : flags L n k) (z : flags L n k → Fin 2)
    (a : Fin 2) : Op (Reg L) 2 :=
  (fixedPart (farDigits 𝒮 {pos i} z) ((digitTest 𝒮 i z a)ᴴ * digitTest 𝒮 i z a))ᵀ

/-- The mean of a test is a nonnegative number. -/
theorem HasOperations.mean_digitOp (h : HasOperations 𝒮 {pos i} z N) (a : Fin 2) :
    vecMean (asVector (branchMatrix G H N)) (extendOp Function.Embedding.inr (digitOp 𝒮 i z a)) =
      (digitWeight G H 𝒮 (wireCopy L n k) i z a : ℂ) := by
  obtain ⟨s, hs, h₁⟩ := h.partialOut G H
  have hs' : ((s ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hs 2).ne'
  have e : digitVec G H 𝒮 (wireCopy L n k) i z =
      withLetters (farDigits 𝒮 {pos i} z) ((s : ℂ) • (branchMatrix G H N)ᴴ) := h₁
  have e₁ : expectOn (digitVec G H 𝒮 (wireCopy L n k) i z) ((digitTest 𝒮 i z a)ᴴ * digitTest 𝒮 i z a) =
      ((s ^ 2 : ℝ) : ℂ) * expectOn (branchMatrix G H N)ᴴ
        (fixedPart (farDigits 𝒮 {pos i} z) ((digitTest 𝒮 i z a)ᴴ * digitTest 𝒮 i z a)) := by
    rw [e, expectOn_withLetters, expectOn_smul]
  have e₂ : sqNorm (digitVec G H 𝒮 (wireCopy L n k) i z) = s ^ 2 * sqNorm (branchMatrix G H N) := by
    rw [e, sqNorm_withLetters, sqNorm_smul, sqNorm_conjTranspose]
  have e₃ := expectOn_gram (digitVec G H 𝒮 (wireCopy L n k) i z) (digitTest 𝒮 i z a)
  rw [digitWeight, digitOp, vecMean_cols, e₂]
  have e₄ : (((expectOn (digitVec G H 𝒮 (wireCopy L n k) i z)
      ((digitTest 𝒮 i z a)ᴴ * digitTest 𝒮 i z a)).re : ℝ) : ℂ) =
        expectOn (digitVec G H 𝒮 (wireCopy L n k) i z) ((digitTest 𝒮 i z a)ᴴ * digitTest 𝒮 i z a) := by
    rw [e₃, Complex.ofReal_re]
  rw [Complex.ofReal_div, e₄, e₁, Complex.ofReal_mul, mul_div_mul_left _ _ hs']

theorem digitWeight_nonneg (a : Fin 2) : 0 ≤ digitWeight G H 𝒮 (wireCopy L n k) i z a := by
  rw [digitWeight, expectOn_gram, Complex.ofReal_re]
  exact div_nonneg (sqNorm_nonneg _) (sqNorm_nonneg _)

theorem vecMean_add {ι : Type*} [Fintype ι] (φ : ι → ℂ) (A B : Matrix ι ι ℂ) :
    vecMean φ (A + B) = vecMean φ A + vecMean φ B := by
  rw [vecMean, vecMean, vecMean, add_mulVec, dotProduct_add, add_div]

/-- The normalization of the conditional law of one digit is a mean, too. -/
theorem HasOperations.mean_digitOp_add (h : HasOperations 𝒮 {pos i} z N) :
    vecMean (asVector (branchMatrix G H N))
        (extendOp Function.Embedding.inr (digitOp 𝒮 i z 0 + digitOp 𝒮 i z 1)) =
      ((digitWeight G H 𝒮 (wireCopy L n k) i z 0 + digitWeight G H 𝒮 (wireCopy L n k) i z 1 : ℝ) : ℂ) := by
  rw [map_add, vecMean_add, h.mean_digitOp G H 0, h.mean_digitOp G H 1, Complex.ofReal_add]

/-- **The update of one digit.** The conditional law of the digit `i`, given all other digits, is a quotient
of two means of local operators in the vector of the branch without the steps near `i`. -/
theorem HasOperations.heatBath_eq (h : HasOperations 𝒮 {pos i} z N)
    (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, wireCopy L n k x ∉ p.blank) (a : Fin 2) :
    (heatBath ((instrumentMeasurement G H 𝒮 (wireCopy L n k) hcopy).law (gibbsOf H)) i z a : ℂ) =
      vecMean (asVector (branchMatrix G H N)) (extendOp Function.Embedding.inr (digitOp 𝒮 i z a)) /
        vecMean (asVector (branchMatrix G H N))
          (extendOp Function.Embedding.inr (digitOp 𝒮 i z 0 + digitOp 𝒮 i z 1)) := by
  rw [heatBath_instrument, h.mean_digitOp G H a, h.mean_digitOp_add G H, Complex.ofReal_div]

/-- The normalization is bounded below. -/
theorem HasOperations.le_mean_digitOp_add (h : HasOperations 𝒮 {pos i} z N) (hκ : 0 < κ)
    (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, wireCopy L n k x ∉ p.blank) :
    κ ^ (nearPart pos r {pos i} 𝒮.rounds).length ≤ (vecMean (asVector (branchMatrix G H N))
      (extendOp Function.Embedding.inr (digitOp 𝒮 i z 0 + digitOp 𝒮 i z 1))).re := by
  rw [h.mean_digitOp_add G H, Complex.ofReal_re]
  exact pow_le_digitWeight G H 𝒮 (wireCopy L n k) hcopy hκ i z

/-- The mean for one letter is at most the normalization. -/
theorem HasOperations.norm_mean_digitOp_le (h : HasOperations 𝒮 {pos i} z N) (a : Fin 2) :
    ‖vecMean (asVector (branchMatrix G H N)) (extendOp Function.Embedding.inr (digitOp 𝒮 i z a))‖ ≤
      (vecMean (asVector (branchMatrix G H N))
        (extendOp Function.Embedding.inr (digitOp 𝒮 i z 0 + digitOp 𝒮 i z 1))).re := by
  rw [h.mean_digitOp G H a, h.mean_digitOp_add G H, Complex.ofReal_re, Complex.norm_real,
    Real.norm_of_nonneg (digitWeight_nonneg G H a)]
  have h₀ := digitWeight_nonneg G H (𝒮 := 𝒮) (i := i) (z := z) 0
  have h₁ := digitWeight_nonneg G H (𝒮 := 𝒮) (i := i) (z := z) 1
  fin_cases a
  · exact le_add_of_nonneg_right h₁
  · exact le_add_of_nonneg_left h₀

/-! #### The operator of one digit is local -/

/-- The registers on which the near steps act. -/
def nearRegisters (𝒮 : Instrument (Wires L n k) 2 pos (flags L n k) κ r) (i : flags L n k) : Finset (Reg L) :=
  (stepRegion (nearPart pos r {pos i} 𝒮.rounds)).preimage Sum.inl Sum.inl_injective.injOn

theorem supportedOn_digitOp (𝒮 : Instrument (Wires L n k) 2 pos (flags L n k) κ r) (i : flags L n k)
    (z : flags L n k → Fin 2) (a : Fin 2) : SupportedOn (nearRegisters 𝒮 i) (digitOp 𝒮 i z a) :=
  supportedOn_transpose (supportedOn_fixedPart _
    ((supportedOn_stepTest _ _).conjTranspose.mul (supportedOn_stepTest _ _)))

theorem dist_nearRegisters (hpos : ∀ w, pos (Sum.inl w) = w.1) {i : flags L n k} {w : Reg L}
    (hw : w ∈ nearRegisters 𝒮 i) : Site.dist w.1 (pos i) ≤ (𝒮.rounds.length + 1) * r := by
  obtain ⟨p, hp, h⟩ := mem_stepRegion.mp (mem_preimage.mp hw)
  obtain ⟨x, hx, h₁⟩ := 𝒮.goodRounds.near_region p hp _ h
  rwa [mem_singleton.mp hx, hpos] at h₁

theorem fresh_near (𝒮 : Instrument (Wires L n k) 2 pos (flags L n k) κ r) (X₀ : Finset (Site L)) :
    (nearPart pos r X₀ 𝒮.rounds).Pairwise fun p p' => Disjoint p.blank p'.region :=
  𝒮.fresh_pairwise.sublist (nearPart_sublist _)

theorem norm_digitOp_le (𝒮 : Instrument (Wires L n k) 2 pos (flags L n k) κ r) (i : flags L n k)
    (z : flags L n k → Fin 2) (a : Fin 2) : ‖digitOp 𝒮 i z a‖ ≤ 1 := by
  rw [digitOp, GibbsDepth.norm_transpose]
  refine (norm_fixedPart_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose_mul_self]
  have h := norm_stepTest_le (fresh_near 𝒮 {pos i}) (flagWord (Function.update z i a))
  exact mul_le_one₀ h (norm_nonneg _) h

/-- The digit `i` is written by a step near `i`. -/
theorem mem_stepDigits_near (𝒮 : Instrument (Wires L n k) 2 pos (flags L n k) κ r) (i : flags L n k) :
    (i : Wires L n k) ∈ stepDigits (nearPart pos r {pos i} 𝒮.rounds) := by
  obtain ⟨p, hp, hi⟩ := 𝒮.cover i i.2
  rcases mem_near_or_far (pos := pos) (r := r) (X₀ := {pos i}) hp with h | h
  · exact mem_stepDigits.mpr ⟨p, h, hi⟩
  · exact absurd (mem_singleton_self _) (farPart_notMem p h i (p.blank_subset (p.digits_subset hi)))

/-- The steps of a list are isometric on the blank words. -/
theorem norm_steps_le {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {Fl : Finset W} {κ : ℝ}
    {l : List (FlagStep W q Fl κ)} (hf : l.Pairwise fun p p' => Disjoint p.blank p'.region) :
    ‖stepProd l * blankProj (stepBlank l)‖ ≤ 1 := by
  have h₁ : (stepProd l * blankProj (stepBlank l))ᴴ * (stepProd l * blankProj (stepBlank l)) =
      blankProj (stepBlank l) := by
    refine isoProd_iso (l.map FlagStep.toIsoStep) (List.pairwise_map.mpr hf) fun p hp w hw => ?_
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact mem_stepBlank.mpr ⟨p', hp', hw⟩
  have h₂ := l2_opNorm_conjTranspose_mul_self (stepProd l * blankProj (stepBlank l))
  rw [h₁] at h₂
  have h₃ : ‖(blankProj (stepBlank l) : Op W q)‖ ≤ 1 := norm_letterProj_le _ _
  nlinarith [norm_nonneg (stepProd l * blankProj (stepBlank l))]

/-- **The two letters of a digit together** still give an operator of norm at most one. -/
theorem norm_digitOp_add_le (𝒮 : Instrument (Wires L n k) 2 pos (flags L n k) κ r) (i : flags L n k)
    (z : flags L n k → Fin 2) : ‖digitOp 𝒮 i z 0 + digitOp 𝒮 i z 1‖ ≤ 1 := by
  set l := nearPart pos r {pos i} 𝒮.rounds with hl
  set B : Op (Wires L n k) 2 := stepProd l * blankProj (stepBlank l) with hB
  set P : Fin 2 → Op (Wires L n k) 2 := fun a =>
    letterProj (stepDigits l) (flagWord (Function.update z i a)) with hP
  have hB1 : ‖B‖ ≤ 1 := norm_steps_le (fresh_near 𝒮 {pos i})
  have hgram : ∀ a, (digitTest 𝒮 i z a)ᴴ * digitTest 𝒮 i z a = Bᴴ * P a * B := fun a => by
    have e : digitTest 𝒮 i z a = P a * B := rfl
    rw [e, conjTranspose_mul]
    calc Bᴴ * (P a)ᴴ * (P a * B) = Bᴴ * ((P a)ᴴ * P a) * B := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [letterProj_gram]
  -- the two projections are orthogonal
  have hP1 : ‖P 0 + P 1‖ ≤ 1 := by
    have e : P 0 + P 1 = diagonal fun y =>
        (if AgreeOn (stepDigits l) y (flagWord (Function.update z i 0)) then (1 : ℂ) else 0) +
          if AgreeOn (stepDigits l) y (flagWord (Function.update z i 1)) then 1 else 0 := by
      rw [hP]
      exact diagonal_add _ _
    rw [e, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y => ?_
    split_ifs with h₀ h₁
    · exfalso
      have hi := mem_stepDigits_near 𝒮 i
      have e₀ := (h₀ i hi).symm.trans (h₁ i hi)
      rw [flagWord, flagWord, dif_pos i.2, dif_pos i.2, Function.update_self, Function.update_self] at e₀
      exact absurd e₀ (by decide)
    all_goals simp
  have e : digitOp 𝒮 i z 0 + digitOp 𝒮 i z 1 =
      (fixedPart (farDigits 𝒮 {pos i} z) (Bᴴ * (P 0 + P 1) * B))ᵀ := by
    rw [digitOp, digitOp, ← transpose_add, hgram, hgram, Matrix.mul_add, Matrix.add_mul]
    rfl
  rw [e, GibbsDepth.norm_transpose]
  refine (norm_fixedPart_le _ _).trans ?_
  calc ‖Bᴴ * (P 0 + P 1) * B‖ ≤ ‖Bᴴ‖ * ‖P 0 + P 1‖ * ‖B‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * 1 * 1 := by
        rw [l2_opNorm_conjTranspose]
        gcongr
    _ = 1 := by norm_num

/-- A digit is blank before the near steps exactly if it is a digit of a near step. -/
theorem mem_far_iff (𝒮 : Instrument (Wires L n k) 2 pos (flags L n k) κ r) (X₀ : Finset (Site L))
    (f : Step n × Fin k) : Sum.inr f ∈ stepDigits (farPart pos r X₀ 𝒮.rounds) ↔
      Sum.inr f ∉ stepDigits (nearPart pos r X₀ 𝒮.rounds) := by
  constructor
  · intro h h'
    obtain ⟨p, hp, h₁⟩ := mem_stepDigits.mp h
    obtain ⟨p', hp', h₂⟩ := mem_stepDigits.mp h'
    exact disjoint_left.mp (rel_near_far (fun _ _ h => h.symm) 𝒮.digits_disjoint p' hp' p hp) h₂ h₁
  · intro h
    have h₁ := 𝒮.flags_eq X₀ ▸ mem_flags (L := L) f
    exact (mem_union.mp h₁).resolve_left h

/-- An operator at fixed letters depends only on the letters in its support. -/
theorem _root_.LocalExpectations.BranchLists.fixedPart_congr {W F : Type*} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {q : ℕ} {z z' : Word F q} {X : Finset (W ⊕ F)} {A : Op (W ⊕ F) q}
    (hA : SupportedOn X A) (h : ∀ f, Sum.inr f ∈ X → z f = z' f) : fixedPart z A = fixedPart z' A := by
  ext u v
  rw [fixedPart, fixedPart, of_apply, of_apply]
  by_cases huv : AgreeOff X (Sum.elim u z) (Sum.elim v z)
  · have huv' : AgreeOff X (Sum.elim u z') (Sum.elim v z') := by
      rintro (w | f) hw
      · exact huv (Sum.inl w) hw
      · rfl
    refine hA.same _ _ _ _ huv huv' ?_ ?_ <;>
    · rintro (w | f) hw
      · rfl
      · exact h f hw
  · have huv' : ¬ AgreeOff X (Sum.elim u z') (Sum.elim v z') := fun h' => huv (by
      rintro (w | f) hw
      · exact h' (Sum.inl w) hw
      · rfl)
    rw [hA.zero _ _ huv, hA.zero _ _ huv']

theorem digitTest_congr {𝒮 𝒮' : Instrument (Wires L n k) 2 pos (flags L n k) κ r} {i : flags L n k}
    {z z' : flags L n k → Fin 2}
    (hs : nearPart pos r {pos i} 𝒮.rounds = nearPart pos r {pos i} 𝒮'.rounds)
    (hz : ∀ f, Sum.inr f ∈ stepRegion (nearPart pos r {pos i} 𝒮.rounds) → digitWord z f = digitWord z' f)
    (a : Fin 2) : digitTest 𝒮 i z a = digitTest 𝒮' i z' a := by
  have h₁ : digitTest 𝒮 i z a =
      stepTest (nearPart pos r {pos i} 𝒮.rounds) (flagWord (Function.update z' i a)) := by
    refine stepTest_congr fun w hw => ?_
    obtain ⟨p, hp, h₁⟩ := mem_stepDigits.mp hw
    obtain ⟨f, -, rfl⟩ := mem_map.mp (p.digits_flags h₁)
    have h₂ := hz f (mem_stepRegion.mpr ⟨p, hp, p.blank_subset (p.digits_subset h₁)⟩)
    change flagWord (Function.update z i a) (Sum.inr f) = flagWord (Function.update z' i a) (Sum.inr f)
    by_cases hi : (Sum.inr f : Wires L n k) = i
    · have hi' : (⟨Sum.inr f, mem_flags f⟩ : flags L n k) = i := Subtype.ext hi
      rw [flagWord_inr, flagWord_inr, digitWord, digitWord, hi', Function.update_self, Function.update_self]
    · rw [flagWord_update z i a hi, flagWord_update z' i a hi, flagWord_inr, flagWord_inr, h₂]
  rw [h₁, hs]

/-- **Locality of the operator of one digit.** It depends only on the near steps, and on the letters of the
digits that these steps use. -/
theorem digitOp_congr {𝒮 𝒮' : Instrument (Wires L n k) 2 pos (flags L n k) κ r} {i : flags L n k}
    {z z' : flags L n k → Fin 2}
    (hs : nearPart pos r {pos i} 𝒮.rounds = nearPart pos r {pos i} 𝒮'.rounds)
    (hz : ∀ f, Sum.inr f ∈ stepRegion (nearPart pos r {pos i} 𝒮.rounds) → digitWord z f = digitWord z' f)
    (a : Fin 2) : digitOp 𝒮 i z a = digitOp 𝒮' i z' a := by
  have h₁ : SupportedOn (stepRegion (nearPart pos r {pos i} 𝒮.rounds))
      ((digitTest 𝒮 i z a)ᴴ * digitTest 𝒮 i z a) :=
    (supportedOn_stepTest _ _).conjTranspose.mul (supportedOn_stepTest _ _)
  have h₂ : ∀ f, Sum.inr f ∈ stepRegion (nearPart pos r {pos i} 𝒮.rounds) →
      farDigits 𝒮 {pos i} z f = farDigits 𝒮' {pos i} z' f := fun f hf => by
    rw [farDigits, farDigits]
    refine if_congr ?_ (hz f hf) rfl
    rw [mem_far_iff, mem_far_iff, hs]
  rw [digitOp, digitOp, fixedPart_congr h₁ h₂, digitTest_congr hs hz]

end Digit

/-! ### The states of the branches -/

omit [NeZero L] in
theorem farPart_empty {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {pos : W → Site L}
    {Fl : Finset W} {κ : ℝ} {r : ℕ} (ls : List (List (FlagStep W q Fl κ))) :
    farPart pos r ∅ ls = ls.flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [farPart, List.flatten_cons, ih, List.filter_eq_self.mpr fun p _ => ?_]
    rw [decide_eq_true_eq]
    rintro ⟨w, -, x, hx, -⟩
    exact notMem_empty x hx

theorem stepDigits_all : stepDigits (farPart pos r ∅ 𝒮.rounds) = flags L n k := by
  refine Subset.antisymm (stepDigits_subset _) fun f hf => ?_
  rw [farPart_empty]
  exact mem_stepDigits.mpr (𝒮.cover f hf)

/-- **The effect of a label** is given by the operations of the pattern. This is the hypothesis of
`decays_branch`. -/
theorem HasOperations.effect_eq (h : HasOperations 𝒮 ∅ z N) : ∃ a : ℝ, 0 < a ∧
    effect G H 𝒮 (wireCopy L n k) z = (a : ℂ) • ((frame G H)ᴴ * (N * Nᴴ) * frame G H) := by
  obtain ⟨c, hc, h₁⟩ := h.letterProj_mul
  refine ⟨c ^ 2, pow_pos hc 2, ?_⟩
  rw [stepDigits_all, farPart_empty] at h₁
  set P : Op (Wires L n k) 2 := letterProj (flags L n k) (flagWord z) with hP
  have hS : 𝒮.op = stepProd 𝒮.rounds.flatten := rfl
  have h₂ := congrArg (fun M : Matrix (Word (Wires L n k) 2) (Word (Site L) 2) ℂ => Mᴴ * M) h₁
  beta_reduce at h₂
  rw [gram_withLetters, conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq] at h₂
  have hPP : Pᴴ * P = P := letterProj_gram _ _
  have h₃ : (blankEmb (wireCopy L n k))ᴴ * ((𝒮.op)ᴴ * P * 𝒮.op) * blankEmb (wireCopy L n k) =
      ((c ^ 2 : ℝ) : ℂ) • (N * Nᴴ) := by
    rw [← h₂, hS, conjTranspose_mul, conjTranspose_mul]
    calc _ = (blankEmb (wireCopy L n k))ᴴ * ((stepProd 𝒮.rounds.flatten)ᴴ * (Pᴴ * P) *
          stepProd 𝒮.rounds.flatten) * blankEmb (wireCopy L n k) := by rw [hPP]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [effect, h₃, Matrix.mul_smul, Matrix.smul_mul]

/-- **The query.** The mean of an operator on the sites in the state of a branch is its mean in the vector of
the branch. -/
theorem HasOperations.trace_branch (h : HasOperations 𝒮 ∅ z N)
    (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, wireCopy L n k x ∉ p.blank) (O : Op (Site L) 2) :
    trace ((instrumentMeasurement G H 𝒮 (wireCopy L n k) hcopy).branch (gibbsOf H) z * O) =
      vecMean (asVector (branchMatrix G H N)) (extendOp Function.Embedding.inl O) := by
  obtain ⟨a, ha, h₁⟩ := h.effect_eq G H
  exact trace_branch_mul (instrumentMeasurement G H 𝒮 (wireCopy L n k) hcopy) z ha.ne' h₁ O

/-- **Decay in the states of the branches.** -/
theorem HasOperations.decays (h : HasOperations 𝒮 ∅ z N)
    (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, wireCopy L n k x ∉ p.blank) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hc : Clusters (id : Site L → Site L) Λ (branchMatrix G H N)) :
    Decays ((instrumentMeasurement G H 𝒮 (wireCopy L n k) hcopy).branch (gibbsOf H) z) Λ := by
  obtain ⟨a, -, h₁⟩ := h.effect_eq G H
  exact decays_branch hΛ hc (instrumentMeasurement G H 𝒮 (wireCopy L n k) hcopy) z h₁

/-! ### Numbered labels -/

section Relabel
variable {I : Type*} [Fintype I] [DecidableEq I] (e : flags L n k ≃ I) {z : I → Fin 2}

/-- **The query for numbered labels.** The digits are renamed by `e`. -/
theorem HasOperations.trace_branch_relabel (h : HasOperations 𝒮 ∅ (z ∘ e) N)
    (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, wireCopy L n k x ∉ p.blank) (O : Op (Site L) 2) :
    trace (((instrumentMeasurement G H 𝒮 (wireCopy L n k) hcopy).relabel e).branch (gibbsOf H) z * O) =
      vecMean (asVector (branchMatrix G H N)) (extendOp Function.Embedding.inl O) := by
  rw [Measurement.branch_relabel]
  exact h.trace_branch G H hcopy O

/-- **The update of one digit for numbered labels.** -/
theorem HasOperations.heatBath_relabel_eq {i : I} (h : HasOperations 𝒮 {pos (e.symm i)} (z ∘ e) N)
    (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, wireCopy L n k x ∉ p.blank) (a : Fin 2) :
    (heatBath (((instrumentMeasurement G H 𝒮 (wireCopy L n k) hcopy).relabel e).law (gibbsOf H)) i z a : ℂ) =
      vecMean (asVector (branchMatrix G H N))
          (extendOp Function.Embedding.inr (digitOp 𝒮 (e.symm i) (z ∘ e) a)) /
        vecMean (asVector (branchMatrix G H N)) (extendOp Function.Embedding.inr
          (digitOp 𝒮 (e.symm i) (z ∘ e) 0 + digitOp 𝒮 (e.symm i) (z ∘ e) 1)) := by
  rw [Measurement.heatBath_relabel]
  exact h.heatBath_eq G H hcopy a

/-- **Decay in the states of the branches**, for numbered labels. -/
theorem HasOperations.decays_relabel (h : HasOperations 𝒮 ∅ (z ∘ e) N)
    (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, wireCopy L n k x ∉ p.blank) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hc : Clusters (id : Site L → Site L) Λ (branchMatrix G H N)) :
    Decays (((instrumentMeasurement G H 𝒮 (wireCopy L n k) hcopy).relabel e).branch (gibbsOf H) z) Λ := by
  rw [Measurement.branch_relabel]
  exact h.decays G H hcopy hΛ hc

end Relabel

end Instrument

/-! ### The operations of the instrument of Section 4.3 -/

/-- The last statement of `exists_instrument` as `HasOperations`: for every label and every set `X₀` of left
out places the operations belong to a label pattern. -/
theorem exists_hasOperations {L n k : ℕ} [NeZero L] [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
    {c₁ c₂ ρ : ℕ} {B : ℝ} {N₁ N₂ : ℕ} {P : UniformPasses 2 sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N₁ N₂} {ζ₁ ζ₂ : ℝ}
    {pos : Wires L n k → Site L} {κ : ℝ} {r : ℕ} {𝒮 : Instrument (Wires L n k) 2 pos (flags L n k) κ r}
    {X₀ : Finset (Site L)}
    (h : ∀ z : Word (Step n × Fin k) 2,
      ((∃ f, Sum.inr f ∉ stepDigits (farPart pos r X₀ 𝒮.rounds) ∧ z f ≠ 0) →
        branchMat (stepProd (farPart pos r X₀ 𝒮.rounds)) z = 0) ∧
      ((∀ f, Sum.inr f ∉ stepDigits (farPart pos r X₀ 𝒮.rounds) → z f = 0) →
        ∃ (exc : Finset (Vtx n)) (ξ : ∀ v, P.D.Ξ v) (𝒬 : Pattern (P.C exc ξ) ζ₁ ζ₂) (c : ℝ),
          0 < c ∧ branchMat (stepProd (farPart pos r X₀ 𝒮.rounds)) z = (c : ℂ) • 𝒬.operationsᴴ))
    (z : flags L n k → Fin 2) :
    ∃ (exc : Finset (Vtx n)) (ξ : ∀ v, P.D.Ξ v) (𝒬 : Pattern (P.C exc ξ) ζ₁ ζ₂),
      HasOperations 𝒮 X₀ z 𝒬.operations := by
  obtain ⟨exc, ξ, 𝒬, c, hc, h₁⟩ := (h (farDigits 𝒮 X₀ z)).2 fun f hf => if_neg hf
  exact ⟨exc, ξ, 𝒬, fun z' => (h z').1, c, hc, h₁⟩

end LocalExpectations
