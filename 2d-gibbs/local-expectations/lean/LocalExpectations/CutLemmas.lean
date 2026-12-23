import GibbsDepth.RingMarkov
import LocalExpectations.CutVariance
import LocalExpectations.InstrumentMeasurement
import LocalExpectations.LabelInfluence

/-!
# Lemmas for the cut of the measurement at the boundary of a region

These lemmas belong to the proof of Lemma 6 with an explicit temperature dependence. The proof cuts the
thermal amplitude at the boundary of a region `Ω`, leaves out the steps of the measurement near this
boundary, and shows that the labels on the two sides are almost independent.

* `sqNorm_two_sides`: if every operator acts on one side of `Ω`, then the squared norm of the output is a
  product of two factors, one for each side.
* `sum_weight_near`: the sum of the weights over the flags that the steps near a set `X₀` write is the squared
  norm of the vector without these steps. The flags are `nearDigits`.
* `almostIndependent_of_exterior`: a law that is almost a product after summation over some labels off a set
  `B` is almost a product for given letters off `B`. The labels near `B` cost their single differences, and
  the other ones cost their mixed differences with `B`. The proof exchanges the letters off `B` between two
  words (`CutLemmas.blockSum_cross_le`).
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

/-! ### The norm factorizes over the two sides of a region -/

section Norms
variable {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W]

namespace CutLemmas

/-- The squared norm is the full trace. -/
theorem trace_gram_eq_sqNorm {q : ℕ} {Ph : Type*} [Fintype Ph] (M : Matrix (Word W q) Ph ℂ) :
    trace (Mᴴ * M) = (sqNorm M : ℂ) :=
  Complex.ext rfl (Complex.le_def.mp (posSemidef_conjTranspose_mul_self M).trace_nonneg).2.symm

section Blank
variable (copy : Site L ↪ W)

/-- The word `w` on the copy, with zeros on all other registers. -/
def blankWord (w : Word (Site L) 2) : Word W 2 := (wordEquiv copy).symm (w, fun _ => 0)

omit [Fintype W] in
theorem blankWord_copy (w : Word (Site L) 2) (x : Site L) : blankWord copy w (copy x) = w x :=
  InstrumentComparison.wordEquiv_symm_copy copy _ x

omit [Fintype W] in
theorem blankWord_off (w : Word (Site L) 2) {y : W} (hy : y ∉ univ.map copy) : blankWord copy w y = 0 :=
  InstrumentComparison.wordEquiv_symm_off copy (w, fun _ => 0) ⟨y, hy⟩

omit [Fintype W] in
theorem eq_blankWord_iff {u : Word W 2} {w : Word (Site L) 2} :
    u = blankWord copy w ↔ (∀ x, u (copy x) = w x) ∧ ∀ y ∉ univ.map copy, u y = 0 := by
  constructor
  · rintro rfl
    exact ⟨blankWord_copy copy w, fun y hy => blankWord_off copy w hy⟩
  · rintro ⟨h1, h2⟩
    funext y
    by_cases hy : y ∈ univ.map copy
    · obtain ⟨x, -, rfl⟩ := mem_map.mp hy
      rw [h1, blankWord_copy]
    · rw [h2 y hy, blankWord_off copy w hy]

theorem mul_blankEmb {n : Type*} (X : Matrix n (Word W 2) ℂ) :
    X * blankEmb copy = X.submatrix id (blankWord copy) := by
  ext i w
  rw [mul_apply, submatrix_apply, id, sum_eq_single (blankWord copy w)]
  · rw [blankEmb, of_apply, if_pos ((eq_blankWord_iff copy).mp rfl), mul_one]
  · intro u _ hu
    rw [blankEmb, of_apply, if_neg fun h => hu ((eq_blankWord_iff copy).mpr h), mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- The compression of an operator to the blank words. -/
theorem compress_eq (X : Op W 2) :
    (blankEmb copy)ᴴ * X * blankEmb copy = X.submatrix (blankWord copy) (blankWord copy) := by
  have h1 : (blankEmb copy)ᴴ * X = X.submatrix (blankWord copy) id := by
    rw [← conjTranspose_conjTranspose X, ← conjTranspose_mul, mul_blankEmb, conjTranspose_submatrix]
  rw [h1, mul_blankEmb]
  rfl

variable {copy}

omit [Fintype W] in
/-- The compression acts on the sites whose copies carry the operator. -/
theorem supportedOn_compress {U : Finset W} {K : Op W 2} (hK : SupportedOn U K) {Ω : Finset (Site L)}
    (h : ∀ x, copy x ∈ U → x ∈ Ω) : SupportedOn Ω (K.submatrix (blankWord copy) (blankWord copy)) := by
  refine SupportedOn.mono (Z := ({x | copy x ∈ U} : Finset (Site L))) ?_ fun x hx =>
    h x ((mem_filter_univ x).mp hx)
  have key : ∀ {i j : Word (Site L) 2}, AgreeOff ({x | copy x ∈ U} : Finset (Site L)) i j →
      AgreeOff U (blankWord copy i) (blankWord copy j) := fun {i j} hij y hy => by
    by_cases hc : y ∈ univ.map copy
    · obtain ⟨x, -, rfl⟩ := mem_map.mp hc
      rw [blankWord_copy, blankWord_copy]
      exact hij x fun hx => hy ((mem_filter_univ x).mp hx)
    · rw [blankWord_off copy i hc, blankWord_off copy j hc]
  have key' : ∀ {i j : Word (Site L) 2}, AgreeOn ({x | copy x ∈ U} : Finset (Site L)) i j →
      AgreeOn U (blankWord copy i) (blankWord copy j) := fun {i j} hij y hy => by
    by_cases hc : y ∈ univ.map copy
    · obtain ⟨x, -, rfl⟩ := mem_map.mp hc
      rw [blankWord_copy, blankWord_copy]
      exact hij x ((mem_filter_univ x).mpr hy)
    · rw [blankWord_off copy i hc, blankWord_off copy j hc]
  refine ⟨fun i j hij => hK.zero _ _ fun h1 => hij fun x hx => ?_, fun i j i' j' h1 h2 h3 h4 =>
    hK.same _ _ _ _ (key h1) (key h2) (key' h3) (key' h4)⟩
  have h2 := h1 (copy x) fun h3 => hx ((mem_filter_univ x).mpr h3)
  rwa [blankWord_copy, blankWord_copy] at h2

/-- The compression of a product of operators on disjoint registers. -/
theorem compress_mul {U₁ U₂ : Finset W} {K₁ K₂ : Op W 2} (h₁ : SupportedOn U₁ K₁) (h₂ : SupportedOn U₂ K₂)
    (hd : Disjoint U₁ U₂) : (K₁ * K₂).submatrix (blankWord copy) (blankWord copy) =
      K₁.submatrix (blankWord copy) (blankWord copy) * K₂.submatrix (blankWord copy) (blankWord copy) := by
  ext w w'
  rw [submatrix_apply, mul_apply, mul_apply]
  have hinj : Function.Injective (blankWord copy) := fun v v' h => by
    funext x
    rw [← blankWord_copy copy v x, h, blankWord_copy]
  refine (Fintype.sum_of_injective (blankWord copy) hinj _ _ (fun u hu => ?_) fun v => rfl).symm
  -- a word that is not blank off the copy
  obtain ⟨y, hy, hy0⟩ : ∃ y ∉ univ.map copy, u y ≠ 0 := by
    by_contra h
    push Not at h
    exact hu ⟨fun x => u (copy x), ((eq_blankWord_iff copy).mpr ⟨fun _ => rfl, h⟩).symm⟩
  by_cases hU : y ∈ U₁
  · rw [h₂.zero u _ fun h => hy0 ?_, mul_zero]
    rw [h y (disjoint_left.mp hd hU), blankWord_off copy w' hy]
  · rw [h₁.zero _ u fun h => hy0 ?_, zero_mul]
    rw [← h y hU, blankWord_off copy w hy]

end Blank

end CutLemmas

open CutLemmas

/-- **The norm factorizes over the two sides of a region.** The operators `T₁` and `A₁` act on one side of the
region `Ω`, and the operators `T₂` and `A₂` act on the other side. -/
theorem sqNorm_two_sides {pos : W → Site L} {copy : Site L ↪ W} (hc : ∀ x, pos (copy x) = x)
    {Ω : Finset (Site L)} {T₁ T₂ : Op W 2} {U₁ U₂ : Finset W} (h₁ : SupportedOn U₁ T₁)
    (h₂ : SupportedOn U₂ T₂) (hU₁ : ∀ w ∈ U₁, pos w ∈ Ω) (hU₂ : ∀ w ∈ U₂, pos w ∉ Ω) {A₁ A₂ : Op (Site L) 2}
    (hA₁ : SupportedOn Ω A₁) (hA₂ : SupportedOn Ωᶜ A₂) :
    sqNorm (T₁ * T₂ * (blankEmb copy * (A₁ * A₂)ᴴ)) = ((2 : ℝ) ^ Fintype.card (Site L))⁻¹ *
      (sqNorm (T₁ * (blankEmb copy * A₁ᴴ)) * sqNorm (T₂ * (blankEmb copy * A₂ᴴ))) := by
  have hd : Disjoint U₁ U₂ := disjoint_left.mpr fun w h h' => hU₂ w h' (hU₁ w h)
  set B := blankEmb copy with hB
  -- the compressed squares of the operators on the registers
  set C₁ : Op (Site L) 2 := (T₁ᴴ * T₁).submatrix (blankWord copy) (blankWord copy) with hC₁
  set C₂ : Op (Site L) 2 := (T₂ᴴ * T₂).submatrix (blankWord copy) (blankWord copy) with hC₂
  have sC₁ : SupportedOn Ω C₁ := supportedOn_compress (h₁.conjTranspose.mul h₁) fun x hx => hc x ▸ hU₁ _ hx
  have sC₂ : SupportedOn Ωᶜ C₂ := supportedOn_compress (h₂.conjTranspose.mul h₂) fun x hx =>
    mem_compl.mpr fun h => hU₂ _ hx (by rwa [hc])
  have hT : (T₁ * T₂)ᴴ * (T₁ * T₂) = T₁ᴴ * T₁ * (T₂ᴴ * T₂) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T₁ᴴ, ← Matrix.mul_assoc,
      h₂.conjTranspose.mul_comm (h₁.conjTranspose.mul h₁) hd.symm, Matrix.mul_assoc]
  have hC : Bᴴ * ((T₁ * T₂)ᴴ * (T₁ * T₂)) * B = C₁ * C₂ := by
    rw [hT, compress_eq, compress_mul (h₁.conjTranspose.mul h₁) (h₂.conjTranspose.mul h₂) hd]
  have hA : (A₁ * A₂)ᴴ * (A₁ * A₂) = A₁ᴴ * A₁ * (A₂ᴴ * A₂) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A₁ᴴ, ← Matrix.mul_assoc,
      hA₂.conjTranspose.mul_comm (hA₁.conjTranspose.mul hA₁) disjoint_compl_left, Matrix.mul_assoc]
  -- one trace for each side
  have hone : ∀ (T : Op W 2) (A : Op (Site L) 2),
      trace (Aᴴ * A * ((Tᴴ * T).submatrix (blankWord copy) (blankWord copy))) =
        (sqNorm (T * (B * Aᴴ)) : ℂ) := fun T A => by
    rw [← trace_gram_eq_sqNorm, ← compress_eq, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rfl
  have h3 : (sqNorm (T₁ * T₂ * (B * (A₁ * A₂)ᴴ)) : ℂ) = ((2 : ℂ) ^ Fintype.card (Site L))⁻¹ *
      (sqNorm (T₁ * (B * A₁ᴴ)) * sqNorm (T₂ * (B * A₂ᴴ))) := by
    calc (sqNorm (T₁ * T₂ * (B * (A₁ * A₂)ᴴ)) : ℂ)
        = trace ((A₁ * A₂)ᴴ * (A₁ * A₂) * (Bᴴ * ((T₁ * T₂)ᴴ * (T₁ * T₂)) * B)) := by
          rw [← hone, compress_eq]
      _ = trace (A₁ᴴ * A₁ * C₁ * (A₂ᴴ * A₂ * C₂)) := by
          rw [hC, hA, Matrix.mul_assoc, ← Matrix.mul_assoc (A₂ᴴ * A₂),
            (hA₂.conjTranspose.mul hA₂).mul_comm sC₁ disjoint_compl_left]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [RingMarkov.trace_mul_of_disjoint ((hA₁.conjTranspose.mul hA₁).mul sC₁)
            ((hA₂.conjTranspose.mul hA₂).mul sC₂), hone, hone, mul_assoc, Nat.cast_ofNat]
  apply Complex.ofReal_injective
  rw [h3]
  push_cast
  rfl

end Norms

/-! ### The near steps can be summed out -/

section Near
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {pos : W → Site L} {Fl : Finset W}
  {κ : ℝ} {r : ℕ} {Ph : Type*} [Fintype Ph]

namespace CutLemmas

/-- The tests of all words with given letters off the set `S` of flags add up to one. -/
theorem sum_letterProj_fiber {S : Finset W} {D : Finset Fl} (hD : ∀ i : Fl, i ∈ D ↔ (i : W) ∈ S) (hS : S ⊆ Fl)
    (z : Fl → Fin q) : ∑ y ∈ fiber D z, (letterProj S (flagWord y) : Op W q) = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [one_apply_eq, sum_eq_single fun k : Fl => if (k : W) ∈ S then i k else z k]
    · rw [letterProj, diagonal_apply_eq]
      refine if_pos fun w hw => ?_
      rw [flagWord, dif_pos (hS hw), if_pos hw]
    · intro y hy hne
      rw [letterProj, diagonal_apply_eq]
      refine if_neg fun h => hne ?_
      funext k
      split_ifs with hk
      · have h1 := h k hk
        rw [flagWord, dif_pos k.2] at h1
        exact h1.symm
      · exact (mem_filter_univ y).mp hy k fun h2 => hk ((hD k).mp h2)
    · refine fun h => absurd ((mem_filter_univ _).mpr fun k hk => ?_) h
      exact if_neg fun h2 => hk ((hD k).mpr h2)
  · rw [one_apply_ne hij]
    exact sum_eq_zero fun y _ => diagonal_apply_ne _ hij

/-- Tests that add up to one do not change the total squared norm. -/
theorem sum_sqNorm_letterProj {ι : Type*} {s : Finset ι} {S : Finset W} {y : ι → Word W q}
    (h : ∑ k ∈ s, (letterProj S (y k) : Op W q) = 1) (N : Matrix (Word W q) Ph ℂ) :
    ∑ k ∈ s, sqNorm (letterProj S (y k) * N) = sqNorm N := by
  have h1 : ∀ k, sqNorm (letterProj S (y k) * N) = (trace (Nᴴ * letterProj S (y k) * N)).re := fun k => by
    rw [sqNorm_mul, letterProj_gram]
    rfl
  rw [sum_congr rfl fun k _ => h1 k, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, h,
    Matrix.mul_one]
  rfl

/-- The steps preserve the squared norm of a vector that is blank where they need it. -/
theorem sqNorm_stepProd_mul {l : List (FlagStep W q Fl κ)}
    (hf : l.Pairwise fun p p' => Disjoint p.blank p'.region) {Φ : Matrix (Word W q) Ph ℂ}
    (hΦ : ∀ p ∈ l, blankProj p.blank * Φ = Φ) : sqNorm (stepProd l * Φ) = sqNorm Φ := by
  have h1 : (stepProd l * blankProj (stepBlank l))ᴴ * (stepProd l * blankProj (stepBlank l)) =
      blankProj (stepBlank l) := by
    refine isoProd_iso (l.map FlagStep.toIsoStep) (List.pairwise_map.mpr hf) fun p hp w hw => ?_
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact mem_stepBlank.mpr ⟨p', hp', hw⟩
  have h2 := blankProj_stepBlank_mul hΦ
  have h3 : stepProd l * Φ = stepProd l * blankProj (stepBlank l) * Φ := by rw [Matrix.mul_assoc, h2]
  rw [h3, sqNorm_mul, h1, expectOn, Matrix.mul_assoc, h2]
  rfl

end CutLemmas

open CutLemmas

/-- The flags that the steps near `X₀` write. -/
def nearDigits (𝒮 : Instrument W q pos Fl κ r) (X₀ : Finset (Site L)) : Finset Fl :=
  {i | (i : W) ∈ stepDigits (nearPart pos r X₀ 𝒮.rounds)}

theorem mem_nearDigits {𝒮 : Instrument W q pos Fl κ r} {X₀ : Finset (Site L)} {i : Fl} :
    i ∈ nearDigits 𝒮 X₀ ↔ (i : W) ∈ stepDigits (nearPart pos r X₀ 𝒮.rounds) := mem_filter_univ i

omit [Fintype Ph] in
/-- The vector without the near steps does not depend on the flags that these steps write. -/
theorem Instrument.partialOut_congr (𝒮 : Instrument W q pos Fl κ r) {M : Matrix (Word W q) Ph ℂ}
    {X₀ : Finset (Site L)} {y z : Fl → Fin q} (h : y ∈ fiber (nearDigits 𝒮 X₀) z) :
    𝒮.partialOut M X₀ y = 𝒮.partialOut M X₀ z := by
  have h1 : ∀ w ∈ stepDigits (farPart pos r X₀ 𝒮.rounds), (flagWord y : Word W q) w = flagWord z w :=
    fun w hw => by
      have hF : w ∈ Fl := stepDigits_subset _ hw
      rw [flagWord, flagWord, dif_pos hF, dif_pos hF]
      refine mem_fiber.mp h ⟨w, hF⟩ fun hn => ?_
      -- near and far steps write different flags
      obtain ⟨p, hp, h2⟩ := mem_stepDigits.mp (mem_nearDigits.mp hn)
      obtain ⟨p', hp', h3⟩ := mem_stepDigits.mp hw
      exact disjoint_left.mp (rel_near_far (fun _ _ h => h.symm) 𝒮.digits_disjoint p hp p' hp') h2 h3
  rw [Instrument.partialOut, Instrument.partialOut, letterProj_congr h1]

/-- **The near steps can be summed out.** The sum of the weights over the flags that the steps near `X₀` write
is the squared norm of the vector without these steps. -/
theorem sum_weight_near (𝒮 : Instrument W q pos Fl κ r) {M : Matrix (Word W q) Ph ℂ}
    (hM : ∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M) (X₀ : Finset (Site L)) (z : Fl → Fin q) :
    blockSum (𝒮.weight M) (nearDigits 𝒮 X₀) z = sqNorm (𝒮.partialOut M X₀ z) := by
  have h1 : ∀ y ∈ fiber (nearDigits 𝒮 X₀) z, 𝒮.weight M y =
      sqNorm (letterProj (stepDigits (nearPart pos r X₀ 𝒮.rounds)) (flagWord y) *
        (stepProd (nearPart pos r X₀ 𝒮.rounds) * 𝒮.partialOut M X₀ z)) := fun y hy => by
    rw [Instrument.weight, 𝒮.outcome_eq M X₀ y, 𝒮.partialOut_congr hy]
  rw [blockSum, sum_congr rfl h1, sum_sqNorm_letterProj (sum_letterProj_fiber (D := nearDigits 𝒮 X₀)
    (fun _ => mem_nearDigits) (stepDigits_subset _) z)]
  exact sqNorm_stepProd_mul (𝒮.fresh_pairwise.sublist (nearPart_sublist _)) (𝒮.blank_partialOut hM X₀ z)

end Near

/-! ### The labels off a set can be summed out -/

section Exterior
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] {π : (I → 𝒜) → ℝ}
  {B O R N F : Finset I} {T K : ℝ} {η : I → I → ℝ}

namespace CutLemmas

omit [Fintype I] [Fintype 𝒜] [DecidableEq 𝒜] in
theorem splice_union (P S : Finset I) (y z : I → 𝒜) : splice S y (splice P y z) = splice (P ∪ S) y z := by
  funext i
  by_cases hS : i ∈ S <;> by_cases hP : i ∈ P <;> simp [splice, hS, hP]

theorem splice_mem_fiber_splice (R : Finset I) {u v y z : I → 𝒜} (hu : u ∈ fiber O y) (hv : v ∈ fiber O z) :
    splice R u v ∈ fiber O (splice R y z) := mem_fiber.mpr fun i hi => by
  by_cases h : i ∈ R
  · rw [splice_of_mem h, splice_of_mem h, mem_fiber.mp hu i hi]
  · rw [splice_of_notMem h, splice_of_notMem h, mem_fiber.mp hv i hi]

omit [Fintype I] [Fintype 𝒜] [DecidableEq 𝒜] in
/-- A change of the letters on `P` changes `w` by at most `T` for every letter. -/
theorem abs_splice_sub_le {w : (I → 𝒜) → ℝ} {P : Finset I}
    (hT : ∀ i ∈ P, ∀ z a, |w (Function.update z i a) - w z| ≤ T) (y z : I → 𝒜) :
    |w (splice P y z) - w z| ≤ T * #P := by
  induction P using Finset.induction_on with
  | empty => rw [splice_empty, sub_self, abs_zero, card_empty, Nat.cast_zero, mul_zero]
  | insert i P hi ih =>
    have h1 := hT i (mem_insert_self i P) (splice P y z) (y i)
    have h2 := ih fun j hj => hT j (mem_insert_of_mem hj)
    rw [splice_insert, card_insert_of_notMem hi]
    push_cast
    calc _ = |(w (Function.update (splice P y z) i (y i)) - w (splice P y z)) +
            (w (splice P y z) - w z)| := by
          congr 1; ring
      _ ≤ T + T * #P := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = _ := by ring

omit [Fintype I] [Fintype 𝒜] [DecidableEq 𝒜] in
/-- **The mixed difference of `B` against the labels off `B`.** The labels in `N` cost their single
differences, and the labels in `F` cost their mixed differences. -/
theorem abs_mixed_exterior_le {w : (I → 𝒜) → ℝ} (hF : Disjoint B F)
    (hT : ∀ i ∈ N, ∀ z a, |w (Function.update z i a) - w z| ≤ T)
    (hη : ∀ i j, i ≠ j → ∀ z a b, |w (Function.update (Function.update z i a) j b) -
      w (Function.update z i a) - w (Function.update z j b) + w z| ≤ η i j) (y z : I → 𝒜) :
    |w (splice (B ∪ (N ∪ F)) y z) - w (splice B y z) - w (splice (N ∪ F) y z) + w z| ≤
      2 * T * #N + ∑ i ∈ B, ∑ j ∈ F, η i j := by
  have h1 := abs_mixed_le hη hF y z
  have h2 := abs_splice_sub_le hT y (splice (B ∪ F) y z)
  have h3 := abs_splice_sub_le hT y (splice F y z)
  rw [splice_union, union_assoc, union_comm F N] at h2
  rw [splice_union, union_comm F N] at h3
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

/-- **An exchange of the labels off `B` after summation.** Let `p` and `p'` be words with the same letters off
`B`, and let `R` be a set of labels off `B`. If the exchange of the letters on `R` costs at most the factor
`K` for every pair of words, then it costs at most the factor `K` after summation over the letters on
`O ⊆ B`. -/
theorem blockSum_cross_le (hO : O ⊆ B) (hR : Disjoint B R)
    (hK : ∀ y z, π (splice R y z) * π (splice B y z) ≤ K * (π (splice (B ∪ R) y z) * π z)) {p p' : I → 𝒜}
    (hp : p' ∈ fiber B p) : blockSum π (O ∪ R) p * blockSum π O p' ≤
      K * (blockSum π (O ∪ R) p' * blockSum π O p) := by
  have hd : Disjoint R O := (hR.mono_left hO).symm
  rw [union_comm O R, blockSum_union hd π p, blockSum_union hd π p', sum_fiber_splice R p' p, sum_mul,
    sum_mul, mul_sum]
  refine sum_le_sum fun o₀ ho₀ => ?_
  -- all letters are equal off `B ∪ R`
  have hoff : ∀ i, i ∉ B → i ∉ R → o₀ i = p' i := fun i hB hR' => by
    rw [mem_fiber.mp ho₀ i hR', mem_fiber.mp hp i hB]
  simp only [blockSum]
  rw [sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product', mul_sum]
  calc ∑ u ∈ fiber O o₀ ×ˢ fiber O p', π u.1 * π u.2
      ≤ ∑ u ∈ fiber O o₀ ×ˢ fiber O p', K * (π (splice R u.1 u.2) * π (splice R u.2 u.1)) := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨h1, h2⟩ := mem_product.mp hu
        have e0 : ∀ i, i ∉ B → i ∉ R → u.1 i = u.2 i := fun i hB hR' => by
          rw [mem_fiber.mp h1 i fun h => hB (hO h), mem_fiber.mp h2 i fun h => hB (hO h), hoff i hB hR']
        have h3 := hK (splice R u.1 u.2) (splice R u.2 u.1)
        have e1 : splice R (splice R u.1 u.2) (splice R u.2 u.1) = u.1 := splice_splice R u.2 u.1
        have e2 : splice B (splice R u.1 u.2) (splice R u.2 u.1) = u.2 := by
          funext i
          by_cases hB : i ∈ B
          · rw [splice_of_mem hB, splice_of_notMem (disjoint_left.mp hR hB)]
          · rw [splice_of_notMem hB]
            by_cases hR' : i ∈ R
            · rw [splice_of_mem hR']
            · rw [splice_of_notMem hR', e0 i hB hR']
        have e3 : splice (B ∪ R) (splice R u.1 u.2) (splice R u.2 u.1) = splice R u.1 u.2 := by
          funext i
          by_cases h : i ∈ B ∪ R
          · rw [splice_of_mem h]
          · rw [splice_of_notMem h]
            rw [mem_union, not_or] at h
            rw [splice_of_notMem h.2, splice_of_notMem h.2, e0 i h.1 h.2]
        rwa [e1, e2, e3] at h3
    _ = ∑ v ∈ fiber O (splice R o₀ p') ×ˢ fiber O p, K * (π v.1 * π v.2) := by
        have ep : splice R p' o₀ = p := by
          funext i
          by_cases hR' : i ∈ R
          · rw [splice_of_mem hR', mem_fiber.mp hp i (disjoint_right.mp hR hR')]
          · rw [splice_of_notMem hR', mem_fiber.mp ho₀ i hR']
        refine sum_nbij' (fun u => (splice R u.1 u.2, splice R u.2 u.1))
          (fun v => (splice R v.1 v.2, splice R v.2 v.1)) (fun u hu => ?_) (fun v hv => ?_)
          (fun u _ => Prod.ext (splice_splice R u.2 u.1) (splice_splice R u.1 u.2))
          (fun v _ => Prod.ext (splice_splice R v.2 v.1) (splice_splice R v.1 v.2)) fun u _ => rfl
        · obtain ⟨h1, h2⟩ := mem_product.mp hu
          exact mem_product.mpr ⟨splice_mem_fiber_splice R h1 h2, ep ▸ splice_mem_fiber_splice R h2 h1⟩
        · obtain ⟨h1, h2⟩ := mem_product.mp hv
          rw [← ep] at h2
          have h3 := splice_mem_fiber_splice R h1 h2
          have h4 := splice_mem_fiber_splice R h2 h1
          rw [splice_splice] at h3 h4
          exact mem_product.mpr ⟨h3, h4⟩

end CutLemmas

open CutLemmas

/-- **The labels off `B` can be summed out.** Let `N` and `F` be sets of labels off `B`. If the law is almost
a product after summation over the letters on `B \ (X ∪ Y)`, `N` and `F`, then it is almost a product for
given letters off `B`. Every label in `N` costs `4 T`, and the labels in `F` cost their mixed differences with
`B`. -/
theorem almostIndependent_of_exterior (hπ : ∀ z, 0 < π z) {X Y Ω : Finset I} {V : ℝ} (hX : X ⊆ B)
    (hY : Y ⊆ B) (hXΩ : X ⊆ Ω) (hYΩ : Disjoint Y Ω) (hN : Disjoint B N) (hF : Disjoint B F)
    (hT : ∀ i ∈ N, ∀ z a, |Real.log (π (Function.update z i a)) - Real.log (π z)| ≤ T)
    (hη : ∀ i j, i ≠ j → ∀ z a b, |Real.log (π (Function.update (Function.update z i a) j b)) -
      Real.log (π (Function.update z i a)) - Real.log (π (Function.update z j b)) + Real.log (π z)| ≤ η i j)
    (hV : ∀ z y, blockSum π (B \ (X ∪ Y) ∪ (N ∪ F)) z * blockSum π (B \ (X ∪ Y) ∪ (N ∪ F)) y ≤
      Real.exp V * (blockSum π (B \ (X ∪ Y) ∪ (N ∪ F)) (splice Ω y z) *
        blockSum π (B \ (X ∪ Y) ∪ (N ∪ F)) (splice Ω z y))) :
    AlmostIndependent π B X Y (V + 4 * T * #N + 2 * ∑ i ∈ B, ∑ j ∈ F, η i j) := by
  have hXY : Disjoint X Y := (hYΩ.mono_right hXΩ).symm
  refine .of_cross hX hY hXY fun z y hy => ?_
  set k := 2 * T * #N + ∑ i ∈ B, ∑ j ∈ F, η i j with hk
  set O := B \ (X ∪ Y) with hO
  have hR : Disjoint B (N ∪ F) := disjoint_union_right.mpr ⟨hN, hF⟩
  -- the exchange of the letters on `N ∪ F`
  have hK : ∀ y z, π (splice (N ∪ F) y z) * π (splice B y z) ≤
      Real.exp k * (π (splice (B ∪ (N ∪ F)) y z) * π z) := fun y z => by
    have h1 := (abs_le.mp (abs_mixed_exterior_le (w := fun z => Real.log (π z)) hF hT hη y z)).1
    beta_reduce at h1
    rw [← Real.exp_log (hπ (splice (N ∪ F) y z)), ← Real.exp_log (hπ (splice B y z)),
      ← Real.exp_log (hπ (splice (B ∪ (N ∪ F)) y z)), ← Real.exp_log (hπ z), ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcross : ∀ {p p' : I → 𝒜}, p' ∈ fiber B p → blockSum π (O ∪ (N ∪ F)) p * blockSum π O p' ≤
      Real.exp k * (blockSum π (O ∪ (N ∪ F)) p' * blockSum π O p) := fun hp =>
    blockSum_cross_le sdiff_subset hR hK hp
  -- the words after the exchange of the letters on `Y` or on `X`
  set a := splice Y y z with ha
  set b := splice X y z with hb
  have h1 := hcross (p := z) (p' := a) (splice_mem_fiber hY y z)
  have h2 := hcross (p := y) (p' := b) (mem_fiber.mpr fun i hi => by
    rw [hb, splice_of_notMem fun h => hi (hX h), mem_fiber.mp hy i hi])
  have e1 : splice Ω a b = z := by
    funext i
    by_cases hi : i ∈ Ω
    · rw [splice_of_mem hi, ha, splice_of_notMem (disjoint_right.mp hYΩ hi)]
    · rw [splice_of_notMem hi, hb, splice_of_notMem fun h => hi (hXΩ h)]
  have e2 : splice Ω b a ∈ fiber (O ∪ (N ∪ F)) y := mem_fiber.mpr fun i hi => by
    have hoff : i ∉ X → i ∉ Y → z i = y i := fun hx hy' => by
      refine (mem_fiber.mp hy i fun hB => hi (mem_union_left _ (mem_sdiff.mpr ⟨hB, ?_⟩))).symm
      rw [mem_union, not_or]
      exact ⟨hx, hy'⟩
    by_cases hΩ : i ∈ Ω
    · rw [splice_of_mem hΩ, hb]
      by_cases hx : i ∈ X
      · rw [splice_of_mem hx]
      · rw [splice_of_notMem hx, hoff hx (disjoint_right.mp hYΩ hΩ)]
    · rw [splice_of_notMem hΩ, ha]
      by_cases hy' : i ∈ Y
      · rw [splice_of_mem hy']
      · rw [splice_of_notMem hy', hoff (fun h => hΩ (hXΩ h)) hy']
  have h3 := hV a b
  rw [e1, blockSum_congr e2] at h3
  -- the common factors cancel
  set W := blockSum π O with hW
  set W' := blockSum π (O ∪ (N ∪ F)) with hW'
  have pW : ∀ u, 0 < W u := blockSum_pos hπ O
  have pW' : ∀ u, 0 < W' u := blockSum_pos hπ _
  have hexp : Real.exp (V + 4 * T * #N + 2 * ∑ i ∈ B, ∑ j ∈ F, η i j) =
      Real.exp k * Real.exp k * Real.exp V := by
    rw [← Real.exp_add, ← Real.exp_add, hk]
    congr 1
    ring
  rw [hexp]
  refine le_of_mul_le_mul_left ?_ (mul_pos (pW' z) (pW' y))
  calc W' z * W' y * (W a * W b) = W' z * W a * (W' y * W b) := by ring
    _ ≤ Real.exp k * (W' a * W z) * (Real.exp k * (W' b * W y)) :=
        mul_le_mul h1 h2 (mul_pos (pW' y) (pW b)).le
          (mul_nonneg (Real.exp_pos k).le (mul_pos (pW' a) (pW z)).le)
    _ = Real.exp k * Real.exp k * (W z * W y) * (W' a * W' b) := by ring
    _ ≤ Real.exp k * Real.exp k * (W z * W y) * (Real.exp V * (W' y * W' z)) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_pos (Real.exp_pos k) (Real.exp_pos k)).le
          (mul_pos (pW z) (pW y)).le)
    _ = _ := by ring

end Exterior

end LocalExpectations
