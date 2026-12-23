import GibbsDepth.PatchVisitOrder
import GibbsDepth.ColumnEncoders

/-!
# One visit on a patch: the Gram difference of the two families of operators

* `continuousAt_rootAmp`, `rootAmp_conj_mul`, `norm_rootAmp_sq`: the amplitudes `√C_t` are continuous at `t =
  0`, their squares are the coordinates `C_t`, and at `t = 1` they are the roots of positive numbers.
* `good_words`: a word of small degree and few deviating sites form a good set for the codes.
* `isBigO_visit`: **the order of the Gram difference** of the operators `L t` (new code, product without the
  marked gates) and `M t` (collected old code, all gates).
* `exists_delta_block`: **a small block for the Gram difference at `t = 1`**, from the order of vanishing at
  `t = 0` and blocks of bounded scale on a circle (`HasBlock.of_order`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset Asymptotics Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

namespace GibbsDepth
namespace PatchVisit
open Transport ProductLaws LocalReplacement ExactCodes GradedTransport GradedGram CircuitVisits CodeBlocks
  WordPhase QuantumCode

/-! ### Polynomials and the root amplitudes -/

section Amplitude

theorem evalP_zero {M : Type*} [AddCommMonoid M] [Module ℂ M] {N : ℕ} (hN : 1 ≤ N) (A : ℕ → M) :
    evalP N A 0 = A 0 := by
  rw [evalP, sum_eq_single 0 (fun n _ hn => by rw [zero_pow hn, zero_smul])
    (fun h => absurd (mem_range.mpr hN) h), pow_zero, one_smul]

theorem continuous_evalP {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] (N : ℕ) (A : ℕ → M) :
    Continuous (evalP N A) := by
  unfold evalP
  fun_prop

/-- A polynomial without terms below the order `n₀` is `O(t ^ n₀)`. -/
theorem isBigO_evalP {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] {N n₀ : ℕ} {A : ℕ → M}
    (h : ∀ n < n₀, A n = 0) : evalP N A =O[𝓝 0] fun t : ℂ => t ^ n₀ := by
  unfold evalP
  refine IsBigO.sum fun n _ => ?_
  by_cases hn : n < n₀
  · simp only [h n hn, smul_zero]
    exact isBigO_zero _ _
  · refine (IsBigO.of_bound ‖A n‖ (Eventually.of_forall fun t => ?_)).trans (isBigO_pow_pow (not_lt.mp hn))
    rw [norm_smul, mul_comm]

/-- Real coefficients: the conjugate value is the value at the conjugate point. -/
theorem conj_evalP {N : ℕ} {A : ℕ → ℂ} (h : ∀ n, star (A n) = A n) (t : ℂ) :
    conj (evalP N A t) = evalP N A (conj t) := by
  rw [evalP, evalP, map_sum]
  refine sum_congr rfl fun n _ => ?_
  have h1 : conj (A n) = A n := h n
  rw [smul_eq_mul, smul_eq_mul, map_mul, map_pow, h1]

variable {q : ℕ} [NeZero q] {V : Type*} [Fintype V] [DecidableEq V] {S Y : Type*} [Fintype S] [DecidableEq S]
  [Fintype Y] [DecidableEq Y] {I : Finset V} {m N₀ : ℕ}
  {Cc : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℕ → ℂ} (hN : 1 ≤ N₀) (h0 : ∀ z w, Cc z w 0 = 1)
  (hreal : ∀ z w n, star (Cc z w n) = Cc z w n) (Mg : I → Matrix (Fin (m + 2)) S (ZMod q))
  (a' a : I → Fin q × Fin q) (s' s : I → Fin (m + 2) → ZMod q)

include hN h0 in
theorem continuousAt_rootAmp (l : Word S q) (y : Word (S ⊕ Y) q) :
    ContinuousAt (fun t => rootAmp N₀ Cc Mg a' a s' s t l y) 0 := by
  unfold rootAmp
  set A := Cc (shortLabel Mg a' (seedOf y) s') (shortLabel Mg a (digits l) s) with hA
  have h1 : evalP N₀ A 0 - 1 = 0 := by rw [evalP_zero hN, hA, h0, sub_self]
  have h2 : ContinuousAt LetterFrames.cs (evalP N₀ A 0 - 1) := by
    rw [h1]
    exact (LetterFrames.differentiableAt_cs (by simp)).continuousAt
  exact ContinuousAt.comp (f := fun t => evalP N₀ A t - 1) h2
    ((continuous_evalP N₀ A).continuousAt.sub continuousAt_const)

include hN h0 hreal in
/-- **The square of the amplitudes**, with the conjugate point for the bra. -/
theorem rootAmp_conj_mul : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ (l : Word S q) (y : Word (S ⊕ Y) q),
    star (rootAmp N₀ Cc Mg a' a s' s (conj t) l y) * rootAmp N₀ Cc Mg a' a s' s t l y =
      evalP N₀ (Cc (shortLabel Mg a' (seedOf y) s') (shortLabel Mg a (digits l) s)) t := by
  refine eventually_all.mpr fun l => eventually_all.mpr fun y => ?_
  set A := Cc (shortLabel Mg a' (seedOf y) s') (shortLabel Mg a (digits l) s) with hA
  have h1 : Tendsto (fun t => ‖evalP N₀ A t - 1‖) (𝓝 0) (𝓝 0) := by
    have h2 := ((continuous_evalP N₀ A).sub (continuous_const (y := (1 : ℂ)))).norm.tendsto 0
    rwa [evalP_zero hN, hA, h0, sub_self, norm_zero] at h2
  filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with t ht
  rw [rootAmp, rootAmp, ← hA, ← conj_evalP fun n => hreal _ _ n]
  have h2 : conj (evalP N₀ A t) - 1 = conj (evalP N₀ A t - 1) := by rw [map_sub, map_one]
  rw [h2, ← LetterFrames.cs_conj ht, Complex.star_def, Complex.conj_conj, ← sq, LetterFrames.cs_sq]
  ring

omit [Fintype V] in
include hreal in
/-- The amplitudes at `t = 1`. -/
theorem norm_rootAmp_sq (h1 : ∀ z w, ‖evalP N₀ (Cc z w) 1 - 1‖ ≤ 1 / 100) (l : Word S q)
    (y : Word (S ⊕ Y) q) :
    ‖rootAmp N₀ Cc Mg a' a s' s 1 l y‖ ^ 2 =
      (evalP N₀ (Cc (shortLabel Mg a' (seedOf y) s') (shortLabel Mg a (digits l) s)) 1).re := by
  rw [rootAmp, LetterFrames.norm_cs_sq]
  set e := evalP N₀ (Cc (shortLabel Mg a' (seedOf y) s') (shortLabel Mg a (digits l) s)) 1 with he
  have h2 : conj e = e := by rw [he, conj_evalP fun n => hreal _ _ n, map_one]
  have h3 : ((e.re : ℝ) : ℂ) = e := Complex.conj_eq_iff_re.mp h2
  have h4 : |e.re - 1| ≤ 1 / 100 := by
    have h5 := h1 (shortLabel Mg a' (seedOf y) s') (shortLabel Mg a (digits l) s)
    rwa [← he, ← h3, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h5
  have h6 := (abs_le.mp h4).1
  rw [add_sub_cancel]
  conv_lhs => rw [← h3, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

end Amplitude

/-! ### The order of the Gram difference of a visit -/

section Delta
variable {q : ℕ} [NeZero q] {V : Type} [Fintype V] [DecidableEq V] {E : Type} {dist : V → V → ℕ} {C c : ℝ}
  {X y₀ κ k₁ : ℕ} {gate : E → Gate V q} {len : E → ℕ} {l l' : List E} {I : Finset V} {U : Finset I}

/-- **The good sets.** A word of degree `n` and fewer than `n₀ - n` deviating sites are not enough to see the
message. -/
theorem good_words (hC : 1 ≤ C) (H : WeakList dist C c X gate len l)
    (hs : ∀ (x : V) (r : ℕ), #(U.filter fun u : I => dist x u ≤ r) ≤ (r / y₀ + 3) ^ 2) {κ₀ a : ℝ}
      (hκ : 0 < κ₀)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (haC : 9 * C ^ 2 * a ^ 2 ≤ κ₀) (hy : 1 ≤ y₀) (hyX : y₀ ^ 4 ≤ X)
    (hX1 : 8 * C ^ 2 / κ₀ ≤ (X : ℝ) ^ (3 / 4 : ℝ)) (hX2 : 72 / κ₀ ≤ (X : ℝ) ^ (1 / 2 : ℝ))
    (hκκ : κ₀ * ((X : ℝ) / y₀) ^ 2 ≤ κ) {n₀ : ℕ} (hn₀ : (n₀ : ℝ) ≤ a * X) (hk₁ : n₀ ≤ k₁)
    {good : Finset I → Prop} (hgood : ∀ T : Finset I, FewSites U κ k₁ T → good T) {w w' : List E}
    (hw : ∀ e ∈ w, e ∈ l) (hw' : ∀ e ∈ w', e ∈ l) (T : Finset I) (hT : Disjoint T U)
    (hn : #T + (wdeg len X w + wdeg len X w') < n₀) :
    good (T ∪ ((wsupp gate w ∪ wsupp gate w').subtype (· ∈ I) ∩ U)) := by
  refine hgood _ ⟨?_, ?_⟩
  · have h1 : (T ∪ ((wsupp gate w ∪ wsupp gate w').subtype (· ∈ I) ∩ U)) ∩ U =
        (wsupp gate w ∪ wsupp gate w').subtype (· ∈ I) ∩ U := by
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hT, empty_union, inter_assoc, inter_self]
    rw [h1]
    have h2 := card_pair_sites hC H hs hw hw'
    have h3 := siteBound_le (C := C) (X := X) (y₀ := y₀) (D := ((wdeg len X w + wdeg len X w' : ℕ) : ℝ))
      hκ ha ha1
      haC hy hyX hX1 hX2 (Nat.cast_nonneg _) (le_trans (by exact_mod_cast (by omega : _ ≤ n₀)) hn₀)
    exact_mod_cast h2.trans (h3.trans hκκ)
  · have h1 : (T ∪ ((wsupp gate w ∪ wsupp gate w').subtype (· ∈ I) ∩ U)) \ U ⊆ T := fun x hx => by
      rcases mem_union.mp (mem_sdiff.mp hx).1 with h | h
      · exact h
      · exact absurd (mem_inter.mp h).2 (mem_sdiff.mp hx).2
    exact (card_le_card h1).trans (by omega)

variable {S Y' D₁ D₂ : Type} [Fintype S] [DecidableEq S] [Fintype Y'] [DecidableEq Y'] [Fintype D₁]
  [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂] {m k₀ r : ℕ} {good₁ good₂ : Finset I → Prop}

/-- **The order of the Gram difference of a visit.** The operators `L t` (new code, product without the marked
gates) and `M t` (collected old code, all gates) have the same Gram matrices up to `O(t ^ n₀)`. The good sets
contain the words of degree below `n₀`, `C_t` are the coordinates of densities `Ω_t(z)` in the graded old
basis, and the partial traces of the transport agree up to `O(t ^ n₀)`. -/
theorem isBigO_visit (hq : 2 ≤ q) (c₁ : Code q I D₁ (S ⊕ (S ⊕ Y')) 5 U good₁)
    (c₂ : Code q I D₂ (S ⊕ Y') 5 U good₂)
    (p₁ : Word D₁ q) (r₁ : I × Fin 6 → ZMod q) (p₂ : Word D₂ q) (r₂ : I × Fin 6 → ZMod q)
    {Mg : I → Matrix (Fin (m + 2)) S (ZMod q)} (hM : SmallUniform k₀ Mg) (a a' : I → Fin q × Fin q)
    (s s' : I → Fin (m + 2) → ZMod q) {w : I → Fin q} {η : I → ℝ}
    {R₀ R₀' R₁' : I → Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ} {τ : ℝ} (hτ : 0 < τ)
    (h : GradedData U w η R₀ 0 τ) (h' : GradedData U w η R₀' R₁' τ) (k : Word S q) {n₀ : ℕ}
    (hl : ∀ e ∈ l', e ∈ l)
    (hgood : ∀ w w' : List E, (∀ e ∈ w, e ∈ l) → (∀ e ∈ w', e ∈ l) → ∀ T : Finset I, Disjoint T U →
      #T + (wdeg len X w + wdeg len X w') < n₀ →
        good₁ (T ∪ ((wsupp gate w ∪ wsupp gate w').subtype (· ∈ I) ∩ U)) ∧
        good₂ (T ∪ ((wsupp gate w ∪ wsupp gate w').subtype (· ∈ I) ∩ U)))
    {N₀ : ℕ} (hN : 1 ≤ N₀) {Cc : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℕ → ℂ}
    (h0 : ∀ z w, Cc z w 0 = 1) (hreal : ∀ z w n, star (Cc z w n) = Cc z w n)
    (hC : ∀ z (n : ℕ), ∃ (ι : Type) (_ : Fintype ι) (Tl : ι → Finset I) (f : ι → (I → Fin q × Fin q) → ℂ),
      (∀ i, #(Tl i) ≤ n + r ∧ ∀ w w', (∀ x ∈ Tl i, w x = w' x) → f i w = f i w') ∧
        ∀ w, Cc z w n = ∑ i, f i w)
    (hk : n₀ + r ≤ k₀) {Ω Ξ : (I → Fin q × Fin q) → ℂ → Op V q} (hΩ : ∀ z t, SupportedOn I (Ω z t))
    (hΞ : ∀ z t, SupportedOn I (Ξ z t))
    (hcoord : ∀ z t, ∑ w', ((plaw q m a w' : ℂ) * evalP N₀ (Cc z w') t) •
      productOp (fun x => gradedDens U w η R₀ 0 t x (w' x)) = restrict I (Ω z t))
    (hξ' : ∀ z t, restrict I (Ξ z t) = productOp fun x => gradedDens U w η R₀' R₁' t x (z x))
    (htr : ∀ z, (fun t => ptrace I (Ω z t * gramT gate len X l t) - ptrace I (Ξ z t * gramT gate len X l' t))
      =O[𝓝 0] fun t => t ^ n₀)
    {L M : ℂ → Op ((S ⊕ Y') ⊕ V) q}
    (hL : L = stepOp gate len X l' I fun t => labelVecs c₂ p₂ r₂ Mg a' s' (gradedFrame U w η R₀' R₁' t))
    (hMM : M = stepOp gate len X l I fun t => charCol I (labelVecs c₁ p₁ r₁ Mg a s (gradedFrame U w η R₀ 0 t))
      (rootAmp N₀ Cc Mg a' a s' s t) k) :
    (fun t => (L (conj t))ᴴ * L t - (M (conj t))ᴴ * M t) =O[𝓝 0] fun t => t ^ n₀ := by
  -- the new columns
  obtain ⟨ι', _, w₁', w₂', B', hB', hF'⟩ := exists_gram_words gate len X l'
  have h1 := isBigO_gram_graded hq c₂ p₂ r₂ h' hτ (fun y => shortLabel Mg a' (seedOf y) s') univ
    (fun j _ => (hB' j).2.2) (n := fun j => wdeg len X (w₁' j) + wdeg len X (w₂' j)) (n₀ := n₀)
    (fun j _ T hT hn => (hgood _ _ (fun e he => hl e ((hB' j).1.subset he))
      (fun e he => hl e ((hB' j).2.1.subset he)) T hT hn).2)
  simp only [← hF'] at h1
  -- the old columns
  obtain ⟨ι, _, w₁, w₂, B, hB, hF⟩ := exists_gram_words gate len X l
  have h2 := isBigO_old_gram hq c₁ p₁ r₁ hM a s h hτ (fun j => (hB j).2.2)
    (nJ := fun j => wdeg len X (w₁ j) + wdeg len X (w₂ j)) (n₀ := n₀)
    (fun j T hT hn => (hgood _ _ (fun e he => (hB j).1.subset he) (fun e he => (hB j).2.1.subset he)
      T hT hn).1)
    hF hC hk hΩ hΞ hcoord (ξ' := fun z t x => gradedDens U w η R₀' R₁' t x (z x)) hξ' htr
    (fun y => shortLabel Mg a' (seedOf y) s') (A := fun t => rootAmp N₀ Cc Mg a' a s' s t)
    (continuousAt_rootAmp hN h0 Mg a' a s' s) (rootAmp_conj_mul hN h0 hreal Mg a' a s' s) k
  -- the operators
  have h3 : ∀ t, (L (conj t))ᴴ * L t - (M (conj t))ᴴ * M t = envIn (S ⊕ Y') I *
      ((cols I (labelVecs c₂ p₂ r₂ Mg a' s' (gradedFrame U w η R₀' R₁' (conj t))))ᴴ * gramT gate len X l' t *
        cols I (labelVecs c₂ p₂ r₂ Mg a' s' (gradedFrame U w η R₀' R₁' t)) -
      (cols I (charCol I (labelVecs c₁ p₁ r₁ Mg a s (gradedFrame U w η R₀ 0 (conj t)))
        (rootAmp N₀ Cc Mg a' a s' s (conj t)) k))ᴴ * gramT gate len X l t *
        cols I (charCol I (labelVecs c₁ p₁ r₁ Mg a s (gradedFrame U w η R₀ 0 t))
          (rootAmp N₀ Cc Mg a' a s' s t) k)) * (envIn (S ⊕ Y') I)ᴴ := fun t => by
    rw [hL, hMM]
    have h4 := stepOp_gram I gate len X l' (fun t => labelVecs c₂ p₂ r₂ Mg a' s'
      (gradedFrame U w η R₀' R₁' t)) t
    have h5 := stepOp_gram I gate len X l (fun t => charCol I (labelVecs c₁ p₁ r₁ Mg a s
      (gradedFrame U w η R₀ 0 t)) (rootAmp N₀ Cc Mg a' a s' s t) k) t
    rw [Matrix.mul_sub, Matrix.sub_mul]
    exact congrArg₂ (· - ·) h4 h5
  simp only [h3]
  have h6 := h1.sub h2
  refine IsBigO.trans (IsBigO.of_bound (‖envIn (q := q) (S ⊕ Y') I‖ * ‖(envIn (q := q) (S ⊕ Y') I)ᴴ‖)
    (Eventually.of_forall fun t => ?_)) h6
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
    (norm_nonneg _)).trans_eq ?_)
  rw [mul_right_comm]
  congr 2
  exact (sub_sub_sub_cancel_right _ _ _).symm

end Delta

/-! ### A small block for the Gram difference -/

section Small
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

/-- The product of approximations. -/
theorem norm_gram_sub_le {A A' B B' : Op W q} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ 2)
    (h : ‖A' - A‖ ≤ ε) (h' : ‖B' - B‖ ≤ ε) : ‖A'ᴴ * B' - Aᴴ * B‖ ≤ 5 * ε := by
  have h1 : A'ᴴ * B' - Aᴴ * B = (A' - A)ᴴ * B' + Aᴴ * (B' - B) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  have h2 : ‖B'‖ ≤ 3 := by
    have := norm_add_le (B' - B) B
    rw [sub_add_cancel] at this
    linarith
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have e1 : ‖(A' - A)ᴴ‖ ≤ ε := (l2_opNorm_conjTranspose (A' - A)).trans_le h
  have e2 : ‖Aᴴ‖ ≤ 2 := (l2_opNorm_conjTranspose A).trans_le hA
  have h3 : ‖(A' - A)ᴴ * B'‖ ≤ ε * 3 :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul e1 h2 (norm_nonneg _) hε)
  have h4 : ‖Aᴴ * (B' - B)‖ ≤ 2 * ε :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul e2 h' (norm_nonneg _) (by norm_num))
  linarith

/-- The depth and the work of the block of the Gram difference, from blocks with depth `d` and work `w` on `v`
spins and `K` points of the circle. -/
def deltaDepth (q v K d w : ℕ) : ℕ :=
  sumDepth q (Blocks.indexSize K) (v + (w + w + 2)) (K * sumDepth q 2 (v + (w + w)) (d + d + (d + d)))

def deltaWork (K w : ℕ) : ℕ := w + w + 2 + Blocks.indexSize K

/-- **A small block for the Gram difference of a visit.** The families `L` and `M` are holomorphic on `|t| ≤
T`, with norms at most two and approximate blocks at the scale two, and their Gram matrices agree up to `O(t ^
n₀)`. Then the Gram difference at `t = 1` has a block at the scale `16 (T / 2)^(-n₀)`, up to the errors. -/
theorem exists_delta_block (hq : 2 ≤ q) {L M : ℂ → Op W q} {T : ℝ} (hT : 4 ≤ T) {n₀ : ℕ}
    (hd : ∀ t, ‖t‖ ≤ T → DifferentiableAt ℂ L t ∧ DifferentiableAt ℂ M t)
    (hn : ∀ t, ‖t‖ ≤ T → ‖L t‖ ≤ 2 ∧ ‖M t‖ ≤ 2)
    (hord : (fun t => (L (conj t))ᴴ * L t - (M (conj t))ᴴ * M t) =O[𝓝 0] fun t => t ^ n₀)
    {d w : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hb : ∀ t, ‖t‖ ≤ T → (∃ L' : Op W q, HasBlock d w 2 L' ∧ ‖L' - L t‖ ≤ ε) ∧
      ∃ M' : Op W q, HasBlock d w 2 M' ∧ ‖M' - M t‖ ≤ ε) {K : ℕ} (hK : 1 ≤ K) :
    ∃ D : Op W q, HasBlock (deltaDepth q (Fintype.card W) K d w) (deltaWork K w) (16 * ((T / 2) ^ n₀)⁻¹) D ∧
      ‖D - ((L 1)ᴴ * L 1 - (M 1)ᴴ * M 1)‖ ≤ 20 * ε + 16 * (1 / 2) ^ K := by
  set Δ : ℂ → Op W q := fun t => (L (conj t))ᴴ * L t - (M (conj t))ᴴ * M t with hΔ
  have hT0 : 0 < T := by linarith
  have hconj : ∀ t : ℂ, ‖t‖ ≤ T → ‖conj t‖ ≤ T := fun t ht => by rwa [Complex.norm_conj]
  -- holomorphy and the bound on the disc
  have h1 : ∀ t, ‖t‖ ≤ T → DifferentiableAt ℂ Δ t := fun t ht =>
    ((CodeBlocks.differentiableAt_conj (hd _ (hconj t ht)).1).mul (hd t ht).1).sub
      ((CodeBlocks.differentiableAt_conj (hd _ (hconj t ht)).2).mul (hd t ht).2)
  have hprod : ∀ {A B : Op W q}, ‖A‖ ≤ 2 → ‖B‖ ≤ 2 → ‖Aᴴ * B‖ ≤ 4 := fun {A B} hA hB => by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    nlinarith [norm_nonneg A, norm_nonneg B]
  have h2 : ∀ t, ‖t‖ ≤ T → ‖Δ t‖ ≤ 8 := fun t ht => by
    have h3 := hprod (hn _ (hconj t ht)).1 (hn t ht).1
    have h4 := hprod (hn _ (hconj t ht)).2 (hn t ht).2
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨A, hA, hs⟩ := LetterFrames.exists_coeffs hT0 h1 h2
  have h0 : ∀ k < n₀, A k = 0 := by
    refine coeff_eq_zero_of_isBigO (F := Δ) ?_ hord
    have h3 : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < T := by
      have h4 := (continuous_norm (E := ℂ)).tendsto 0
      rw [norm_zero] at h4
      exact h4.eventually (gt_mem_nhds hT0)
    exact h3.mono fun t ht => hs t ht
  -- the points on the circle
  set τ : ℝ := T / 2 with hτ
  have hτ2 : 2 ≤ τ := by rw [hτ]; linarith
  have hτ0 : 0 < τ := by linarith
  have h2τ : 2 * τ = T := by rw [hτ]; ring
  have hζ := Complex.isPrimitiveRoot_exp K (by omega)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / K) with hζdef
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hpt : ∀ j : Fin K, ‖(τ : ℂ) * ζ ^ (j : ℕ)‖ = τ := fun j => by
    rw [norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  have hptT : ∀ j : Fin K, ‖(τ : ℂ) * ζ ^ (j : ℕ)‖ ≤ T := fun j => by rw [hpt]; linarith
  -- the blocks at the points
  have h3 : ∀ j : Fin K, ∃ F : Op W q, HasBlock (sumDepth q 2 (Fintype.card W + (w + w)) (d + d + (d + d)))
      (w + w + 2) 8 F ∧ ‖F - Δ ((τ : ℂ) * ζ ^ (j : ℕ))‖ ≤ 10 * ε := fun j => by
    set t := (τ : ℂ) * ζ ^ (j : ℕ) with ht
    obtain ⟨⟨L₁, hL₁, hL₁'⟩, M₁, hM₁, hM₁'⟩ := hb _ (hconj t (hptT j))
    obtain ⟨⟨L₂, hL₂, hL₂'⟩, M₂, hM₂, hM₂'⟩ := hb t (hptT j)
    have h4 := (hL₁.conjTranspose.mul hL₂).sub hq (hM₁.conjTranspose.mul hM₂)
    rw [max_self] at h4
    refine ⟨L₁ᴴ * L₂ - M₁ᴴ * M₂, by convert h4 using 1; norm_num, ?_⟩
    have h5 := norm_gram_sub_le hε hε1 (hn _ (hconj t (hptT j))).1 (hn t (hptT j)).1 hL₁' hL₂'
    have h6 := norm_gram_sub_le hε hε1 (hn _ (hconj t (hptT j))).2 (hn t (hptT j)).2 hM₁' hM₂'
    have h7 : L₁ᴴ * L₂ - M₁ᴴ * M₂ - Δ t = (L₁ᴴ * L₂ - (L (conj t))ᴴ * L t) -
      (M₁ᴴ * M₂ - (M (conj t))ᴴ * M t) := by
      exact sub_sub_sub_comm _ _ _ _
    rw [h7]
    exact (norm_sub_le _ _).trans (by linarith)
  choose F hF hFe using h3
  have h4 := HasBlock.of_order hq hτ2 (a := 8) (by norm_num) (n₀ := n₀) hK (Blocks.indexSize_spec K) hζ
    (A := A) (fun k => by rw [h2τ, ← div_eq_mul_inv]; exact hA k) h0 hF (δ := 10 * ε) fun j => by
      rw [(hs _ (by rw [hpt]; linarith)).tsum_eq]
      exact hFe j
  obtain ⟨D, hD, hD'⟩ := h4
  have h5 : ∑' k, A k = (L 1)ᴴ * L 1 - (M 1)ᴴ * M 1 := by
    have h6 := hs 1 (by rw [norm_one]; linarith)
    simp only [one_pow, one_smul] at h6
    rw [h6.tsum_eq, hΔ]
    simp only [map_one]
  refine ⟨D, ?_, ?_⟩
  · rw [deltaDepth, deltaWork]
    convert hD using 1
    norm_num
  · rw [← h5]
    refine hD'.trans ?_
    have h6 : (τ ^ n₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have h7 : 2 * (τ ^ n₀)⁻¹ * (10 * ε) ≤ 2 * 1 * (10 * ε) := by gcongr
    linarith

end Small

end PatchVisit
end GibbsDepth
