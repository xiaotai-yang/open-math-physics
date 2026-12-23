import GibbsDepth.PatchVisitDefs
import GibbsDepth.GramBlocksAux
import Mathlib.Analysis.Analytic.Binomial

/-!
# Blocks for one visit: labels, amplitudes, collected columns and graded gates

Tools for `PatchVisitBlocks.lean`. All blocks have explicit depth, work and scale.

* `hasBlock_diagonal_comp`: a diagonal operator of a word that is computed by a circuit.
* `exists_label_circuit`: the labels of Lemma 28 are computed by a circuit from the digits of the seed.
* `exists_root_block`: the principal root of a diagonal operator close to one, by the binomial series.
* `exists_amp_block`: the amplitudes `rootAmp` as a diagonal operator on the old seed and the new message.
* `prepS`, `charCol_eq`, `hasBlock_charCol`, `norm_charCol_sub_le`: the columns of the old code, collected
  over the old seed. The old seed is a register of blank work.
* `hasBlock_gopT`: the graded product of the gates.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace LabelBlocks
open ExactCodes CodeCircuits CodeBlocks Blocks WordPhase QuantumCode PatchVisit LetterFrames
    GradedTransport CircuitVisits

/-! ### Diagonal operators of a computed word -/

section Diagonal
variable {q : ℕ} [NeZero q] {S L R : Type*} [Fintype S] [DecidableEq S] [Fintype L]
    [DecidableEq L] [Fintype R]
  [DecidableEq R]

omit [NeZero q] in
theorem extendOp_diagonal (e : L ↪ R) (δ : Word L q → ℂ) :
    extendOp e (diagonal δ) = diagonal fun w : Word R q => δ fun v => w (e v) := by
  ext i j
  rw [extendOp_apply, diagonal_apply, diagonal_apply]
  by_cases h : i = j
  · subst h
    rw [if_pos (show AgreeOff (univ.map e) i i from fun _ _ => rfl), if_pos rfl, if_pos rfl]
  · rw [if_neg h]
    split_ifs with h1 h2
    · refine absurd (funext fun x => ?_) h
      by_cases hx : x ∈ univ.map e
      · obtain ⟨v, -, rfl⟩ := mem_map.mp hx
        exact congrFun h2 v
      · exact h1 x hx
    · rfl
    · rfl

/-- **A diagonal operator of a computed word.** A circuit `K` computes the word `f l` from the word `l` into
blank spins, with some further letters `g l`. A block of the diagonal operator `δ` on the computed spins gives
a block of the diagonal operator `δ (f l)`. The further letters need not be removed, since `K` is undone. -/
theorem hasBlock_diagonal_comp {k d w : ℕ} {α : ℝ} {K : Op (S ⊕ R) q} (hK : FreeDepth k K) (e : L ↪ R)
    {f : Word S q → Word L q} {g : Word S q → Word R q}
    (hKg : ∀ l, K *ᵥ Pi.single (Sum.elim l 0) 1 = Pi.single (Sum.elim l (g l)) 1)
      (hg : ∀ l i, g l (e i) = f l i)
    {δ : Word L q → ℂ} (h : HasBlock d w α (diagonal δ)) :
    HasBlock (k + d + k) (Fintype.card R + w) α (diagonal fun l => δ (f l)) := by
  have h1 := (((HasBlock.of_circuit hK.conjTranspose).mul (h.extend (e.trans Function.Embedding.inr))).mul
    (HasBlock.of_circuit hK)).compress (Function.Embedding.inl : S ↪ S ⊕ R) (b := Fintype.card R) (by simp)
  have hKK : Kᴴ * K = 1 := (Unitary.mem_iff.mp hK.unitary).1
  have hfill : ∀ l : Word S q, fillWord (Function.Embedding.inl : S ↪ S ⊕ R) 0 l = Sum.elim l 0 := fun l => by
    funext x
    rcases x with x | x
    · exact fillWord_apply _ _ _ x
    · exact fillWord_off _ _ _ fun v hv => by simp at hv
  have h2 : (addWord (Function.Embedding.inl : S ↪ S ⊕ R) 0)ᴴ *
      (Kᴴ * extendOp (e.trans Function.Embedding.inr) (diagonal δ) * K) *
        addWord (Function.Embedding.inl : S ↪ S ⊕ R) 0 = diagonal fun l => δ (f l) := by
    refine ext_of_mulVec_single fun l => ?_
    have h3 : (diagonal fun w : Word (S ⊕ R) q => δ fun v => w (e.trans Function.Embedding.inr v)) *ᵥ
        Pi.single (Sum.elim l (g l)) 1 = δ (f l) • Pi.single (Sum.elim l (g l)) 1 := by
      rw [diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
      congr 2
      exact funext fun i => hg l i
    have h4 : Kᴴ *ᵥ Pi.single (Sum.elim l (g l)) 1 = Pi.single (Sum.elim l 0) 1 := by
      rw [← hKg, mulVec_mulVec, hKK, one_mulVec]
    have h5 : (addWord (Function.Embedding.inl : S ↪ S ⊕ R) 0)ᴴ *ᵥ Pi.single (Sum.elim l 0) 1 =
      Pi.single l 1 := by
      rw [← hfill, ← addWord_mulVec_single, mulVec_mulVec, addWord_star_mul_self, one_mulVec]
    rw [← mulVec_mulVec, addWord_mulVec_single, hfill, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hKg,
      extendOp_diagonal, h3, mulVec_smul, h4, mulVec_smul, h5, diagonal_mulVec_single, mul_one,
        ← Pi.single_smul,
      smul_eq_mul, mul_one]
  rw [h2, one_mul, mul_one] at h1
  exact h1.mono le_rfl (by omega)

end Diagonal

/-! ### Functions computed on disjoint sets of spins -/

section Shear
variable {q : ℕ} [NeZero q] {W ι : Type*} [Fintype W] [DecidableEq W] [DecidableEq ι]

/-- **Functions on disjoint blocks.** The letters on `T i` receive a function of the letters on the small set
`Z i`. -/
theorem freeDepthOn_shear_blocks (A : Finset ι) {T Z : ι → Finset W} {T₀ : Finset W} {f : Word W q → W →
    Fin q} {n : ℕ}
    (hq : 1 ≤ q) (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (hT₀ : ∀ i, T i ⊆ T₀) (hTZ : ∀ i, T i ⊆ Z i)
    (hZ : ∀ i, #(Z i) ≤ n) (hf : ∀ i w w', AgreeOn (Z i) w w' → ∀ x ∈ T i, f w x = f w' x)
    (hf₀ : ∀ w w', AgreeOff T₀ w w' → f w = f w') :
    FreeDepth (#A * synthDepth q n) (wordOp (shear (A.biUnion T) f) : Op W q) := by
  induction A using Finset.induction_on with
  | empty =>
    have : shear ((∅ : Finset ι).biUnion T) f = 1 := by
      ext1 w
      funext s
      exact shear_of_notMem (by simp)
    rw [this, wordOp_one]
    exact .one _ _
  | insert i A hi ih =>
    have hd : Disjoint (T i) (A.biUnion T) := (disjoint_biUnion_right _ _ _).mpr fun j hj =>
      hT i j fun h => hi (h ▸ hj)
    have hsub : T i ∪ A.biUnion T ⊆ T₀ := union_subset (hT₀ i) (biUnion_subset.mpr fun j _ => hT₀ j)
    have hz : ∀ w, f (zeroOn (T i) w) = f w := fun w => hf₀ _ _ fun s hs =>
      zeroOn_agreeOff (T i) w s fun h => hs (hT₀ i h)
    rw [biUnion_insert, shear_union hd fun w w' h => hf₀ w w' fun s hs => h s fun h' =>
      hs (hsub h'), wordOp_mul,
      card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    refine FreeDepthOn.mul (Λ := univ) ?_ ih
    have h1 : FreeDepthOn (Z i) (synthDepth q #(Z i)) (wordOp (shear (T i) f) : Op W q) := by
      refine freeDepthOn_wordOp (fun w x hx => shear_of_notMem fun h => hx (hTZ i h)) fun w w' h x hx => ?_
      rw [shear_apply, shear_apply, hz, hz]
      split_ifs with hxT
      · rw [h x hx, hf i w w' h x hxT]
      · exact h x hx
    refine h1.free.mono_depth (Nat.pow_le_pow_right ?_ (hZ i))
    exact Nat.mul_pos (by norm_num) (Nat.pow_pos hq)

end Shear

/-! ### The labels of a register -/

section Labels
variable {q : ℕ} [NeZero q] {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {m : ℕ}

/-- The registers for the labels of the sites `ι`: two letters for the label of every site, and `m + 2` digits
for its computation. -/
abbrev LabReg (ι : Type*) (m : ℕ) := (ι × Fin 2) ⊕ (ι × Fin (m + 2))

/-- The word of two letters per site. -/
def labWord (z : ι → Fin q × Fin q) (i : ι × Fin 2) : Fin q := if i.2 = 0 then (z i.1).1 else (z i.1).2

/-- The depth of the computation of `n` labels from `a` digits. -/
def labDepth (q m n a : ℕ) : ℕ := n * synthDepth q (m + 4) + n * (m + 2) * (a + 1)

/-- **The labels are computed by a circuit.** The digits `M i l + s i` are linear in the digits `l`, and the
label is a function of the `m + 2` digits of its site. -/
theorem exists_label_circuit (M : ι → Matrix (Fin (m + 2)) S (ZMod q)) (a : ι → Fin q × Fin q)
    (s : ι → Fin (m + 2) → ZMod q) :
    ∃ (K : Op (S ⊕ LabReg ι m) q) (g : Word S q → Word (LabReg ι m) q),
      FreeDepth (labDepth q m (Fintype.card ι) (Fintype.card S)) K ∧
      (∀ l, K *ᵥ Pi.single (Sum.elim l 0) 1 = Pi.single (Sum.elim l (g l)) 1) ∧
      ∀ l i, g l (.inl i) = labWord (fun i => shortLabel M a (digits l) s i) i := by
  classical
  let dig : ι × Fin (m + 2) ↪ S ⊕ LabReg ι m := Function.Embedding.inr.trans Function.Embedding.inr
  let lb : ι × Fin 2 ↪ S ⊕ LabReg ι m := Function.Embedding.inl.trans Function.Embedding.inr
  let T₁ : Finset (S ⊕ LabReg ι m) := univ.map dig
  let S₁ : Finset (S ⊕ LabReg ι m) := univ.map Function.Embedding.inl
  let co : S ⊕ LabReg ι m → S ⊕ LabReg ι m → ZMod q := fun x y =>
    match x, y with
    | .inr (.inr i), .inl k => M i.1 i.2 k
    | _, _ => 0
  let β : S ⊕ LabReg ι m → ZMod q := fun x => match x with
    | .inr (.inr i) => s i.1 i.2
    | _ => 0
  let pick : Word (S ⊕ LabReg ι m) q → S ⊕ LabReg ι m → Fin q := fun w x => match x with
    | .inr (.inl i) => labWord (fun i => pickLabel (a i) fun j => ZMod.finEquiv q (w (.inr (.inr (i, j))))) i
    | _ => 0
  let T : ι → Finset (S ⊕ LabReg ι m) := fun i => univ.map ⟨fun j : Fin 2 => lb (i, j), fun j j' h => by
    simpa using lb.injective h⟩
  let Z : ι → Finset (S ⊕ LabReg ι m) := fun i => T i ∪ univ.map ⟨fun j : Fin (m + 2) => dig (i, j),
      fun j j' h => by
    simpa using dig.injective h⟩
  have hd : Disjoint T₁ S₁ := by
    rw [disjoint_left]
    intro x h h'
    obtain ⟨i, -, rfl⟩ := mem_map.mp h
    obtain ⟨k, -, hk⟩ := mem_map.mp h'
    simp [dig] at hk
  have hA : FreeDepth (Fintype.card ι * (m + 2) * (Fintype.card S + 1))
      (wordOp (shear T₁ (linFun S₁ co β)) : Op (S ⊕ LabReg ι m) q) := by
    have h1 := (freeDepthOn_linear hd (isLinear_linFun T₁ S₁ co β)).free
    simpa [T₁, S₁] using h1
  have hT : ∀ i j, i ≠ j → Disjoint (T i) (T j) := fun i j hij => by
    rw [disjoint_left]
    intro x h h'
    obtain ⟨k, -, rfl⟩ := mem_map.mp h
    obtain ⟨k', -, hk⟩ := mem_map.mp h'
    simp [lb] at hk
    exact hij hk.1.symm
  have hB : FreeDepth (Fintype.card ι * synthDepth q (m + 4))
      (wordOp (shear ((univ : Finset ι).biUnion T) pick) : Op (S ⊕ LabReg ι m) q) := by
    refine freeDepthOn_shear_blocks univ (Z := Z) (T₀ := univ.map lb) (NeZero.one_le) hT (fun i x hx => ?_)
      (fun i => subset_union_left) (fun i => ?_) (fun i w w' h x hx => ?_) fun w w' h => ?_
    · obtain ⟨k, -, rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨(i, k), mem_univ _, rfl⟩
    · refine (card_union_le _ _).trans ?_
      simp only [T, card_map, card_univ, Fintype.card_fin]
      omega
    · obtain ⟨k, -, rfl⟩ := mem_map.mp hx
      simp only [pick, lb, Function.Embedding.coeFn_mk, Function.Embedding.trans_apply,
        Function.Embedding.inl_apply,
        Function.Embedding.inr_apply, labWord]
      have h1 : (fun j => ZMod.finEquiv q (w (.inr (.inr (i, j))))) = fun j =>
        ZMod.finEquiv q (w' (.inr (.inr (i, j)))) :=
        funext fun j => congrArg _ (h _ (mem_union_right _ (mem_map.mpr ⟨j, mem_univ _, rfl⟩)))
      rw [h1]
    · funext x
      rcases x with k | i | i
      · rfl
      · simp only [pick]
        have h1 : ∀ i j, w (.inr (.inr (i, j))) = w' (.inr (.inr (i, j))) := fun i j => h _ fun h' => by
          obtain ⟨k, -, hk⟩ := mem_map.mp h'
          simp [lb] at hk
        simp only [h1]
      · rfl
  refine ⟨wordOp (shear ((univ : Finset ι).biUnion T) pick) * wordOp (shear T₁ (linFun S₁ co β)),
    fun l r => shear ((univ : Finset ι).biUnion T) pick (shear T₁ (linFun S₁ co β) (Sum.elim l 0)) (.inr r),
    hB.mul hA, fun l => ?_, fun l i => ?_⟩
  · rw [← mulVec_mulVec, wordOp_mulVec_single, wordOp_mulVec_single]
    congr 1
    funext x
    rcases x with k | r
    · rw [shear_of_notMem, shear_of_notMem]
      · rfl
      · intro h; obtain ⟨i, -, hi⟩ := mem_map.mp h; simp [dig] at hi
      · intro h
        obtain ⟨i, -, hi⟩ := mem_biUnion.mp h
        obtain ⟨j, -, hj⟩ := mem_map.mp hi
        simp [lb] at hj
    · rfl
  · have hmem : (Sum.inr (Sum.inl i) : S ⊕ LabReg ι m) ∈ (univ : Finset ι).biUnion T :=
      mem_biUnion.mpr ⟨i.1, mem_univ _, mem_map.mpr ⟨i.2, mem_univ _, rfl⟩⟩
    have hn1 : (Sum.inr (Sum.inl i) : S ⊕ LabReg ι m) ∉ T₁ := fun h => by
      obtain ⟨k, -, hk⟩ := mem_map.mp h; simp [dig] at hk
    have hn2 : ∀ i j, (Sum.inr (Sum.inr (i, j)) : S ⊕ LabReg ι m) ∉ (univ : Finset ι).biUnion T :=
      fun i j h => by
      obtain ⟨k, -, hk⟩ := mem_biUnion.mp h
      obtain ⟨j, -, hj⟩ := mem_map.mp hk
      simp [lb] at hj
    have hdig : ∀ i j, ZMod.finEquiv q (shear T₁ (linFun S₁ co β) (Sum.elim l 0) (.inr (.inr (i, j)))) =
        (M i *ᵥ digits l + s i) j := fun i j => by
      have h1 := shear_linear_apply hd (isLinear_linFun T₁ S₁ co β) (Sum.elim l 0) (x := .inr (.inr (i, j)))
        (mem_map.mpr ⟨(i, j), mem_univ _, rfl⟩)
      rw [h1, sum_map]
      simp only [Sum.elim_inr, Pi.zero_apply, map_zero, zero_add, Function.Embedding.inl_apply,
        Sum.elim_inl, co, β]
      rfl
    dsimp only
    rw [shear_of_mem hmem, shear_of_notMem hn1]
    simp only [Sum.elim_inr, Pi.zero_apply, zero_add, pick, zeroOn_of_notMem (hn2 _ _), hdig]
    rfl

end Labels

/-! ### Square roots of diagonal operators -/

section Root

/-- The principal root as the binomial series. -/
theorem cs_eq_ser {z : ℂ} (hz : ‖z‖ < 1) : cs z = GramBlocks.ser (GramBlocks.bc 2⁻¹) z := by
  have h1 := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (2⁻¹ : ℂ))).hasSum (y := z) (by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact_mod_cast hz)
  rw [zero_add] at h1
  rw [cs, ← h1.tsum_eq, GramBlocks.ser]
  refine tsum_congr fun k => ?_
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate]
  rfl

theorem tser_diagonal {n : Type*} [Fintype n] [DecidableEq n] (c : ℕ → ℂ) (k : ℕ) (δ : n → ℂ) :
    GramBlocks.tser c k (diagonal δ) = diagonal fun r => GramBlocks.tser c k (δ r) := by
  ext i j
  simp only [GramBlocks.tser, Matrix.sum_apply, Matrix.smul_apply, diagonal_pow, diagonal_apply,
      smul_eq_mul, Pi.pow_apply]
  split_ifs with h
  · rfl
  · simp

theorem norm_entry_le_diagonal {n : Type*} [Fintype n] [DecidableEq n] (δ : n → ℂ) (r : n) :
    ‖δ r‖ ≤ ‖(diagonal δ : Matrix n n ℂ)‖ := by
  rw [Matrix.l2_opNorm_diagonal]
  exact norm_le_pi_norm δ r

theorem norm_diagonal_le {n : Type*} [Fintype n] [DecidableEq n] {δ : n → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ r, ‖δ r‖ ≤ b) : ‖(diagonal δ : Matrix n n ℂ)‖ ≤ b := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hb).mpr h

variable {q : ℕ} [NeZero q] {L : Type*} [Fintype L] [DecidableEq L]

/-- **The root of a diagonal operator.** If `δ` has a block at a scale `α ≤ 1/2`, then an operator within `2 α
^ n` of the diagonal operator `√(1 + δ)` has a block at the scale `1 + 2 α`. -/
theorem exists_root_block (hq : 2 ≤ q) {d w : ℕ} {α : ℝ} {δ : Word L q → ℂ} (h : HasBlock d w α (diagonal δ))
    (hα : α ≤ 1 / 2) {n k : ℕ} (hn : n + 2 ≤ 2 ^ k) :
    ∃ B : Word L q → ℂ, HasBlock (sumDepth q k (Fintype.card L + (w + k)) (n * prodDepth w k (n * d)))
      (w + k + k)
      (1 + 2 * α) (diagonal B) ∧ ∀ r, ‖B r - cs (δ r)‖ ≤ 2 * α ^ n := by
  have hα0 := h.pos
  have hb : GramBlocks.Bdd (GramBlocks.bc 2⁻¹) := GramBlocks.bdd_bc (by norm_num)
  refine ⟨fun r => GramBlocks.tser (GramBlocks.bc 2⁻¹) n (δ r), ?_, fun r => ?_⟩
  · rw [← tser_diagonal]
    refine h.powerSum hq (by omega) hn (GramBlocks.bc 2⁻¹) (by linarith) ?_
    calc ∑ i ∈ range n, ‖GramBlocks.bc 2⁻¹ i‖ * α ^ i ≤ ∑ i ∈ range n, α ^ i := sum_le_sum fun i _ =>
          mul_le_of_le_one_left (pow_nonneg hα0.le i) (hb i)
      _ ≤ (1 - α)⁻¹ := by
          have h1 := (hasSum_geometric_of_lt_one hα0.le (by linarith)).tsum_eq
          rw [← h1]
          exact (summable_geometric_of_lt_one hα0.le (by linarith)).sum_le_tsum _ fun i _ =>
            pow_nonneg hα0.le i
      _ ≤ 1 + 2 * α := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith
  · have hr : ‖δ r‖ ≤ α := (norm_entry_le_diagonal δ r).trans h.norm_le
    rw [cs_eq_ser (by linarith), norm_sub_rev]
    exact GramBlocks.norm_ser_sub_tser_le hb hr hα n

end Root

/-! ### Collecting the columns over the old seed -/

section Collect
variable {q : ℕ} [NeZero q] {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

/-- The superposition over the seeds with the character `k`, as an operator on the blank seed register. -/
def prepS (k : Word S q) : Op S q := productOp fun i => siteClock (k i) * fourier q

theorem freeDepth_prepS (k : Word S q) : FreeDepth 1 (prepS k) := by
  refine .layer (freeLayerOn_productOp fun i => ?_)
  have hF : fourier q ∈ unitary (Matrix (Fin q) (Fin q) ℂ) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]
    exact ⟨mul_eq_one_comm.mp fourier_mul_star, fourier_mul_star⟩
  exact mul_mem (siteClock_mem_unitary _) hF

theorem prepS_apply (k l : Word S q) :
    prepS k l 0 = ((√((q ^ Fintype.card S : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ * seedPhase k l := by
  have h1 : ∀ i, (siteClock (k i) * fourier q) (l i) 0 =
      ((√(q : ℝ) : ℝ) : ℂ)⁻¹ * clockRoot q ^ (k i * l i : ℕ) := fun i => by
    rw [siteClock, diagonal_mul, fourier, of_apply]
    simp [mul_comm]
  have h4 : ((√((q ^ Fintype.card S : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ = ∏ _i : S, ((√(q : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [prod_const, card_univ, inv_pow, ← Complex.ofReal_pow]
    congr 2
    rw [Nat.cast_pow, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (Nat.cast_nonneg q)]
  rw [prepS, productOp_apply, h4, seedPhase, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => h1 i

variable {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}

/-- The new message and the region, among the old seed, the new message and the region. -/
abbrev keepEmb (S R : Type*) (I : Finset V) : R ⊕ I ↪ (S ⊕ R) ⊕ I :=
  (Function.Embedding.inr : R ↪ S ⊕ R).sumMap (Function.Embedding.refl I)

theorem star_addWord_mul_keep : (addWord (Function.Embedding.inl : S ⊕ R ↪ (S ⊕ R) ⊕ I) 0)ᴴ *
    addWord (keepEmb S R I) 0 = (addWord (Function.Embedding.inr : R ↪ S ⊕ R) 0 *
      (addWord (Function.Embedding.inl : R ↪ R ⊕ I) 0)ᴴ : Matrix (Word (S ⊕ R) q) (Word (R ⊕ I) q) ℂ) := by
  ext u j
  rw [addWord_star_mul, submatrix_apply, id, addWord, submatrix_apply, id, one_apply, mul_apply,
    sum_eq_single (fun r => j (.inl r)) (fun y _ hy => ?_) (by simp)]
  · rw [conjTranspose_apply, addWord, addWord, submatrix_apply, submatrix_apply, id, id, one_apply, one_apply]
    have h1 : fillWord (Function.Embedding.inl : S ⊕ R ↪ (S ⊕ R) ⊕ I) 0 u = fillWord (keepEmb S R I) 0 j ↔
        u = fillWord (Function.Embedding.inr : R ↪ S ⊕ R) 0 (fun r => j (.inl r)) ∧
          j = fillWord (Function.Embedding.inl : R ↪ R ⊕ I) 0 (fun r => j (.inl r)) := by
      have e1 : ∀ s, fillWord (keepEmb S R I) 0 j (.inl (.inl s)) = 0 := fun s =>
        fillWord_off _ _ _ fun v hv => by rcases v with v | v <;> simp [keepEmb] at hv
      have e2 : ∀ r, fillWord (keepEmb S R I) 0 j (.inl (.inr r)) = j (.inl r) :=
        fun r => fillWord_apply _ _ j (.inl r)
      have e3 : ∀ x, fillWord (keepEmb S R I) 0 j (.inr x) = j (.inr x) :=
        fun x => fillWord_apply _ _ j (.inr x)
      have e4 : ∀ σ, fillWord (Function.Embedding.inl : S ⊕ R ↪ (S ⊕ R) ⊕ I) 0 u (.inl σ) = u σ := fun σ =>
        fillWord_apply _ _ _ σ
      have e5 : ∀ x, fillWord (Function.Embedding.inl : S ⊕ R ↪ (S ⊕ R) ⊕ I) 0 u (.inr x) = 0 := fun x =>
        fillWord_off _ _ _ fun v hv => by simp at hv
      have e6 : ∀ s, fillWord (Function.Embedding.inr : R ↪ S ⊕ R) 0 (fun r => j (.inl r)) (.inl s) = 0 :=
        fun s =>
        fillWord_off _ _ _ fun v hv => by simp at hv
      have e7 : ∀ r, fillWord (Function.Embedding.inr : R ↪ S ⊕ R) 0 (fun r => j (.inl r)) (.inr r)
        = j (.inl r) :=
        fun r => fillWord_apply _ _ _ r
      have e8 : ∀ r, fillWord (Function.Embedding.inl : R ↪ R ⊕ I) 0 (fun r => j (.inl r)) (.inl r)
        = j (.inl r) :=
        fun r => fillWord_apply _ _ _ r
      have e9 : ∀ x, fillWord (Function.Embedding.inl : R ↪ R ⊕ I) 0 (fun r => j (.inl r)) (.inr x) = 0 :=
        fun x =>
        fillWord_off _ _ _ fun v hv => by simp at hv
      constructor
      · intro h
        refine ⟨funext fun σ => ?_, funext fun σ => ?_⟩
        · rcases σ with s | r
          · rw [← e4, h, e1, e6]
          · rw [← e4, h, e2, e7]
        · rcases σ with r | x
          · rw [e8]
          · rw [← e3, ← h, e5, e9]
      · rintro ⟨h2, h3⟩
        funext σ
        rcases σ with (s | r) | x
        · rw [e4, h2, e6, e1]
        · rw [e4, h2, e7, e2]
        · rw [e5, e3, h3, e9]
    rw [if_congr h1 rfl rfl]
    by_cases h2 : u = fillWord (Function.Embedding.inr : R ↪ S ⊕ R) 0 (fun r => j (.inl r))
    · by_cases h3 : j = fillWord (Function.Embedding.inl : R ↪ R ⊕ I) 0 (fun r => j (.inl r))
      · rw [if_pos ⟨h2, h3⟩, if_pos h2, if_pos h3, star_one, mul_one]
      · rw [if_neg fun h => h3 h.2, if_neg h3, star_zero, mul_zero]
    · rw [if_neg fun h => h2 h.1, if_neg h2, zero_mul]
  · rw [conjTranspose_apply, addWord, addWord, submatrix_apply, submatrix_apply, id, id, one_apply, one_apply]
    have h1 : j ≠ fillWord (Function.Embedding.inl : R ↪ R ⊕ I) 0 y := fun h => hy (funext fun r => by
      rw [h]; exact (fillWord_apply _ _ _ r).symm)
    rw [if_neg h1, star_zero, mul_zero]

theorem star_keep_mul_addWord : (addWord (keepEmb S R I) 0)ᴴ *
    addWord (Function.Embedding.inr : I ↪ (S ⊕ R) ⊕ I) 0 =
      (addWord (Function.Embedding.inr : I ↪ R ⊕ I) 0 : Matrix (Word (R ⊕ I) q) (Word I q) ℂ) := by
  have h1 : (Function.Embedding.inr : I ↪ (S ⊕ R) ⊕ I) =
      (Function.Embedding.inr : I ↪ R ⊕ I).trans (keepEmb S R I) := by ext x; rfl
  rw [h1, addWord_zero_trans, ← Matrix.mul_assoc, addWord_star_mul_self, Matrix.one_mul]

/-- An operator on the seed and the message before the columns, with the seed register as blank work. -/
theorem compress_transferOp (C : Matrix (Word I q) (Word (S ⊕ R) q) ℂ) (A : Op (S ⊕ R) q) :
    (addWord (keepEmb S R I) 0)ᴴ * (transferOp C * extendOp Function.Embedding.inl A) *
      addWord (keepEmb S R I) 0 =
      transferOp (C * A * addWord (Function.Embedding.inr : R ↪ S ⊕ R) 0) := by
  have h1 := star_addWord_mul_keep (q := q) (S := S) (R := R) (I := I)
  have h2 := star_keep_mul_addWord (q := q) (S := S) (R := R) (I := I)
  have h3 := addWord_star_mul_extendOp (Function.Embedding.inl : S ⊕ R ↪ (S ⊕ R) ⊕ I) 0 A
  rw [transferOp, transferOp]
  generalize (addWord (keepEmb S R I) 0 : Matrix (Word ((S ⊕ R) ⊕ I) q) (Word (R ⊕ I) q) ℂ) = Z at *
  generalize (addWord (Function.Embedding.inl : S ⊕ R ↪ (S ⊕ R) ⊕ I) 0 :
    Matrix (Word ((S ⊕ R) ⊕ I) q) (Word (S ⊕ R) q) ℂ) = P at *
  generalize (addWord (Function.Embedding.inr : I ↪ (S ⊕ R) ⊕ I) 0 :
    Matrix (Word ((S ⊕ R) ⊕ I) q) (Word I q) ℂ) = Q at *
  generalize extendOp (Function.Embedding.inl : S ⊕ R ↪ (S ⊕ R) ⊕ I) A = A' at *
  calc Zᴴ * (Q * C * Pᴴ * A') * Z = Zᴴ * Q * C * (Pᴴ * A') * Z := by simp only [Matrix.mul_assoc]
    _ = Zᴴ * Q * C * A * (Pᴴ * Z) := by rw [h3]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2]; simp only [Matrix.mul_assoc]

/-- The columns collected over the old seed. -/
theorem charCol_eq (v : Word (S ⊕ R) q → Word I q → ℂ) (a : Word (S ⊕ R) q → ℂ) (k : Word S q) :
    (of fun w y => charCol I v (fun l y => a (Sum.elim l y)) k y w) =
      (of fun w y => v y w) * (diagonal a * extendOp (Function.Embedding.inl : S ↪ S ⊕ R) (prepS k)) *
        addWord (Function.Embedding.inr : R ↪ S ⊕ R) 0 := by
  ext w y
  rw [of_apply, mul_addWord, submatrix_apply, id, mul_apply]
  have h1 : ∀ u : Word (S ⊕ R) q, (of fun w y => v y w) w u *
      (diagonal a * extendOp (Function.Embedding.inl : S ↪ S ⊕ R) (prepS k)) u
        (fillWord (Function.Embedding.inr : R ↪ S ⊕ R) 0 y) =
      if (fun r => u (.inr r)) = y then v u w * (a u * prepS k (fun s => u (.inl s)) 0) else 0 := fun u => by
    rw [diagonal_mul, of_apply, extendOp_apply]
    have h2 : AgreeOff (univ.map (Function.Embedding.inl : S ↪ S ⊕ R)) u
        (fillWord (Function.Embedding.inr : R ↪ S ⊕ R) 0 y) ↔ (fun r => u (.inr r)) = y := by
      constructor
      · intro h
        funext r
        rw [h (.inr r) (by simp)]
        exact fillWord_apply _ _ _ r
      · intro h x hx
        rcases x with s | r
        · simp at hx
        · rw [← h]; exact (fillWord_apply (Function.Embedding.inr : R ↪ S ⊕ R) (0 : Word (S ⊕ R) q)
            (fun r => u (.inr r)) r).symm
    have h3 : (fun s => fillWord (Function.Embedding.inr : R ↪ S ⊕ R) 0 y
        ((Function.Embedding.inl : S ↪ S ⊕ R) s)) = (0 : Word S q) := funext fun s =>
      fillWord_off _ _ _ fun v hv => by simp at hv
    rw [if_congr h2 rfl rfl, h3]
    split_ifs
    · rfl
    · rw [mul_zero, mul_zero]
  rw [sum_congr rfl fun u _ => h1 u, ← (Equiv.sumArrowEquivProdArrow S R (Fin q)).symm.sum_comp,
      Fintype.sum_prod_type]
  rw [charCol, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single y (fun y' _ hy' => if_neg fun h => hy' (by rw [← h]; rfl)) (by simp)]
  have h4 : ((Equiv.sumArrowEquivProdArrow S R (Fin q)).symm (l, y) : Word (S ⊕ R) q) = Sum.elim l y := by
    funext x; rcases x with x | x <;> rfl
  rw [h4, if_pos (show (fun r => (Sum.elim l y : Word (S ⊕ R) q) (.inr r)) = y from rfl)]
  have h5 : prepS k (fun s => (Sum.elim l y : Word (S ⊕ R) q) (.inl s)) 0 = prepS k l 0 := rfl
  rw [h5, prepS_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Blocks of the collected columns.** The old seed is a register of blank work. -/
theorem hasBlock_charCol {v : Word (S ⊕ R) q → Word I q → ℂ} {a : Word (S ⊕ R) q → ℂ} (k : Word S q)
    {d₁ w₁ d₂ w₂ : ℕ} {α₁ α₂ : ℝ} (h₁ : HasBlock d₁ w₁ α₁ (transferOp (of fun w y => v y w)))
    (h₂ : HasBlock d₂ w₂ α₂ (diagonal a)) :
    HasBlock (d₁ + (d₂ + 1)) (Fintype.card S + (w₁ + w₂)) (α₁ * α₂)
      (transferOp (of fun w y => charCol I v (fun l y => a (Sum.elim l y)) k y w)) := by
  have h3 := (h₁.mul ((h₂.mul ((HasBlock.of_circuit (freeDepth_prepS k)).extend
    (Function.Embedding.inl : S ↪ S ⊕ R))).extend (Function.Embedding.inl : S ⊕ R ↪ (S ⊕ R) ⊕ I))).compress
      (keepEmb S R I) (b := Fintype.card S) (by simp only [Fintype.card_sum]; omega)
  rw [compress_transferOp, ← charCol_eq, mul_one] at h3
  exact h3.mono le_rfl (by omega)

/-- The collected columns depend continuously on the amplitudes. -/
theorem norm_charCol_sub_le (v : Word (S ⊕ R) q → Word I q → ℂ) {a a' : Word (S ⊕ R) q → ℂ} (k : Word S q)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ u, ‖a u - a' u‖ ≤ b) :
    ‖transferOp (of fun w y => charCol I v (fun l y => a (Sum.elim l y)) k y w) -
        transferOp (of fun w y => charCol I v (fun l y => a' (Sum.elim l y)) k y w)‖ ≤
      ‖transferOp (of fun w y => v y w)‖ * b := by
  have h1 : transferOp (of fun w y => charCol I v (fun l y => a (Sum.elim l y)) k y w) -
      transferOp (of fun w y => charCol I v (fun l y => a' (Sum.elim l y)) k y w) =
        (addWord (keepEmb S R I) 0)ᴴ * (transferOp (of fun w y => v y w) * extendOp Function.Embedding.inl
          (diagonal (a - a') * extendOp (Function.Embedding.inl : S ↪ S ⊕ R) (prepS k))) *
            addWord (keepEmb S R I) 0 := by
    rw [charCol_eq, charCol_eq, ← compress_transferOp, ← compress_transferOp, ← Matrix.sub_mul,
      ← Matrix.mul_sub,
      ← Matrix.mul_sub, ← map_sub, ← Matrix.sub_mul, diagonal_sub]
    rfl
  have h2 : ‖(diagonal (a - a') : Op (S ⊕ R) q)‖ ≤ b := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hb).mpr h
  have h3 : ‖(extendOp (Function.Embedding.inl : S ↪ S ⊕ R) (prepS k) : Op (S ⊕ R) q)‖ ≤ 1 := by
    rw [norm_extendOp]
    exact Words.norm_le_one_of_unitary (freeDepth_prepS k).unitary
  rw [h1]
  refine (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_addWord_le _ _)).trans ?_)
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_)
  · rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_addWord_le _ _
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_extendOp]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h3).trans h2)

end Collect

/-! ### The amplitudes -/

section Amplitude
variable {q : ℕ} [NeZero q] {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V} {S Y : Type*} [Fintype S]
  [DecidableEq S] [Fintype Y] [DecidableEq Y] {m : ℕ}

theorem lab_labWord (z : I → Fin q × Fin q) : lab (labWord z) = z := by
  funext x
  rw [lab, labWord, labWord, if_pos rfl, if_neg (by simp)]

/-- The label matrices of the new labels (from the seed of the new message) and of the old labels (from the
old seed). -/
def pairMat (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) : I ⊕ I → Matrix (Fin (m + 2))
    (S ⊕ (S ⊕ Y)) (ZMod q) :=
  Sum.elim (fun x => of fun i => Sum.elim 0 (Sum.elim (Mg x i) 0)) fun x => of fun i => Sum.elim (Mg x i) 0

/-- The two label registers among the registers of the label circuit. -/
def pairEmb (I : Finset V) (m : ℕ) : (I × Fin 2) ⊕ (I × Fin 2) ↪ LabReg (I ⊕ I) m :=
  ⟨Sum.elim (fun i => .inl (.inl i.1, i.2)) fun i => .inl (.inr i.1, i.2), by
    rintro (⟨x, i⟩ | ⟨x, i⟩) (⟨y, j⟩ | ⟨y, j⟩) h <;> simp_all⟩

/-- The depth of the block of the amplitudes. -/
def ampDepth (q m v s d w n k : ℕ) : ℕ :=
  labDepth q m (v + v) s + sumDepth q k (v * 2 + v * 2 + (w + k)) (n * prodDepth w k (n * d)) +
      labDepth q m (v + v) s

/-- **Blocks of the amplitudes.** The amplitude `√C_t` is a function of the new and the old labels. -/
theorem exists_amp_block (hq : 2 ≤ q) {N₀ : ℕ} {Cc : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℕ → ℂ}
    (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (a' a : I → Fin q × Fin q) (s' s : I → Fin (m + 2) →
      ZMod q) {t : ℂ}
    {d w : ℕ} {α : ℝ} (h : HasBlock d w α (diagonal fun r : Word ((I × Fin 2) ⊕ (I × Fin 2)) q =>
      evalP N₀ (Cc (lab fun i => r (Sum.inl i)) (lab fun i => r (Sum.inr i))) t - 1))
        (hα : α ≤ 1 / 2) {n k : ℕ}
    (hn : n + 2 ≤ 2 ^ k) :
    ∃ A : Word (S ⊕ (S ⊕ Y)) q → ℂ,
      HasBlock (ampDepth q m (Fintype.card I) (Fintype.card (S ⊕ (S ⊕ Y))) d w n k)
        (Fintype.card (LabReg (I ⊕ I) m) + (w + k + k)) (1 + 2 * α) (diagonal A) ∧
      ∀ l y, ‖A (Sum.elim l y) - rootAmp N₀ Cc Mg a' a s' s t l y‖ ≤ 2 * α ^ n := by
  obtain ⟨B, hB, hBr⟩ := exists_root_block hq h hα hn
  obtain ⟨K, g, hK, hKg, hg⟩ := exists_label_circuit (pairMat (Y := Y) Mg) (Sum.elim a' a) (Sum.elim s' s)
  let f : Word (S ⊕ (S ⊕ Y)) q → Word ((I × Fin 2) ⊕ (I × Fin 2)) q := fun u i => g u (pairEmb I m i)
  have h1 := hasBlock_diagonal_comp hK (pairEmb I m) (f := f) hKg (fun _ _ => rfl) hB
  have hnew : ∀ l y, lab (fun i => f (Sum.elim l y) (.inl i)) = shortLabel Mg a' (seedOf y) s' :=
      fun l y => by
    rw [← lab_labWord (shortLabel Mg a' (seedOf y) s')]
    congr 1
    funext i
    have h2 := hg (Sum.elim l y) (.inl i.1, i.2)
    refine h2.trans ?_
    have h3 : shortLabel (pairMat (Y := Y) Mg) (Sum.elim a' a) (digits (Sum.elim l y : Word (S ⊕ (S ⊕ Y)) q))
        (Sum.elim s' s) (.inl i.1) = shortLabel Mg a' (seedOf y) s' i.1 := by
      rw [shortLabel, shortLabel]
      congr 2
      funext j
      simp [pairMat, mulVec, dotProduct, seedOf]
      rfl
    rw [labWord, labWord, h3]
  have hold : ∀ l y, lab (fun i => f (Sum.elim l y) (.inr i)) = shortLabel Mg a (digits l) s := fun l y => by
    rw [← lab_labWord (shortLabel Mg a (digits l) s)]
    congr 1
    funext i
    have h2 := hg (Sum.elim l y) (.inr i.1, i.2)
    refine h2.trans ?_
    have h3 : shortLabel (pairMat (Y := Y) Mg) (Sum.elim a' a) (digits (Sum.elim l y : Word (S ⊕ (S ⊕ Y)) q))
        (Sum.elim s' s) (.inr i.1) = shortLabel Mg a (digits l) s i.1 := by
      rw [shortLabel, shortLabel]
      congr 2
      funext j
      simp [pairMat, mulVec, dotProduct]
      rfl
    rw [labWord, labWord, h3]
  refine ⟨fun u => B (f u), ?_, fun l y => ?_⟩
  · have h4 : Fintype.card (I ⊕ I) = Fintype.card I + Fintype.card I := Fintype.card_sum
    have h5 : Fintype.card ((I × Fin 2) ⊕ (I × Fin 2)) = Fintype.card I * 2 + Fintype.card I * 2 := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [h4, h5] at h1
    exact h1
  · refine le_trans (le_of_eq ?_) (hBr (f (Sum.elim l y)))
    rw [rootAmp, hnew, hold]

end Amplitude

/-! ### The graded product of the gates -/

section Gates
variable {q : ℕ} [NeZero q] {V : Type*} [Fintype V] [DecidableEq V]

theorem hasBlock_one_add_smul (hq : 2 ≤ q) {b : Op V q} {d w : ℕ} {β α : ℝ} (h : HasBlock d w β b) {z : ℂ}
    (hα : 1 + ‖z‖ * β ≤ α) : HasBlock (sumDepth q 2 (Fintype.card V + w) d) (w + 2) α (1 + z • b) := by
  have h0 : 0 ≤ ‖z‖ * β := mul_nonneg (norm_nonneg z) h.pos.le
  have h1 := HasBlock.sum hq (ι := Fin 2) (w := w) (D := ![0, d]) (β := ![1, β]) (B := ![1, b]) (fun i => by
    fin_cases i
    · exact HasBlock.one.mono le_rfl (Nat.zero_le _)
    · exact h) (c := ![1, z]) (α := α) (by linarith) (by simpa [Fin.sum_univ_two] using hα) (m := 2) (by simp)
  simpa [Fin.sum_univ_two] using h1

/-- The depth and the work of the graded product of `n` gates. -/
def gopDepth (q v n d w : ℕ) : ℕ :=
  n * sumDepth q 2 (v + w) d + 2 * n * (2 * (w + 2 + Nat.clog 2 n) ^ 2 + 2)

def gopWork (n w : ℕ) : ℕ := w + 2 + Nat.clog 2 n

/-- **Blocks of the graded product of the gates.** -/
theorem hasBlock_gopT (hq : 2 ≤ q) {E : Type*} {gate : E → Gate V q} {len : E → ℕ}
    {X : ℕ} {l : List E} {t : ℂ}
    {d w : ℕ} {β : E → ℝ} (h : ∀ e ∈ l, HasBlock d w (β e) (restrict (gate e).supp ((gate e).op - 1))) {ε : ℝ}
    (hε : ∀ e ∈ l, ‖t‖ ^ deg X len e * β e ≤ ε) :
    HasBlock (gopDepth q (Fintype.card V) l.length d w) (gopWork l.length w) ((1 + ε) ^ l.length)
      (gopT gate len X l t) := by
  have h1 : ∀ e ∈ l, HasBlock (sumDepth q 2 (Fintype.card V + w) d) (w + 2) (1 + ε)
      (1 + (t ^ deg X len e) • ((gate e).op - 1)) := fun e he => by
    have h2 := (h e he).extend (Function.Embedding.subtype (· ∈ (gate e).supp))
    rw [KernelPhase.extendOp_subtype, embed_restrict ((gate e).supp_op.sub (SupportedOn.one _))] at h2
    refine hasBlock_one_add_smul hq h2 ?_
    rw [norm_pow]
    linarith [hε e he]
  have h3 := HasBlock.list_prod_log hq h1
  rw [List.map_const', List.sum_replicate, List.map_const', List.prod_replicate, smul_eq_mul] at h3
  exact h3

end Gates

end LabelBlocks
end GibbsDepth
