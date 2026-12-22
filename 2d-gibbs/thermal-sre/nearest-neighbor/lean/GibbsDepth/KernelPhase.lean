import GibbsDepth.LocalUpdatesEnsemble
import GibbsDepth.BlockGates
import GibbsDepth.Quadrature

/-!
# Circuits for the phases about kernel projections (Theorem 1, circuits)

The local updates of `LocalUpdates.lean` use the phases `1 + (z - 1) P` about the projection `P` onto the
common kernel of the rows `q_i = F Q_i F⁻¹` near a site. This file gives circuits of polynomial depth for
them, if the gates of `F` have blocks (`BlockGate`). It removes the exact synthesis, whose depth is
exponential in the number of data sites.

**The construction.**
1. The row `q_i` is a product of the gates that act on it, their inverses, and a projection at one site. The
   scales of the gates add up to at most one, so `q_i` has a block at a bounded scale
   (`KernelPhase.blockOn_gateRow`).
2. `H = ∑ q_i† q_i` is close to the Hermitian operator `∑ B_i† B_i` for the blocks `B_i` of the rows. This
   operator has an exact block (`KernelPhase.exists_ham`).
3. `P` is close to the Gaussian average of `e^{i t H}`, because of the gap `1/2`. The average is a sum with
   positive coefficients of total weight at most `2` and with polynomially many terms
   (`KernelPhase.exists_gauss_sum`).
4. Every exponential has a circuit (`HasBlock.evolution_poly`). The sum gives a block of `1 + (z - 1) P` at
   the scale `5`, and amplification gives the circuit (`KernelPhase.exists_kernel_phase`).
5. The circuit runs in a square with borrowed blank sites as work spins
   (`KernelPhase.exists_borrowed_circuit`).

The errors of the blocks enter only through `‖e^{i t H} - e^{i t H'}‖ ≤ |t| ‖H - H'‖`. The kernel of the
perturbed operator is not used.

**Main results**
* `exists_phaseCircuits`: the circuits `PhaseCircuits` for a list of gates, from blocks for the rows
  (`RowBlocks`) and the gap.
* `exists_phaseCircuits_of_cones`: the same from conditions on the cones of the sites in the list.
* `exists_phaseCircuits_framed`: all sublists of the framed list of a preparation list, hypothesis (H1) of
  `exists_branch_circuit`. The number of borrowed sites is a power of `Xd + T₀ + log (1 / ε)`.
* `exists_phaseCircuits_gibbs`: the hypothesis on phases of `exists_gibbs_circuit`.
* `exists_gap_framed`: the gap of Lemma 37 for these sublists.

**Why rows and not cones.** The gates of one layer of the framed list commute, but their supports can overlap,
since the unitary frame enlarges them. If such a layer is read gate by gate, the cone of a site can run
through the whole layer. So the list of gates that act on a row is found layer by layer
(`KernelPhase.exists_acting`), and `RowBlocks` allows any list of gates that gives the row.

**The depth.** The borrowed sites are any blank sites within `Xw` of the center. The routing between them and
the data costs the factor `16 Xw + 10` in the depth.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open LocalUpdates LocalProjection WordPhase Blocks

namespace KernelPhase

/-! ### Exponentials of nearby Hamiltonians -/

section Exponentials
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unitaries `e^{i t H}` of two Hamiltonians differ by at most `|t| ‖H - H'‖`. -/
theorem norm_exp_sub_exp_le {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian) (t : ℝ) :
    ‖NormedSpace.exp ((Complex.I * t) • H) - NormedSpace.exp ((Complex.I * t) • H')‖ ≤ |t| * ‖H - H'‖ := by
  set f : ℝ → Matrix n n ℂ := fun s => NormedSpace.exp ((Complex.I * ((t - s : ℝ) : ℂ)) • H') *
    NormedSpace.exp ((Complex.I * (s : ℂ)) • H) with hf
  have hd : ∀ s : ℝ, HasDerivAt f (NormedSpace.exp ((Complex.I * ((t - s : ℝ) : ℂ)) • H') *
      (Complex.I • (H - H')) * NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) s := fun s => by
    have h1 := EvoAux.hasDerivAt_exp_comp H' Complex.I (f := fun s => t - s) ((hasDerivAt_id' s).const_sub t)
    have h2 := EvoAux.hasDerivAt_exp_comp H Complex.I (hasDerivAt_id' s)
    refine (h1.mul h2).congr_deriv ?_
    have hc : Commute H' (NormedSpace.exp ((Complex.I * ((t - s : ℝ) : ℂ)) • H')) :=
      ((Commute.refl H').smul_right _).exp_right
    dsimp only
    generalize NormedSpace.exp ((Complex.I * ((t - s : ℝ) : ℂ)) • H') = E' at hc ⊢
    generalize NormedSpace.exp ((Complex.I * (s : ℂ)) • H) = E
    rw [hc.eq]
    push_cast
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc,
      mul_neg, mul_one, neg_smul, Matrix.neg_mul]
    abel
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖H - H'‖)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => by
      rw [CStarRing.norm_mul_mem_unitary _ (exp_I_smul_mem_unitary hH s),
        CStarRing.norm_mem_unitary_mul _ (exp_I_smul_mem_unitary hH' _), norm_smul, Complex.norm_I, one_mul])
    (Set.mem_univ 0) (Set.mem_univ t)
  simp only [hf, sub_self, sub_zero, Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero,
    Matrix.one_mul, Matrix.mul_one] at h
  exact h.trans_eq (by rw [Real.norm_eq_abs, mul_comm])

end Exponentials

/-! ### Blocks on a region of a larger set of spins -/

section Region
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {S Z : Finset V} {A A₁ A₂ : Op V q}
  {T T' T₁ T₂ : ℕ} {δ δ' δ₁ δ₂ α α₁ α₂ : ℝ}

theorem extendOp_subtype (Z : Finset V) (B : Op Z q) :
    extendOp (Function.Embedding.subtype (· ∈ Z)) B = embed Z B := by
  ext i j
  rw [extendOp_apply, embed_apply]
  have h : univ.map (Function.Embedding.subtype (· ∈ Z)) = Z := by ext x; simp
  by_cases h1 : AgreeOff Z i j
  · rw [if_pos h1, if_pos (h.symm ▸ h1)]; rfl
  · rw [if_neg h1, if_neg fun h2 => h1 (h ▸ h2)]

theorem embed_extendOp (h : S ⊆ Z) (B : Op S q) :
    embed Z (extendOp (Subtype.impEmbedding (· ∈ S) (· ∈ Z) h) B) = embed S B := by
  rw [← extendOp_subtype, ← extendOp_trans, ← extendOp_subtype]; rfl

/-- The operator `A` has a block at the scale `α` on the spins of `Z`, up to the error `δ`. The number `T`
bounds the depth and the work. -/
def BlockOn (Z : Finset V) (T : ℕ) (δ α : ℝ) (A : Op V q) : Prop :=
  ∃ B : Op Z q, HasBlock T T α B ∧ ‖embed Z B - A‖ ≤ δ

namespace BlockOn

theorem mono (h : BlockOn Z T δ α A) (hT : T ≤ T') (hδ : δ ≤ δ') : BlockOn Z T' δ' α A := by
  obtain ⟨B, h1, h2⟩ := h
  exact ⟨B, h1.mono hT hT, h2.trans hδ⟩

theorem norm_le (h : BlockOn Z T δ α A) : ‖A‖ ≤ α + δ := by
  obtain ⟨B, h1, h2⟩ := h
  have h3 := norm_sub_le (embed Z B) (embed Z B - A)
  rw [sub_sub_cancel, norm_embed] at h3
  linarith [h1.norm_le]

theorem mono_scale (hq : 2 ≤ q) (h : BlockOn Z T δ α A) (hα : α ≤ α₁) : BlockOn Z (T + 1) δ α₁ A := by
  obtain ⟨B, h1, h2⟩ := h
  exact ⟨B, h1.mono_scale hq hα, h2⟩

/-- An operator with a block on a smaller region. -/
theorem of_subset (h : S ⊆ Z) (hA : SupportedOn S A) (hB : NearBlock T δ α (restrict S A)) :
    BlockOn Z T δ α A := by
  obtain ⟨B, h1, h2⟩ := hB
  refine ⟨_, h1.extend (Subtype.impEmbedding (· ∈ S) (· ∈ Z) h), ?_⟩
  rw [embed_extendOp h]
  conv_lhs => rw [← embed_restrict hA]
  rwa [← map_sub, norm_embed]

theorem mul (h₁ : BlockOn Z T₁ δ₁ α₁ A₁) (h₂ : BlockOn Z T₂ δ₂ α₂ A₂) :
    BlockOn Z (T₁ + T₂) (α₁ * δ₂ + δ₁ * ‖A₂‖) (α₁ * α₂) (A₁ * A₂) := by
  obtain ⟨B₁, h1, h1'⟩ := h₁
  obtain ⟨B₂, h2, h2'⟩ := h₂
  refine ⟨B₁ * B₂, h1.mul h2, ?_⟩
  have e : embed Z (B₁ * B₂) - A₁ * A₂ = embed Z B₁ * (embed Z B₂ - A₂) + (embed Z B₁ - A₁) * A₂ := by
    rw [map_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_))
  · rw [norm_embed]
    exact mul_le_mul h1.norm_le h2' (norm_nonneg _) h1.pos.le
  · exact mul_le_mul_of_nonneg_right h1' (norm_nonneg _)

/-- A small change of the identity. -/
theorem one_add (hq : 2 ≤ q) (h : BlockOn Z T δ α (A - 1)) {n : ℕ} (hn : #Z ≤ n) :
    BlockOn Z (sumDepth q 2 (n + T) T + (T + 2)) δ (1 + α) A := by
  obtain ⟨B, h1, h2⟩ := h
  refine ⟨1 + B, ((HasBlock.one (V := Z) (q := q)).add hq h1).mono ?_ ?_, ?_⟩
  · refine le_trans ?_ (Nat.le_add_right _ _)
    rw [Fintype.card_coe, zero_add, Nat.zero_max]
    unfold sumDepth
    gcongr
  · rw [Nat.zero_max]; exact Nat.le_add_left _ _
  · rw [map_add, map_one]
    rwa [show 1 + embed Z B - A = embed Z B - (A - 1) by abel]

/-- **Ordered products.** The errors of the factors are relative errors of the product. -/
theorem list_prod {m : List (ℝ × Gate V q)} (h : ∀ p ∈ m, 0 ≤ p.1 ∧ BlockOn Z T δ (1 + p.1) p.2.op)
    (hδ : 0 ≤ δ) : BlockOn Z (m.length * T) ((m.map fun p => 1 + p.1).prod * ((1 + δ) ^ m.length - 1))
      (m.map fun p => 1 + p.1).prod (gprod (m.map Prod.snd)) := by
  induction m with
  | nil =>
    refine ⟨1, by simpa using HasBlock.one (V := Z) (q := q), ?_⟩
    rw [map_one, List.map_nil, gprod_nil, sub_self, norm_zero]
    simp
  | cons p m ih =>
    obtain ⟨hp, hpB⟩ := h p List.mem_cons_self
    have ih := ih fun p' hp' => h p' (List.mem_cons_of_mem p hp')
    have h0 : 0 ≤ (m.map fun p => 1 + p.1).prod := by
      obtain ⟨B, h1, -⟩ := ih
      exact h1.pos.le
    have h1 := hpB.mul ih
    have h2 := ih.norm_le
    simp only [List.map_cons, gprod_cons, List.prod_cons, List.length_cons]
    refine h1.mono (by ring_nf; exact le_rfl) ?_
    set π := (m.map fun p => 1 + p.1).prod with hπ
    have h3 : 1 ≤ (1 + δ) ^ m.length := one_le_pow₀ (by linarith)
    calc (1 + p.1) * (π * ((1 + δ) ^ m.length - 1)) + δ * ‖gprod (m.map Prod.snd)‖
        ≤ (1 + p.1) * (π * ((1 + δ) ^ m.length - 1)) + δ * (π + π * ((1 + δ) ^ m.length - 1)) := by gcongr
      _ = (1 + p.1) * (π * ((1 + δ) ^ m.length - 1)) + 1 * (δ * (π * (1 + δ) ^ m.length)) := by ring
      _ ≤ (1 + p.1) * (π * ((1 + δ) ^ m.length - 1)) + (1 + p.1) * (δ * (π * (1 + δ) ^ m.length)) := by
          gcongr; linarith
      _ = (1 + p.1) * π * ((1 + δ) ^ (m.length + 1) - 1) := by ring

/-- Products of weak gates with bounded total size have blocks at the scale `3`. -/
theorem gprod_weak (hq : 2 ≤ q) {m : List (ℝ × Gate V q)}
    (h : ∀ p ∈ m, 0 ≤ p.1 ∧ BlockOn Z T δ (1 + p.1) p.2.op) (hδ : 0 ≤ δ) {n : ℕ} (hn : m.length ≤ n)
    (hs : (m.map Prod.fst).sum ≤ 1) (hnδ : n * δ ≤ 1) :
    BlockOn Z (n * T + 1) (6 * (n * δ)) 3 (gprod (m.map Prod.snd)) := by
  have h1 := list_prod h hδ
  have hn' : (m.length : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (m.map fun p => 1 + p.1).prod ≤ 3 := by
    have h3 : ∀ m : List (ℝ × Gate V q), (∀ p ∈ m, 0 ≤ p.1) →
        0 ≤ (m.map fun p => 1 + p.1).prod ∧
          (m.map fun p => 1 + p.1).prod ≤ Real.exp (m.map Prod.fst).sum := fun m hm => by
      induction m with
      | nil => simp
      | cons p m ih =>
        obtain ⟨i1, i2⟩ := ih fun p' hp' => hm p' (List.mem_cons_of_mem p hp')
        have hp := hm p List.mem_cons_self
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        refine ⟨mul_nonneg (by linarith) i1, ?_⟩
        rw [Real.exp_add]
        exact mul_le_mul (by linarith [Real.add_one_le_exp p.1]) i2 i1 (Real.exp_pos _).le
    have h4 := (h3 m fun p hp => (h p hp).1).2.trans (Real.exp_le_exp.mpr hs)
    linarith [Real.exp_one_lt_d9]
  have h0 : 0 ≤ (m.map fun p => 1 + p.1).prod := by
    obtain ⟨B, h1, -⟩ := h1
    exact h1.pos.le
  refine (h1.mono_scale hq h2).mono (Nat.add_le_add_right (Nat.mul_le_mul_right T hn) 1) ?_
  have h5 : (1 + δ) ^ m.length ≤ Real.exp (n * δ) := by
    calc (1 + δ) ^ m.length ≤ Real.exp δ ^ m.length :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) _
      _ = Real.exp (m.length * δ) := (Real.exp_nat_mul δ m.length).symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn' hδ)
  have h6 := GateCalculus.exp_sub_one_le_two_mul (x := n * δ) (by positivity) hnδ
  calc _ ≤ 3 * (2 * (n * δ)) := mul_le_mul h2 (by linarith) (by
        linarith [one_le_pow₀ (n := m.length) (show 1 ≤ 1 + δ by linarith)]) (by norm_num)
    _ = _ := by ring

end BlockOn

/-- The cost of a block of one weak gate on a region of at most `n` spins, if its change has the cost `T`. -/
def gateDepth (q n T : ℕ) : ℕ := sumDepth q 2 (n + T) T + (T + 2)

/-- The cost of a block of a row with at most `T` gates on a region of at most `n` spins. -/
def rowDepth (q n T : ℕ) : ℕ := 2 * (T * gateDepth q n T + 1) + (synthDepth q 2 + 1)

/-- The projection onto the wrong letters has a block at scale one. -/
theorem blockOn_wrongLetter (hq : 2 ≤ q) (w : Word V q) {i : V} (hi : i ∈ Z) :
    BlockOn Z (synthDepth q 2 + 1) 0 1 (wrongLetter w i) := by
  refine .of_subset (singleton_subset_iff.mpr hi) (supportedOn_wrongLetter w i)
    ⟨restrict {i} (wrongLetter w i), ?_, by rw [sub_self, norm_zero]⟩
  have h1 := HasBlock.of_norm_le hq (SupportedOn.univ (restrict {i} (wrongLetter w i))) one_pos
    ((norm_restrict_le _ _).trans (norm_wrongLetter_le w i))
  rw [card_univ, Fintype.card_coe, card_singleton] at h1
  exact h1.mono (Nat.le_succ _) (Nat.le_add_left _ _)

/-- **Rows with blocks.** A row `F Q_i F⁻¹` with a product `F` of at most `T` weak gates on `Z`, of total size
at most one, has a block at the scale `9` on `Z`. -/
theorem blockOn_gateRow (hq : 2 ≤ q) (w : Word V q) {i : V} (hi : i ∈ Z) {m : List (ℝ × Gate V q)}
    (h : ∀ p ∈ m, BlockGate T δ p.1 p.2 ∧ p.2.supp ⊆ Z) (hδ : 0 ≤ δ) (hT : m.length ≤ T)
    (hs : (m.map Prod.fst).sum ≤ 1) (hTδ : 6 * (T * δ) ≤ 1) {n : ℕ} (hn : #Z ≤ n) :
    BlockOn Z (rowDepth q n T) (42 * (T * δ)) 9 (gateRow (m.map Prod.snd) w i) := by
  have hTδ0 : 0 ≤ T * δ := by positivity
  have key : ∀ {g : Gate V q} {A : Op V q} {a : ℝ}, g.supp ⊆ Z → SupportedOn g.supp A →
      NearBlock T δ a (restrict g.supp (A - 1)) → BlockOn Z (gateDepth q n T) δ (1 + a) A :=
    fun hg hA hB => (BlockOn.of_subset hg (hA.sub (SupportedOn.one _)) hB).one_add hq hn
  -- the product and its inverse
  have h1 := BlockOn.gprod_weak hq (m := m) (fun p hp => ⟨(h p hp).1.pos.le,
    key (h p hp).2 p.2.supp_op (h p hp).1.op⟩) hδ hT hs (by linarith)
  have h2 := BlockOn.gprod_weak hq (m := m.reverse.map fun p => (p.1, p.2.symm)) (Z := Z)
    (T := gateDepth q n T) (δ := δ) (fun p hp => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h3, h4⟩ := h p' (List.mem_reverse.mp hp')
      exact ⟨h3.pos.le, key h4 p'.2.supp_inv h3.inv⟩) hδ (n := T) (by simpa using hT) (by
      rw [List.map_map]
      have e : (Prod.fst ∘ fun p : ℝ × Gate V q => (p.1, p.2.symm)) = Prod.fst := rfl
      rwa [e, List.map_reverse, List.sum_reverse]) (by linarith)
  have e2 : gprod ((m.reverse.map fun p => (p.1, p.2.symm)).map Prod.snd) = ginv (m.map Prod.snd) := by
    rw [ginv_eq_gprod, List.map_map, ← List.map_reverse, List.map_map]; rfl
  rw [e2] at h2
  have h3 := (h1.mul (blockOn_wrongLetter hq w hi)).mul h2
  rw [← gateRow] at h3
  have e3 : (3 : ℝ) * 1 * 3 = 9 := by norm_num
  rw [e3] at h3
  refine h3.mono (le_of_eq (by unfold rowDepth; ring)) ?_
  have h4 := h2.norm_le
  have h5 := norm_wrongLetter_le w i
  have h6 : 6 * (T * δ) * ‖wrongLetter w i‖ ≤ 6 * (T * δ) * 1 := mul_le_mul_of_nonneg_left h5 (by linarith)
  have h7 : (3 * 0 + 6 * (T * δ) * ‖wrongLetter w i‖) * ‖ginv (m.map Prod.snd)‖ ≤ (6 * (T * δ) * 1) * 4 :=
    mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by linarith)
  linarith

end Region

/-! ### The Hamiltonian of rows with blocks -/

section Ham
variable {V ι : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {Z : Finset V} {J : Finset ι}
  {Q : ι → Op V q} {n T : ℕ} {δ : ℝ}

/-- The Hamiltonian `∑ q_i† q_i` of rows with blocks is close to a Hermitian operator with an exact block. The
number of the rows and the number of the spins are at most `n`. -/
theorem exists_ham {Cs Ks : ℕ} (hsum : ∀ (V : Type) [Fintype V] [DecidableEq V] (ι : Type) [Fintype ι]
      (T : ι → ℕ) (β : ι → ℝ) (B : ι → Op V q) (c : ι → ℂ) (α : ℝ),
      (∀ i, HasBlock (T i) (T i) (β i) (B i)) → 0 < α → ∑ i, ‖c i‖ * β i ≤ α →
      HasBlock (Cs * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ Ks)
        (Cs * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ Ks) α (∑ i, c i • B i))
    (hZ : #Z ≤ n) (hJ : #J ≤ n) (hQ : ∀ i ∈ J, BlockOn Z T δ 9 (Q i)) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ B : Op Z q, B.IsHermitian ∧
      HasBlock (Cs * (n + n + n * (2 * T) + 1) ^ Ks) (Cs * (n + n + n * (2 * T) + 1) ^ Ks) (81 * n + 1) B ∧
      ‖embed Z B - rowHam Q J‖ ≤ 19 * n * δ ∧ ‖rowHam Q J‖ ≤ 100 * n := by
  choose B hB hB' using fun i : J => hQ i i.2
  have hn : (#J : ℝ) ≤ n := by exact_mod_cast hJ
  have hQn : ∀ i : J, ‖Q i‖ ≤ 10 := fun i => (hQ i i.2).norm_le.trans (by linarith)
  have e : rowHam Q J = ∑ i : J, (Q i)ᴴ * Q i := rfl
  refine ⟨∑ i, (B i)ᴴ * B i,
    isSelfAdjoint_sum _ fun i _ => isHermitian_conjTranspose_mul_self (B i), ?_, ?_, ?_⟩
  · have h1 := hsum Z J (fun _ => 2 * T) (fun _ => 81) (fun i => (B i)ᴴ * B i) (fun _ => 1) (81 * n + 1)
      (fun i => by
        have h2 := (hB i).conjTranspose.mul (hB i)
        rw [← two_mul] at h2
        norm_num at h2
        exact h2) (by positivity) (by
        simp only [norm_one, one_mul, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        linarith)
    simp only [one_smul, sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at h1
    have h2 : Cs * (#Z + #J + #J * (2 * T) + 1) ^ Ks ≤ Cs * (n + n + n * (2 * T) + 1) ^ Ks := by gcongr
    exact h1.mono h2 h2
  · rw [e, map_sum, ← sum_sub_distrib]
    have h1 : ∀ i : J, ‖embed Z ((B i)ᴴ * B i) - (Q i)ᴴ * Q i‖ ≤ 19 * δ := fun i => by
      have e1 : embed Z ((B i)ᴴ * B i) - (Q i)ᴴ * Q i =
          (embed Z (B i))ᴴ * (embed Z (B i) - Q i) + (embed Z (B i) - Q i)ᴴ * Q i := by
        rw [map_mul, embed_conjTranspose, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖(embed Z (B i))ᴴ * (embed Z (B i) - Q i)‖ ≤ 9 * δ := by
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hB' i) (norm_nonneg _) (by norm_num))
        rw [Matrix.l2_opNorm_conjTranspose, norm_embed]; exact (hB i).norm_le
      have h3 : ‖(embed Z (B i) - Q i)ᴴ * Q i‖ ≤ δ * 10 := by
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hQn i) (norm_nonneg _) hδ)
        rw [Matrix.l2_opNorm_conjTranspose]; exact hB' i
      linarith
    refine (norm_sum_le_of_le _ fun i _ => h1 i).trans ?_
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    nlinarith
  · rw [e]
    refine (norm_sum_le_of_le (n := fun _ => 100) _ fun i _ => ?_).trans ?_
    · refine (norm_mul_le _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      nlinarith [hQn i, norm_nonneg (Q i)]
    · rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      linarith

end Ham

/-! ### Numbers -/

/-- The error of the quadrature rule. -/
theorem quadrature_bound (g n E : ℕ) : 16 * (g : ℝ) * Real.exp ((g + 2) * (100 * n)) *
    (1 / 2) ^ (2 * ((g + 2) * (100 * n) + 16 * g + E + 10)) ≤ Real.exp (-(E + 10)) := by
  have h1 : ((1 : ℝ) / 2) ^ (2 * ((g + 2) * (100 * n) + 16 * g + E + 10)) ≤
      Real.exp (-(((g + 2) * (100 * n) + 16 * g + E + 10 : ℕ) : ℝ)) := by
    rw [pow_mul]
    have h2 : ((1 : ℝ) / 2) ^ 2 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      calc ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
        _ ≤ 1 / Real.exp 1 := one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : 16 * (g : ℝ) ≤ Real.exp (16 * g) := by linarith [Real.add_one_le_exp (16 * (g : ℝ))]
  calc _ ≤ Real.exp (16 * g) * Real.exp ((g + 2) * (100 * n)) *
        Real.exp (-(((g + 2) * (100 * n) + 16 * g + E + 10 : ℕ) : ℝ)) := by gcongr
    _ = Real.exp (-(E + 10)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring

/-- The length of the time interval of the quadrature rule for the error `e^{-E}`. -/
@[irreducible] def timeBound (E : ℕ) : ℕ := 6 * (E + 10)

/-- The degree of the quadrature rule for a Hamiltonian of norm at most `100 n` and the error `e^{-E}`. -/
@[irreducible] def ruleDegree (n E : ℕ) : ℕ := 2 * ((timeBound E + 2) * (100 * n) + 16 * timeBound E + E + 10)

theorem exp_ten_le (E : ℕ) : 1000 * Real.exp (-((E : ℝ) + 10)) ≤ Real.exp (-(E : ℝ)) := by
  have h1 : Real.exp (-((E : ℝ) + 10)) = Real.exp (-(E : ℝ)) * Real.exp (-10) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-10) ≤ 1 / 1000 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h3 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  nlinarith [Real.exp_pos (-(E : ℝ))]

/-! ### The Gaussian average -/

section Gauss
variable {n ι : Type} [Fintype n] [DecidableEq n] {Q : ι → Matrix n n ℂ} {J : Finset ι} {v : ℕ}

/-- **The kernel projection as a sum of exponentials.** With the gap `1/2` the projection onto the common
kernel is a positive combination of the unitaries `e^{i t H}`, up to the error `4 e^{-(E + 10)}`. The number
of terms and the times are polynomial, and the total weight is at most `2`. -/
theorem exists_gauss_sum (hH : ‖rowHam Q J‖ ≤ 100 * v) (hgap : ∀ k,
      (rowHam_isHermitian Q J).eigenvalues k = 0 ∨ 1 / 2 ≤ (rowHam_isHermitian Q J).eigenvalues k) (E : ℕ) :
    ∃ (m : ℕ) (t c : Fin m → ℝ), m ≤ 2 * timeBound E * (ruleDegree v E + 1) ∧ (∀ i, |t i| ≤ timeBound E) ∧
      (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≤ 2 ∧
      ‖(∑ i, (c i : ℂ) • NormedSpace.exp ((Complex.I * t i) • rowHam Q J)) - rowProj Q J‖ ≤
        4 * Real.exp (-((E : ℝ) + 10)) := by
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hquad := quadrature_bound (timeBound E) v E
  have eN : 2 * ((timeBound E + 2) * (100 * v) + 16 * timeBound E + E + 10) = ruleDegree v E := by
    unfold ruleDegree; rfl
  have eg : (timeBound E : ℝ) = 6 * ((E : ℝ) + 10) := by unfold timeBound; push_cast; ring
  rw [eN] at hquad
  generalize timeBound E = g at *
  generalize ruleDegree v E = N at *
  obtain ⟨m, t, c, hm, ht, hc, hcs, hrule⟩ := exists_gauss_rule (s := 4 * ((E : ℝ) + 10)) (by linarith) g N
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hN0 : (0 : ℝ) ≤ (1 / 2) ^ N := pow_nonneg (by norm_num) N
  refine ⟨m, t, c, hm, ht, hc, hcs.trans ?_, ?_⟩
  · have h0 : 1 ≤ Real.exp ((g + 2) * (100 * v)) :=
      Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
    have h1 : 16 * (g : ℝ) * (1 / 2) ^ N ≤ 16 * (g : ℝ) * Real.exp ((g + 2) * (100 * v)) * (1 / 2) ^ N :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) h0) hN0
    have h2 := h1.trans hquad
    have h3 : Real.exp (-((E : ℝ) + 10)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · have h1 := norm_kerProj_sub_gauss_le (rowHam_isHermitian Q J) (γ := 1 / 2) (s := 4 * ((E : ℝ) + 10))
      (by norm_num) (by linarith) hgap
    have h2 := hrule (rowHam_isHermitian Q J) hH
    have e1 : 4 * ((E : ℝ) + 10) * (1 / 2) ^ 2 = E + 10 := by ring
    rw [e1] at h1
    have h3 : Real.exp (-((g : ℝ) ^ 2 / (8 * (4 * ((E : ℝ) + 10))))) ≤ Real.exp (-((E : ℝ) + 10)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [eg, le_div_iff₀ (by linarith)]
      nlinarith
    have h4 := norm_add_le
      (kerProj (rowHam_isHermitian Q J) - gauss (rowHam_isHermitian Q J) (4 * ((E : ℝ) + 10)))
      (gauss (rowHam_isHermitian Q J) (4 * ((E : ℝ) + 10)) -
        ∑ i, (c i : ℂ) • NormedSpace.exp ((Complex.I * t i) • rowHam Q J))
    rw [sub_add_sub_cancel] at h4
    rw [norm_sub_rev, rowProj]
    linarith

end Gauss

/-! ### The phase as a sum of exponentials -/

section Phase
variable {V ι : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {Z : Finset V} {J : Finset ι}
  {Q : ι → Op V q} {n T E : ℕ} {δ : ℝ}

/-- The blocks in the sum `1 + (z - 1) ∑ c_i A_i`. -/
def phaseTerms {m : ℕ} (A : Fin m → Op Z q) : Option (Fin m) → Op Z q := fun o => o.elim 1 A

/-- The coefficients in the sum `1 + (z - 1) ∑ c_i A_i`. -/
def phaseCoeff {m : ℕ} (z : ℂ) (c : Fin m → ℝ) : Option (Fin m) → ℂ :=
  fun o => o.elim 1 fun i => (z - 1) * c i

theorem embed_phase_sum {m : ℕ} (A : Fin m → Op Z q) (z : ℂ) (c : Fin m → ℝ) (P : Op V q) :
    embed Z (∑ o, phaseCoeff z c o • phaseTerms A o) - phase P z =
      (z - 1) • ((∑ i, (c i : ℂ) • embed Z (A i)) - P) := by
  rw [map_sum, Fintype.sum_option]
  simp only [phaseCoeff, phaseTerms, Option.elim_none, Option.elim_some, one_smul, map_one, map_smul, phase,
    smul_sub, smul_sum, smul_smul]
  abel

theorem norm_sub_one_le_two {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [hz, norm_one]; norm_num

/-- **The distance to the phase.** The Hamiltonian `B` is close to that of the rows, the `A i` are close to
the exponentials of `B`, and the exponentials of the rows give the projection. -/
theorem norm_phase_sum_le {m : ℕ} {t c : Fin m → ℝ} {A : Fin m → Op Z q} {B : Op Z q} {η : ℝ} {g : ℕ}
    (hB : B.IsHermitian) (hBH : ‖embed Z B - rowHam Q J‖ ≤ 19 * n * δ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (ht : ∀ i, |t i| ≤ g) (hc : ∀ i, 0 ≤ c i) (hcs : ∑ i, c i ≤ 2)
    (hA : ∀ i, ‖A i - NormedSpace.exp ((Complex.I * t i) • B)‖ ≤ η)
    (hP : ‖(∑ i, (c i : ℂ) • NormedSpace.exp ((Complex.I * t i) • rowHam Q J)) - rowProj Q J‖ ≤ 4 * η)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖embed Z (∑ o, phaseCoeff z c o • phaseTerms A o) - phase (rowProj Q J) z‖ ≤
      12 * η + 76 * (g * (n * δ)) := by
  have hBh' : (embed Z B).IsHermitian := by rw [IsHermitian, ← embed_conjTranspose, hB.eq]
  rw [embed_phase_sum, norm_smul]
  have h1 : ‖(∑ i, (c i : ℂ) • embed Z (A i)) -
      ∑ i, (c i : ℂ) • NormedSpace.exp ((Complex.I * t i) • rowHam Q J)‖ ≤ 2 * (η + g * (19 * n * δ)) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le (n := fun i => c i * (η + g * (19 * n * δ))) _ fun i _ => ?_).trans ?_
    · rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc i)]
      refine mul_le_mul_of_nonneg_left ?_ (hc i)
      have h2 : ‖embed Z (A i) - NormedSpace.exp ((Complex.I * t i) • embed Z B)‖ ≤ η := by
        rw [← map_smul, ← embed_exp, ← map_sub, norm_embed]; exact hA i
      have h3 := norm_exp_sub_exp_le hBh' (rowHam_isHermitian Q J) (t i)
      have h4 : |t i| * ‖embed Z B - rowHam Q J‖ ≤ g * (19 * n * δ) :=
        mul_le_mul (ht i) hBH (norm_nonneg _) (Nat.cast_nonneg _)
      have h5 := norm_add_le (embed Z (A i) - NormedSpace.exp ((Complex.I * t i) • embed Z B))
        (NormedSpace.exp ((Complex.I * t i) • embed Z B) - NormedSpace.exp ((Complex.I * t i) • rowHam Q J))
      rw [sub_add_sub_cancel] at h5
      linarith
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hcs (by positivity)
  have h6 := norm_add_le ((∑ i, (c i : ℂ) • embed Z (A i)) -
    ∑ i, (c i : ℂ) • NormedSpace.exp ((Complex.I * t i) • rowHam Q J))
    ((∑ i, (c i : ℂ) • NormedSpace.exp ((Complex.I * t i) • rowHam Q J)) - rowProj Q J)
  rw [sub_add_sub_cancel] at h6
  calc ‖z - 1‖ * ‖(∑ i, (c i : ℂ) • embed Z (A i)) - rowProj Q J‖
      ≤ 2 * (2 * (η + g * (19 * n * δ)) + 4 * η) :=
        mul_le_mul (norm_sub_one_le_two hz) (by linarith) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-! ### The circuit -/

/-- The cost of the block of the Hamiltonian. -/
@[irreducible] def hamCost (Cs Ks n T : ℕ) : ℕ := Cs * (n + n + n * (2 * T) + 1) ^ Ks

/-- The cost of the circuit for one exponential. -/
@[irreducible] def expCost (Ce Ke n E H : ℕ) : ℕ :=
  Ce * ((1 + (81 * n + 1) * timeBound E) * (H + n + 1) * (E + 11)) ^ Ke

/-- The number of terms of the sum. -/
@[irreducible] def termCount (n E : ℕ) : ℕ := 2 * timeBound E * (ruleDegree n E + 1) + 1

/-- The cost of the block of the phase. -/
@[irreducible] def phaseCost (Cs Ks n E U : ℕ) : ℕ := Cs * (n + termCount n E + termCount n E * U + 1) ^ Ks

/-- The phase about the kernel projection, with explicit costs in terms of the constants in
`HasBlock.sum_poly` and `HasBlock.evolution_poly`. -/
theorem exists_circuit (hq : 2 ≤ q) {Cs Ks Ce Ke : ℕ}
    (hsum : ∀ (V : Type) [Fintype V] [DecidableEq V] (ι : Type) [Fintype ι]
      (T : ι → ℕ) (β : ι → ℝ) (B : ι → Op V q) (c : ι → ℂ) (α : ℝ),
      (∀ i, HasBlock (T i) (T i) (β i) (B i)) → 0 < α → ∑ i, ‖c i‖ * β i ≤ α →
      HasBlock (Cs * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ Ks)
        (Cs * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ Ks) α (∑ i, c i • B i))
    (hevo : ∀ (V : Type) [Fintype V] [DecidableEq V] (T : ℕ) (α : ℝ) (A : Op V q), A.IsHermitian →
      HasBlock T T α A → ∀ t δ : ℝ, 0 < δ → δ ≤ 1 → ApproxOn
        ⌈Ce * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ Ke⌉₊
        ⌈Ce * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ Ke⌉₊ δ
        (NormedSpace.exp ((Complex.I * t) • A)))
    (hZ : #Z ≤ n) (hJ : #J ≤ n) (hQ : ∀ i ∈ J, SupportedOn Z (Q i) ∧ BlockOn Z T δ 9 (Q i)) (hgap : ∀ k,
      (rowHam_isHermitian Q J).eigenvalues k = 0 ∨ 1 / 2 ≤ (rowHam_isHermitian Q J).eigenvalues k)
    (hδ : 0 ≤ δ) (hδE : δ * (1672 * (timeBound E * n) + 1 : ℕ) ≤ Real.exp (-E)) {z : ℂ} (hz : ‖z‖ = 1) {N : ℕ}
    (hN : 60 * (phaseCost Cs Ks n E (expCost Ce Ke n E (hamCost Cs Ks n T)) + 1) ^ 2 ≤ N) :
    ∃ U₀ : Op Z q, embed Z U₀ = phase (rowProj Q J) z ∧ ApproxOn N N (Real.exp (-E)) U₀ := by
  have hE1 : Real.exp (-(E : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  have hηE := exp_ten_le E
  have hη0 : 0 < Real.exp (-((E : ℝ) + 10)) := Real.exp_pos _
  have eη : 1 + Real.log (1 / Real.exp (-((E : ℝ) + 10))) = E + 11 := by
    rw [one_div, ← Real.exp_neg, Real.log_exp]; ring
  set η := Real.exp (-((E : ℝ) + 10)) with hη
  have eδ : δ * (1672 * (timeBound E * n) + 1 : ℕ) = 1672 * (timeBound E * (n * δ)) + δ := by push_cast; ring
  rw [eδ] at hδE
  have hgn : 0 ≤ (timeBound E : ℝ) * (n * δ) := by positivity
  -- the Hamiltonian and the Gaussian average
  obtain ⟨B, hBh, hB, hBH, hHn⟩ := exists_ham (fun V _ _ ι _ => hsum V ι) hZ hJ (fun i hi => (hQ i hi).2) hδ
    (by linarith)
  have eH : Cs * (n + n + n * (2 * T) + 1) ^ Ks = hamCost Cs Ks n T := by unfold hamCost; rfl
  rw [eH] at hB
  obtain ⟨m, t, c, hm, ht, hc, hcs, hP⟩ := exists_gauss_sum hHn hgap E
  -- circuits for the exponentials
  have hU : ∀ i, ∃ A : Op Z q, HasBlock (expCost Ce Ke n E (hamCost Cs Ks n T))
      (expCost Ce Ke n E (hamCost Cs Ks n T)) 1 A ∧
        ‖A - NormedSpace.exp ((Complex.I * t i) • B)‖ ≤ η := fun i => by
    have h1 := hevo Z (hamCost Cs Ks n T) (81 * n + 1) B hBh hB (t i) η hη0 (by linarith)
    rw [eη, Fintype.card_coe] at h1
    have h2 : ⌈(Ce : ℝ) * ((1 + (81 * n + 1) * |t i|) * (hamCost Cs Ks n T + #Z + 1) * (E + 11)) ^ Ke⌉₊ ≤
        expCost Ce Ke n E (hamCost Cs Ks n T) := by
      refine Nat.ceil_le.mpr ?_
      have h3 : (#Z : ℝ) ≤ n := by exact_mod_cast hZ
      have h4 := ht i
      have h5 : 0 ≤ |t i| := abs_nonneg _
      unfold expCost
      push_cast
      gcongr
    exact (h1.mono h2 h2 le_rfl).exists_block
  choose A hA hA' using hU
  -- the sum
  have hA5 : HasBlock (phaseCost Cs Ks n E (expCost Ce Ke n E (hamCost Cs Ks n T)))
      (phaseCost Cs Ks n E (expCost Ce Ke n E (hamCost Cs Ks n T))) 5
      (∑ o, phaseCoeff z c o • phaseTerms A o) := by
    have h1 := hsum Z (Option (Fin m)) (fun _ => expCost Ce Ke n E (hamCost Cs Ks n T)) (fun _ => 1)
      (phaseTerms A) (phaseCoeff z c) 5 (fun o => by
        cases o with
        | none => exact HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
        | some i => exact hA i) (by norm_num) (by
        rw [Fintype.sum_option]
        simp only [phaseCoeff, Option.elim_none, Option.elim_some, norm_one, mul_one, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc _)]
        rw [← mul_sum]
        have h0 : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => hc i
        nlinarith [norm_nonneg (z - 1), norm_sub_one_le_two hz])
    rw [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, Fintype.card_coe, smul_eq_mul] at h1
    have h2 : m + 1 ≤ termCount n E := by unfold termCount; exact Nat.add_le_add_right hm 1
    have h3 : Cs * (#Z + (m + 1) + (m + 1) * expCost Ce Ke n E (hamCost Cs Ks n T) + 1) ^ Ks ≤
        phaseCost Cs Ks n E (expCost Ce Ke n E (hamCost Cs Ks n T)) := by
      unfold phaseCost
      gcongr
    exact h1.mono h3 h3
  -- the distance to the phase, and the amplification
  have hφ : embed Z (restrict Z (phase (rowProj Q J) z)) = phase (rowProj Q J) z :=
    embed_restrict (supportedOn_phase (supportedOn_rowProj fun i hi => (hQ i hi).1) z)
  have hclose := norm_phase_sum_le hBh hBH hδ hη0.le ht hc hcs hA' hP hz
  rw [← hφ, ← map_sub, norm_embed] at hclose
  have hUu : restrict Z (phase (rowProj Q J) z) ∈ unitary (Op Z q) := by
    rw [← embed_mem_unitary_iff (V := V), hφ]; exact phase_mem_unitary (rowProj_isProj Q J) hz
  refine ⟨restrict Z (phase (rowProj Q J) z), hφ, ?_⟩
  have h1 := hA5.amplify_poly hq hUu hclose (by linarith)
  generalize phaseCost Cs Ks n E (expCost Ce Ke n E (hamCost Cs Ks n T)) = X at h1 hN
  have h2 : ⌈10 * (1 + (5 : ℝ)) * ((X : ℝ) + 1) ^ 2⌉₊ ≤ N := by
    refine Nat.ceil_le.mpr ?_
    have h3 : ((60 * (X + 1) ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h3
    linarith
  exact h1.mono h2 h2 (by linarith)

end Phase

/-- **Phases about kernel projections of rows with blocks.** Let the rows `Q i`, `i ∈ J`, act on `Z` and have
blocks at the scale `9` on `Z`, with cost `T` and error `δ`. Let every nonzero eigenvalue of `∑ (Q i)† Q i` be
at least `1/2`. Then the phase `1 + (z - 1) P` about the projection `P` onto the common kernel has a circuit
on `Z` with error `e^{-E}`. Its cost, and the inverse of the error `δ` that is allowed, are polynomial in
`n + T + E`, where `n` bounds the number of spins and the number of rows. The constants depend only on `q`. -/
theorem exists_kernel_phase (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V ι : Type} [Fintype V]
    [DecidableEq V] {Z : Finset V} {J : Finset ι} {Q : ι → Op V q} {n T E : ℕ} {δ : ℝ}, #Z ≤ n → #J ≤ n →
    (∀ i ∈ J, SupportedOn Z (Q i) ∧ BlockOn Z T δ 9 (Q i)) → (∀ k,
      (rowHam_isHermitian Q J).eigenvalues k = 0 ∨ 1 / 2 ≤ (rowHam_isHermitian Q J).eigenvalues k) →
    0 ≤ δ → δ * (C * (n + T + E + 1) ^ K : ℕ) ≤ Real.exp (-E) → ∀ z : ℂ, ‖z‖ = 1 →
    ∃ U₀ : Op Z q, embed Z U₀ = phase (rowProj Q J) z ∧
      ApproxOn (C * (n + T + E + 1) ^ K) (C * (n + T + E + 1) ^ K) (Real.exp (-E)) U₀ := by
  obtain ⟨Cs, Ks, hsum⟩ := HasBlock.sum_poly.{0, 0} q hq
  obtain ⟨Ce, Ke, hevo⟩ := HasBlock.evolution_poly.{0} q hq
  -- the costs as functions of `(n, T, E)`
  let s : ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2
  have key : PolyBound s fun p => 60 * (phaseCost Cs Ks p.1 p.2.2 (expCost Ce Ke p.1 p.2.2
      (hamCost Cs Ks p.1 p.2.1)) + 1) ^ 2 + (1672 * (timeBound p.2.2 * p.1) + 1) := by
    have h1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have h2 : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have h3 : PolyBound s fun p => p.2.2 := .of_le fun p => by simp only [s]; omega
    have hg : PolyBound s fun p => timeBound p.2.2 := by
      unfold timeBound
      exact (PolyBound.const 6).mul (h3.add (.const 10))
    have hN : PolyBound s fun p => ruleDegree p.1 p.2.2 := by
      unfold ruleDegree
      exact (PolyBound.const 2).mul ((((hg.add (.const 2)).mul ((PolyBound.const 100).mul h1)).add
        ((PolyBound.const 16).mul hg)).add h3 |>.add (.const 10))
    have hH : PolyBound s fun p => hamCost Cs Ks p.1 p.2.1 := by
      unfold hamCost
      exact (PolyBound.const Cs).mul ((((h1.add h1).add (h1.mul ((PolyBound.const 2).mul h2))).add
        (.const 1)).pow Ks)
    have hU : PolyBound s fun p => expCost Ce Ke p.1 p.2.2 (hamCost Cs Ks p.1 p.2.1) := by
      unfold expCost
      exact (PolyBound.const Ce).mul ((((PolyBound.const 1).add ((((PolyBound.const 81).mul h1).add
        (.const 1)).mul hg)).mul ((hH.add h1).add (.const 1))).mul (h3.add (.const 11)) |>.pow Ke)
    have hm : PolyBound s fun p => termCount p.1 p.2.2 := by
      unfold termCount
      exact (((PolyBound.const 2).mul hg).mul (hN.add (.const 1))).add (.const 1)
    have hA : PolyBound s fun p => phaseCost Cs Ks p.1 p.2.2
        (expCost Ce Ke p.1 p.2.2 (hamCost Cs Ks p.1 p.2.1)) := by
      unfold phaseCost
      exact (PolyBound.const Cs).mul ((((h1.add hm).add (hm.mul hU)).add (.const 1)).pow Ks)
    exact ((PolyBound.const 60).mul ((hA.add (.const 1)).pow 2)).add
      (((PolyBound.const 1672).mul (hg.mul h1)).add (.const 1))
  obtain ⟨C, K, key⟩ := key
  refine ⟨C, K, ?_⟩
  intro V ι _ _ Z J Q n T E δ hZ hJ hQ hgap hδ hδE z hz
  have hcost := key (n, T, E)
  simp only [s] at hcost
  refine exists_circuit hq (fun V _ _ ι _ => hsum V ι) (fun V _ _ => hevo V) hZ hJ hQ hgap hδ
    (le_trans (mul_le_mul_of_nonneg_left ?_ hδ) hδE) hz ((Nat.le_add_right _ _).trans hcost)
  exact_mod_cast (Nat.le_add_left _ _).trans hcost

end KernelPhase

/-- **Rows with blocks.** The operator `A` is the row `F Q_i F⁻¹` of an ordered product `F` of at most `T`
gates on `Z ∋ i`. Every gate has blocks, as in `BlockGate`, and the scales of the changes add up to at most
one. The list `m` contains the gates with their scales. -/
def RowBlocks {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (w : Word V q) (T : ℕ) (δ : ℝ)
    (Z : Finset V) (i : V) (A : Op V q) : Prop :=
  i ∈ Z ∧ ∃ m : List (ℝ × Gate V q), A = gateRow (m.map Prod.snd) w i ∧ m.length ≤ T ∧
    (m.map Prod.fst).sum ≤ 1 ∧ ∀ p ∈ m, BlockGate T δ p.1 p.2 ∧ p.2.supp ⊆ Z

namespace KernelPhase

/-! ### Boxes and borrowed sites -/

section Lattice
variable {L q : ℕ} [NeZero L] [NeZero q]

theorem dist_le_side (x y : Site L) : Site.dist x y ≤ L := by
  have h : ∀ a : ZMod L, 2 * cyc a ≤ L := fun a => by
    have := ZMod.val_lt a
    rw [cyc_eq_min]; omega
  have h1 := h (x.1 - y.1)
  have h2 := h (x.2 - y.2)
  rw [Site.dist]; omega

/-- A square between two balls. If the ball is larger than the torus, the square is the torus. -/
theorem exists_square (x : Site L) (r : ℕ) : ∃ (a b : ZMod L) (n : ℕ), n ≤ L ∧ 0 < n ∧ n ≤ 2 * r + 1 ∧
    nbhd {x} r ⊆ box a b n n ∧ box a b n n ⊆ nbhd {x} (2 * r) := by
  rcases le_or_gt (2 * r + 1) L with h | h
  · obtain ⟨a, b, h1, h2⟩ := exists_box_around x r
    exact ⟨a, b, 2 * r + 1, h, Nat.succ_pos _, le_rfl, h1, h2⟩
  · refine ⟨0, 0, L, le_rfl, NeZero.pos L, h.le, ?_, fun y _ => ?_⟩
    · rw [box_eq_univ]; exact subset_univ _
    · have := dist_le_side x y
      exact mem_nbhd_singleton.mpr (by omega)

/-- **A circuit with borrowed sites.** A circuit on the spins of `Z` with `N` work spins becomes a
nearest-neighbor circuit that uses blank sites of `A` as work spins. -/
theorem exists_borrowed_circuit {x : Site L} {Xd Xw X₂ N : ℕ} {ε : ℝ} {U₀ : Op (nbhd {x} Xd) q}
    (h : ApproxOn N N ε U₀) (hd : Xd ≤ Xw) (hX : 2 * Xw ≤ X₂) {A : Finset (Site L)} (hN : N ≤ #A)
    (hA : A ⊆ nbhd {x} Xw) (hdA : Disjoint (nbhd {x} Xd) A) :
    ∃ U : Op (Site L) q, DepthOn (nbhd {x} X₂) (N * (16 * Xw + 10)) U ∧ ∀ ψ : Word (Site L) q → ℂ, Blank A ψ →
      vnorm (U *ᵥ ψ - embed (nbhd {x} Xd) U₀ *ᵥ ψ) ≤ ε * vnorm ψ := by
  obtain ⟨a, b, n, hnL, hn0, hn, h1, h2⟩ := exists_square x Xw
  let f : Fin N → Site L := fun k => (A.equivFin.symm (Fin.castLE hN k)).1
  have hf : Function.Injective f := fun k k' hk =>
    Fin.castLE_injective hN (A.equivFin.symm.injective (Subtype.ext hk))
  have hfA : ∀ k, f k ∈ A := fun k => (A.equivFin.symm (Fin.castLE hN k)).2
  let e : nbhd {x} Xd ⊕ Fin N ↪ Site L := ⟨Sum.elim Subtype.val f,
    Function.Injective.sumElim Subtype.val_injective hf fun y k h =>
      Finset.disjoint_left.mp hdA y.2 (h ▸ hfA k)⟩
  have he : ∀ y, e y ∈ box a b n n := fun y => by
    rcases y with y | k
    · exact h1 (nbhd_mono Subset.rfl hd y.2)
    · exact h1 (hA (hfA k))
  obtain ⟨U, hU, hUe⟩ := h.on_box hnL hnL hn0 hn0 e he
  have e1 : extendOp (Function.Embedding.inl.trans e) U₀ = embed (nbhd {x} Xd) U₀ := by
    rw [← extendOp_subtype]; rfl
  rw [e1] at hUe
  refine ⟨U, (hU.mono_region (h2.trans (nbhd_mono Subset.rfl hX))).mono_depth
    (Nat.mul_le_mul_left N (by omega)), fun ψ hψ => ?_⟩
  -- the test of the work spins does nothing on blank vectors
  have e2 : letterProj (univ.map (Function.Embedding.inr.trans e)) 0 *ᵥ ψ = ψ := by
    funext v
    rw [letterProj, mulVec_diagonal]
    by_cases hv : ψ v = 0
    · rw [hv, mul_zero]
    · rw [if_pos, one_mul]
      intro y hy
      obtain ⟨k, -, rfl⟩ := mem_map.mp hy
      exact hψ v hv _ (hfA k)
  have e3 : U *ᵥ ψ - embed (nbhd {x} Xd) U₀ *ᵥ ψ =
      (U * letterProj (univ.map (Function.Embedding.inr.trans e)) 0 -
        embed (nbhd {x} Xd) U₀ * letterProj (univ.map (Function.Embedding.inr.trans e)) 0) *ᵥ ψ := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e2]
  rw [e3]
  exact (vnorm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hUe (vnorm_nonneg ψ))

end Lattice

end KernelPhase

open KernelPhase

/-- **Circuits for the phases about kernel projections, item (R6).** Let `l` be a list of gates and `w` a
word, such that

* for every site `x` the rows at the sites within `X₁` of `x` have blocks on the ball of radius `Xd` about
  `x`, with at most `T₀` gates of cost `T₀` and error `δ` (`RowBlocks`),
* every nonzero eigenvalue of the Hamiltonians `∑_{i ∈ J} q_i† q_i` is at least `1/2`.

Then the phases about the kernel projections of the rows have circuits of error `ε` with `N` borrowed sites
and depth `N (16 Xw + 10)`, if `N` is at least a fixed power of `Xd + T₀ + log (1 / ε) + 1` and `δ N ≤ ε`. The
constants depend only on `q`. The factor `16 Xw + 10` is the depth of the routing between the data and the
borrowed sites, which can have distance `Xw`. Further borrowed sites are not used. -/
theorem exists_phaseCircuits (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {L : ℕ} [NeZero L]
    {w : Word (Site L) q} {l : List (Gate (Site L) q)} {X₁ Xd Xw X₂ T₀ N T d : ℕ} {δ ε : ℝ},
    (∀ x : Site L, ∀ i ∈ nbhd {x} X₁, RowBlocks w T₀ δ (nbhd {x} Xd) i (gateRow l w i)) →
    (∀ (J : Finset (Site L)) k, (rowHam_isHermitian (gateRow l w) J).eigenvalues k = 0 ∨
      1 / 2 ≤ (rowHam_isHermitian (gateRow l w) J).eigenvalues k) →
    Xd ≤ Xw → 2 * Xw ≤ X₂ → 0 < ε → ε ≤ 1 → C * (Xd + T₀ + Real.log (1 / ε) + 1) ^ K ≤ N → δ * N ≤ ε →
    N ≤ T → N * (16 * Xw + 10) ≤ d → PhaseCircuits w X₁ Xd Xw X₂ T d ε l := by
  obtain ⟨C, K, hphase⟩ := exists_kernel_phase q hq
  -- the costs as functions of `(Xd, T₀, E)`
  let s : ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2
  let cost : ℕ × ℕ × ℕ → ℕ := fun p =>
    C * ((2 * p.1 + 1) ^ 2 + rowDepth q ((2 * p.1 + 1) ^ 2) p.2.1 + p.2.2 + 1) ^ K
  have key : PolyBound s fun p => cost p + 126 * p.2.1 * (cost p + 1) := by
    have h1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have h2 : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have h3 : PolyBound s fun p => p.2.2 := .of_le fun p => by simp only [s]; omega
    have hn : PolyBound s fun p => (2 * p.1 + 1) ^ 2 := (((PolyBound.const 2).mul h1).add (.const 1)).pow 2
    have hs : PolyBound s fun p => sumDepth q 2 ((2 * p.1 + 1) ^ 2 + p.2.1) p.2.1 := by
      unfold sumDepth
      exact ((PolyBound.const 2).mul (.const _)).add (h2.mul (((hn.add h2).add (.const 1)).mul (.const _)))
    have hr : PolyBound s fun p => rowDepth q ((2 * p.1 + 1) ^ 2) p.2.1 := by
      unfold rowDepth gateDepth
      exact ((PolyBound.const 2).mul ((h2.mul (hs.add (h2.add (.const 2)))).add (.const 1))).add (.const _)
    have hc : PolyBound s cost := (PolyBound.const C).mul ((((hn.add hr).add h3).add (.const 1)).pow K)
    exact hc.add (((PolyBound.const 126).mul h2).mul (hc.add (.const 1)))
  obtain ⟨C', K', key⟩ := key
  refine ⟨C' * 2 ^ K', K', ?_⟩
  intro L _ w l X₁ Xd Xw X₂ T₀ N T d δ ε hrow hgap hdw hwX hε hε1 hN hδN hNT hd x z hz A hAT hAw hdA
  -- the natural number `E` with `ε / 3 ≤ e^{-E} ≤ ε`
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set E := ⌈Real.log (1 / ε)⌉₊ with hE
  have hE1 : Real.log (1 / ε) ≤ E := Nat.le_ceil _
  have hE2 : (E : ℝ) ≤ Real.log (1 / ε) + 1 := (Nat.ceil_lt_add_one hlog).le
  have hεE : Real.exp (-(E : ℝ)) ≤ ε := by
    calc Real.exp (-(E : ℝ)) ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (neg_le_neg hE1)
      _ = ε := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  have hεE' : ε ≤ 3 * Real.exp (-(E : ℝ)) := by
    have h1 : Real.exp (-(Real.log (1 / ε) + 1)) ≤ Real.exp (-(E : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hE2)
    have h2 : ε = Real.exp 1 * Real.exp (-(Real.log (1 / ε) + 1)) := by
      rw [← Real.exp_add, one_div, Real.log_inv, show 1 + -(-Real.log ε + 1) = Real.log ε by ring,
        Real.exp_log hε]
    rw [h2]
    exact mul_le_mul (by linarith [Real.exp_one_lt_d9]) h1 (Real.exp_pos _).le (by norm_num)
  -- the number `N` bounds the costs
  have hcost : cost (Xd, T₀, E) + 126 * T₀ * (cost (Xd, T₀, E) + 1) ≤ N := by
    refine (key (Xd, T₀, E)).trans ?_
    have h1 : ((C' * (s (Xd, T₀, E) + 1) ^ K' : ℕ) : ℝ) ≤ N := by
      refine le_trans ?_ hN
      simp only [s]
      push_cast
      rw [mul_assoc, ← mul_pow]
      have : (0 : ℝ) ≤ Xd := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg _
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) K') (Nat.cast_nonneg _)
    exact_mod_cast h1
  -- the error of the blocks may be taken nonnegative
  set δ' := max δ 0 with hδ'
  have hδ0 : 0 ≤ δ' := le_max_right _ _
  have hδN' : δ' * N ≤ ε := by
    rcases le_total δ 0 with h | h
    · rw [hδ', max_eq_right h, zero_mul]; exact hε.le
    · rwa [hδ', max_eq_left h]
  have hδ1 : 126 * (T₀ * δ') * (cost (Xd, T₀, E) + 1) ≤ ε := by
    refine le_trans ?_ hδN'
    have h1 : ((126 * T₀ * (cost (Xd, T₀, E) + 1) : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (Nat.le_add_left _ _).trans hcost
    push_cast at h1
    calc _ = δ' * (126 * T₀ * (cost (Xd, T₀, E) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hδ0
  have hTδ : 0 ≤ T₀ * δ' := by positivity
  have hcost0 : (0 : ℝ) ≤ cost (Xd, T₀, E) := Nat.cast_nonneg _
  have hprod : 0 ≤ T₀ * δ' * cost (Xd, T₀, E) := mul_nonneg hTδ hcost0
  -- the circuit on the ball
  have hball := card_nbhd_singleton_le x Xd
  have hsub : nbhd {x} X₁ ⊆ nbhd {x} Xd := fun i hi => (hrow x i hi).1
  obtain ⟨U₀, hU₀, happ⟩ := hphase (V := Site L) (ι := Site L) (Z := nbhd {x} Xd) (J := nbhd {x} X₁)
    (Q := gateRow l w) (n := (2 * Xd + 1) ^ 2) (T := rowDepth q ((2 * Xd + 1) ^ 2) T₀) (E := E)
    (δ := 42 * (T₀ * δ')) hball ((card_le_card hsub).trans hball) (fun i hi => by
      obtain ⟨hiZ, m, hm, hmT, hms, hmg⟩ := hrow x i hi
      rw [hm]
      refine ⟨?_, blockOn_gateRow hq w hiZ (fun p hp => ⟨(hmg p hp).1.mono le_rfl (le_max_left _ _),
        (hmg p hp).2⟩) hδ0 hmT hms (by nlinarith) hball⟩
      have h1 : ∀ g ∈ m.map Prod.snd, g.supp ⊆ nbhd {x} Xd := fun g hg => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
        exact (hmg p hp).2
      exact ((supportedOn_gprod h1).mul ((supportedOn_wrongLetter w i).mono
        (singleton_subset_iff.mpr hiZ))).mul (supportedOn_ginv h1)) (hgap _) (by positivity) (by
      change 42 * (T₀ * δ') * (cost (Xd, T₀, E) : ℝ) ≤ _
      nlinarith) z hz
  have hN0 : cost (Xd, T₀, E) ≤ N := (Nat.le_add_right _ _).trans hcost
  obtain ⟨U, hU, hUψ⟩ := exists_borrowed_circuit (happ.mono hN0 hN0 hεE) hdw hwX (hNT.trans hAT.ge) hAw hdA
  refine ⟨U, hU.mono_depth hd, fun ψ hψ => ?_⟩
  rw [← hU₀]
  exact hUψ ψ hψ

/-- **The rows of a list and the cones of the sites.** The gates that act on the row at `i` are those in the
cone of `i`, when the list is read from its last gate. -/
theorem rowBlocks_of_cone {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {l : List (Gate V q)}
    {T : ℕ} {δ : ℝ} {a : Gate V q → ℝ} (h : ∀ g ∈ l, BlockGate T δ (a g) g) (w : Word V q) {Z : Finset V}
    {i : V} (hs : ((hit l.reverse {i}).map a).sum ≤ 1) (hT : (hit l.reverse {i}).length ≤ T)
    (hZ : cone l.reverse {i} ⊆ Z) : RowBlocks w T δ Z i (gateRow l w i) := by
  refine ⟨hZ (subset_cone _ _ (mem_singleton_self i)),
    (hit l.reverse {i}).reverse.map fun g => (a g, g), ?_, by simpa, ?_, fun p hp => ?_⟩
  · have e : ((hit l.reverse {i}).reverse.map fun g => (a g, g)).map Prod.snd =
        (hit l.reverse {i}).reverse := by
      rw [List.map_map]; exact List.map_id _
    rw [e, gateRow, gateRow, conj_eq_hit_reverse l (supportedOn_wrongLetter w i)]
  · have e : ((hit l.reverse {i}).reverse.map fun g => (a g, g)).map Prod.fst =
        ((hit l.reverse {i}).map a).reverse := by
      rw [List.map_map, ← List.map_reverse]; rfl
    rwa [e, List.sum_reverse]
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    have hg := List.mem_reverse.mp hg
    exact ⟨h g (List.mem_reverse.mp (mem_of_mem_hit hg)), (supp_subset_cone hg).trans hZ⟩

/-- **Circuits for the phases from the cones of the sites.** The hypotheses are

1. every gate `g` of `l` has blocks at the scale `a g`,
2. the scales of the gates in the cone of a site add up to at most one, and there are at most `T₀` such gates,
3. the cones of the sites within `X₁` of `x` lie in the ball of radius `Xd` about `x`,
4. the Hamiltonians of the rows have the gap `1/2`,
5. the error `δ` of the blocks is small, `δ N ≤ ε`.

The cones are those of the flat list. In a layer of commuting gates with overlapping supports they can be much
larger than the supports of the rows. For such lists use `exists_phaseCircuits`. -/
theorem exists_phaseCircuits_of_cones (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {L : ℕ} [NeZero L]
    {w : Word (Site L) q} {l : List (Gate (Site L) q)} {a : Gate (Site L) q → ℝ} {X₁ Xd Xw X₂ T₀ N T d : ℕ}
    {δ ε : ℝ}, (∀ g ∈ l, BlockGate T₀ δ (a g) g) →
    (∀ i, ((hit l.reverse {i}).map a).sum ≤ 1 ∧ (hit l.reverse {i}).length ≤ T₀) →
    (∀ x : Site L, ∀ i ∈ nbhd {x} X₁, cone l.reverse {i} ⊆ nbhd {x} Xd) →
    (∀ (J : Finset (Site L)) k, (rowHam_isHermitian (gateRow l w) J).eigenvalues k = 0 ∨
      1 / 2 ≤ (rowHam_isHermitian (gateRow l w) J).eigenvalues k) →
    Xd ≤ Xw → 2 * Xw ≤ X₂ → 0 < ε → ε ≤ 1 → C * (Xd + T₀ + Real.log (1 / ε) + 1) ^ K ≤ N → δ * N ≤ ε →
    N ≤ T → N * (16 * Xw + 10) ≤ d → PhaseCircuits w X₁ Xd Xw X₂ T d ε l := by
  obtain ⟨C, K, h⟩ := exists_phaseCircuits q hq
  refine ⟨C, K, ?_⟩
  intro L _ w l a X₁ Xd Xw X₂ T₀ N T d δ ε hg hcone hloc
  exact h fun x i hi => rowBlocks_of_cone hg w (hcone i).1 (hcone i).2 (hloc x i hi)

namespace KernelPhase

/-! ### The rows of a list of commuting layers -/

section Layers
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {K' M : ℕ} {β : ℕ → ℕ}
  {Fs : List (ℕ × List (Gate V q))} {i : V} {A : Op V q}

/-- **The gates that act on a row.** Let `Fs` be a list of layers of commuting gates with lengths. In every
layer read the gates that meet the ball reached by the layers that act before it. The list `m` of these gates,
with their lengths, gives the same conjugation of an operator at the site `i`. Let the lengths behind each
layer add up to at most `M` times its length, and let at most `β R` gates of a layer meet the ball of radius
`R` about `i`. Then a sum over `m` is bounded by the sum over the layers with the weights `β (K' M r)`. -/
theorem exists_acting (hd : IsDist dist) (hβ : Monotone β)
    (hcomm : ∀ p ∈ Fs, p.2.Pairwise fun g h => Commute g.op h.op)
    (hdiam : ∀ p ∈ Fs, ∀ g ∈ p.2, ∀ x ∈ g.supp, ∀ y ∈ g.supp, dist x y ≤ K' * p.1)
    (hsum : ∀ p Fs', (p :: Fs') <:+ Fs → (Fs'.map Prod.fst).sum ≤ M * p.1)
    (hcount : ∀ p ∈ Fs, ∀ R,
      (p.2.filter fun g => decide (¬ Disjoint g.supp (distBall dist i R))).length ≤ β R)
    (hA : SupportedOn {i} A) :
    ∃ m : List (ℕ × Gate V q), gprod (Fs.map Prod.snd).flatten * A * ginv (Fs.map Prod.snd).flatten =
        gprod (m.map Prod.snd) * A * ginv (m.map Prod.snd) ∧
      (∀ e ∈ m, (∃ p ∈ Fs, e.1 = p.1 ∧ e.2 ∈ p.2) ∧
        e.2.supp ⊆ distBall dist i (K' * (Fs.map Prod.fst).sum)) ∧
      ∀ f : ℕ → ℝ, (∀ r, 0 ≤ f r) →
        (m.map fun e => f e.1).sum ≤ (Fs.map fun p => β (K' * (M * p.1)) * f p.1).sum := by
  induction Fs with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons p Fs ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih (fun p' hp' => hcomm p' (List.mem_cons_of_mem p hp'))
      (fun p' hp' => hdiam p' (List.mem_cons_of_mem p hp'))
      (fun p' Fs' h => hsum p' Fs' (h.trans (List.suffix_cons p Fs)))
      fun p' hp' => hcount p' (List.mem_cons_of_mem p hp')
    have hp : p ∈ p :: Fs := List.mem_cons_self
    set R := K' * (Fs.map Prod.fst).sum with hR
    set l := p.2.filter fun g => decide (¬ Disjoint g.supp (distBall dist i R)) with hl
    -- the row after the layers behind `p`
    have hB : SupportedOn (distBall dist i R) (gprod (m.map Prod.snd) * A * ginv (m.map Prod.snd)) := by
      have h4 : ∀ g ∈ m.map Prod.snd, g.supp ⊆ distBall dist i R := fun g hg => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
        exact (h2 e he).2
      refine ((supportedOn_gprod h4).mul (hA.mono ?_)).mul (supportedOn_ginv h4)
      rw [singleton_subset_iff, mem_distBall, hd.self]
      exact Nat.zero_le _
    have h5 := (conj_eq_filter_of_commute (D := fun _ => False) (S := Gate.supp) (G := id) (G' := id)
      (l := p.2) hB (fun _ _ => Subset.rfl) (fun _ _ _ => rfl) (hcomm p hp) (hcomm p hp)).2
    simp only [List.map_id, false_or] at h5
    rw [← hl] at h5
    refine ⟨l.map (fun g => (p.1, g)) ++ m, ?_, fun e he => ?_, fun f hf => ?_⟩
    · have e1 : (l.map (fun g => (p.1, g)) ++ m).map Prod.snd = l ++ m.map Prod.snd := by
        rw [List.map_append, List.map_map]
        congr 1
        exact List.map_id l
      have e2 : gprod ((p :: Fs).map Prod.snd).flatten * A * ginv ((p :: Fs).map Prod.snd).flatten =
          gprod p.2 * (gprod (Fs.map Prod.snd).flatten * A * ginv (Fs.map Prod.snd).flatten) * ginv p.2 := by
        rw [List.map_cons, List.flatten_cons, gprod_append, ginv_append]
        simp only [Matrix.mul_assoc]
      rw [e2, h1, h5, e1, gprod_append, ginv_append]
      simp only [Matrix.mul_assoc]
    · rw [List.map_cons, List.sum_cons, mul_add, ← hR]
      rcases List.mem_append.mp he with he | he
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
        refine ⟨⟨p, hp, rfl, hg1⟩, fun y hy => ?_⟩
        obtain ⟨x, hx, hxR⟩ := Finset.not_disjoint_iff.mp (of_decide_eq_true hg2)
        have h6 := hdiam p hp g hg1 x hx y hy
        have h7 := hd.triangle i x y
        rw [mem_distBall] at hxR ⊢
        omega
      · obtain ⟨⟨p', hp', h6⟩, h7⟩ := h2 e he
        refine ⟨⟨p', List.mem_cons_of_mem p hp', h6⟩, fun y hy => ?_⟩
        have h8 := h7 hy
        rw [mem_distBall] at h8 ⊢
        omega
    · rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      refine add_le_add ?_ (h3 f hf)
      rw [List.map_map]
      have e3 : ((fun e : ℕ × Gate V q => f e.1) ∘ fun g => (p.1, g)) = fun _ => f p.1 := rfl
      rw [e3, List.map_const', List.sum_replicate, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hf p.1)
      have h6 : R ≤ K' * (M * p.1) := Nat.mul_le_mul_left K' (hsum p Fs List.suffix_rfl)
      exact_mod_cast (hcount p hp R).trans (hβ h6)

/-- A sum over lengths, of which at most `M` are equal. -/
theorem sum_lengths_le {l : List ℕ} {M ℓ N : ℕ} (h : ∀ r ∈ l, ℓ ≤ r ∧ r < N)
    (hM : ∀ r, ℓ ≤ r → (l.filter fun s => decide (s = r)).length ≤ M) {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) :
    (l.map f).sum ≤ ∑ r ∈ Ico ℓ N, M * f r := by
  rw [Finset.sum_list_map_count]
  refine (sum_le_sum fun r hr => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => ?_)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hf r)
    have h1 := hM r (h r (List.mem_toFinset.mp hr)).1
    have h2 : l.count r = (l.filter fun s => decide (s = r)).length := by
      rw [List.count_eq_countP, List.countP_eq_length_filter]
      congr 1
    rw [h2]
    exact_mod_cast h1
  · exact mem_Ico.mpr (h r (List.mem_toFinset.mp hr))
  · exact mul_nonneg (Nat.cast_nonneg M) (hf r)

end Layers

/-! ### The layers of the framed list -/

section Framed
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {K M ℓ D dim : ℕ} {c : ℝ}
  {Ls : List (ℕ × List (Gate V q))}

/-- A layer of the framed list: the gates commute, their supports have a bounded diameter, and only few of
them meet a ball. -/
theorem framed_layer (hd : IsDist dist) (h : PreparationList dist K M ℓ c Ls)
    (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) {p' : ℕ × List (Gate V q)}
    (hp' : p' ∈ framedLayers ℓ Ls) : ℓ ≤ p'.1 ∧ (p'.2.Pairwise fun g h => Commute g.op h.op) ∧
      (∀ g ∈ p'.2, ∀ x ∈ g.supp, ∀ y ∈ g.supp, dist x y ≤ (K + 2 * (K * M)) * p'.1) ∧
      ∀ x R, (p'.2.filter fun g => decide (¬ Disjoint g.supp (distBall dist x R))).length ≤
        D * (1 + R + K * M * ℓ) ^ dim := by
  obtain ⟨p, hp, Ls₂, hs, h1, m, hm, -, h2⟩ := mem_framedLayers hp'
  have hlen : ℓ ≤ p'.1 := h1 ▸ h.le_len p hp
  refine ⟨hlen, ?_, fun g' hg' x hx y hy => ?_, fun x R => ?_⟩
  · rw [h2, List.pairwise_map]
    exact ((h.disjoint p hp).sublist hm).imp fun hd => Gate.commute_conj (Gate.commute hd) _
  · rw [h2] at hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨z, hz, h3⟩ := exists_dist_le_of_mem_cone hd h hs hx
    obtain ⟨z', hz', h4⟩ := exists_dist_le_of_mem_cone hd h hs hy
    have h5 := h.diam p hp g (hm.subset hg) z hz z' hz'
    have h6 := hd.triangle x z y
    have h7 := hd.triangle z z' y
    have h8 : K * M * ℓ ≤ K * M * p'.1 := Nat.mul_le_mul_left _ hlen
    rw [hd.comm x z] at h6
    rw [← h1] at h5
    calc dist x y ≤ K * M * p'.1 + (K * p'.1 + K * M * p'.1) := by omega
      _ = _ := by ring
  · rw [h2, List.filter_map, List.length_map]
    have h4 : (m.filter ((fun g : Gate V q => decide (¬ Disjoint g.supp (distBall dist x R))) ∘
        Gate.conj (frameGates ℓ Ls₂))).length ≤ #(distBall dist x (R + K * M * ℓ)) := by
      refine length_le_card_of_pairwise_disjoint (S := Gate.supp) (((h.disjoint p hp).sublist hm).filter _)
        fun g hg => ?_
      have h5 := (List.mem_filter.mp hg).2
      simp only [Function.comp_apply, decide_eq_true_eq] at h5
      obtain ⟨y, hy, hyx⟩ := Finset.not_disjoint_iff.mp h5
      obtain ⟨z, hz, hzy⟩ := exists_dist_le_of_mem_cone hd h hs hy
      refine Finset.not_disjoint_iff.mpr ⟨z, hz, mem_distBall.mpr ?_⟩
      rw [mem_distBall] at hyx
      exact (hd.triangle x y z).trans (add_le_add hyx (by rwa [hd.comm y z]))
    refine h4.trans ((hball x _).trans_eq (by rw [← add_assoc]))

/-- A sublist of the framed list comes from sublists of its layers. -/
theorem exists_sublayers {Ls : List (ℕ × List (Gate V q))} {l : List (Gate V q)}
    (h : l.Sublist (Ls.map Prod.snd).flatten) : ∃ Fs : List (ℕ × List (Gate V q)),
      List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2) Fs Ls ∧ (Fs.map Prod.snd).flatten = l := by
  obtain ⟨ls, hls, rfl⟩ := exists_forall₂_sublist h
  suffices key : ∃ Fs : List (ℕ × List (Gate V q)),
      List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2) Fs Ls ∧ Fs.map Prod.snd = ls by
    obtain ⟨Fs, h1, rfl⟩ := key
    exact ⟨Fs, h1, rfl⟩
  clear h
  induction Ls generalizing ls with
  | nil =>
    rw [List.map_nil, List.forall₂_nil_right_iff] at hls
    exact ⟨[], .nil, hls.symm⟩
  | cons p Ls ih =>
    rw [List.map_cons, List.forall₂_cons_right_iff] at hls
    obtain ⟨m, ls', h1, h2, rfl⟩ := hls
    obtain ⟨Fs, h3, h4⟩ := ih _ h2
    exact ⟨(p.1, m) :: Fs, .cons ⟨rfl, h1⟩ h3, by rw [List.map_cons, h4]⟩

omit [Fintype V] [DecidableEq V] in
theorem map_fst_sublayers {W : Type*} {Fs Ls : List (ℕ × List W)}
    (h : List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2) Fs Ls) :
    Fs.map Prod.fst = Ls.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, h.1, ih]

/-- The number of gates that can act on one row of the framed list. -/
def actingCount (K M D dim X₀ : ℕ) : ℕ :=
  M * X₀ * (D * (1 + 2 * (((K + 2 * (K * M)) * M + K * M) * X₀)) ^ dim)

/-- **The rows of all sublists of the framed list have blocks.** The gate of a layer of length `r` has blocks
at the scale `e^{-c' r log r}`. For large first lengths the scales of the gates that act on one row add up to
at most `1/2`. -/
theorem exists_rowBlocks_framed [NeZero q] (hd : IsDist dist) (h : PreparationList dist K M ℓ c Ls)
    (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) (hℓ : 1 ≤ ℓ) {X₀ : ℕ} (hℓX : ℓ ≤ X₀)
    (hlen : ∀ p ∈ Ls, p.1 ≤ X₀) {c' : ℝ} (hc' : 0 ≤ c')
    (hθ : ∀ N, ∑ r ∈ Ico ℓ N, radiusTail ((K + 2 * (K * M)) * M + K * M) (M * D) dim c' r ≤ 1 / 2)
    {T : ℕ} {δ : ℝ} (hB : ∀ p ∈ framedLayers ℓ Ls, ∀ g ∈ p.2,
      BlockGate T δ (Real.exp (-(c' * (p.1 * Real.log p.1)))) g)
    {l : List (Gate V q)} (hl : l.Sublist (framedGates ℓ Ls)) (w : Word V q) (i : V) :
    RowBlocks w (T + actingCount K M D dim X₀) δ (distBall dist i ((K + 2 * (K * M)) * M * X₀)) i
      (gateRow l w i) := by
  obtain ⟨Fs, hFs, rfl⟩ := exists_sublayers hl
  set K' := K + 2 * (K * M) with hK'
  set C := K' * M + K * M with hC
  -- the layers of the sublist
  have hfst : Fs.map Prod.fst = Ls.map Prod.fst := by
    rw [← map_fst_framedLayers ℓ Ls]; exact map_fst_sublayers hFs
  have hmem : ∀ p' ∈ Fs, ∃ p ∈ framedLayers ℓ Ls, p'.1 = p.1 ∧ p'.2.Sublist p.2 := fun p' hp' => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp'
    have h1 := List.Forall₂.get hFs hn (hFs.length_eq ▸ hn)
    exact ⟨_, List.get_mem _ _, h1⟩
  have hrange : ∀ r ∈ Fs.map Prod.fst, ℓ ≤ r ∧ r < X₀ + 1 := fun r hr => by
    rw [hfst] at hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨h.le_len p hp, Nat.lt_succ_of_le (hlen p hp)⟩
  have hsort : (Fs.map Prod.fst).Pairwise fun s t => t ≤ s := by
    rw [hfst]; exact List.pairwise_map.mpr h.sorted
  have htotal : (Fs.map Prod.fst).sum ≤ M * X₀ := by
    have h1 := h.sum_len X₀ hℓX
    rwa [← hfst, List.filter_eq_self.mpr fun r hr =>
      decide_eq_true (Nat.lt_succ_iff.mp (hrange r hr).2)] at h1
  have hsum : ∀ p Fs', (p :: Fs') <:+ Fs → (Fs'.map Prod.fst).sum ≤ M * p.1 := fun p Fs' hs => by
    have h1 := (hs.map Prod.fst).sublist
    have h2 := (List.pairwise_cons.mp (hsort.sublist h1)).1
    have h3 := h.sum_len p.1 (hrange p.1 (h1.subset List.mem_cons_self)).1
    refine le_trans ?_ h3
    rw [← hfst, ← List.filter_eq_self.mpr fun r hr => decide_eq_true (h2 r hr)]
    exact List.Sublist.sum_le_sum (((List.sublist_cons_self _ _).trans h1).filter _) fun _ _ => Nat.zero_le _
  obtain ⟨m, h1, h2, h3⟩ := exists_acting (K' := K') (M := M) (β := fun R => D * (1 + R + K * M * ℓ) ^ dim)
    (Fs := Fs) (i := i) hd (fun R R' hR => by dsimp only; gcongr)
    (fun p' hp' => by
      obtain ⟨p, hp, e1, hs⟩ := hmem p' hp'
      exact (framed_layer hd h hball hp).2.1.sublist hs)
    (fun p' hp' g hg => by
      obtain ⟨p, hp, e1, hs⟩ := hmem p' hp'
      rw [e1]
      exact (framed_layer hd h hball hp).2.2.1 g (hs.subset hg)) hsum
    (fun p' hp' R => by
      obtain ⟨p, hp, e1, hs⟩ := hmem p' hp'
      exact ((hs.filter _).length_le).trans ((framed_layer hd h hball hp).2.2.2 i R))
    (supportedOn_wrongLetter w i)
  -- the number of the gates of a layer that act on the row
  have hβ : ∀ r, ℓ ≤ r →
      D * (1 + K' * (M * r) + K * M * ℓ) ^ dim ≤ D * (1 + 2 * (C * r)) ^ dim := fun r hr => by
    refine Nat.mul_le_mul_left D (Nat.pow_le_pow_left ?_ dim)
    have h4 : K * M * ℓ ≤ K * M * r := Nat.mul_le_mul_left _ hr
    have h5 : C * r = K' * (M * r) + K * M * r := by rw [hC]; ring
    omega
  refine ⟨?_, m.map fun e => (Real.exp (-(c' * (e.1 * Real.log e.1))), e.2), ?_, ?_, ?_, fun p hp => ?_⟩
  · rw [mem_distBall, hd.self]; exact Nat.zero_le _
  · rw [List.map_map]; exact h1
  · -- the number of all gates
    rw [List.length_map]
    refine le_trans ?_ (Nat.le_add_left _ _)
    have h4 := h3 (fun _ => 1) fun _ => zero_le_one
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at h4
    have h5 : ((Fs.map fun p => ((D * (1 + K' * (M * p.1) + K * M * ℓ) ^ dim : ℕ) : ℝ)).sum) ≤
        (actingCount K M D dim X₀ : ℕ) := by
      have h6 : (Fs.map fun p => ((D * (1 + K' * (M * p.1) + K * M * ℓ) ^ dim : ℕ) : ℝ)).sum ≤
          (Fs.map fun p => ((D * (1 + K' * (M * p.1) + K * M * ℓ) ^ dim : ℕ) : ℝ)).length •
            ((D * (1 + 2 * (C * X₀)) ^ dim : ℕ) : ℝ) := by
        refine List.sum_le_card_nsmul _ _ fun s hs => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
        obtain ⟨h7, h8⟩ := hrange p.1 (List.mem_map_of_mem hp)
        have h9 := (hβ p.1 h7).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left
          (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C
            (Nat.lt_succ_iff.mp h8))) 1) dim))
        exact_mod_cast h9
      refine h6.trans ?_
      rw [List.length_map, nsmul_eq_mul]
      have h7 : Fs.length ≤ M * X₀ := by
        refine le_trans ?_ htotal
        have h8 := List.card_nsmul_le_sum (Fs.map Prod.fst) 1 fun r hr => hℓ.trans (hrange r hr).1
        rwa [List.length_map, smul_eq_mul, mul_one] at h8
      exact_mod_cast Nat.mul_le_mul_right _ h7
    exact_mod_cast h4.trans h5
  · -- the total scale
    rw [List.map_map]
    refine (h3 (fun r => Real.exp (-(c' * (r * Real.log r)))) fun r => (Real.exp_pos _).le).trans ?_
    have e1 : (Fs.map fun p => ((D * (1 + K' * (M * p.1) + K * M * ℓ) ^ dim : ℕ) : ℝ) *
        Real.exp (-(c' * (p.1 * Real.log p.1)))) = (Fs.map Prod.fst).map fun r : ℕ =>
          ((D * (1 + K' * (M * r) + K * M * ℓ) ^ dim : ℕ) : ℝ) * Real.exp (-(c' * (r * Real.log r))) := by
      rw [List.map_map]; rfl
    rw [e1]
    refine (sum_lengths_le (M := M) hrange (fun r hr => ?_) fun r => by positivity).trans
      ((sum_le_sum fun r hr => ?_).trans ((hθ (X₀ + 1)).trans (by norm_num)))
    · rw [hfst]
      exact count_len_le (hℓ.trans hr) (h.sum_len r hr)
    · have h4 : ((D * (1 + K' * (M * r) + K * M * ℓ) ^ dim : ℕ) : ℝ) ≤ D * (1 + 2 * C * r) ^ dim := by
        have h5 := hβ r (mem_Ico.mp hr).1
        calc ((D * (1 + K' * (M * r) + K * M * ℓ) ^ dim : ℕ) : ℝ)
            ≤ ((D * (1 + 2 * (C * r)) ^ dim : ℕ) : ℝ) := by exact_mod_cast h5
          _ = _ := by push_cast; ring
      have h6 := one_le_radius C r
      have h7 : (1 + 2 * (C : ℝ) * r) ^ dim ≤ (1 + 2 * C * r) ^ (2 * dim) := pow_le_pow_right₀ h6 (by omega)
      have h8 := sz_le_half hc' r
      rw [sz] at h8
      have h9 : (M : ℝ) * D ≤ 256 * ((M * D : ℕ) + 1) ^ 2 := by
        push_cast
        have : (0 : ℝ) ≤ M * D := by positivity
        nlinarith
      calc (M : ℝ) * (((D * (1 + K' * (M * r) + K * M * ℓ) ^ dim : ℕ) : ℝ) *
            Real.exp (-(c' * (r * Real.log r))))
          ≤ M * ((D * (1 + 2 * C * r) ^ (2 * dim)) * Real.exp (-(c' / 2 * (r * Real.log r)))) := by
            gcongr
            exact h4.trans (mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg D))
        _ = (M * D) * (1 + 2 * C * r) ^ (2 * dim) * Real.exp (-(c' / 2 * (r * Real.log r))) := by ring
        _ ≤ radiusTail C (M * D) dim c' r := by
            rw [radiusTail]
            gcongr
  · -- the gates
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨p', hp', e1, hg⟩, h4⟩ := h2 e he
    obtain ⟨p, hp, e2, hs⟩ := hmem p' hp'
    refine ⟨?_, h4.trans fun y hy => ?_⟩
    · have h5 := (hB p hp e.2 (hs.subset hg)).mono (Nat.le_add_right T (actingCount K M D dim X₀)) (le_refl δ)
      rw [← e2, ← e1] at h5
      exact h5
    · rw [mem_distBall] at hy ⊢
      refine hy.trans ?_
      rw [mul_assoc]
      exact Nat.mul_le_mul_left K' htotal

end Framed

end KernelPhase

/-- **Lemma 37, gap, for all sublists of the framed list.** The constants of a preparation list determine a
length `ℓ₀`. If the first length is at least `ℓ₀`, then every nonzero eigenvalue of the Hamiltonians
`∑_{i ∈ J} q_i† q_i` for the rows of any sublist of the framed list is at least `1/2`. -/
theorem exists_gap_framed (K M D dim : ℕ) {c : ℝ} (hc : 0 < c) : ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {q ℓ : ℕ} {dist : V → V → ℕ} {Ls : List (ℕ × List (Gate V q))},
      ℓ₀ ≤ ℓ → IsDist dist → (∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) →
      PreparationList dist K M ℓ c Ls → ∀ {l : List (Gate V q)}, l.Sublist (framedGates ℓ Ls) →
      ∀ (w : Word V q) (J : Finset V) k,
        (rowHam_isHermitian (gateRow l w) J).eigenvalues k = 0 ∨
          1 / 2 ≤ (rowHam_isHermitian (gateRow l w) J).eigenvalues k := by
  obtain ⟨ℓ₁, h1, h2⟩ := exists_localRows (coneConst K M) D dim (half_pos hc)
  obtain ⟨ℓ₂, -, h3⟩ := exists_radiusTail_le (coneConst K M + K * M) (M * D) dim hc
  refine ⟨max ℓ₁ ℓ₂, h1.trans (le_max_left _ _), ?_⟩
  intro V _ _ q ℓ dist Ls hℓ hd hball h l hl w J k
  have hℓ1 := (le_max_left _ _).trans hℓ
  have hW := weakLayers_framedLayers hd h (h1.trans hℓ1) hball (Nat.le_succ _ : _ ≤ coneConst K M)
    (h3 ℓ ((le_max_right _ _).trans hℓ))
  have e1 : framedGates ℓ Ls = (radiusLayers (framedLayers ℓ Ls)).flatten.map Prod.snd :=
    (map_snd_flatten_radiusLayers _).symm
  rw [e1] at hl
  obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.mp hl
  obtain ⟨ls, hls, rfl⟩ := exists_forall₂_sublist hl'
  obtain ⟨N, hN⟩ := h2 hℓ1 hd hball (hW.sublist hls) w
  exact hN.gap J k

/-- **Circuits for the phases of the framed lists**, hypothesis (H1) of `exists_branch_circuit`. Let `Ls` be a
preparation list with constants `K`, `M`, `c`, with first length `ℓ` and no length above `X₀`. Suppose that
every gate of a layer of length `r` of its framed list has blocks at the scale `e^{-c' r log r}`, of cost `T₀`
and with error `δ`. If `ℓ ≥ ℓ₀`, then the phases for all sublists of the framed list and all words have
circuits of error `ε` with `N` borrowed sites and depth `N (16 Xw + 10)`, if `N` is at least a fixed power of
`Xd + T₀ + log (1 / ε) + 1` and `δ N ≤ ε`. The constants `C`, `n` depend only on `q`, `K`, `M`. The length
`ℓ₀` depends on `K`, `M`, `c`, `c'`. -/
theorem exists_phaseCircuits_framed (q K M : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C n : ℕ,
    ∀ {c c' : ℝ}, 0 < c → 0 < c' → ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ {L ℓ X₀ X₁ Xd Xw X₂ T₀ N T d : ℕ} [NeZero L] {δ ε : ℝ}
      {Ls : List (ℕ × List (Gate (Site L) q))}, ℓ₀ ≤ ℓ → ℓ ≤ X₀ → PreparationList Site.dist K M ℓ c Ls →
      (∀ p ∈ Ls, p.1 ≤ X₀) →
      (∀ p ∈ framedLayers ℓ Ls, ∀ g ∈ p.2, BlockGate T₀ δ (Real.exp (-(c' * (p.1 * Real.log p.1)))) g) →
      X₁ + coneConst K M * X₀ ≤ Xd → Xd ≤ Xw → 2 * Xw ≤ X₂ → 0 < ε → ε ≤ 1 →
      C * (Xd + T₀ + Real.log (1 / ε) + 1) ^ n ≤ N → δ * N ≤ ε → N ≤ T → N * (16 * Xw + 10) ≤ d →
      ∀ (w : Word (Site L) q) (l : List (Gate (Site L) q)), l.Sublist (framedGates ℓ Ls) →
        PhaseCircuits w X₁ Xd Xw X₂ T d ε l := by
  obtain ⟨C, n, hphase⟩ := exists_phaseCircuits q hq
  set C₁ := (K + 2 * (K * M)) * M + K * M with hC₁
  refine ⟨C * (1 + 4 * M * (1 + 2 * C₁) ^ 2) ^ n, 3 * n, fun {c c'} hc hc' => ?_⟩
  obtain ⟨ℓ₁, h1, hgap⟩ := exists_gap_framed K M 4 2 hc
  obtain ⟨ℓ₂, h2, hθ⟩ := exists_radiusTail_le C₁ (M * 4) 2 hc'
  refine ⟨max ℓ₁ ℓ₂, h1.trans (le_max_left _ _), ?_⟩
  intro L ℓ X₀ X₁ Xd Xw X₂ T₀ N T d _ δ ε Ls hℓ hℓX h hlen hB hXd hdw hwX hε hε1 hN hδN hNT hd w l hl
  have hℓ1 := (le_max_left _ _).trans hℓ
  have hℓ2 := (le_max_right _ _).trans hℓ
  have hrow := fun i => exists_rowBlocks_framed Site.isDist h card_distBall_site_le (h1.trans hℓ1) hℓX hlen
    hc'.le (hθ ℓ hℓ2) hB hl w i
  have hcone : (K + 2 * (K * M)) * M * X₀ ≤ coneConst K M * X₀ := Nat.mul_le_mul_right X₀ (Nat.le_succ _)
  refine hphase (T₀ := T₀ + actingCount K M 4 2 X₀) (fun x i hi => ?_)
    (hgap hℓ1 Site.isDist card_distBall_site_le h hl w) hdw hwX hε hε1 ?_ hδN hNT hd
  · -- the region of a row
    have hsub : distBall Site.dist i ((K + 2 * (K * M)) * M * X₀) ⊆ nbhd {x} Xd := by
      rw [distBall_site_eq_nbhd]
      calc nbhd {i} ((K + 2 * (K * M)) * M * X₀) ⊆ nbhd (nbhd {x} X₁) (coneConst K M * X₀) :=
            nbhd_mono (singleton_subset_iff.mpr hi) hcone
        _ = nbhd {x} (X₁ + coneConst K M * X₀) := nbhd_nbhd _ _ _
        _ ⊆ _ := nbhd_mono Subset.rfl hXd
    obtain ⟨h3, m, h4, h5, h6, h7⟩ := hrow i
    exact ⟨hsub h3, m, h4, h5, h6, fun p hp => ⟨(h7 p hp).1, (h7 p hp).2.trans hsub⟩⟩
  · -- the cost
    refine le_trans ?_ hN
    have hX : X₀ ≤ Xd := by
      have h3 : 1 * X₀ ≤ coneConst K M * X₀ := Nat.mul_le_mul_right X₀ (Nat.succ_le_succ (Nat.zero_le _))
      omega
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have hXd0 : (0 : ℝ) ≤ Xd := Nat.cast_nonneg _
    have hT0 : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg _
    have hX' : (X₀ : ℝ) ≤ Xd := by exact_mod_cast hX
    set Y : ℝ := Xd + T₀ + Real.log (1 / ε) + 1 with hY
    have hY1 : 1 ≤ Y := by linarith
    have hXY : (X₀ : ℝ) ≤ Y := by linarith
    have hcount : ((actingCount K M 4 2 X₀ : ℕ) : ℝ) ≤ 4 * M * (1 + 2 * C₁) ^ 2 * Y ^ 3 := by
      unfold actingCount
      rw [← hC₁]
      push_cast
      calc (M : ℝ) * X₀ * (4 * (1 + 2 * (C₁ * X₀)) ^ 2) ≤ M * Y * (4 * (Y + 2 * (C₁ * Y)) ^ 2) := by gcongr
        _ = _ := by ring
    have hsum : (Xd : ℝ) + ((T₀ + actingCount K M 4 2 X₀ : ℕ) : ℝ) + Real.log (1 / ε) + 1 ≤
        (1 + 4 * M * (1 + 2 * C₁) ^ 2) * Y ^ 3 := by
      have h3 : Y ≤ Y ^ 3 := le_self_pow₀ hY1 (by norm_num)
      push_cast
      calc (Xd : ℝ) + (T₀ + (actingCount K M 4 2 X₀ : ℕ)) + Real.log (1 / ε) + 1
          = Y + (actingCount K M 4 2 X₀ : ℕ) := by rw [hY]; ring
        _ ≤ Y ^ 3 + 4 * M * (1 + 2 * C₁) ^ 2 * Y ^ 3 := add_le_add h3 hcount
        _ = _ := by ring
    calc C * ((Xd : ℝ) + ((T₀ + actingCount K M 4 2 X₀ : ℕ) : ℝ) + Real.log (1 / ε) + 1) ^ n
        ≤ C * ((1 + 4 * M * (1 + 2 * C₁) ^ 2) * Y ^ 3) ^ n := by gcongr
      _ = ((C * (1 + 4 * M * (1 + 2 * C₁) ^ 2) ^ n : ℕ) : ℝ) * Y ^ (3 * n) := by
          rw [mul_pow, ← pow_mul]; push_cast; ring

open LengthSteps in
/-- **Circuits for the phases of the Gibbs state**, the hypothesis on phases of `exists_gibbs_circuit`, in the
notation of that theorem. The gates of the framed lists of the thermal corrections and of all branches at the
base length `ℓ` are assumed to have blocks at the scales `e^{-c' r log r}`, where `r` is the length of the
layer. -/
theorem exists_phaseCircuits_gibbs (q K k : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C n : ℕ,
    ∀ {c c' : ℝ}, 0 < c → 0 < c' → ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
    ∀ {L r₀ ℓ X₀ X₁ Xd Xw X₂ T₀ N T d C₁ : ℕ} [NeZero L] {b c₁ δ ε : ℝ} {G : Scales L r₀}
      {H : Interaction L q r₀ b}, Facts C₁ c₁ G H → C₁ ≤ K → c ≤ c₁ → ℓ₀ ≤ ℓ → ℓ ≤ X₀ →
      (∀ Gs : List (List (Gate (Site L) q)), IsBranch k (K * ℓ) (Real.exp (-(c * (ℓ * Real.log ℓ)))) Gs →
        ∀ p ∈ framedLayers ℓ (correctionList G H ℓ X₀ ++ Gs.map fun m => (ℓ, m)), ∀ g ∈ p.2,
          BlockGate T₀ δ (Real.exp (-(c' * (p.1 * Real.log p.1)))) g) →
      X₁ + coneConst K (2 * 256 + k) * X₀ ≤ Xd → Xd ≤ Xw → 2 * Xw ≤ X₂ → 0 < ε → ε ≤ 1 →
      C * (Xd + T₀ + Real.log (1 / ε) + 1) ^ n ≤ N → δ * N ≤ ε → N ≤ T → N * (16 * Xw + 10) ≤ d →
      ∀ Gs : List (List (Gate (Site L) q)), IsBranch k (K * ℓ) (Real.exp (-(c * (ℓ * Real.log ℓ)))) Gs →
        ∀ (w : Word (Site L) q) (l : List (Gate (Site L) q)),
          l.Sublist (framedGates ℓ (correctionList G H ℓ X₀ ++ Gs.map fun m => (ℓ, m))) →
            PhaseCircuits w X₁ Xd Xw X₂ T d ε l := by
  obtain ⟨C, n, h⟩ := exists_phaseCircuits_framed q K (2 * 256 + k) hq
  refine ⟨C, n, fun hc hc' => ?_⟩
  obtain ⟨ℓ₀, h1, h2⟩ := h hc hc'
  refine ⟨ℓ₀, h1, ?_⟩
  intro L r₀ ℓ X₀ X₁ Xd Xw X₂ T₀ N T d C₁ _ b c₁ δ ε G H hF hCK hcc hℓ hℓX hB hXd hdw hwX hε hε1 hN hδN
    hNT hd Gs hGs
  refine h2 hℓ hℓX ((hF.preparationList hCK hcc).append_branch hGs) (fun p hp => ?_) (hB Gs hGs) hXd hdw
    hwX hε hε1 hN hδN hNT hd
  rcases List.mem_append.mp hp with hp | hp
  · exact correctionList_len_le hp
  · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
    exact hℓX

end GibbsDepth
