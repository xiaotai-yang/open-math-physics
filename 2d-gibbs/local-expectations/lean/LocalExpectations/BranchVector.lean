import LocalExpectations.BranchDecay
import LocalExpectations.Pairs
import LocalExpectations.Pattern

/-!
# The branch vector is prepared by local gates

For a fixed label pattern the branch `Φ` of the measurement is a vector on the physical sites and the
registers. `Pattern.exists_layers` shows that it is a positive number times at most `c₁ + c₂ + 6` layers of
gates applied to blank spins. Every gate is unitary or close to the identity, and its support has a bounded
diameter. There is no sum over branches, and the registers are kept. `Pattern.exists_branchList` adds the
thermal corrections and has the form of the hypotheses of Lemma 4, `BranchList`. Every site carries four spins
(`Spins.card_pos`).

**The proof.** The two passes of cuts are undone one after the other, as in Section 11.4 of the depth paper.
1. `BranchVector.pass_eq`: at a pattern, the amplitude of one pass is a product of the transported small
   changes, the insertion of the insides of the good cuts, and an operator off these insides.
2. `BranchVector.asVector_replace_mul`: the matrix of the replaced disks consists of pairs. The physical
   inside of a disk is paired with its copy. The rows of the opened amplitude are paired with its columns, and
   the second pass on the columns acts from the right (`Pattern.vector_eq`).
3. `BranchVector.exists_insertion_gates`: the insertion of one inside is a small change after a unitary gate.
   The copy purifies the inside, so the bound for the average of `T† T` over the inside is enough.
4. `BranchVector.exists_source_gate`: an invertible matrix on a bounded set, written on pairs, takes one
   unitary gate. The source of the second pass is a product over the parts of the labelling
   (`Pattern.parts_source`).
5. `Pattern.exists_layers`: the list of all layers.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations
open BranchVector

namespace BranchVector

section Local
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]
  {ι κ : V ↪ W} {Z Z' : Finset V}

theorem both_mono (h : Z ⊆ Z') : both ι κ Z ⊆ both ι κ Z' :=
  union_subset_union (map_subset_map.mpr h) (map_subset_map.mpr h)

theorem map_subset_both : Z.map ι ⊆ both ι κ Z := subset_union_left

theorem supportedOn_extend_both {A : Op V q} (hA : SupportedOn Z A) :
    SupportedOn (both ι κ Z) (extendOp ι A : Op W q) :=
  (supportedOn_extendOp ι hA).mono map_subset_both

theorem norm_blank_le (Y : Finset W) : ‖(Insertion.blank Y 0 : Op W q)‖ ≤ 1 := by
  rw [Insertion.blank, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  split_ifs <;> simp

/-- The Gram matrix of a matrix written on pairs. -/
theorem gram_extend_pair (hd : ∀ x y, ι x ≠ κ y) (A : Op V q) :
    (extendOp ι A * (pair ι κ Z : Op W q))ᴴ * (extendOp ι A * (pair ι κ Z : Op W q)) =
      extendOp ι (Transport.ptrace Z (Aᴴ * A)) * Insertion.blank (both ι κ Z) 0 := by
  rw [← pair_gram hd, conjTranspose_mul, ← extendOp_star, map_mul]
  simp only [Matrix.mul_assoc]

theorem isUnit_ne_zero_entry {A : Op V q} (hA : IsUnit A) (j : Word V q) : ∃ k, A k j ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨B, hB⟩ := hA.exists_left_inv
  have h1 := congrFun (congrFun hB j) j
  rw [Matrix.mul_apply, one_apply_eq, sum_eq_zero fun k _ => by rw [h k, mul_zero]] at h1
  exact zero_ne_one h1

/-- The partial trace of `A† A` over the support of an invertible operator `A` is a positive number. -/
theorem ptrace_gram_pos {A : Op V q} (hA : SupportedOn Z A) (hu : IsUnit A) :
    ∃ t : ℝ, 0 < t ∧ Transport.ptrace Z (Aᴴ * A) = (t : ℂ) • 1 := by
  have h1 : SupportedOn ∅ (Transport.ptrace Z (Aᴴ * A)) := by
    rw [Transport.ptrace_apply]
    exact (((hA.conjTranspose.mul hA).expect Z).mono (by simp)).smul _
  obtain ⟨z, hz⟩ : ∃ z : ℂ, Transport.ptrace Z (Aᴴ * A) = z • 1 := ⟨_, h1.eq_smul_one⟩
  have h2 : z = ((∑ w : Z → Fin q, ∑ k, ‖A k (Function.updateFinset (0 : Word V q) Z w)‖ ^ 2 : ℝ) : ℂ) := by
    have h3 := congrFun (congrFun hz (0 : Word V q)) 0
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Transport.ptrace_apply, Matrix.smul_apply,
      GibbsDepth.expect_apply, if_pos (show AgreeOn Z (0 : Word V q) 0 from fun _ _ => rfl), smul_eq_mul,
      ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))), one_mul] at h3
    rw [← h3]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  refine ⟨_, ?_, by rw [hz, h2]⟩
  obtain ⟨k, hk⟩ := isUnit_ne_zero_entry hu (0 : Word V q)
  have hk' : A k (Function.updateFinset (0 : Word V q) Z fun _ => 0) ≠ 0 := by
    convert hk using 2
    funext x
    by_cases hx : x ∈ Z
    · rw [Function.updateFinset, dif_pos hx]; rfl
    · rw [Function.updateFinset, dif_neg hx]
  refine (pow_pos (norm_pos_iff.mpr hk') 2).trans_le ?_
  refine (single_le_sum (f := fun k => ‖A k (Function.updateFinset (0 : Word V q) Z fun _ => 0)‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ k)).trans ?_
  exact single_le_sum (f := fun w : Z → Fin q =>
    ∑ k, ‖A k (Function.updateFinset (0 : Word V q) Z w)‖ ^ 2) (fun _ _ => by positivity) (mem_univ _)

/-- **A source.** An invertible matrix on `Z`, written on the pairs of `Z`, is prepared by one unitary gate.
-/
theorem exists_source_gate (hd : ∀ x y, ι x ≠ κ y) {A : Op V q} (hA : SupportedOn Z A) (hu : IsUnit A) :
    ∃ (τ : ℝ) (w : Gate W q), 0 < τ ∧ w.supp = both ι κ Z ∧ w.IsUnitary ∧
      extendOp ι A * (pair ι κ Z : Op W q) = (τ : ℂ) • (w.op * Insertion.blank (both ι κ Z) 0) := by
  obtain ⟨t, ht, hg⟩ := ptrace_gram_pos hA hu
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  have hs' : ((√t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set M : Op W q := ((√t : ℝ) : ℂ)⁻¹ • (extendOp ι A * (pair ι κ Z : Op W q)) with hM
  have hgram : Mᴴ * M = Insertion.blank (both ι κ Z) 0 := by
    rw [hM, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, gram_extend_pair hd, hg,
      map_smul, map_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ht.le, inv_mul_cancel₀ (by exact_mod_cast ht.ne'), one_smul]
  obtain ⟨b, w, -, hw, hwu, hb, hMbw⟩ := Insertion.exists_gates_of_blank (a := (0 : Word W q))
    (Subset.refl (both ι κ Z)) (M := M) (((supportedOn_extend_both hA).mul supportedOn_pair).smul _)
    (by rw [hM, Matrix.smul_mul, Matrix.mul_assoc, pair_mul_blank]) (η := 0)
    (by rw [hgram, sub_self, norm_zero]) (by norm_num)
  have hb1 : b.op = 1 := by
    have h1 := norm_nonneg (b.op - 1)
    have h2 := norm_nonneg (b.inv - 1)
    rw [Gate.size, mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  refine ⟨√t, w, hs, hw, hwu, ?_⟩
  rw [hb1, Matrix.one_mul] at hMbw
  rw [← hMbw, hM, smul_smul, mul_inv_cancel₀ hs', one_smul]

/-- **One insertion.** The inside of a cut with the hypothesis `Fresh`, written on the pairs of its sites,
together with the operations of the cut, is a small change after a unitary gate. The second copy of the inside
purifies it, so only the average of `T† T` over the inside enters. -/
theorem exists_insertion_gates {I : Type*} [Fintype I] {δ Λ : ℝ} {c : ℕ} {P : CutPass V q I δ Λ c}
    (hd : ∀ x y, ι x ≠ κ y) {i : I} {G R : Finset V} {η : ℝ} (h : P.Fresh i G R η) :
    ∃ (τ : ℝ) (b w : Gate W q), 0 < τ ∧ b.supp = both ι κ (P.region i) ∧ w.supp = both ι κ (P.region i) ∧
      w.IsUnitary ∧ b.size ≤ 6 * η ∧
      extendOp ι ((P.u i)ᴴ * P.T i * P.Rin i) * (pair ι κ (P.N i) : Op W q) =
        (τ : ℂ) • (b.op * w.op * Insertion.blank (both ι κ (P.N i)) 0) := by
  obtain ⟨t, m, H, ε, ht0, hm, hI⟩ := h
  have ht : 0 < t := by
    refine lt_of_le_of_ne ht0 fun h0 => ?_
    rw [← h0, Complex.ofReal_zero, zero_smul] at hm
    have h1 : IsUnit (P.Rin i * (P.Rin i)ᴴ) := (P.isUnit_Rin i).mul (P.isUnit_Rin i).star
    rw [hm] at h1
    exact not_isUnit_zero h1
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  have hs' : ((√t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set B : Op V q := (P.u i)ᴴ * P.T i * P.Rin i with hB
  set M : Op W q := ((√t : ℝ) : ℂ)⁻¹ • (extendOp ι B * (pair ι κ (P.N i) : Op W q)) with hM
  -- the Gram matrix
  have hBB : Transport.ptrace (P.N i) (Bᴴ * B) =
      (t : ℂ) • Transport.ptrace (P.N i) (m * ((P.T i)ᴴ * P.T i)) := by
    have h1 : Bᴴ * B = (P.Rin i)ᴴ * ((P.T i)ᴴ * P.T i * P.Rin i) := by
      have huu : P.u i * (P.u i)ᴴ = 1 := Unitary.mul_star_self_of_mem (P.unitary_u i)
      rw [hB, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc (P.Rin i)ᴴ * ((P.T i)ᴴ * P.u i) * ((P.u i)ᴴ * P.T i * P.Rin i)
          = (P.Rin i)ᴴ * ((P.T i)ᴴ * (P.u i * (P.u i)ᴴ) * P.T i * P.Rin i) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [huu, Matrix.mul_one]
    rw [h1, Transport.ptrace_mul_comm (P.supp_Rin i).conjTranspose, Matrix.mul_assoc, hm, Matrix.mul_smul,
      map_smul, ← Transport.ptrace_mul_comm hI.supp_m]
  have hgram : Mᴴ * M = extendOp ι (Transport.ptrace (P.N i) (m * ((P.T i)ᴴ * P.T i))) *
      Insertion.blank (both ι κ (P.N i)) 0 := by
    rw [hM, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, gram_extend_pair hd, hBB,
      map_smul, Matrix.smul_mul, smul_smul]
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ht.le, inv_mul_cancel₀ (by exact_mod_cast ht.ne'), one_smul]
  have hε : ε ≤ η := by
    refine le_trans (le_add_of_nonneg_right ?_) hI.small
    positivity
  have hBs : SupportedOn (P.region i) B := by
    refine (((P.supp_u i).conjTranspose.mono (CutPass.zone_subset_region i)).mul
      ((P.supp_T i).mono (CutPass.zone_subset_region i))).mul
        ((P.supp_Rin i).mono (CutPass.N_subset_region i))
  obtain ⟨b, w, hb, hw, hwu, hbs, hMbw⟩ := Insertion.exists_gates_of_blank (a := (0 : Word W q))
    (both_mono (ι := ι) (κ := κ) (CutPass.N_subset_region (P := P) i)) (M := M)
    (((supportedOn_extend_both hBs).mul
      (supportedOn_pair.mono (both_mono (CutPass.N_subset_region i)))).smul _)
    (by rw [hM, Matrix.smul_mul, Matrix.mul_assoc, pair_mul_blank]) (η := η) (by
      have h1 : Mᴴ * M - Insertion.blank (both ι κ (P.N i)) 0 =
          extendOp ι (Transport.ptrace (P.N i) (m * ((P.T i)ᴴ * P.T i)) - 1) *
            Insertion.blank (both ι κ (P.N i)) 0 := by
        rw [hgram, map_sub, map_one, Matrix.sub_mul, Matrix.one_mul]
      rw [h1]
      refine (l2_opNorm_mul _ _).trans ?_
      rw [norm_extendOp]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_blank_le _)).trans (hI.gram.trans hε)) hI.half
  refine ⟨√t, b, w, hs, hb, hw, hwu, hbs, ?_⟩
  rw [← hMbw, hM, smul_smul, mul_inv_cancel₀ hs', one_smul]

end Local

section Rows
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]
  {ι κ : V ↪ W} {I : Type*} [DecidableEq I] {s : Finset I}

theorem gprod_toList (b : I → Gate W q) : gprod (s.toList.map b) = cprod s fun i => (b i).op := by
  rw [gprod, List.map_map]; rfl

theorem extendOp_cprod (f : I → Op V q) :
    (extendOp ι (cprod s f) : Op W q) = cprod s fun i => extendOp ι (f i) := by
  rw [cprod, map_list_prod, List.map_map]; rfl

theorem both_biUnion (N : I → Finset V) : both ι κ (s.biUnion N) = s.biUnion fun i => both ι κ (N i) := by
  ext y
  simp only [mem_both, mem_biUnion]
  constructor
  · rintro ⟨x, ⟨i, hi, hx⟩, h⟩; exact ⟨i, hi, x, hx, h⟩
  · rintro ⟨i, hi, x, hx, h⟩; exact ⟨x, ⟨i, hi, hx⟩, h⟩

theorem disjoint_both_family (hd : ∀ x y, ι x ≠ κ y) {N : I → Finset V}
    (hN : ∀ i j, i ≠ j → Disjoint (N i) (N j)) (i j : I) (h : i ≠ j) :
    Disjoint (both ι κ (N i)) (both ι κ (N j)) := disjoint_both hd (hN i j h)

/-- The pairs of a family of disjoint sets. -/
theorem pair_biUnion (hd : ∀ x y, ι x ≠ κ y) {N : I → Finset V} (hN : ∀ i j, i ≠ j → Disjoint (N i) (N j)) :
    (pair ι κ (s.biUnion N) : Op W q) = cprod s fun i => pair ι κ (N i) := by
  have hc := commute_of_supp (q := q) (disjoint_both_family (ι := ι) (κ := κ) hd hN)
    (fun i => supportedOn_pair) fun i => supportedOn_pair
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (pair ι κ (∅ : Finset V) : Op W q) = 1 := by
      ext i j
      rw [pair_apply, one_apply]
      refine if_congr ⟨fun h => funext fun y => h.1 y (by simp [both]), ?_⟩ rfl rfl
      rintro rfl
      exact ⟨fun _ _ => rfl, by simp [both], by simp⟩
    rw [biUnion_empty, h0]; simp [cprod]
  | insert i s hi ih =>
    rw [cprod_insert hi hc, biUnion_insert, pair_union hd ((disjoint_biUnion_right _ _ _).mpr fun j hj =>
      hN i j fun e => hi (e ▸ hj)), ih]

theorem blank_biUnion (hd : ∀ x y, ι x ≠ κ y) {N : I → Finset V} (hN : ∀ i j, i ≠ j → Disjoint (N i) (N j)) :
    (Insertion.blank (both ι κ (s.biUnion N)) 0 : Op W q) =
      cprod s fun i => Insertion.blank (both ι κ (N i)) 0 := by
  have hc := commute_of_supp (q := q) (disjoint_both_family (ι := ι) (κ := κ) hd hN)
    (fun i => Insertion.supportedOn_blank _ 0) fun i => Insertion.supportedOn_blank _ 0
  induction s using Finset.induction_on with
  | empty => rw [biUnion_empty]; simp [cprod, both, Insertion.blank_empty]
  | insert i s hi ih =>
    rw [cprod_insert hi hc, biUnion_insert, both_union, ← Insertion.blank_mul_blank, ih]

/-- Products of local identities `X p = τ b w k` over disjoint supports. -/
theorem cprod_local {S : I → Finset W} (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {X p b w k : I → Op W q} {τ : I → ℝ} (hX : ∀ i, SupportedOn (S i) (X i))
    (hp : ∀ i, SupportedOn (S i) (p i)) (hb : ∀ i, SupportedOn (S i) (b i))
    (hw : ∀ i, SupportedOn (S i) (w i)) (hk : ∀ i, SupportedOn (S i) (k i))
    (h : ∀ i ∈ s, X i * p i = (τ i : ℂ) • (b i * w i * k i)) :
    cprod s X * cprod s p = ((∏ i ∈ s, τ i : ℝ) : ℂ) • (cprod s b * cprod s w * cprod s k) := by
  have hbw := fun i => (hb i).mul (hw i)
  rw [← cprod_mul (commute_of_supp hS hX hX) (commute_of_supp hS hp hp) (commute_of_supp hS hX hp),
    cprod_congr h,
    cprod_smul _ (commute_of_supp hS (fun i => (hbw i).mul (hk i)) fun i => (hbw i).mul (hk i)),
    cprod_mul (commute_of_supp hS hbw hbw) (commute_of_supp hS hk hk) (commute_of_supp hS hbw hk),
    cprod_mul (commute_of_supp hS hb hb) (commute_of_supp hS hw hw) (commute_of_supp hS hb hw)]
  push_cast
  rfl

/-- **A row of insertions.** The insides of the cuts in `s`, with the operations of these cuts, take one layer
of small changes and one layer of unitary gates. -/
theorem exists_insertion_row [Fintype I] {δ Λ : ℝ} {c : ℕ} {P : CutPass V q I δ Λ c}
    (hd : ∀ x y, ι x ≠ κ y) {G R : I → Finset V} {η : ℝ} (h : ∀ i, P.Fresh i (G i) (R i) η) (s : Finset I) :
    ∃ (τ : ℝ) (b w : I → Gate W q), 0 < τ ∧ (∀ i, (b i).supp = both ι κ (P.region i) ∧
        (w i).supp = both ι κ (P.region i) ∧ (w i).IsUnitary ∧ (b i).size ≤ 6 * η) ∧
      extendOp ι (P.outer s * cprod s P.Rin) * (pair ι κ (s.biUnion P.N) : Op W q) =
        (τ : ℂ) • (gprod (s.toList.map b) * gprod (s.toList.map w) *
          Insertion.blank (both ι κ (s.biUnion P.N)) 0) := by
  choose τ b w hτ hb hw hwu hbs heq using fun i => exists_insertion_gates (ι := ι) (κ := κ) hd (h i)
  have hreg := disjoint_both_family (ι := ι) (κ := κ) hd (CutPass.disjoint_region (P := P))
  have hu : ∀ i, SupportedOn (P.region i) (P.u i)ᴴ := fun i =>
    (P.supp_u i).conjTranspose.mono (CutPass.zone_subset_region i)
  have hT : ∀ i, SupportedOn (P.region i) (P.T i) := fun i => (P.supp_T i).mono (CutPass.zone_subset_region i)
  have hRs : ∀ i, SupportedOn (P.region i) (P.Rin i) := fun i =>
    (P.supp_Rin i).mono (CutPass.N_subset_region i)
  have hr := CutPass.disjoint_region (P := P)
  have hX : ∀ i, SupportedOn (P.region i) ((P.u i)ᴴ * P.T i * P.Rin i) := fun i =>
    ((hu i).mul (hT i)).mul (hRs i)
  have e1 : P.outer s * cprod s P.Rin = cprod s fun i => (P.u i)ᴴ * P.T i * P.Rin i := by
    rw [CutPass.outer, conjTranspose_cprod CutPass.comm_u,
      cprod_mul (commute_of_supp hr (fun i => (hu i).mul (hT i)) fun i => (hu i).mul (hT i))
        (commute_of_supp hr hRs hRs) (commute_of_supp hr (fun i => (hu i).mul (hT i)) hRs),
      cprod_mul (commute_of_supp hr hu hu) (commute_of_supp hr hT hT) (commute_of_supp hr hu hT)]
  refine ⟨∏ i ∈ s, τ i, b, w, prod_pos fun i _ => hτ i, fun i => ⟨hb i, hw i, hwu i, hbs i⟩, ?_⟩
  rw [e1, extendOp_cprod, pair_biUnion hd (CutPass.disjoint_N (P := P)), blank_biUnion hd
    (CutPass.disjoint_N (P := P)), gprod_toList, gprod_toList]
  refine cprod_local hreg (fun i => supportedOn_extend_both (hX i))
    (fun i => supportedOn_pair.mono (both_mono (CutPass.N_subset_region i))) (fun i => hb i ▸ (b i).supp_op)
    (fun i => hw i ▸ (w i).supp_op)
    (fun i => (Insertion.supportedOn_blank _ 0).mono (both_mono (CutPass.N_subset_region i))) fun i _ => heq i

/-- **A row of sources.** A product of invertible matrices over disjoint sets, written on the pairs of these
sets, takes one layer of unitary gates. -/
theorem exists_source_row [Fintype I] (hd : ∀ x y, ι x ≠ κ y) {Dc : I → Finset V}
    (hD : ∀ i j, i ≠ j → Disjoint (Dc i) (Dc j)) {f : I → Op V q} (hf : ∀ i, SupportedOn (Dc i) (f i))
    (hu : ∀ i, IsUnit (f i)) :
    ∃ (τ : ℝ) (w : I → Gate W q), 0 < τ ∧ (∀ i, (w i).supp = both ι κ (Dc i) ∧ (w i).IsUnitary) ∧
      extendOp ι (cprod univ f) * (pair ι κ (univ.biUnion Dc) : Op W q) =
        (τ : ℂ) • (gprod ((univ : Finset I).toList.map w) *
          Insertion.blank (both ι κ (univ.biUnion Dc)) 0) := by
  choose τ w hτ hw hwu heq using fun i => exists_source_gate (ι := ι) (κ := κ) hd (hf i) (hu i)
  refine ⟨∏ i, τ i, w, prod_pos fun i _ => hτ i, fun i => ⟨hw i, hwu i⟩, ?_⟩
  rw [extendOp_cprod, pair_biUnion hd hD, blank_biUnion hd hD, gprod_toList]
  have h1 := cprod_local (s := univ) (τ := τ) (disjoint_both_family (ι := ι) (κ := κ) hd hD)
    (fun i => supportedOn_extend_both (hf i)) (fun i => supportedOn_pair) (b := fun _ => 1)
    (fun i => SupportedOn.one _) (w := fun i => (w i).op) (fun i => hw i ▸ (w i).supp_op)
    (k := fun i => Insertion.blank (both ι κ (Dc i)) 0) (fun i => Insertion.supportedOn_blank _ 0)
    fun i _ => by
      rw [Matrix.one_mul]; exact heq i
  rwa [cprod_one, Matrix.one_mul] at h1

end Rows

section PairVec
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]
  {ι κ : V ↪ W} {Z : Finset V}

theorem pair_mulVec_apply (v : Word W q → ℂ) (i : Word W q) :
    ((pair ι κ Z : Op W q) *ᵥ v) i =
      if ∀ x ∈ Z, i (ι x) = i (κ x) then v (fun y => if y ∈ both ι κ Z then 0 else i y) else 0 := by
  rw [mulVec, dotProduct]
  split_ifs with h
  · rw [sum_eq_single (fun y => if y ∈ both ι κ Z then 0 else i y)]
    · rw [pair_apply, if_pos ⟨fun y hy => (if_neg hy).symm, fun y hy => if_pos hy, h⟩, one_mul]
    · intro k _ hk
      rw [pair_apply, if_neg, zero_mul]
      rintro ⟨h1, h2, -⟩
      refine hk (funext fun y => ?_)
      by_cases hy : y ∈ both ι κ Z
      · rw [h2 y hy, if_pos hy]
      · rw [← h1 y hy, if_neg hy]
    · exact fun h' => absurd (mem_univ _) h'
  · refine sum_eq_zero fun k _ => ?_
    rw [pair_apply, if_neg fun h' => h h'.2.2, zero_mul]

end PairVec

/-! ### The spins of the torus -/

section Torus
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {U R : Finset (Site L)}

/-- The physical sites. -/
def phys : Site L ↪ Spins L := Function.Embedding.inl

/-- The measured copy. -/
def copy : Site L ↪ Spins L := ⟨fun x => Sum.inr (x, 0), fun _ _ h => (Prod.ext_iff.mp (Sum.inr.inj h)).1⟩

/-- The rows of an amplitude with opened disks on the sites `U`. -/
def rows (U : Finset (Site L)) : Site L ↪ Spins L :=
  ⟨fun x => if x ∈ U then Sum.inr (x, 2) else Sum.inl x, fun x y h => by
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · exact (Prod.ext_iff.mp (Sum.inr.inj h)).1
    · exact Sum.inl.inj h⟩

/-- The register that holds the column of a site if the disks on `U` are opened. -/
def secondOn (U : Finset (Site L)) : Site L ↪ Reg L :=
  ⟨fun x => (x, if x ∈ U then 1 else 0), fun _ _ h => (Prod.ext_iff.mp h).1⟩

/-- The columns of an amplitude with opened disks on the sites `U`. -/
def cols (U : Finset (Site L)) : Site L ↪ Spins L := (secondOn U).trans Function.Embedding.inr

theorem rows_of_mem {x : Site L} (h : x ∈ U) : rows U x = Sum.inr (x, 2) := if_pos h

theorem rows_of_notMem {x : Site L} (h : x ∉ U) : rows U x = Sum.inl x := if_neg h

theorem cols_of_mem {x : Site L} (h : x ∈ U) : cols U x = Sum.inr (x, 1) := by
  change Sum.inr (x, if x ∈ U then (1 : Fin 3) else 0) = _
  rw [if_pos h]

theorem cols_of_notMem {x : Site L} (h : x ∉ U) : cols U x = Sum.inr (x, 0) := by
  change Sum.inr (x, if x ∈ U then (1 : Fin 3) else 0) = _
  rw [if_neg h]

theorem reg_inj {x y : Site L} {a b : Fin 3} (h : (Sum.inr (x, a) : Spins L) = Sum.inr (y, b)) :
    x = y ∧ a = b := Prod.ext_iff.mp (Sum.inr.inj h)

theorem phys_ne_copy (x y : Site L) : phys x ≠ copy y := fun h => by cases h

theorem rows_ne_cols (x y : Site L) : rows U x ≠ cols U y := fun h => by
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · rw [rows_of_mem hx, cols_of_mem hy] at h
    have := (Prod.ext_iff.mp (Sum.inr.inj h)).2
    simp at this
  · rw [rows_of_mem hx, cols_of_notMem hy] at h
    have := (Prod.ext_iff.mp (Sum.inr.inj h)).2
    simp at this
  · rw [rows_of_notMem hx] at h; cases h
  · rw [rows_of_notMem hx] at h; cases h

theorem pos_rows (x : Site L) : Spins.pos (rows U x) = x := by
  by_cases h : x ∈ U
  · rw [rows_of_mem h]; rfl
  · rw [rows_of_notMem h]; rfl

theorem pos_cols (x : Site L) : Spins.pos (cols U x) = x := rfl

/-- The spins of the replaced disks on `R` and those of the opened amplitude do not meet. -/
theorem disjoint_inside_opened :
    Disjoint (both phys copy R) (both (rows U) (cols U) (R \ U)ᶜ) := by
  refine disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨x, hx, h1⟩ := mem_both.mp hy
  obtain ⟨x', hx', h2⟩ := mem_both.mp hy'
  have hx' : x' ∈ R → x' ∈ U := fun h => by
    by_contra h'
    exact mem_compl.mp hx' (mem_sdiff.mpr ⟨h, h'⟩)
  by_cases h : x' ∈ U
  · rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · rw [rows_of_mem h] at h2; cases h2
    · rw [cols_of_mem h] at h2; cases h2
    · rw [rows_of_mem h] at h2
      have := (Prod.ext_iff.mp (Sum.inr.inj h2)).2
      simp at this
    · rw [cols_of_mem h] at h2
      have := (Prod.ext_iff.mp (Sum.inr.inj h2)).2
      simp at this
  · have hR : x' ∉ R := fun h' => h (hx' h')
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · rw [rows_of_notMem h] at h2; exact hR (Sum.inl.inj h2 ▸ hx)
    · rw [cols_of_notMem h] at h2; cases h2
    · rw [rows_of_notMem h] at h2; cases h2
    · rw [cols_of_notMem h] at h2
      exact hR ((reg_inj h2).1 ▸ hx)

/-- The matrix of an operator `M` on the amplitude with opened disks on `U`, next to the identity between the
physical sites and the copy on the replaced disks `R`. -/
def replace (U R : Finset (Site L)) (M : Op (Site L) q) : Matrix (Word (Site L) q) (Word (Reg L) q) ℂ :=
  of fun w w' => if (∀ x ∈ R, w x = w' (x, 0)) ∧ ∀ x ∉ U, w' (x, 1) = 0 ∧ w' (x, 2) = 0 then
    M (fun x => if x ∈ U then w' (x, 2) else if x ∈ R then 0 else w x)
      (fun x => if x ∈ U then w' (x, 1) else if x ∈ R then 0 else w' (x, 0)) else 0

/-- **The replacement as a vector**: pairs on the replaced disks, and the operator `M` on the pairs of rows
and columns of the opened amplitude. -/
theorem asVector_replace (hUR : U ⊆ R) {M : Op (Site L) q} (hM : SupportedOn (R \ U)ᶜ M) :
    asVector (replace U R M) = ((pair phys copy R : Op (Spins L) q) * (extendOp (rows U) M *
      (pair (rows U) (cols U) (R \ U)ᶜ : Op (Spins L) q))) *ᵥ Pi.single 0 1 := by
  funext i
  rw [← mulVec_mulVec, pair_mulVec_apply, asVector, replace, of_apply]
  have h1 : (∀ x ∈ R, (i ∘ Sum.inl) x = (i ∘ Sum.inr) (x, (0 : Fin 3))) ↔
      ∀ x ∈ R, i (phys x) = i (copy x) := Iff.rfl
  by_cases h : ∀ x ∈ R, i (phys x) = i (copy x)
  swap
  · rw [if_neg h, if_neg fun h' => h (h1.mp h'.1)]
  rw [if_pos h, extend_pair_single rows_ne_cols hM]
  set k : Word (Spins L) q := fun y => if y ∈ both phys copy R then 0 else i y with hk
  have hkin : ∀ {y}, y ∈ both phys copy R → k y = 0 := fun hy => if_pos hy
  have hkout : ∀ {y}, y ∉ both phys copy R → k y = i y := fun hy => if_neg hy
  have hreg : ∀ (x : Site L) (a : Fin 3), a ≠ 0 → (Sum.inr (x, a) : Spins L) ∉ both phys copy R := by
    intro x a ha hy
    obtain ⟨x', -, h2 | h2⟩ := mem_both.mp hy
    · cases h2
    · exact ha (reg_inj h2).2.symm
  have hphys : ∀ {x : Site L}, x ∉ R → (Sum.inl x : Spins L) ∉ both phys copy R := fun {x} hx hy => by
    obtain ⟨x', hx', h2 | h2⟩ := mem_both.mp hy
    · exact hx (Sum.inl.inj h2 ▸ hx')
    · cases h2
  have hcopy : ∀ {x : Site L}, x ∉ R → (Sum.inr (x, 0) : Spins L) ∉ both phys copy R := fun {x} hx hy => by
    obtain ⟨x', hx', h2 | h2⟩ := mem_both.mp hy
    · cases h2
    · exact hx ((reg_inj h2).1 ▸ hx')
  have hmemc : ∀ {x : Site L}, x ∈ (R \ U)ᶜ ↔ x ∈ U ∨ x ∉ R := fun {x} => by
    rw [mem_compl, mem_sdiff, not_and_or, not_not, or_comm]
  -- the conditions on the unused registers
  have hiff : (∀ y ∉ both (rows U) (cols U) (R \ U)ᶜ, k y = 0) ↔
      ∀ x ∉ U, i (Sum.inr (x, 1)) = 0 ∧ i (Sum.inr (x, 2)) = 0 := by
    constructor
    · intro h2 x hx
      have key : ∀ a : Fin 3, a ≠ 0 → i (Sum.inr (x, a)) = 0 := fun a ha => by
        rw [← hkout (hreg x a ha)]
        refine h2 _ fun hy => ?_
        obtain ⟨x', -, h3 | h3⟩ := mem_both.mp hy
        · by_cases hx' : x' ∈ U
          · rw [rows_of_mem hx'] at h3
            exact hx ((reg_inj h3).1 ▸ hx')
          · rw [rows_of_notMem hx'] at h3; cases h3
        · by_cases hx' : x' ∈ U
          · rw [cols_of_mem hx'] at h3
            exact hx ((reg_inj h3).1 ▸ hx')
          · rw [cols_of_notMem hx'] at h3
            exact ha (reg_inj h3).2.symm
      exact ⟨key 1 (by decide), key 2 (by decide)⟩
    · intro h2 y hy
      by_cases hy' : y ∈ both phys copy R
      · exact hkin hy'
      rw [hkout hy']
      rcases y with x | ⟨x, a⟩
      · -- a physical site
        exfalso
        have hx : x ∉ R := fun hx => hy' (left_mem_both (ι := phys) hx)
        refine hy (mem_both.mpr ⟨x, hmemc.mpr (Or.inr hx), Or.inl ?_⟩)
        rw [rows_of_notMem fun hU => hx (hUR hU)]
      · by_cases hxU : x ∈ U
        · have hx : x ∈ (R \ U)ᶜ := hmemc.mpr (Or.inl hxU)
          fin_cases a
          · exact absurd (right_mem_both (κ := copy) (hUR hxU)) hy'
          · exact absurd (mem_both.mpr ⟨x, hx, Or.inr (cols_of_mem hxU)⟩) hy
          · exact absurd (mem_both.mpr ⟨x, hx, Or.inl (rows_of_mem hxU)⟩) hy
        · fin_cases a
          · by_cases hxR : x ∈ R
            · exact absurd (right_mem_both (κ := copy) hxR) hy'
            · exact absurd (mem_both.mpr ⟨x, hmemc.mpr (Or.inr hxR), Or.inr (cols_of_notMem hxU)⟩) hy
          · exact (h2 x hxU).1
          · exact (h2 x hxU).2
  refine if_congr ⟨fun h2 => hiff.mpr h2.2, fun h2 => ⟨h1.mpr h, hiff.mp h2⟩⟩ ?_ rfl
  -- the entries
  congr 1
  · funext x
    by_cases hxU : x ∈ U
    · rw [if_pos hxU, rows_of_mem hxU]; exact (hkout (hreg x 2 (by decide))).symm
    · rw [if_neg hxU, rows_of_notMem hxU]
      by_cases hxR : x ∈ R
      · rw [if_pos hxR]; exact (hkin (left_mem_both (ι := phys) hxR)).symm
      · rw [if_neg hxR]; exact (hkout (hphys hxR)).symm
  · funext x
    by_cases hxU : x ∈ U
    · rw [if_pos hxU, if_pos (hmemc.mpr (Or.inl hxU)), cols_of_mem hxU]
      exact (hkout (hreg x 1 (by decide))).symm
    · rw [if_neg hxU]
      by_cases hxR : x ∈ R
      · rw [if_pos hxR, if_neg fun h2 => (hmemc.mp h2).elim hxU fun h3 => h3 hxR]
      · rw [if_neg hxR, if_pos (hmemc.mpr (Or.inr hxR)), cols_of_notMem hxU]; exact (hkout (hcopy hxR)).symm

/-- **The secondOn pass on the columns** acts on the opened amplitude from the right. -/
theorem asVector_replace_mul (hUR : U ⊆ R) {M S : Op (Site L) q} (hM : SupportedOn (R \ U)ᶜ M)
    (hS : SupportedOn (R \ U)ᶜ S) :
    asVector (replace U R M * extendOp (secondOn U) S) = ((pair phys copy R : Op (Spins L) q) *
      (extendOp (rows U) (M * S) * (pair (rows U) (cols U) (R \ U)ᶜ : Op (Spins L) q))) *ᵥ Pi.single 0 1 := by
  rw [asVector_mul_right, extendOp_transpose, ← extendOp_trans, asVector_replace hUR hM, mulVec_mulVec]
  congr 1
  have hSc : SupportedOn (both (rows U) (cols U) (R \ U)ᶜ) (extendOp (cols U) Sᵀ : Op (Spins L) q) :=
    (supportedOn_extendOp (cols U) (supportedOn_transpose hS)).mono subset_union_right
  have c1 := (supportedOn_pair (ι := phys) (κ := copy) (Z := R) (q := q)).mul_comm hSc
    disjoint_inside_opened
  have c2 : (extendOp (rows U) M : Op (Spins L) q) * extendOp (cols U) Sᵀ =
      extendOp (cols U) Sᵀ * extendOp (rows U) M := by
    refine (supportedOn_extendOp (rows U) (SupportedOn.univ M)).mul_comm
      (supportedOn_extendOp (cols U) (SupportedOn.univ Sᵀ)) (disjoint_left.mpr fun y hy hy' => ?_)
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy
    obtain ⟨x', -, h⟩ := mem_map.mp hy'
    exact rows_ne_cols x x' h.symm
  change extendOp (cols U) Sᵀ * _ = _
  rw [← Matrix.mul_assoc, ← c1, Matrix.mul_assoc, ← Matrix.mul_assoc (extendOp (cols U) Sᵀ), ← c2,
    Matrix.mul_assoc, extend_transpose_pair rows_ne_cols hS, map_mul, Matrix.mul_assoc]

end Torus

section Gates
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]
  {e e' : V ↪ W} {Z : Finset V} {I : Type*} [DecidableEq I]

/-- A gate as a gate on more spins. -/
def extendGate (e : V ↪ W) (g : Gate V q) : Gate W q where
  supp := g.supp.map e
  op := extendOp e g.op
  inv := extendOp e g.inv
  supp_op := supportedOn_extendOp e g.supp_op
  supp_inv := supportedOn_extendOp e g.supp_inv
  op_inv := by rw [← map_mul, g.op_inv, map_one]
  inv_op := by rw [← map_mul, g.inv_op, map_one]

theorem size_extendGate (g : Gate V q) : (extendGate e g).size = g.size := by
  have h : ∀ A : Op V q, ‖(extendOp e A : Op W q) - 1‖ = ‖A - 1‖ := fun A => by
    rw [← map_one (extendOp (q := q) e), ← map_sub, norm_extendOp]
  rw [Gate.size, Gate.size]
  exact congrArg₂ (· + ·) (h g.op) (h g.inv)

theorem isUnitary_extendGate {g : Gate V q} (h : g.IsUnitary) : (extendGate e g).IsUnitary :=
  extendOp_unitary e h

/-- The extension depends only on the positions of the support. -/
theorem extendOp_congr (h : ∀ x ∈ Z, e x = e' x) {A : Op V q} (hA : SupportedOn Z A) :
    (extendOp e A : Op W q) = extendOp e' A := by
  have hmap : Z.map e = Z.map e' := by
    ext y
    simp only [mem_map]
    exact ⟨fun ⟨x, hx, hy⟩ => ⟨x, hx, (h x hx).symm.trans hy⟩, fun ⟨x, hx, hy⟩ => ⟨x, hx, (h x hx).trans hy⟩⟩
  have h1 := supportedOn_extendOp e hA
  have h2 := supportedOn_extendOp e' hA
  rw [← hmap] at h2
  ext i j
  by_cases hij : AgreeOff (Z.map e) i j
  swap
  · rw [h1.zero _ _ hij, h2.zero _ _ hij]
  have h3 := (agreeOff_map e Z i j).mp hij
  have h4 := (agreeOff_map e' Z i j).mp (hmap ▸ hij)
  rw [extendOp_apply, extendOp_apply, if_pos h3.1, if_pos h4.1]
  exact hA.same _ _ _ _ h3.2 h4.2 (fun x hx => by rw [h x hx])
    fun x hx => by rw [h x hx]

/-- A commuting product, sorted by colors. -/
theorem cprod_colors {M : Type*} [Monoid M] {c : ℕ} (color : I → Fin c) {f : I → M}
    (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) (s : Finset I) :
    cprod s f = ((List.finRange c).map fun k => cprod {i ∈ s | color i = k} f).prod := by
  have key : ∀ l : List (Fin c), l.Nodup →
      cprod {i ∈ s | color i ∈ l} f = (l.map fun k => cprod {i ∈ s | color i = k} f).prod := fun l hl => by
    induction l with
    | nil => simp
    | cons k l ih =>
      obtain ⟨hk, hl⟩ := List.nodup_cons.mp hl
      rw [List.map_cons, List.prod_cons, ← ih hl, ← cprod_union ?_ hc]
      · congr 1
        ext i
        simp only [mem_filter, List.mem_cons, mem_union]
        tauto
      · refine disjoint_left.mpr fun i hi hi' => hk ?_
        rw [← (mem_filter.mp hi).2]; exact (mem_filter.mp hi').2
  rw [← key _ (List.nodup_finRange c)]
  congr 1
  ext i
  simp

/-- The layers of a family of gates, one for each color. -/
def colorLayers {c : ℕ} (color : I → Fin c) (s : Finset I) (g : I → Gate W q) : List (List (Gate W q)) :=
  (List.finRange c).map fun k => ({i ∈ s | color i = k} : Finset I).toList.map g

theorem length_colorLayers {c : ℕ} (color : I → Fin c) (s : Finset I) (g : I → Gate W q) :
    (colorLayers color s g).length = c := by rw [colorLayers, List.length_map, List.length_finRange]

theorem gprod_colorLayers {c : ℕ} (color : I → Fin c) (s : Finset I) (g : I → Gate W q)
    (hc : ∀ i j, i ≠ j → Commute (g i).op (g j).op) :
    gprod (colorLayers color s g).flatten = cprod s fun i => (g i).op := by
  rw [cprod_colors color hc, gprod, colorLayers, List.map_flatten, List.prod_flatten, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  exact gprod_toList _

theorem mem_colorLayers {c : ℕ} {color : I → Fin c} {s : Finset I} {g : I → Gate W q} {l : List (Gate W q)}
    (hl : l ∈ colorLayers color s g)
    (hd : ∀ i j, i ≠ j → color i = color j → Disjoint (g i).supp (g j).supp) :
    DisjointLayer l ∧ ∀ g' ∈ l, ∃ i ∈ s, g' = g i := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hl
  refine ⟨List.pairwise_map.mpr ((nodup_toList _).pairwise_of_forall_ne fun i hi j hj hij => hd i j hij ?_),
    fun g' hg' => ?_⟩
  · rw [(mem_filter.mp (mem_toList.mp hi)).2, (mem_filter.mp (mem_toList.mp hj)).2]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg'
    exact ⟨i, (mem_filter.mp (mem_toList.mp hi)).1, rfl⟩

theorem disjointLayer_toList {s : Finset I} {g : I → Gate W q}
    (hd : ∀ i j, i ≠ j → Disjoint (g i).supp (g j).supp) : DisjointLayer (s.toList.map g) :=
  List.pairwise_map.mpr ((nodup_toList _).pairwise_of_forall_ne fun i _ j _ hij => hd i j hij)

end Gates

/-! ### One pass of cuts as an amplitude -/

section OnePass
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {I : Type*} [Fintype I] [DecidableEq I]
  {δ Λ : ℝ} {c : ℕ} {P : CutPass V q I δ Λ c}

theorem isUnit_K (i : I) : IsUnit (P.K i) := by
  have hR : IsUnit (P.RO * cprod univ P.Rin) := P.isUnit_RO.mul (isUnit_cprod fun i _ => P.isUnit_Rin i)
  have h1 : IsUnit (P.T i * (P.RO * cprod univ P.Rin) * P.K i) := by
    rw [P.linked i]; exact hR.mul (P.isUnit_g i)
  exact isUnit_of_mul_isUnit_right h1

/-- The amplitude is `X ∏ K`. -/
theorem amp_eq : P.A = P.X * cprod univ P.K := by
  have hu := CutPass.unitary_cprod_u (P := P) univ
  calc P.A = (cprod univ P.u)ᴴ * (cprod univ P.u * P.A) := by
        rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hu, Matrix.one_mul]
    _ = (cprod univ P.u)ᴴ * (cprod univ P.T * (P.RO * cprod univ P.Rin) * cprod univ P.K) := by
        rw [P.cut, CutPass.linked_cprod]
    _ = _ := by simp only [CutPass.X, frame, Matrix.mul_assoc]

/-- The operations `K⁻¹ Y i` on the copy replace the multipliers by the operators `Y i`. -/
theorem amp_mul (s : Finset I) {Y Y' : I → Op V q} (hY : ∀ i, SupportedOn (P.zone i) (Y i))
    (hY' : ∀ i, SupportedOn (P.zone i) (Y' i)) :
    P.A * (cprod s (fun i => (P.K i)⁻¹ * Y i) * cprod sᶜ fun i => (P.K i)⁻¹ * Y' i) =
      P.X * (cprod s Y * cprod sᶜ Y') := by
  have hz := CutPass.disjoint_zone (P := P)
  have hKi : ∀ i, SupportedOn (P.zone i) (P.K i)⁻¹ := fun i => (P.supp_K i).inv
  have key : ∀ i, P.K i * (P.K i)⁻¹ = 1 := fun i =>
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_K i))
  have h1 : ∀ {t : Finset I} {F : I → Op V q}, (∀ i, SupportedOn (P.zone i) (F i)) →
      cprod t P.K * cprod t (fun i => (P.K i)⁻¹ * F i) = cprod t F := fun {t F} hF => by
    rw [← cprod_mul (commute_of_supp hz P.supp_K P.supp_K)
      (commute_of_supp hz (fun i => (hKi i).mul (hF i)) fun i => (hKi i).mul (hF i))
      (commute_of_supp hz P.supp_K fun i => (hKi i).mul (hF i))]
    exact cprod_congr fun i _ => by rw [← Matrix.mul_assoc, key, Matrix.one_mul]
  have c1 : Commute (cprod sᶜ P.K) (cprod s fun i => (P.K i)⁻¹ * Y i) := commute_cprod_cprod fun i hi j hj =>
    commute_of_supp hz P.supp_K (fun i => (hKi i).mul (hY i)) i j fun e => mem_compl.mp hi (e ▸ hj)
  have c2 : Commute (cprod sᶜ P.K) (cprod s P.K) := commute_cprod_cprod fun i hi j hj =>
    commute_of_supp hz P.supp_K P.supp_K i j fun e => mem_compl.mp hi (e ▸ hj)
  rw [amp_eq, cprod_univ_eq s (commute_of_supp hz P.supp_K P.supp_K), c2.eq]
  calc P.X * (cprod s P.K * cprod sᶜ P.K) * (cprod s (fun i => (P.K i)⁻¹ * Y i) *
        cprod sᶜ fun i => (P.K i)⁻¹ * Y' i)
      = P.X * (cprod s P.K * (cprod sᶜ P.K * cprod s fun i => (P.K i)⁻¹ * Y i) *
        cprod sᶜ fun i => (P.K i)⁻¹ * Y' i) := by simp only [Matrix.mul_assoc]
    _ = P.X * ((cprod s P.K * cprod s fun i => (P.K i)⁻¹ * Y i) *
        (cprod sᶜ P.K * cprod sᶜ fun i => (P.K i)⁻¹ * Y' i)) := by
        rw [c1.eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1 hY, h1 hY']

/-- **One pass at a pattern.** With arbitrary operators `O` at the cuts in `exc` and small changes `H` with
operators `E` off the insides at the other cuts, the amplitude is: the transported changes, the insertion of
the insides of the good cuts, and an operator off these insides. -/
theorem pass_eq (exc : Finset I) {O E : I → Op V q} {H : I → Gate V q}
    (hO : ∀ i, SupportedOn (P.zone i) (O i)) (hH : ∀ i, (H i).supp = P.zone i)
    (hE : ∀ i, SupportedOn (P.zone i \ P.N i) (E i)) :
    P.A * (cprod exc (fun i => (P.K i)⁻¹ * O i) * cprod excᶜ fun i => (P.K i)⁻¹ * (H i).op * E i) =
      cprod excᶜ (fun i => (P.push i (H i) (hH i)).op) * (P.outer excᶜ * cprod excᶜ P.Rin) *
        (P.core exc * (cprod exc O * cprod excᶜ E)) := by
  have hz := CutPass.disjoint_zone (P := P)
  have hHs : ∀ i, SupportedOn (P.zone i) (H i).op := fun i => hH i ▸ (H i).supp_op
  have hEz : ∀ i, SupportedOn (P.zone i) (E i) := fun i => (hE i).mono sdiff_subset
  have e1 : (cprod excᶜ fun i => (P.K i)⁻¹ * (H i).op * E i) =
      cprod excᶜ fun i => (P.K i)⁻¹ * ((H i).op * E i) :=
    cprod_congr fun i _ => Matrix.mul_assoc _ _ _
  have e2 : cprod excᶜ (fun i => (H i).op * E i) = cprod excᶜ (fun i => (H i).op) * cprod excᶜ E :=
    cprod_mul (commute_of_supp hz hHs hHs) (commute_of_supp hz hEz hEz) (commute_of_supp hz hHs hEz)
  have c1 : Commute (cprod exc O) (cprod excᶜ fun i => (H i).op) := commute_cprod_cprod fun i hi j hj =>
    commute_of_supp hz hO hHs i j fun e => mem_compl.mp hj (e ▸ hi)
  rw [e1, amp_mul exc hO fun i => (hHs i).mul (hEz i), e2, ← Matrix.mul_assoc (cprod exc O), c1.eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc P.X, ← CutPass.cprod_push hH, CutPass.X_eq exc]
  -- the insides commute with the rest
  have hoff : ∀ i ∈ exc, P.region i ⊆ (excᶜ.biUnion P.N)ᶜ := fun i hi =>
    subset_compl_iff_disjoint_right.mpr ((disjoint_biUnion_right _ _ _).mpr fun j hj =>
      (CutPass.disjoint_region i j fun e => (mem_compl.mp hj) (e ▸ hi)).mono_right
        (CutPass.N_subset_region j))
  have h2 : SupportedOn (excᶜ.biUnion P.N)ᶜ (P.core exc) :=
    ((CutPass.supportedOn_outer exc).mono (biUnion_subset.mpr fun i hi =>
      (CutPass.zone_subset_region i).trans (hoff i hi))).mul
      ((supportedOn_compl_biUnion fun i _ => P.supp_RO i).mul
        (supportedOn_cprod fun i hi => (P.supp_Rin i).mono ((CutPass.N_subset_region i).trans (hoff i hi))))
  have hR : SupportedOn (excᶜ.biUnion P.N) (cprod excᶜ P.Rin) :=
    supportedOn_cprod fun i hi => (P.supp_Rin i).mono (subset_biUnion_of_mem P.N hi)
  have c2 := h2.mul_comm hR disjoint_compl_left
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P.core exc), c2]
  simp only [Matrix.mul_assoc]

/-- The operator off the insides in `pass_eq`. -/
theorem supportedOn_rest (exc : Finset I) {O E : I → Op V q} (hO : ∀ i, SupportedOn (P.zone i) (O i))
    (hE : ∀ i, SupportedOn (P.zone i \ P.N i) (E i)) :
    SupportedOn (excᶜ.biUnion P.N)ᶜ (P.core exc * (cprod exc O * cprod excᶜ E)) := by
  have hoff : ∀ i ∈ exc, P.region i ⊆ (excᶜ.biUnion P.N)ᶜ := fun i hi =>
    subset_compl_iff_disjoint_right.mpr ((disjoint_biUnion_right _ _ _).mpr fun j hj =>
      (CutPass.disjoint_region i j fun e => (mem_compl.mp hj) (e ▸ hi)).mono_right
        (CutPass.N_subset_region j))
  refine (((CutPass.supportedOn_outer exc).mono (biUnion_subset.mpr fun i hi =>
      (CutPass.zone_subset_region i).trans (hoff i hi))).mul
      ((supportedOn_compl_biUnion fun i _ => P.supp_RO i).mul
        (supportedOn_cprod fun i hi =>
          (P.supp_Rin i).mono ((CutPass.N_subset_region i).trans (hoff i hi))))).mul
    ((supportedOn_cprod fun i hi => (hO i).mono ((CutPass.zone_subset_region i).trans (hoff i hi))).mul
      (supportedOn_cprod fun i _ => (hE i).mono ?_))
  refine subset_compl_iff_disjoint_right.mpr ((disjoint_biUnion_right _ _ _).mpr fun j _ => ?_)
  rcases eq_or_ne i j with rfl | hij
  · exact sdiff_disjoint
  · exact (P.disjoint i j hij).mono (sdiff_subset.trans subset_union_left) subset_union_right

end OnePass

end BranchVector

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}

namespace BranchVector

theorem used_subset_inside : opened D exc ⊆ replaced D exc := biUnion_mono fun v _ => D.used_subset v

theorem inside_sdiff_used : replaced D exc \ opened D exc = D.unused exc := by
  ext x
  simp only [replaced, opened, DiskPass.unused, mem_sdiff, mem_biUnion, not_exists, not_and]
  constructor
  · rintro ⟨⟨v, hv, hx⟩, h⟩; exact ⟨v, hv, hx, h v hv⟩
  · rintro ⟨v, hv, hx, h⟩
    refine ⟨⟨v, hv, hx⟩, fun v' _ hx' => ?_⟩
    have hvv : v' = v := by
      by_contra hne
      exact disjoint_left.mp (D.disjoint v' v hne) (mem_union_right _ (D.used_subset v' hx'))
        (mem_union_right _ hx)
    exact h (hvv ▸ hx')

/-- The sites of the amplitude with opened disks. -/
theorem zone_subset_open (v : Vtx n) : D.zone v ⊆ (replaced D exc \ opened D exc)ᶜ := fun x hx => by
  rw [inside_sdiff_used, mem_compl, DiskPass.unused, mem_biUnion]
  rintro ⟨v', -, hx'⟩
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hx'
  rcases eq_or_ne v v' with rfl | hne
  · exact h2 (D.zone_inter_subset v (mem_inter.mpr ⟨hx, h1⟩))
  · exact disjoint_left.mp (D.disjoint v v' hne) (mem_union_left _ hx) (mem_union_right _ h1)

theorem used_subset_open (v : Vtx n) (hv : v ∉ exc) :
    D.used v ⊆ (replaced D exc \ opened D exc)ᶜ := fun x hx => by
  rw [mem_compl, mem_sdiff, not_and_not_right]
  exact fun _ => mem_biUnion.mpr ⟨v, mem_compl.mpr hv, hx⟩

theorem corridor_subset_open (C : CorridorPass D δ₂ Λ₂ c₂ exc ξ) (e : Tested exc) :
    C.cone e ∪ C.N e ⊆ (replaced D exc \ opened D exc)ᶜ := by
  rw [inside_sdiff_used]
  exact subset_compl_iff_disjoint_right.mpr (C.avoid_unused e)

/-- The amplitudes of all opened disks and the ratios at their cuts. -/
def openedDisks (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (exc : Finset (Vtx n)) (ξ : ∀ v, D.Ξ v) : Op (Site L) q :=
  cprod excᶜ (fun v => D.M v (ξ v)) * cprod excᶜ D.g

theorem supportedOn_openedDisks :
    SupportedOn (replaced D exc \ opened D exc)ᶜ (openedDisks D exc ξ) :=
  (supportedOn_cprod fun v hv => (D.supp_M v _).mono (used_subset_open v (mem_compl.mp hv))).mul
    (supportedOn_cprod fun v _ => (D.supp_g v).mono (zone_subset_open v))

/-- **Eqs. (220), (221) for amplitudes**: the outside of the first pass with the opened disks. -/
theorem core_mul_openedDisks (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (exc : Finset (Vtx n)) (ξ : ∀ v, D.Ξ v) :
    D.core exc * openedDisks D exc ξ = cprod excᶜ D.u * (D.outer exc * D.opened exc ξ) := by
  have hd : Disjoint (exc.biUnion D.region) (excᶜ.biUnion D.region) :=
    CutPass.disjoint_biUnion_region disjoint_compl_right
  have hW : SupportedOn (exc.biUnion D.region) (D.outer exc) :=
    (CutPass.supportedOn_outer _).mono (biUnion_mono fun v _ => CutPass.zone_subset_region v)
  have hU : SupportedOn (excᶜ.biUnion D.region) (cprod excᶜ D.u) := supportedOn_cprod fun v hv =>
    (D.supp_u v).mono ((CutPass.zone_subset_region v).trans (subset_biUnion_of_mem D.region hv))
  have hUU : cprod excᶜ D.u * (cprod excᶜ D.u)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem (CutPass.unitary_cprod_u _)
  have c1 := (hU.commute hW hd.symm).eq
  symm
  calc cprod excᶜ D.u * (D.outer exc * D.opened exc ξ)
      = (cprod excᶜ D.u * D.outer exc) * (cprod excᶜ D.u)ᴴ * (D.RO * cprod exc D.Rin) *
          cprod excᶜ (fun v => D.M v (ξ v)) * cprod excᶜ D.g := by
        simp only [DiskPass.opened, Matrix.mul_assoc]
    _ = D.outer exc * (cprod excᶜ D.u * (cprod excᶜ D.u)ᴴ) * (D.RO * cprod exc D.Rin) *
          cprod excᶜ (fun v => D.M v (ξ v)) * cprod excᶜ D.g := by
        rw [c1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hUU, Matrix.mul_one]; simp only [openedDisks, CutPass.core, Matrix.mul_assoc]

end BranchVector

namespace Pattern
variable {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ} (P : Pattern C ζ₁ ζ₂)

/-- The sites that the second pass leaves without a source: the insides of the good corridors and the free
sites of the opened disks. -/
def free : Finset (Site L) := P.exc₂ᶜ.biUnion C.N ∪ D.unused exc

/-- The parts of the source, one for each value of the labelling. -/
def part (Q : Vtx n) : Finset (Site L) := univ.filter (fun x => P.lab (sq x) = Q) \ P.free

theorem mem_part {x : Site L} {Q : Vtx n} : x ∈ P.part Q ↔ P.lab (sq x) = Q ∧ x ∉ P.free := by
  simp only [part, mem_sdiff, mem_filter, mem_univ, true_and]

theorem disjoint_part (Q Q' : Vtx n) (h : Q ≠ Q') : Disjoint (P.part Q) (P.part Q') :=
  disjoint_left.mpr fun _ hx hx' => h ((P.mem_part.mp hx).1.symm.trans (P.mem_part.mp hx').1)

theorem biUnion_part : univ.biUnion P.part = P.freeᶜ := by
  ext x
  rw [mem_biUnion, mem_compl]
  exact ⟨fun ⟨_, _, h⟩ => (P.mem_part.mp h).2, fun h => ⟨_, mem_univ _, P.mem_part.mpr ⟨rfl, h⟩⟩⟩

/-- The source of the second pass with the operators at all places. -/
def source : Op (Site L) q :=
  D.outer exc * (C.core P.exc₂ * (cprod P.exc₂ P.O₂ * cprod P.exc₂ᶜ fun e => P.E₁ e * P.E₂ e)) * cprod exc P.O

theorem notMem_free {x : Site L} {e : Tested exc} (hx : x ∈ C.region e) (he : x ∉ C.N e ∨ e ∈ P.exc₂) :
    x ∉ P.free := by
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨e', he', hx'⟩ := mem_biUnion.mp h
    rcases eq_or_ne e e' with rfl | hee
    · exact he.elim (fun h => h hx') fun h => mem_compl.mp he' h
    · exact disjoint_left.mp (CutPass.disjoint_region e e' hee) hx (CutPass.N_subset_region _ hx')
  · exact disjoint_left.mp (C.avoid_unused e) (union_subset_union_left (C.zone_subset e) hx) h

theorem zone_subset_part {e : Tested exc} (he : e ∈ P.exc₂) : C.zone e ⊆ P.part (P.lab (side1 e.1)) :=
  fun x hx => by
    have hx' := CutPass.zone_subset_region (P := C.toCutPass) e hx
    refine P.mem_part.mpr ⟨?_, P.notMem_free hx' (Or.inr he)⟩
    rcases C.squares e x hx' with h | h
    · rw [h]
    · rw [h, P.lab_exc₂ e he]

theorem disk_zone_subset_part {v : Vtx n} (hv : v ∈ exc) : D.zone v ⊆ P.part (P.lab v) := fun x hx => by
  refine P.mem_part.mpr ⟨P.lab_exc v hv _ (D.squares v x (mem_union_left _ hx)), fun h => ?_⟩
  rcases mem_union.mp h with h | h
  · obtain ⟨e, -, hx'⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (C.avoid_exc e v hv) (mem_union_right _ hx') hx
  · obtain ⟨v', hv', hx'⟩ := mem_biUnion.mp h
    have hne : v ≠ v' := fun e => mem_compl.mp hv' (e ▸ hv)
    exact disjoint_left.mp (D.disjoint v v' hne) (mem_union_left _ hx)
      (mem_union_right _ (mem_sdiff.mp hx').1)

/-- The source is a product over the parts. -/
theorem parts_source : Parts P.part P.source := by
  have hD := P.disjoint_part
  obtain ⟨B, hB, hBeq⟩ := C.components P.exc₂ᶜ P.lab P.lab_exc fun e he => P.lab_exc₂ e (by simpa using he)
  rw [compl_compl] at hBeq
  have hside : ∀ (e : Tested exc) (S : Vtx n), {y ∈ C.zone e \ C.N e | sq y = S} ⊆ P.part (P.lab S) :=
    fun e S y hy => by
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      obtain ⟨hy3, hy4⟩ := mem_sdiff.mp hy1
      exact P.mem_part.mpr ⟨by rw [hy2], P.notMem_free (CutPass.zone_subset_region _ hy3) (Or.inl hy4)⟩
  refine .mul hD (.mul hD (.mul hD ?_ (.cprod hD fun v hv => .of_supportedOn ((D.supp_T v).mono
    (P.disk_zone_subset_part hv)))) (.mul hD (.mul hD (.mul hD ?_ (.cprod hD fun e he => .of_supportedOn
      ((C.supp_T e).mono (P.zone_subset_part he)))) ⟨B, hB, hBeq⟩) (.mul hD (.cprod hD fun e he =>
        .of_supportedOn ((P.supp_O₂ e).mono (P.zone_subset_part he))) (.cprod hD fun e _ => .mul hD
          (.of_supportedOn ((P.supp_E₁ e).mono (hside e _)))
          (.of_supportedOn ((P.supp_E₂ e).mono (hside e _)))))))
    (.cprod hD fun v hv => .of_supportedOn ((P.supp_O v).mono (P.disk_zone_subset_part hv)))
  · rw [conjTranspose_cprod CutPass.comm_u]
    exact .cprod hD fun v hv => .of_supportedOn ((D.supp_u v).conjTranspose.mono (P.disk_zone_subset_part hv))
  · rw [conjTranspose_cprod CutPass.comm_u]
    exact .cprod hD fun e he => .of_supportedOn ((C.supp_u e).conjTranspose.mono (P.zone_subset_part he))

theorem isUnit_outer {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {δ Λ : ℝ} {c : ℕ}
    (P : CutPass V q I δ Λ c) (s : Finset I) : IsUnit (P.outer s) := by
  have h := CutPass.unitary_cprod_u (P := P) s
  exact IsUnit.mul ⟨⟨(cprod s P.u)ᴴ, cprod s P.u, Unitary.star_mul_self_of_mem h,
    Unitary.mul_star_self_of_mem h⟩, rfl⟩ (isUnit_cprod fun i _ => P.isUnit_T i)

theorem isUnit_source : IsUnit P.source :=
  ((isUnit_outer _ _).mul (((isUnit_outer _ _).mul
    (C.isUnit_RO.mul (isUnit_cprod fun e _ => C.isUnit_Rin e))).mul
    ((isUnit_cprod fun e _ => P.isUnit_O₂ e).mul (isUnit_cprod fun e _ =>
      (P.isUnit_E₁ e).mul (P.isUnit_E₂ e))))).mul (isUnit_cprod fun v _ => P.isUnit_O v)

end Pattern

end Pattern

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}

namespace Pattern
variable {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ} (P : Pattern C ζ₁ ζ₂)

theorem supp_E (e : Tested exc) : SupportedOn (C.zone e \ C.N e) (P.E₁ e * P.E₂ e) :=
  ((P.supp_E₁ e).mono (filter_subset _ _)).mul ((P.supp_E₂ e).mono (filter_subset _ _))

theorem corridors_disjoint_exc :
    Disjoint (exc.biUnion D.zone) (univ.biUnion fun e : Tested exc => C.cone e ∪ C.N e) :=
  (disjoint_biUnion_right _ _ _).mpr fun e _ => (disjoint_biUnion_left _ _ _).mpr fun v hv =>
    (C.avoid_exc e v hv).symm

theorem supp_secondPass : SupportedOn (univ.biUnion fun e : Tested exc => C.cone e ∪ C.N e) P.secondPass := by
  have hz : ∀ e, C.zone e ⊆ univ.biUnion fun e : Tested exc => C.cone e ∪ C.N e := fun e =>
    ((C.zone_subset e).trans subset_union_left).trans
      (subset_biUnion_of_mem (fun e : Tested exc => C.cone e ∪ C.N e) (mem_univ e))
  refine (supportedOn_cprod fun e _ => ((C.supp_K e).inv.mono (hz e)).mul ((P.supp_O₂ e).mono (hz e))).mul
    (supportedOn_cprod fun e _ => (((C.supp_K e).inv.mono (hz e)).mul (?_)).mul
      ((P.supp_E e).mono (sdiff_subset.trans (hz e))))
  exact ((P.supp_H₂ e) ▸ (P.H₂ e).supp_op).mono (hz e)

/-- The small changes at the good disks, moved to the output. -/
def diskGate (v : Vtx n) : Gate (Site L) q := D.push v (P.H v) (P.supp_H v)

/-- The small changes at the good corridors, moved to the output. -/
def corridorGate (e : Tested exc) : Gate (Site L) q := C.push e (P.H₂ e) (P.supp_H₂ e)

omit [NeZero L] [NeZero q] [NeZero n] in
/-- The order of the factors in `opened_eq`. -/
theorem opened_algebra {V : Type*} [Fintype V] [DecidableEq V] {core O M S u W A G T : Op V q}
    (h1 : core * M = u * (W * A)) (h2 : O * M = M * O) (h3 : O * S = S * O) (h4 : A * S = G * T)
    (h5 : W * G = G * W) : core * O * (M * S) = u * G * (W * T * O) := by
  calc core * O * (M * S) = core * (O * M) * S := by simp only [Matrix.mul_assoc]
    _ = core * M * (O * S) := by rw [h2]; simp only [Matrix.mul_assoc]
    _ = u * (W * (A * S)) * O := by rw [h1, h3]; simp only [Matrix.mul_assoc]
    _ = u * (W * G) * T * O := by rw [h4]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h5]; simp only [Matrix.mul_assoc]

/-- The operator on the opened amplitude. -/
theorem opened_eq : D.core exc * cprod exc P.O * (openedDisks D exc ξ * P.secondPass) =
    cprod excᶜ D.u * (cprod P.exc₂ᶜ (fun e => (P.corridorGate e).op) *
      (C.outer P.exc₂ᶜ * cprod P.exc₂ᶜ C.Rin)) * P.source := by
  have e2 := pass_eq (P := C.toCutPass) P.exc₂ P.supp_O₂ P.supp_H₂ P.supp_E
  -- the exceptional disks commute with the opened ones and with the secondOn pass
  have hOz : SupportedOn (exc.biUnion D.zone) (cprod exc P.O) :=
    supportedOn_cprod fun v hv => (P.supp_O v).mono (subset_biUnion_of_mem D.zone hv)
  have hOr : SupportedOn (exc.biUnion D.region) (cprod exc P.O) :=
    hOz.mono (biUnion_mono fun v _ => CutPass.zone_subset_region v)
  have hMG : SupportedOn (excᶜ.biUnion D.region) (openedDisks D exc ξ) :=
    (supportedOn_cprod fun v hv => (D.supp_M v _).mono (((D.used_subset v).trans
      (CutPass.N_subset_region v)).trans (subset_biUnion_of_mem D.region hv))).mul
      (supportedOn_cprod fun v hv => (D.supp_g v).mono ((CutPass.zone_subset_region v).trans
        (subset_biUnion_of_mem D.region hv)))
  have c1 := hOr.mul_comm hMG (CutPass.disjoint_biUnion_region disjoint_compl_right)
  have c2 := hOz.mul_comm P.supp_secondPass corridors_disjoint_exc
  have hins : SupportedOn (univ.biUnion fun e : Tested exc => C.cone e ∪ C.N e)
      (cprod P.exc₂ᶜ (fun e => (P.corridorGate e).op) * (C.outer P.exc₂ᶜ * cprod P.exc₂ᶜ C.Rin)) := by
    have hs : ∀ e, C.cone e ∪ C.N e ⊆ univ.biUnion fun e : Tested exc => C.cone e ∪ C.N e := fun e =>
      subset_biUnion_of_mem (fun e : Tested exc => C.cone e ∪ C.N e) (mem_univ e)
    refine (supportedOn_cprod fun e _ => (P.corridorGate e).supp_op.mono (subset_union_left.trans (hs e))).mul
      (((CutPass.supportedOn_outer _).mono (biUnion_subset.mpr fun e _ =>
        ((C.zone_subset e).trans subset_union_left).trans (hs e))).mul
        (supportedOn_cprod fun e _ => (C.supp_Rin e).mono (subset_union_right.trans (hs e))))
  have c3 := (CutPass.supportedOn_outer (P := D.toCutPass) exc).mul_comm hins corridors_disjoint_exc
  have h1 := core_mul_openedDisks D exc ξ
  rw [← C.A_eq] at h1
  exact opened_algebra h1 c1 c2 e2 c3

/-- The part of the first pass off the insides of the good disks. There the rows are physical sites. -/
theorem outside_eq (B : Op (Site L) q) (hB : SupportedOn (replaced D exc)ᶜ B) (T : Op (Site L) q)
    (Y : Op (Spins L) q) :
    (extendOp phys B : Op (Spins L) q) * ((pair phys copy (replaced D exc) : Op (Spins L) q) *
      (extendOp (rows (opened D exc)) T * Y)) =
    (pair phys copy (replaced D exc) : Op (Spins L) q) *
      (extendOp (rows (opened D exc)) (B * T) * Y) := by
  have e3 : (extendOp phys B : Op (Spins L) q) = extendOp (rows (opened D exc)) B :=
    extendOp_congr (fun x hx => (rows_of_notMem fun h => mem_compl.mp hx (used_subset_inside h)).symm) hB
  have c1 := (supportedOn_extendOp phys hB).mul_comm
    (supportedOn_pair (ι := phys) (κ := copy) (Z := replaced D exc) (q := q)) (by
      refine disjoint_left.mpr fun y hy hy' => ?_
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      obtain ⟨x', hx', h | h⟩ := mem_both.mp hy'
      · exact mem_compl.mp hx (Sum.inl.inj h ▸ hx')
      · exact phys_ne_copy x x' h.symm)
  rw [← Matrix.mul_assoc, c1, e3, map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y]

/-- The first pass at the pattern. -/
theorem firstPass_eq : D.A * P.firstPass = cprod excᶜ (fun v => (P.diskGate v).op) *
    (D.outer excᶜ * cprod excᶜ D.Rin) * (D.core exc * cprod exc P.O) := by
  have h := pass_eq (P := D.toCutPass) exc (E := fun _ => 1) P.supp_O P.supp_H fun _ => SupportedOn.one _
  simp only [Matrix.mul_one, cprod_one] at h
  exact h

theorem supp_outside : SupportedOn (replaced D exc)ᶜ (D.core exc * cprod exc P.O) := by
  have h := supportedOn_rest (P := D.toCutPass) exc (E := fun _ => 1) P.supp_O fun _ => SupportedOn.one _
  rwa [cprod_one, Matrix.mul_one] at h

omit [NeZero n] in
/-- The order of the factors in `vector_eq`. -/
theorem vec_order {U R : Finset (Site L)} {A F G B M S : Op (Site L) q} {Y : Op (Spins L) q}
    (hUR : U ⊆ R) (hM : SupportedOn (R \ U)ᶜ M) (hS : SupportedOn (R \ U)ᶜ S) (h1 : A * F = G * B)
    (h2 : (extendOp phys B : Op (Spins L) q) * ((pair phys copy R : Op (Spins L) q) *
      (extendOp (rows U) (M * S) * (pair (rows U) (cols U) (R \ U)ᶜ : Op (Spins L) q))) = Y) :
    asVector (A * (F * replace U R M) * extendOp (secondOn U) S) =
      (extendOp phys G * Y) *ᵥ Pi.single 0 1 := by
  have e4 : A * (F * replace U R M) * extendOp (secondOn U) S =
      (A * F) * (replace U R M * extendOp (secondOn U) S) := by simp only [Matrix.mul_assoc]
  rw [e4, asVector_mul_left, asVector_replace_mul hUR hM hS, mulVec_mulVec, h1, ← h2]
  congr 1
  change (extendOp phys (G * B) : Op (Spins L) q) * _ = _
  rw [map_mul, Matrix.mul_assoc]

/-- **The branch vector as an ordered product**: the changes and the insertion of the good disks, on the pairs
of their insides, and then the opened amplitude on the pairs of its rows and columns. -/
theorem vector_eq : P.vector = (extendOp phys (cprod excᶜ (fun v => (P.diskGate v).op) *
      (D.outer excᶜ * cprod excᶜ D.Rin)) * ((pair phys copy (replaced D exc) : Op (Spins L) q) *
      (extendOp (rows (opened D exc)) (cprod excᶜ D.u * (cprod P.exc₂ᶜ (fun e => (P.corridorGate e).op) *
        (C.outer P.exc₂ᶜ * cprod P.exc₂ᶜ C.Rin)) * P.source) *
        (pair (rows (opened D exc)) (cols (opened D exc)) (replaced D exc \ opened D exc)ᶜ :
          Op (Spins L) q)))) *ᵥ Pi.single 0 1 := by
  have hS : SupportedOn (replaced D exc \ opened D exc)ᶜ P.secondPass :=
    P.supp_secondPass.mono (biUnion_subset.mpr fun e _ => corridor_subset_open C e)
  have h : P.vector = asVector (D.A * (P.firstPass * replace (opened D exc) (replaced D exc)
      (openedDisks D exc ξ)) * extendOp (secondOn (opened D exc)) P.secondPass) := rfl
  rw [h]
  refine vec_order used_subset_inside supportedOn_openedDisks hS P.firstPass_eq ?_
  rw [outside_eq _ P.supp_outside, P.opened_eq]

end Pattern

end Pattern

namespace BranchVector

section Order
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

/-- Blank spins stay blank. -/
theorem blank_mulVec (Y : Finset W) : (Insertion.blank Y 0 : Op W q) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  rw [mulVec_single_one]
  ext i
  rw [col_apply, Insertion.blank_apply, Pi.single_apply]
  exact if_congr ⟨fun h => h.1, fun h => ⟨h, fun x _ => by rw [h]⟩⟩ rfl rfl

/-- The order of the factors of the branch vector: three rows of insertions and sources, each on its own blank
spins, with the changes and rotations between them. -/
theorem layers_order {F₁ I₁ p₁ u F₂ I₂ T p₂ p₀ g₁ k₁ g₂ k₂ g₀ k₀ : Op W q} {t₁ t₂ t₀ : ℂ}
    (h₁ : I₁ * p₁ = t₁ • (g₁ * k₁)) (h₂ : I₂ * p₂ = t₂ • (g₂ * k₂)) (h₀ : T * p₀ = t₀ • (g₀ * k₀))
    (c₁ : T * p₂ = p₂ * T) (c₂ : k₂ * g₀ = g₀ * k₂) (c₃ : k₁ * (u * (F₂ * (g₂ * g₀))) =
      u * (F₂ * (g₂ * g₀)) * k₁) {e : Word W q → ℂ} (e₁ : k₁ *ᵥ e = e) (e₂ : k₂ *ᵥ e = e) (e₀ : k₀ *ᵥ e = e) :
    (F₁ * I₁ * (p₁ * (u * (F₂ * I₂) * T * (p₂ * p₀)))) *ᵥ e =
      (t₁ * t₂ * t₀) • ((F₁ * (g₁ * (u * (F₂ * (g₂ * g₀))))) *ᵥ e) := by
  have h : F₁ * I₁ * (p₁ * (u * (F₂ * I₂) * T * (p₂ * p₀))) =
      (t₁ * t₂ * t₀) • (F₁ * (g₁ * (u * (F₂ * (g₂ * g₀)))) * (k₁ * (k₂ * k₀))) := by
    calc F₁ * I₁ * (p₁ * (u * (F₂ * I₂) * T * (p₂ * p₀)))
        = F₁ * (I₁ * p₁) * (u * (F₂ * (I₂ * (T * p₂) * p₀))) := by simp only [Matrix.mul_assoc]
      _ = F₁ * (I₁ * p₁) * (u * (F₂ * ((I₂ * p₂) * (T * p₀)))) := by
          rw [c₁]; simp only [Matrix.mul_assoc]
      _ = (t₁ * t₂ * t₀) • (F₁ * (g₁ * k₁) * (u * (F₂ * (g₂ * (k₂ * g₀) * k₀)))) := by
          rw [h₁, h₂, h₀]
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          congr 1; ring
      _ = (t₁ * t₂ * t₀) • (F₁ * g₁ * (k₁ * (u * (F₂ * (g₂ * g₀)))) * (k₂ * k₀)) := by
          rw [c₂]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [c₃]; simp only [Matrix.mul_assoc]
  have hk : (k₁ * (k₂ * k₀)) *ᵥ e = e := by rw [← mulVec_mulVec, ← mulVec_mulVec, e₀, e₂, e₁]
  rw [h, smul_mulVec]
  congr 1
  exact (mulVec_mulVec _ _ _).symm.trans (by rw [hk])

end Order

end BranchVector

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}

namespace Pattern
variable {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ} (P : Pattern C ζ₁ ζ₂)

/-- The cut rotation at a disk as a gate. -/
def rotation (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (v : Vtx n) : Gate (Site L) q :=
  Gate.ofUnitary (D.zone v) (D.u v) (D.supp_u v) (D.unitary_u v)

/-- The layers of a branch, the last one first. -/
def layers (b₁ w₁ : Vtx n → Gate (Spins L) q) (b₂ w₂ : Tested exc → Gate (Spins L) q)
    (w₀ : Vtx n → Gate (Spins L) q) : List (List (Gate (Spins L) q)) :=
  colorLayers D.color excᶜ (fun v => extendGate phys (P.diskGate v)) ++
    ([excᶜ.toList.map b₁, excᶜ.toList.map w₁, excᶜ.toList.map fun v => extendGate (rows (opened D exc))
      (rotation D v)] ++ (colorLayers C.color P.exc₂ᶜ (fun e => extendGate (rows (opened D exc))
        (P.corridorGate e)) ++
      [P.exc₂ᶜ.toList.map b₂, P.exc₂ᶜ.toList.map w₂, (univ : Finset (Vtx n)).toList.map w₀]))

theorem length_layers (b₁ w₁ : Vtx n → Gate (Spins L) q) (b₂ w₂ : Tested exc → Gate (Spins L) q)
    (w₀ : Vtx n → Gate (Spins L) q) : (P.layers b₁ w₁ b₂ w₂ w₀).length = c₁ + c₂ + 6 := by
  simp only [layers, List.length_append, length_colorLayers, List.length_cons, List.length_nil]
  omega

/-- The transported changes of one pass commute. -/
theorem commute_push {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {δ Λ : ℝ} {c : ℕ}
    {P : CutPass V q I δ Λ c} {F : I → Gate V q} (hF : ∀ i, (F i).supp = P.zone i) (i j : I) (h : i ≠ j) :
    Commute (P.push i (F i) (hF i)).op (P.push j (F j) (hF j)).op := by
  have h1 : (F i).op * (F j).op = (F j).op * (F i).op := (F i).supp_op.mul_comm (F j).supp_op (by
    rw [hF, hF]; exact CutPass.disjoint_zone i j h)
  change P.X * (F i).op * P.X⁻¹ * (P.X * (F j).op * P.X⁻¹) = P.X * (F j).op * P.X⁻¹ * (P.X * (F i).op * P.X⁻¹)
  rw [CutPass.conj_mul_conj, CutPass.conj_mul_conj, h1]

end Pattern

end Pattern

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}

namespace Pattern
variable {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ} (P : Pattern C ζ₁ ζ₂)

theorem free_compl_subset : P.freeᶜ ⊆ (replaced D exc \ opened D exc)ᶜ := by
  rw [inside_sdiff_used]
  exact compl_subset_compl.mpr subset_union_right

/-- The sites of the opened amplitude are the insides of the good corridors and the sites of the source. -/
theorem open_eq : (replaced D exc \ opened D exc)ᶜ = P.exc₂ᶜ.biUnion C.N ∪ P.freeᶜ := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (biUnion_subset.mpr fun e _ =>
    subset_union_right.trans (corridor_subset_open C e)) P.free_compl_subset)
  rw [inside_sdiff_used, mem_compl] at hx
  by_cases h : x ∈ P.exc₂ᶜ.biUnion C.N
  · exact mem_union_left _ h
  · refine mem_union_right _ (mem_compl.mpr fun h' => ?_)
    exact (mem_union.mp h').elim h hx

theorem disjoint_corridors_free : Disjoint (P.exc₂ᶜ.biUnion C.N) P.freeᶜ :=
  disjoint_compl_right.mono_left subset_union_left

theorem gprod_layers (b₁ w₁ : Vtx n → Gate (Spins L) q) (b₂ w₂ : Tested exc → Gate (Spins L) q)
    (w₀ : Vtx n → Gate (Spins L) q) : gprod (P.layers b₁ w₁ b₂ w₂ w₀).flatten =
      extendOp phys (cprod excᶜ fun v => (P.diskGate v).op) *
        (gprod (excᶜ.toList.map b₁) * gprod (excᶜ.toList.map w₁) *
          (extendOp (rows (opened D exc)) (cprod excᶜ D.u) *
            (extendOp (rows (opened D exc)) (cprod P.exc₂ᶜ fun e => (P.corridorGate e).op) *
              (gprod (P.exc₂ᶜ.toList.map b₂) * gprod (P.exc₂ᶜ.toList.map w₂) *
                gprod ((univ : Finset (Vtx n)).toList.map w₀))))) := by
  have hc₁ : ∀ v v', v ≠ v' → Commute (extendGate phys (P.diskGate v)).op
      (extendGate (W := Spins L) phys (P.diskGate v')).op := fun v v' h => by
    have h1 := (commute_push (P := D.toCutPass) P.supp_H v v' h).eq
    change extendOp phys _ * extendOp phys _ = extendOp phys _ * extendOp phys _
    rw [← map_mul, ← map_mul]
    exact congrArg _ h1
  have hc₂ : ∀ e e', e ≠ e' → Commute (extendGate (rows (opened D exc)) (P.corridorGate e)).op
      (extendGate (rows (opened D exc)) (P.corridorGate e')).op := fun e e' h => by
    have h1 := (commute_push (P := C.toCutPass) P.supp_H₂ e e' h).eq
    change extendOp _ _ * extendOp _ _ = extendOp _ _ * extendOp _ _
    rw [← map_mul, ← map_mul]
    exact congrArg _ h1
  have e₁ : gprod (excᶜ.toList.map fun v => extendGate (rows (opened D exc)) (rotation D v)) =
      extendOp (rows (opened D exc)) (cprod excᶜ D.u) := by
    rw [gprod_toList, extendOp_cprod]; rfl
  have e₂ : gprod (colorLayers D.color excᶜ fun v => extendGate phys (P.diskGate v)).flatten =
      extendOp (phys (L := L)) (cprod excᶜ fun v => (P.diskGate v).op) := by
    rw [gprod_colorLayers _ _ _ hc₁, extendOp_cprod]; rfl
  have e₃ : gprod (colorLayers C.color P.exc₂ᶜ fun e => extendGate (rows (opened D exc))
      (P.corridorGate e)).flatten =
      extendOp (rows (opened D exc)) (cprod P.exc₂ᶜ fun e => (P.corridorGate e).op) := by
    rw [gprod_colorLayers _ _ _ hc₂, extendOp_cprod]; rfl
  rw [layers]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, gprod_append]
  rw [e₁, e₂, e₃]
  simp only [Matrix.mul_assoc]

/-- The factors of the source are invertible. -/
theorem isUnit_factor {I : Type*} [Fintype I] {f : I → Op (Site L) q} (h : IsUnit (cprod univ f)) (i : I) :
    IsUnit (f i) := by
  rw [isUnit_iff_isUnit_det, cprod, ← coe_detMonoidHom, map_list_prod, List.map_map] at h
  rw [isUnit_iff_isUnit_det]
  refine isUnit_iff_ne_zero.mpr fun h0 => h.ne_zero (List.prod_eq_zero ?_)
  exact List.mem_map.mpr ⟨i, mem_toList.mpr (mem_univ i), h0⟩

end Pattern

end Pattern

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}

namespace Pattern
variable {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ} (P : Pattern C ζ₁ ζ₂)

/-- The spins at a set of sites have the distances of these sites. -/
theorem dist_both {ι κ : Site L ↪ Spins L} (hι : ∀ x, Spins.pos (ι x) = x) (hκ : ∀ x, Spins.pos (κ x) = x)
    {Z : Finset (Site L)} (hZ : DiamLE Z ρ) : ∀ x ∈ both ι κ Z, ∀ y ∈ both ι κ Z,
      Site.dist (Spins.pos x) (Spins.pos y) ≤ ρ := by
  have h : ∀ {y}, y ∈ both ι κ Z → Spins.pos y ∈ Z := fun {y} hy => by
    obtain ⟨x, hx, rfl | rfl⟩ := mem_both.mp hy
    · rwa [hι]
    · rwa [hκ]
  exact fun x hx y hy => hZ _ (h hx) _ (h hy)

theorem dist_map {ι : Site L ↪ Spins L} (hι : ∀ x, Spins.pos (ι x) = x) {Z : Finset (Site L)}
    (hZ : DiamLE Z ρ) : ∀ x ∈ Z.map ι, ∀ y ∈ Z.map ι, Site.dist (Spins.pos x) (Spins.pos y) ≤ ρ := by
  have h : ∀ {y}, y ∈ Z.map ι → Spins.pos y ∈ Z := fun {y} hy => by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    rwa [hι]
  exact fun x hx y hy => hZ _ (h hx) _ (h hy)

/-- **The branch vector is prepared by local gates.** The branch of a label pattern is a positive number times
at most `c₁ + c₂ + 6` layers of gates applied to the blank word of all spins. In every layer the supports are
disjoint and have diameter at most `ρ`. Every gate is unitary or a small change of size at most `η'`. -/
theorem exists_layers {η' : ℝ} (hr₁ : ∀ v, DiamLE (D.region v) ρ) (hr₂ : ∀ e, DiamLE (C.region e) ρ)
    (hη : 6 * η ≤ η') (hζ₁ : ζ₁ * Real.exp Λ₁ ≤ η') (hζ₂ : ζ₂ * Real.exp Λ₂ ≤ η') :
    ∃ (c : ℝ) (Bs : List (List (Gate (Spins L) q))), 0 < c ∧ Bs.length ≤ c₁ + c₂ + 6 ∧
      (∀ l ∈ Bs, DisjointLayer l ∧ ∀ g ∈ l,
        (∀ x ∈ g.supp, ∀ y ∈ g.supp, Site.dist (Spins.pos x) (Spins.pos y) ≤ ρ) ∧
          (g.IsUnitary ∨ g.size ≤ η')) ∧
      P.vector = (c : ℂ) • (gprod Bs.flatten *ᵥ Pi.single 0 1) := by
  set U := opened D exc with hU
  -- the two rows of insertions and the row of sources
  obtain ⟨τ₁, b₁, w₁, hτ₁, h₁, e₁⟩ := exists_insertion_row (ι := phys) (κ := copy) (P := D.toCutPass)
    (q := q) phys_ne_copy D.fresh excᶜ
  obtain ⟨τ₂, b₂, w₂, hτ₂, h₂, e₂⟩ := exists_insertion_row (ι := rows U) (κ := cols U) (P := C.toCutPass)
    (q := q) rows_ne_cols C.fresh P.exc₂ᶜ
  obtain ⟨f, hf, hfeq⟩ := P.parts_source
  obtain ⟨τ₀, w₀, hτ₀, h₀, e₀⟩ := exists_source_row (ι := rows U) (κ := cols U) (q := q) rows_ne_cols
    P.disjoint_part hf (isUnit_factor (hfeq ▸ P.isUnit_source))
  rw [← hfeq, P.biUnion_part] at e₀
  refine ⟨τ₁ * τ₂ * τ₀, P.layers b₁ w₁ b₂ w₂ w₀, mul_pos (mul_pos hτ₁ hτ₂) hτ₀,
    (P.length_layers ..).le, ?_, ?_⟩
  · -- the layers
    intro l hl
    have hs₁ : ∀ v v', v ≠ v' → Disjoint (both phys copy (D.region v)) (both phys copy (D.region v')) :=
      disjoint_both_family phys_ne_copy (CutPass.disjoint_region (P := D.toCutPass))
    have hs₂ : ∀ e e', e ≠ e' → Disjoint (both (rows U) (cols U) (C.region e))
        (both (rows U) (cols U) (C.region e')) :=
      disjoint_both_family rows_ne_cols (CutPass.disjoint_region (P := C.toCutPass))
    have hs₀ := disjoint_both_family (ι := rows U) (κ := cols U) rows_ne_cols P.disjoint_part
    have hd₁ := fun v => dist_both (ι := phys) (κ := copy) (fun _ => rfl) (fun _ => rfl) (hr₁ v)
    have hd₂ := fun e => dist_both (ι := rows U) (κ := cols U) pos_rows pos_cols (hr₂ e)
    have hd₀ : ∀ Q, DiamLE (P.part Q) ρ := fun Q x hx y hy =>
      P.lab_diam x y ((P.mem_part.mp hx).1.trans (P.mem_part.mp hy).1.symm)
    simp only [layers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with hl | (rfl | rfl | rfl) | hl | rfl | rfl | rfl
    · -- the changes at the good disks
      obtain ⟨h1, h2⟩ := mem_colorLayers hl fun v v' h hc =>
        (disjoint_map phys).mpr (D.cone_disjoint v v' h hc)
      refine ⟨h1, fun g hg => ?_⟩
      obtain ⟨v, -, rfl⟩ := h2 g hg
      refine ⟨dist_map (fun _ => rfl) (D.diam_cone v), Or.inr ?_⟩
      rw [size_extendGate]
      exact ((CutPass.size_push_le (P := D.toCutPass) v _ (P.supp_H v)).trans
        (mul_le_mul_of_nonneg_right (P.size_H v) (Real.exp_pos _).le)).trans hζ₁
    · refine ⟨disjointLayer_toList fun v v' h => ?_, fun g hg => ?_⟩
      · rw [(h₁ v).1, (h₁ v').1]; exact hs₁ v v' h
      · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hg
        rw [(h₁ v).1]
        exact ⟨hd₁ v, Or.inr ((h₁ v).2.2.2.trans hη)⟩
    · refine ⟨disjointLayer_toList fun v v' h => ?_, fun g hg => ?_⟩
      · rw [(h₁ v).2.1, (h₁ v').2.1]; exact hs₁ v v' h
      · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hg
        rw [(h₁ v).2.1]
        exact ⟨hd₁ v, Or.inl (h₁ v).2.2.1⟩
    · -- the rotations at the good disks
      refine ⟨disjointLayer_toList fun v v' h => (disjoint_map _).mpr
        (CutPass.disjoint_zone (P := D.toCutPass) v v' h), fun g hg => ?_⟩
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hg
      exact ⟨dist_map pos_rows fun x hx y hy => hr₁ v x (CutPass.zone_subset_region v hx) y
        (CutPass.zone_subset_region v hy), Or.inl (isUnitary_extendGate (Gate.isUnitary_ofUnitary ..))⟩
    · -- the changes at the good corridors
      obtain ⟨h1, h2⟩ := mem_colorLayers hl fun e e' h hc =>
        (disjoint_map _).mpr (C.cone_disjoint e e' h hc)
      refine ⟨h1, fun g hg => ?_⟩
      obtain ⟨e, -, rfl⟩ := h2 g hg
      refine ⟨dist_map pos_rows (C.diam_cone e), Or.inr ?_⟩
      rw [size_extendGate]
      exact ((CutPass.size_push_le (P := C.toCutPass) e _ (P.supp_H₂ e)).trans
        (mul_le_mul_of_nonneg_right (P.size_H₂ e) (Real.exp_pos _).le)).trans hζ₂
    · refine ⟨disjointLayer_toList fun e e' h => ?_, fun g hg => ?_⟩
      · rw [(h₂ e).1, (h₂ e').1]; exact hs₂ e e' h
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
        rw [(h₂ e).1]
        exact ⟨hd₂ e, Or.inr ((h₂ e).2.2.2.trans hη)⟩
    · refine ⟨disjointLayer_toList fun e e' h => ?_, fun g hg => ?_⟩
      · rw [(h₂ e).2.1, (h₂ e').2.1]; exact hs₂ e e' h
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
        rw [(h₂ e).2.1]
        exact ⟨hd₂ e, Or.inl (h₂ e).2.2.1⟩
    · refine ⟨disjointLayer_toList fun Q Q' h => ?_, fun g hg => ?_⟩
      · rw [(h₀ Q).1, (h₀ Q').1]; exact hs₀ Q Q' h
      · obtain ⟨Q, -, rfl⟩ := List.mem_map.mp hg
        rw [(h₀ Q).1]
        exact ⟨dist_both pos_rows pos_cols (hd₀ Q), Or.inl (h₀ Q).2⟩
  · -- the vector
    have hopen : ∀ {Z : Finset (Site L)}, Z ⊆ (replaced D exc \ U)ᶜ →
        Disjoint (both phys copy (replaced D exc)) (both (rows U) (cols U) Z) := fun hZ =>
      disjoint_inside_opened.mono_right (both_mono hZ)
    have hg₀ : SupportedOn (both (rows U) (cols U) P.freeᶜ)
        (gprod ((univ : Finset (Vtx n)).toList.map w₀)) := by
      refine supportedOn_gprod fun g hg => ?_
      obtain ⟨Q, -, rfl⟩ := List.mem_map.mp hg
      rw [(h₀ Q).1]
      exact both_mono (P.biUnion_part ▸ subset_biUnion_of_mem P.part (mem_univ Q))
    have hreg : ∀ e, C.region e ⊆ (replaced D exc \ U)ᶜ := fun e =>
      (union_subset_union_left (C.zone_subset e)).trans (corridor_subset_open C e)
    have hg₂ : SupportedOn (both (rows U) (cols U) (replaced D exc \ U)ᶜ)
        (gprod (P.exc₂ᶜ.toList.map b₂) * gprod (P.exc₂ᶜ.toList.map w₂)) := by
      refine (supportedOn_gprod fun g hg => ?_).mul (supportedOn_gprod fun g hg => ?_)
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
        rw [(h₂ e).1]; exact both_mono (hreg e)
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
        rw [(h₂ e).2.1]; exact both_mono (hreg e)
    have hsrc : SupportedOn P.freeᶜ P.source := by
      rw [hfeq]
      exact supportedOn_cprod fun Q _ =>
        (hf Q).mono (P.biUnion_part ▸ subset_biUnion_of_mem P.part (mem_univ Q))
    rw [P.vector_eq, P.gprod_layers, P.open_eq, pair_union rows_ne_cols P.disjoint_corridors_free]
    rw [map_mul (extendOp phys) (cprod excᶜ fun v => (P.diskGate v).op),
      map_mul (extendOp (rows U)) _ P.source,
      map_mul (extendOp (rows U)) (cprod excᶜ D.u), map_mul (extendOp (rows U)) (cprod P.exc₂ᶜ _)]
    push_cast
    refine layers_order e₁ e₂ e₀ ?_ ?_ ?_ (blank_mulVec _) (blank_mulVec _) (blank_mulVec _)
    · exact (supportedOn_extend_both hsrc).mul_comm supportedOn_pair
        (disjoint_both rows_ne_cols P.disjoint_corridors_free.symm)
    · exact (Insertion.supportedOn_blank _ 0).mul_comm hg₀
        (disjoint_both rows_ne_cols P.disjoint_corridors_free)
    · refine (Insertion.supportedOn_blank _ 0).mul_comm (.mul (Z := both (rows U) (cols U)
        (replaced D exc \ U)ᶜ) (supportedOn_extend_both ?_) (.mul (supportedOn_extend_both ?_) (.mul hg₂
          (hg₀.mono (both_mono P.free_compl_subset))))) (hopen Subset.rfl)
      · exact supportedOn_cprod fun v _ => (D.supp_u v).mono (zone_subset_open v)
      · exact supportedOn_cprod fun e _ => (P.corridorGate e).supp_op.mono
          (subset_union_left.trans (corridor_subset_open C e))

/-- **The branch with the thermal corrections.** A list of gates on the physical sites, to the left of the
matrix of the branch, is a list of the same gates on all spins. -/
theorem vector_gprod_mul (Ts : List (Gate (Site L) q)) :
    asVector (gprod Ts * P.matrix) = gprod (Ts.map (extendGate phys)) *ᵥ P.vector := by
  have h : ∀ l : List (Gate (Site L) q), (gprod (l.map (extendGate phys)) : Op (Spins L) q) =
      extendOp phys (gprod l) := fun l => by
    rw [gprod, gprod, map_list_prod, List.map_map, List.map_map]; rfl
  rw [asVector_mul_left, h]
  rfl

end Pattern

end Pattern

/-- Every site carries four spins. -/
theorem Spins.card_pos {L : ℕ} [NeZero L] (x : Site L) : #{y : Spins L | y.pos = x} = 4 := by
  have h : ({y : Spins L | y.pos = x} : Finset (Spins L)) =
      insert (Sum.inl x) ((univ : Finset (Fin 3)).image fun a => Sum.inr (x, a)) := by
    ext y
    rcases y with z | ⟨z, a⟩
    · simp [Spins.pos]
    · simp [Spins.pos, eq_comm]
  rw [h, card_insert_of_notMem (by simp), card_image_of_injective _ fun a b h => by simpa using h]
  rfl

section Corrections
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q]

/-- Corrections on the physical sites as corrections on all spins. -/
def liftCorrections (Ts : List (ℕ × List (Gate (Site L) q))) : List (ℕ × List (Gate (Spins L) q)) :=
  Ts.map fun p => (p.1, p.2.map (extendGate phys))

omit [NeZero q] in
theorem flatten_liftCorrections (Ts : List (ℕ × List (Gate (Site L) q))) :
    ((liftCorrections Ts).map Prod.snd).flatten = (Ts.map Prod.snd).flatten.map (extendGate phys) := by
  rw [liftCorrections, List.map_map, List.map_flatten, List.map_map]
  rfl

theorem preparationList_liftCorrections {K M s : ℕ} {c : ℝ} {Ts : List (ℕ × List (Gate (Site L) q))}
    (h : PreparationList Site.dist K M s c Ts) :
    PreparationList (posDist Spins.pos) K M s c (liftCorrections Ts) where
  disjoint p hp := by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    exact List.pairwise_map.mpr ((h.disjoint p hp').imp fun hd => (disjoint_map phys).mpr hd)
  le_len p hp := by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    exact h.le_len p hp'
  diam p hp g hg x hx y hy := by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
    exact h.diam p hp' g hg' x hx' y hy'
  sorted := List.pairwise_map.mpr h.sorted
  sum_len r hr := by
    have e : (liftCorrections Ts).map Prod.fst = Ts.map Prod.fst := by
      rw [liftCorrections, List.map_map]; rfl
    rw [e]
    exact h.sum_len r hr
  gates p hp g hg := by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hg
    rw [size_extendGate]
    exact (h.gates p hp' g hg').imp (fun h1 => ⟨h1.1, isUnitary_extendGate h1.2⟩) id

end Corrections

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}
  {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ}

/-- **The branches of the full amplitude satisfy the hypotheses of Lemma 4.** The thermal corrections `Ts` act
on the physical sites after the branch of a label pattern. Together with the layers of the branch they form a
`BranchList`, and the vector is a positive number times the product of all gates applied to blank spins. -/
theorem Pattern.exists_branchList (P : Pattern C ζ₁ ζ₂) {η' : ℝ} (hr₁ : ∀ v, DiamLE (D.region v) ρ)
    (hr₂ : ∀ e, DiamLE (C.region e) ρ) (hη : 6 * η ≤ η') (hζ₁ : ζ₁ * Real.exp Λ₁ ≤ η')
    (hζ₂ : ζ₂ * Real.exp Λ₂ ≤ η') {K M s : ℕ} {c : ℝ} {Ts : List (ℕ × List (Gate (Site L) q))}
    (hT : PreparationList Site.dist K M s c Ts)
    (hw : ∀ p ∈ Ts, ∀ g ∈ p.2, g.size ≤ Real.exp (-(c * (p.1 * Real.log p.1)))) :
    ∃ (a : ℝ) (Bs : List (List (Gate (Spins L) q))), 0 < a ∧
      BranchList (posDist Spins.pos) K M (c₁ + c₂ + 6) s ρ c η' (liftCorrections Ts) Bs ∧
      asVector (gprod (Ts.map Prod.snd).flatten * P.matrix) =
        (a : ℂ) • (gprod (branchGates (liftCorrections Ts) Bs) *ᵥ Pi.single 0 1) := by
  obtain ⟨a, Bs, ha, hlen, hBs, hv⟩ := P.exists_layers hr₁ hr₂ hη hζ₁ hζ₂
  refine ⟨a, Bs, ha, ⟨preparationList_liftCorrections hT, fun p hp g hg => ?_, hlen, fun l hl => (hBs l hl).1,
    fun l hl g hg => ((hBs l hl).2 g hg).1, fun l hl g hg => ((hBs l hl).2 g hg).2⟩, ?_⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hg
    rw [size_extendGate]
    exact hw p hp' g hg'
  · rw [P.vector_gprod_mul, hv, branchGates, gprod_append, flatten_liftCorrections, mulVec_smul,
      mulVec_mulVec]

end Pattern

end LocalExpectations
