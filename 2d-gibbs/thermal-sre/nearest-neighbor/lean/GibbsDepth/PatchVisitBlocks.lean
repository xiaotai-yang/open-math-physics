import GibbsDepth.PatchVisitBlocksAux

/-!
# Blocks of the graded columns of one visit

`columnBlocks` proves `PatchVisit.ColumnBlocksStatement`. The columns `L t` (new code) and `M t` (old code,
collected over the old seed with the amplitudes `√C_t`) are products of a graded product of gates
(`hasBlock_gopT`) and of transfer operators (`GradedData.hasBlock_cols`, `hasBlock_charCol`). On the disc `|t|
≤ X ^ (2 μ)` all scales are bounded. At `t = 0` all vectors are pure letters off the storage sites, the
amplitudes are one, and the gates are trivial. So the columns are exact partial isometries there. The
differences between `t = 1` and `t = 0` have small blocks by holomorphy (`exists_sub_block`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace PatchVisit
open ExactCodes CodeCircuits CodeBlocks Blocks WordPhase QuantumCode LabelBlocks GradedGram
    GradedTransport CircuitVisits
  LetterFrames

/-- The coordinates are close to one, by the block on the label registers. -/
theorem norm_evalP_sub_one_le {q : ℕ} [NeZero q] {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    {N₀ : ℕ}
    {Cc : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℕ → ℂ} {t : ℂ} {d w : ℕ} {α : ℝ}
    (h : HasBlock d w α (diagonal fun r : Word ((I × Fin 2) ⊕ (I × Fin 2)) q =>
      evalP N₀ (Cc (lab fun i => r (Sum.inl i)) (lab fun i => r (Sum.inr i))) t - 1)) (z z' : I →
        Fin q × Fin q) :
    ‖evalP N₀ (Cc z z') t - 1‖ ≤ α := by
  have h1 := (norm_entry_le_diagonal _ (Sum.elim (labWord z) (labWord z'))).trans h.norm_le
  have h2 : (lab fun i => (Sum.elim (labWord z) (labWord z') : Word ((I × Fin 2) ⊕ (I × Fin 2)) q)
      (Sum.inl i)) = z :=
    lab_labWord z
  have h3 : (lab fun i => (Sum.elim (labWord z) (labWord z') : Word ((I × Fin 2) ⊕ (I × Fin 2)) q)
      (Sum.inr i)) = z' :=
    lab_labWord z'
  rwa [h2, h3] at h1

/-- The vectors of a labelled code have the letter `b` at `x`, if all one-site vectors at `x` are this letter.
-/
theorem labelVecs_eq_zero {q : ℕ} [NeZero q] {V S Y D : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    [DecidableEq S]
    [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D] {I : Finset V} {m : ℕ} {U : Finset I}
      {good : Finset I → Prop}
    (c : Code q I D (S ⊕ Y) 5 U good) (p : Word D q) (r : I × Fin 6 → ZMod q)
    (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (a : I → Fin q × Fin q) (s : I → Fin (m + 2) → ZMod q)
    {F : I → Fin q × Fin q → Word (Fin 6) q → Fin q → ℂ} {x : I} {b : Fin q}
      (hx : ∀ z u, F x z u = Pi.single b 1)
    (y : Word (S ⊕ Y) q) (w : Word I q) (hw : w x ≠ b) : labelVecs c p r Mg a s F y w = 0 := by
  have h := congrFun (congrFun (labelVecs_eq_cols c p r Mg a s F) w) y
  rw [of_apply] at h
  rw [h]
  exact cols_eq_zero c p r (seedMat Mg) a s hx y hw

set_option maxHeartbeats 400000 in
theorem columnBlocks (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ColumnBlocksStatement q := by
  intro C c lam P hC hc hlam
  -- the exponents
  set ν := min (min lam 1) (c / 2) with hν
  have hν0 : 0 < ν := lt_min (lt_min hlam one_pos) (by linarith)
  have hνlam : ν ≤ lam := (min_le_left _ _).trans (min_le_left _ _)
  have hν1 : ν ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hνc : ν ≤ c / 2 := min_le_right _ _
  obtain ⟨Q, hQ⟩ := Sizes.exists_exponent hq (6 * ⌈C⌉₊ + P + 5) (P + 5)
  refine ⟨max 2 (max ⌈(20 / c) ^ 8⌉₊ (max ⌈40 * (q : ℝ) ^ 3 * C⌉₊ ⌈(24 : ℝ) ^ (2 / ν)⌉₊)), Q,
      ν / 2, by positivity,
    by linarith, ?_⟩
  intro V _ _ E X F gate len l l' I hX hF hV hl hlen hsub hgate m S Y' D₁ D₂ _ _ _ _ _ _ _ _ U good₁ good₂
      c₁ c₂ p₁ r₁ p₂
    r₂ Mg a a' s s' w η R₀ R₀' R₁' k N₀ Cc hm h₁ h₂ hη hxU hCc hblock L M hL hM
  -- the numbers
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hX0 : (0 : ℝ) < X := by linarith
  have hXc : 20 / c ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : (20 / c) ^ 8 ≤ (X : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hX))
    have h2 : ((20 / c) ^ 8) ^ ((8 : ℕ) : ℝ)⁻¹ = 20 / c := Real.pow_rpow_inv_natCast
      (by positivity) (by norm_num)
    rw [← h2, show (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hXC : 40 * (q : ℝ) ^ 3 * C ≤ X := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX)))
  have hX24 : 24 ≤ (X : ℝ) ^ (ν / 2) := by
    have h1 : (24 : ℝ) ^ (2 / ν) ≤ X := (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX)))
    calc (24 : ℝ) = ((24 : ℝ) ^ (2 / ν)) ^ (ν / 2) := by
          rw [← Real.rpow_mul (by norm_num), show 2 / ν * (ν / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ (X : ℝ) ^ (ν / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  set ρ := (X : ℝ) ^ ν with hρ
  have hρ2 : ρ = (X : ℝ) ^ (ν / 2) * (X : ℝ) ^ (ν / 2) := by rw [hρ, ← Real.rpow_add hX0]; congr 1; ring
  have hρ4 : 4 ≤ ρ := by rw [hρ2]; nlinarith
  have hρ0 : 0 < ρ := by linarith
  have hρlam : ρ ≤ (X : ℝ) ^ lam := Real.rpow_le_rpow_of_exponent_le (by linarith) hνlam
  have hμρ : (X : ℝ) ^ (ν / 2) ≤ ρ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hρ24 : 24 / ρ ≤ (X : ℝ) ^ (-(ν / 2)) := by
    rw [Real.rpow_neg hX0.le, hρ2, div_le_iff₀ (by positivity), inv_mul_cancel_left₀ (by positivity)]
    exact hX24
  -- the sizes
  let i : Sizes := ⟨Fintype.card V, Fintype.card I, Fintype.card (S ⊕ Y'), Fintype.card S, Fintype.card D₁,
    Fintype.card D₂, m, P * (X + 1) ^ P, l.length, l'.length⟩
  have hl' : l'.length ≤ X ^ 4 := hsub.length_le.trans hl
  have hcard : Fintype.card (S ⊕ (S ⊕ Y')) = Fintype.card S + Fintype.card (S ⊕ Y') := Fintype.card_sum
  have htot : i.tot q + 1 ≤ (6 * ⌈C⌉₊ + P + 5) * (X + 1) ^ (P + 5) := by
    have e1 := (card_digits_le hq c₂).trans (card_le_univ U)
    have e2 := (card_digits_le hq c₁).trans (card_le_univ U)
    rw [hcard] at e2
    have e3 : Fintype.card I ≤ Fintype.card V := by rw [Fintype.card_coe]; exact card_le_univ I
    have e4 : Fintype.card V ≤ ⌈C⌉₊ * X ^ 4 := by
      have h1 : (Fintype.card V : ℝ) ≤ (⌈C⌉₊ : ℝ) * X ^ 4 :=
        hV.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
      exact_mod_cast h1
    have e5 : q ^ m ≤ X ^ 5 := by exact_mod_cast hm
    have f1 : X ^ 4 ≤ (X + 1) ^ (P + 5) :=
      (Nat.pow_le_pow_left (Nat.le_succ X) 4).trans (Nat.pow_le_pow_right (Nat.succ_pos X) (by omega))
    have f2 : X ^ 5 ≤ (X + 1) ^ (P + 5) :=
      (Nat.pow_le_pow_left (Nat.le_succ X) 5).trans (Nat.pow_le_pow_right (Nat.succ_pos X) (by omega))
    have f3 : (X + 1) ^ P ≤ (X + 1) ^ (P + 5) := Nat.pow_le_pow_right (Nat.succ_pos X) (by omega)
    have f4 : 1 ≤ (X + 1) ^ (P + 5) := Nat.one_le_pow _ _ (Nat.succ_pos X)
    have g1 : Fintype.card V ≤ ⌈C⌉₊ * (X + 1) ^ (P + 5) := e4.trans (Nat.mul_le_mul_left _ f1)
    have g2 : P * (X + 1) ^ P ≤ P * (X + 1) ^ (P + 5) := Nat.mul_le_mul_left _ f3
    have g3 : i.tot q = Fintype.card V + Fintype.card I + Fintype.card (S ⊕ Y') + Fintype.card S +
      Fintype.card D₁ +
      Fintype.card D₂ + q ^ m + P * (X + 1) ^ P + l.length + l'.length := rfl
    have g4 : (6 * ⌈C⌉₊ + P + 5) * (X + 1) ^ (P + 5) = 6 * (⌈C⌉₊ * (X + 1) ^ (P + 5)) + P *
      (X + 1) ^ (P + 5) +
      5 * (X + 1) ^ (P + 5) := by ring
    rw [g3, g4]
    omega
  have hcost := fun N => hQ i X N F hF htot
  -- the gates
  have hG : ∀ l₀ : List E, l₀.Sublist l → ∀ t : ℂ, ‖t‖ ≤ ρ →
      HasBlock (gopDepth q (Fintype.card V) l₀.length (F * (P * (X + 1) ^ P)) (P * (X + 1) ^ P))
        (gopWork l₀.length (P * (X + 1) ^ P)) ((1 + (X : ℝ) ^ (-10 : ℝ)) ^ l₀.length)
          (gopT gate len X l₀ t) :=
    fun l₀ hs t ht => hasBlock_gopT hq (fun e he => hgate e (hs.subset he)) fun e _ =>
      gate_bound (by omega) hc hν1 hνc hXc len e ht
  have hGs : ∀ l₀ : List E, l₀.Sublist l → (1 + (X : ℝ) ^ (-10 : ℝ)) ^ l₀.length ≤ 11 / 10 := fun l₀ hs =>
    gates_scale hX2 (hs.length_le.trans hl)
  -- the columns
  have h₁' := gradedData_mono h₁ hρ0.le hρlam
  have h₂' := gradedData_mono h₂ hρ0.le hρlam
  have hIc : (Fintype.card I : ℝ) ≤ C * X ^ 4 := by
    refine le_trans ?_ hV
    rw [Fintype.card_coe]
    exact_mod_cast card_le_univ I
  have hπ : ∏ x : I, (1 + ρ * |η x| * (2 * (q : ℝ) ^ 3)) ≤ 11 / 10 := columns_scale hX2 hXC hν1 hIc hη
  set T₂ : ℂ → Op ((S ⊕ Y') ⊕ I) q := fun t =>
    transferOp (of fun w' y => labelVecs c₂ p₂ r₂ Mg a' s' (gradedFrame U w η R₀' R₁' t) y w') with hT₂def
  set v₁ : ℂ → Word (S ⊕ (S ⊕ Y')) q → Word I q → ℂ := fun t =>
    labelVecs c₁ p₁ r₁ Mg a s (gradedFrame U w η R₀ 0 t) with hv₁def
  have hT₂ : ∀ t : ℂ, ‖t‖ ≤ ρ →
      HasBlock (colDepth q 5 m (Fintype.card I) (Fintype.card D₂ + Fintype.card (S ⊕ Y')))
      (encWork 5 m (Fintype.card D₂) + Fintype.card I + 1) (∏ x : I, (1 + ρ * |η x| * (2 * (q : ℝ) ^ 3)))
        (T₂ t) :=
    fun t ht => by
      rw [hT₂def]
      dsimp only
      rw [labelVecs_eq_cols]
      exact h₂'.hasBlock_cols c₂ p₂ r₂ (seedMat Mg) a' s' hq ht
  have hT₁ : ∀ t : ℂ, ‖t‖ ≤ ρ → HasBlock
      (colDepth q 5 m (Fintype.card I) (Fintype.card D₁ + Fintype.card (S ⊕ (S ⊕ Y'))))
      (encWork 5 m (Fintype.card D₁) + Fintype.card I + 1) (∏ x : I, (1 + ρ * |η x| * (2 * (q : ℝ) ^ 3)))
      (transferOp (of fun w' y => v₁ t y w')) := fun t ht => by
    rw [hv₁def]
    dsimp only
    rw [labelVecs_eq_cols]
    exact h₁'.hasBlock_cols c₁ p₁ r₁ (seedMat Mg) a s hq ht
  set K₁ : ℂ → Op ((S ⊕ Y') ⊕ I) q := fun t =>
    transferOp (of fun w' y => charCol I (v₁ t) (rootAmp N₀ Cc Mg a' a s' s t) k y w') with hK₁def
  have hLt : ∀ t, L t = extendOp Function.Embedding.inr (gopT gate len X l' t) * extendOp
      (regionEmb (S ⊕ Y') I) (T₂ t) :=
    fun t => by rw [hL]; rfl
  have hMt : ∀ t, M t = extendOp Function.Embedding.inr (gopT gate len X l t) * extendOp
      (regionEmb (S ⊕ Y') I) (K₁ t) :=
    fun t => by rw [hM]; rfl
  -- blocks on the disc
  have hLb : ∀ t : ℂ, ‖t‖ ≤ ρ → HasBlock (i.dL q F) i.wL 2 (L t) := fun t ht => by
    rw [hLt]
    have h3 := ((hG l' hsub t ht).extend (Function.Embedding.inr : V ↪ (S ⊕ Y') ⊕ V)).mul
      ((hT₂ t ht).extend (regionEmb (S ⊕ Y') I))
    refine h3.mono_scale hq ?_
    calc (1 + (X : ℝ) ^ (-10 : ℝ)) ^ l'.length * ∏ x : I, (1 + ρ * |η x| * (2 * (q : ℝ) ^ 3)) ≤ 11 / 10
        * (11 / 10) :=
          mul_le_mul (hGs l' hsub) hπ (hT₂ t ht).pos.le (by norm_num)
      _ ≤ 2 := by norm_num
  have hMb : ∀ (N : ℕ) (t : ℂ), ‖t‖ ≤ ρ → ∃ A : Op ((S ⊕ Y') ⊕ V) q, HasBlock (i.dM q N F) (i.wM N) 2 A ∧
      ‖A - M t‖ ≤ (1 / 2) ^ N := fun N t ht => by
    obtain ⟨A, hA, hAe⟩ := exists_amp_block hq (Y := Y') Mg a' a s' s (hblock t (ht.trans hρlam))
      (by norm_num)
      (n := N + 3) (k := indexSize (N + 3)) (indexSize_spec _)
    have h3 := hasBlock_charCol k (hT₁ t ht) hA
    have h4 := ((hG l (List.Sublist.refl l) t ht).extend (Function.Embedding.inr : V ↪ (S ⊕ Y') ⊕ V)).mul
      (h3.extend (regionEmb (S ⊕ Y') I))
    refine ⟨_, (h4.mono_scale hq (α' := 2) ?_).mono (le_of_eq ?_) (le_of_eq ?_), ?_⟩
    · calc (1 + (X : ℝ) ^ (-10 : ℝ)) ^ l.length * ((∏ x : I, (1 + ρ * |η x| * (2 * (q : ℝ) ^ 3))) *
        (1 + 2 * (1 / 100))) ≤
            11 / 10 * (11 / 10 * (1 + 2 * (1 / 100))) :=
              mul_le_mul (hGs l (List.Sublist.refl l)) (mul_le_mul_of_nonneg_right hπ (by norm_num))
                h3.pos.le (by norm_num)
        _ ≤ 2 := by norm_num
    · rw [hcard]; rfl
    · have h5 : Fintype.card (LabReg (I ⊕ I) m) = (Fintype.card I + Fintype.card I) * 2 +
          (Fintype.card I + Fintype.card I) * (m + 2) := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      rw [h5]; rfl
    · rw [hMt, ← Matrix.mul_sub, ← map_sub]
      have h5 : ‖transferOp (of fun w' y => charCol I (v₁ t) (fun l y => A (Sum.elim l y)) k y w') - K₁ t‖ ≤
          ‖transferOp (of fun w' y => v₁ t y w')‖ * (2 * (1 / 100) ^ (N + 3)) :=
        norm_charCol_sub_le (v₁ t) (a := A) (a' := fun u => rootAmp N₀ Cc Mg a' a s' s t (fun x => u (.inl x))
          fun x => u (.inr x)) k (by positivity) fun u => by
            have h6 := hAe (fun x => u (.inl x)) fun x => u (.inr x)
            rwa [show (Sum.elim (fun x => u (.inl x)) fun x => u (.inr x) : Word (S ⊕ (S ⊕ Y')) q) = u from
              funext fun x => by rcases x with x | x <;> rfl] at h6
      have h6 : ‖gopT gate len X l t‖ ≤ 11 / 10 :=
        (hG l (List.Sublist.refl l) t ht).norm_le.trans (hGs l (List.Sublist.refl l))
      have h7 : ‖transferOp (of fun w' y => v₁ t y w')‖ ≤ 11 / 10 := (hT₁ t ht).norm_le.trans hπ
      refine (norm_mul_le _ _).trans ?_
      rw [norm_extendOp, norm_extendOp]
      calc _ ≤ 11 / 10 * (11 / 10 * (2 * (1 / 100) ^ (N + 3))) :=
            mul_le_mul h6 (h5.trans (mul_le_mul_of_nonneg_right h7 (by positivity)))
              (norm_nonneg _) (by norm_num)
        _ ≤ (1 / 2) ^ (N + 3) * 3 := by
            have h8 : ((1 : ℝ) / 100) ^ (N + 3) ≤ (1 / 2) ^ (N + 3) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
            have h9 : 0 ≤ ((1 : ℝ) / 2) ^ (N + 3) := by positivity
            linarith
        _ ≤ (1 / 2) ^ N := by
            rw [pow_add]
            have : 0 ≤ ((1 : ℝ) / 2) ^ N := by positivity
            nlinarith
  -- holomorphy
  have hLd : ∀ t : ℂ, ‖t‖ ≤ ρ → DifferentiableAt ℂ L t := fun t ht => by
    rw [show L = fun t => extendOp Function.Embedding.inr (gopT gate len X l' t) *
      extendOp (regionEmb (S ⊕ Y') I) (T₂ t) from funext hLt]
    refine (differentiableAt_extendOp _ (differentiable_gopT gate len X l').differentiableAt).mul
      (differentiableAt_extendOp _ ?_)
    rw [hT₂def]
    simp only [labelVecs_eq_cols]
    exact h₂'.differentiableAt_cols c₂ p₂ r₂ (seedMat Mg) a' s' hq ht
  have hMd : ∀ t : ℂ, ‖t‖ ≤ ρ → DifferentiableAt ℂ M t := fun t ht => by
    rw [show M = fun t => extendOp Function.Embedding.inr (gopT gate len X l t) *
      extendOp (regionEmb (S ⊕ Y') I) (K₁ t) from funext hMt]
    refine (differentiableAt_extendOp _ (differentiable_gopT gate len X l).differentiableAt).mul
      (differentiableAt_extendOp _ (differentiableAt_charCol k (fun y w' => ?_) fun l y => ?_))
    · simp only [hv₁def, labelVecs, Code.vec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, prodVec_apply]
      exact (DifferentiableAt.fun_sum fun _ _ => (DifferentiableAt.fun_finset_prod fun x _ =>
        h₁'.differentiableAt_frame hq ht x _ _ _).const_mul _).const_mul _
    · exact differentiableAt_rootAmp Mg a' a s' s (fun z z' =>
        (norm_evalP_sub_one_le (hblock t (ht.trans hρlam)) z z').trans_lt (by norm_num)) l y
  -- the values at zero
  have h0ρ : |(0 : ℝ)| ≤ ρ := by rw [abs_zero]; exact hρ0.le
  have hL0 : L 0 = extendOp (regionEmb (S ⊕ Y') I) (T₂ 0) := by
    rw [hLt, gopT_zero gate len X fun e he => hlen e (hsub.subset he), map_one, Matrix.one_mul]
  have hN₀ : N₀ ≠ 0 := fun h0 => by
    obtain ⟨x, -⟩ := hxU
    have h3 := norm_evalP_sub_one_le (hblock 0 (by rw [norm_zero]; positivity)) (fun _ => (0, 0)) fun _ =>
      (0, 0)
    rw [h0, evalP, range_zero, sum_empty, zero_sub, norm_neg, norm_one] at h3
    norm_num at h3
  have hroot : (rootAmp N₀ Cc Mg a' a s' s 0 : Word S q → Word (S ⊕ Y') q → ℂ) = fun _ _ => 1 := by
    funext l y
    have h3 : ∀ z z', evalP N₀ (Cc z z') 0 = 1 := fun z z' => by
      rw [evalP, sum_eq_single 0 (fun n _ hn => by rw [zero_pow hn, zero_smul]) fun h => absurd (mem_range.mpr
        (Nat.pos_of_ne_zero hN₀)) h, pow_zero, one_smul, hCc]
    rw [rootAmp, h3, sub_self, cs_zero]
  have hM0 : M 0 = extendOp (regionEmb (S ⊕ Y') I)
      (transferOp (of fun w' y => charCol I (v₁ 0) (fun _ _ => 1) k y w')) := by
    rw [hMt, gopT_zero gate len X hlen, map_one, Matrix.one_mul, hK₁def]
    dsimp only
    rw [hroot]
  have hz₂ := h₂'.hasBlock_cols_real c₂ p₂ r₂ (seedMat Mg) a' s' hq h0ρ
  have hz₁ := h₁'.hasBlock_cols_real c₁ p₁ r₁ (seedMat Mg) a s hq h0ρ
  rw [Complex.ofReal_zero, ← labelVecs_eq_cols] at hz₁ hz₂
  have hv₁g : (of fun w' y => v₁ 0 y w' : Matrix (Word I q) (Word (S ⊕ (S ⊕ Y')) q) ℂ)ᴴ *
      (of fun w' y => v₁ 0 y w') = 1 := by
    rw [hv₁def]
    dsimp only
    rw [labelVecs_eq_cols]
    exact cols_gram c₁ p₁ r₁ (seedMat Mg) a s (GradedData.store_eq 0) fun x z u => by
      simpa using (h₁'.isFrame hq (s := 0) h0ρ x z).unit u
  have hM0b := hasBlock_charCol (a := fun _ => (1 : ℂ)) k hz₁.1 (by rw [diagonal_one]; exact HasBlock.one)
  have hone : ∀ N, visitDepth Q X F 0 ≤ visitDepth Q X F N := fun N =>
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hd0 : i.d₀₀ q ≤ visitDepth Q X F 0 := le_trans (by unfold Sizes.depth; omega) (hcost 0).1
  have hw0 : i.w₀₀ ≤ visitWork Q X 0 := le_trans (by unfold Sizes.work; omega) (hcost 0).2
  -- the flag
  obtain ⟨x, hx⟩ := hxU
  haveI : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
  obtain ⟨b, hb⟩ := exists_ne (w x)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := h₂'.flag c₂ p₂ r₂ (seedMat Mg) a' s' hq hρ0.le hx hb
  have hd00 : i.d₀₀ q = encDepth q 5 m (Fintype.card I) (Fintype.card D₂ + Fintype.card (S ⊕ Y')) +
    encDepth q 5 m (Fintype.card I) (Fintype.card D₁ + (Fintype.card S + Fintype.card (S ⊕ Y'))) +
      (2 * Fintype.card I ^ 2 + 2) + 1 := rfl
  have hw00 : i.w₀₀ = Fintype.card S + (encWork 5 m (Fintype.card D₁ + Fintype.card D₂) + 1) := rfl
  have hew : ∀ d d', encWork 5 m d ≤ encWork 5 m (d + d') ∧ encWork 5 m d' ≤ encWork 5 m (d + d') :=
      fun d d' => by
    simp only [encWork]; omega
  refine ⟨fun t ht => ⟨hLd t (ht.trans hμρ), hMd t (ht.trans hμρ), fun N => ⟨L t, (hLb t (ht.trans hμρ)).mono
      (le_trans (by unfold Sizes.depth; omega) (hcost N).1) (le_trans (by unfold Sizes.work; omega)
        (hcost N).2), by
        rw [sub_self, norm_zero]; positivity⟩, fun N => ?_⟩, ?_, ?_, ?_, ?_,
    ⟨extendOp (regionEmb (S ⊕ Y') I) (transferOp (c₂.cols p₂ r₂ (seedMat Mg) a' s'
      (flagFrame (gradedFrame U w η R₀' R₁' 0) x b))), ?_, region_eq, region_gram hf2, ?_, ?_⟩,
        fun N => ?_, fun N => ?_⟩
  · obtain ⟨A, hA, hAe⟩ := hMb N t (ht.trans hμρ)
    exact ⟨A, hA.mono (le_trans (by unfold Sizes.depth; omega) (hcost N).1)
      (le_trans (by unfold Sizes.work; omega) (hcost N).2), hAe⟩
  · rw [hL0]; exact region_gram hz₂.2
  · rw [hM0]; exact region_gram (transferOp_gram (charCol_gram k hv₁g))
  · rw [hL0]
    refine (hz₂.1.extend (regionEmb (S ⊕ Y') I)).mono (le_trans ?_ hd0) (le_trans ?_ hw0)
    · rw [hd00]; omega
    · rw [hw00]; have := (hew (Fintype.card D₁) (Fintype.card D₂)).2; omega
  · rw [hM0]
    have h3 := hM0b.extend (regionEmb (S ⊕ Y') I)
    rw [mul_one] at h3
    refine h3.mono (le_trans ?_ hd0) (le_trans ?_ hw0)
    · rw [hd00, hcard]; omega
    · rw [hw00]; have := (hew (Fintype.card D₁) (Fintype.card D₂)).1; omega
  · refine (hf1.extend (regionEmb (S ⊕ Y') I)).mono (le_trans ?_ hd0) (le_trans ?_ hw0)
    · rw [hd00]; omega
    · rw [hw00]; have := (hew (Fintype.card D₁) (Fintype.card D₂)).2; omega
  · rw [hL0]
    refine region_orthogonal ?_
    rw [hT₂def]
    dsimp only
    rw [labelVecs_eq_cols]
    exact hf4
  · rw [hM0]
    have h3 : ∀ (y : Word (S ⊕ (S ⊕ Y')) q) (w' : Word I q), w' x ≠ w x → v₁ 0 y w' = 0 := fun y w' hw' =>
      labelVecs_eq_zero c₁ p₁ r₁ Mg a s (GradedData.frame_zero hx) y w' hw'
    have h4 : ∀ (w' : Word I q) (y : Word (S ⊕ Y') q), w' x ≠ w x →
        (of fun w' y => charCol I (v₁ 0) (fun _ _ => 1) k y w' : Matrix (Word I q) (Word (S ⊕ Y') q) ℂ) w' y =
          0 :=
      fun w' y hw' => by
        rw [of_apply]
        exact charCol_eq_zero (fun _ _ => 1) k h3 y w' hw'
    exact region_orthogonal (conj_mul_eq_zero hb hf3 (letterProj_transferOp_of h4))
  · obtain ⟨B, hB, hBe⟩ := exists_sub_block hq hρ4 hLd (N := N) (fun t ht => ⟨L t, hLb t ht, by
      rw [sub_self, norm_zero]; positivity⟩) hρ24
    refine ⟨B, hB.mono (le_trans ?_ (hcost N).1) (le_trans ?_ (hcost N).2), hBe⟩
    · have h3 : i.subDepth q N (i.dL q F) i.wL ≤ i.depth q N F := by unfold Sizes.depth; omega
      rw [Fintype.card_sum]
      exact h3
    · have h3 : Sizes.subWork N i.wL ≤ i.work N := by unfold Sizes.work; omega
      exact h3
  · obtain ⟨B, hB, hBe⟩ := exists_sub_block hq hρ4 hMd (N := N) (hMb (N + 4)) hρ24
    refine ⟨B, hB.mono (le_trans ?_ (hcost N).1) (le_trans ?_ (hcost N).2), hBe⟩
    · have h3 : i.subDepth q N (i.dM q (N + 4) F) (i.wM (N + 4)) ≤ i.depth q N F := by
        unfold Sizes.depth; omega
      rw [Fintype.card_sum]
      exact h3
    · have h3 : Sizes.subWork N (i.wM (N + 4)) ≤ i.work N := by unfold Sizes.work; omega
      exact h3

end PatchVisit
end GibbsDepth
