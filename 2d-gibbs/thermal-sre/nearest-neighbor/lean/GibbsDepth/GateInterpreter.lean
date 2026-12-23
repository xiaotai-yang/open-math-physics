import GibbsDepth.LabelCut

/-!
# Circuits with real gates as digital data (step E5)

* `GateNet q δ`, `exists_gateNet`: a finite set of unitaries on two spins such that every unitary
  `g` is `g' + δ ∑_l a_l P_l` with `g'` in the set, `|a_l| ≤ 1` and the `q⁴` Weyl operators `P_l` on two
  spins. The size is at most `(C / δ)^K` with `C`, `K` depending only on `q`.
* `runDesc`, `exists_interpreter`: a circuit with `s` gates from a finite gate set on the wires `W`
  is described by `s` entries, decoded from words on a register `E`. ONE fixed free circuit on the
  wires and the `s` entries (no blanks) applies the described circuit: the interpreter. Its depth is
  `s · |W|² · r · 3 synthDepth q (|E| + 2)`, polynomial in `s`, `|W|`, `r` for `|E| = O(log (|W| r))`.
* `GateNet.runGates_eq_sum`: a circuit with real gates is the sum over the choices `l` (none or a
  Weyl label at each gate) of `δ^{#(l ≠ none)} ∏ a` times the circuit with the gates of the net or the
  Weyl operators; `GateNet.sum_weight_le`: the total weight is at most `(1 + q⁴ δ)^s`.
* Scalars: `HasBlock.pow_digits` applies `r ^ m` for a number `m` stored in base `q`, with one-spin
  rotations of fixed angles controlled by the digits. `prod_eq_prod_pow_count`: a product of numbers
  from a table is the product of the entries to the powers of their multiplicities.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase LabelCut

namespace GateInterpreter
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_single_le (j k : n) : ‖Matrix.single j k (1 : ℂ)‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (Matrix.single j k (1 : ℂ))
  have h1 : (Matrix.single j k (1 : ℂ))ᴴ * Matrix.single j k (1 : ℂ) =
      diagonal (Pi.single k (1 : ℂ)) := by
    rw [conjTranspose_single, star_one, single_mul_single_same, one_mul, diagonal_single]
  have h2 : ‖(diagonal (Pi.single k (1 : ℂ)) : Matrix n n ℂ)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  rw [h1] at h
  nlinarith [norm_nonneg (Matrix.single j k (1 : ℂ))]

/-- The operator norm is at most the sum of the moduli of the entries. -/
theorem norm_le_sum_entries (A : Matrix n n ℂ) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  conv_lhs => rw [matrix_eq_sum_single A]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (sum_le_sum fun j _ => ?_))
  have e : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_single_le i j)

/-- Two reals in the same cell of a grid of mesh `h` differ by less than `h`. -/
theorem abs_sub_lt_of_floor_eq {x y h : ℝ} (hh : 0 < h) (e : ⌊x / h⌋ = ⌊y / h⌋) : |x - y| < h := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor e
  rw [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh] at h1
  exact h1

/-- A number of modulus at most one as the mean of two phases. -/
def phaseSplit (a : ℂ) : ℂ × ℂ :=
  (Complex.exp ((Complex.arg a + Real.arccos ‖a‖ : ℝ) * Complex.I),
    Complex.exp ((Complex.arg a - Real.arccos ‖a‖ : ℝ) * Complex.I))

theorem norm_phaseSplit_fst (a : ℂ) : ‖(phaseSplit a).1‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem norm_phaseSplit_snd (a : ℂ) : ‖(phaseSplit a).2‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phaseSplit_add {a : ℂ} (ha : ‖a‖ ≤ 1) : (phaseSplit a).1 + (phaseSplit a).2 = 2 * a := by
  have h1 : Real.cos (Real.arccos ‖a‖) = ‖a‖ :=
    Real.cos_arccos (by linarith [norm_nonneg a]) ha
  have h2 := Complex.two_cos (Real.arccos ‖a‖ : ℂ)
  rw [← Complex.ofReal_cos, h1] at h2
  have h3 := Complex.norm_mul_exp_arg_mul_I a
  simp only [phaseSplit]
  push_cast
  rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub]
  have h4 : (Complex.exp (↑(Real.arccos ‖a‖) * Complex.I))⁻¹ =
      Complex.exp (-(↑(Real.arccos ‖a‖) : ℂ) * Complex.I) := by
    rw [neg_mul, Complex.exp_neg]
  rw [div_eq_mul_inv, h4]
  conv_rhs => rw [← h3]
  linear_combination (-Complex.exp (↑(Complex.arg a) * Complex.I)) * h2

end GateInterpreter

open GateInterpreter

/-! ### A net of the gates on two spins -/

/-- **A net of the unitaries on two spins with a Weyl remainder.** Every unitary `g` is
`gate (idx g) + (δ / 2) ∑_l ∑_s coef g l s • weylAll l` with PHASES `coef g l s`. The identity belongs to the
net,
and its two phases cancel. -/
structure GateNet (q : ℕ) [NeZero q] (δ : ℝ) where
  size : ℕ
  gate : Fin size → Op (Fin 2) q
  gate_mem : ∀ t, gate t ∈ unitary (Op (Fin 2) q)
  idx : Op (Fin 2) q → Fin size
  coef : Op (Fin 2) q → Label (Fin 2) q → Bool → ℂ
  norm_coef : ∀ g l s, ‖coef g l s‖ = 1
  decomp : ∀ g ∈ unitary (Op (Fin 2) q),
    g = gate (idx g) + ((δ / 2 : ℝ) : ℂ) • ∑ l, ∑ s, coef g l s • weylAll l
  gate_idx_one : gate (idx 1) = 1
  coef_one : ∀ l, coef 1 l true + coef 1 l false = 0

/-- **Nets exist**, with a size polynomial in `1 / δ`. -/
theorem exists_gateNet (q : ℕ) [NeZero q] :
    ∃ C K : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ N : GateNet q δ, (N.size : ℝ) ≤ (C / δ) ^ K := by
  classical
  set n := Fintype.card (Word (Fin 2) q) with hn_def
  have hn : 0 < n := Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨8 * n ^ 2, 2 * n ^ 2, fun δ hδ hδ1 => ?_⟩
  set h : ℝ := δ / (2 * n ^ 2) with hh_def
  have hpos : 0 < h := by positivity
  set M : ℤ := ⌈1 / h⌉ with hM
  have hM0 : 0 ≤ M := Int.ceil_nonneg (by positivity)
  -- the grid cell of every entry
  let ρ : Op (Fin 2) q → (Word (Fin 2) q × Word (Fin 2) q → ℤ × ℤ) :=
    fun g ij => (⌊(g ij.1 ij.2).re / h⌋, ⌊(g ij.1 ij.2).im / h⌋)
  let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  let Pset := Fintype.piFinset fun _ : Word (Fin 2) q × Word (Fin 2) q => box
  let rep : (Word (Fin 2) q × Word (Fin 2) q → ℤ × ℤ) → Op (Fin 2) q := fun π =>
    if hπ : ∃ g ∈ unitary (Op (Fin 2) q), ρ g = π then hπ.choose else 1
  let N : Finset (Op (Fin 2) q) := insert 1 (Pset.image rep)
  have hrep_mem (π) : rep π ∈ unitary (Op (Fin 2) q) := by
    simp only [rep]
    split_ifs with hπ
    · exact hπ.choose_spec.1
    · exact one_mem _
  have hN_mem (g) (hg : g ∈ N) : g ∈ unitary (Op (Fin 2) q) := by
    rcases mem_insert.mp hg with rfl | hg
    · exact one_mem _
    · obtain ⟨π, -, rfl⟩ := mem_image.mp hg
      exact hrep_mem π
  have hcoord (x : ℝ) (hx : |x| ≤ 1) : ⌊x / h⌋ ∈ Finset.Icc (-M) M := by
    rw [Finset.mem_Icc]
    have h1 : -(1 / h) ≤ x / h := by
      rw [neg_div', div_le_div_iff_of_pos_right hpos]; linarith [neg_abs_le x]
    have h2 : x / h ≤ 1 / h := by
      rw [div_le_div_iff_of_pos_right hpos]; linarith [le_abs_self x]
    constructor
    · rw [hM, ← Int.floor_neg]
      exact Int.floor_mono h1
    · exact (Int.floor_le_ceil _).trans (Int.ceil_mono h2)
  have hρ_mem (g) (hg : g ∈ unitary (Op (Fin 2) q)) : ρ g ∈ Pset := by
    refine Fintype.mem_piFinset.mpr fun ij => mem_product.mpr ⟨hcoord _ ?_, hcoord _ ?_⟩
    · exact (Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary hg _ _)
    · exact (Complex.abs_im_le_norm _).trans (entry_norm_bound_of_unitary hg _ _)
  have hrep_spec (g) (hg : g ∈ unitary (Op (Fin 2) q)) : ρ (rep (ρ g)) = ρ g := by
    have hπ : ∃ g' ∈ unitary (Op (Fin 2) q), ρ g' = ρ g := ⟨g, hg, rfl⟩
    simp only [rep, dif_pos hπ]
    exact hπ.choose_spec.2
  have hclose (g g' : Op (Fin 2) q) (e : ρ g = ρ g') : ‖g - g'‖ ≤ δ := by
    refine (norm_le_sum_entries _).trans ?_
    have h1 (i j : Word (Fin 2) q) : ‖(g - g') i j‖ ≤ 2 * h := by
      have e1 := congrFun e (i, j)
      simp only [ρ, Prod.mk.injEq] at e1
      have hre := abs_sub_lt_of_floor_eq hpos e1.1
      have him := abs_sub_lt_of_floor_eq hpos e1.2
      rw [Matrix.sub_apply]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im]
      linarith
    calc ∑ i, ∑ j, ‖(g - g') i j‖ ≤ ∑ _i : Word (Fin 2) q, ∑ _j : Word (Fin 2) q, 2 * h :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
      _ = δ := by
          rw [sum_const, sum_const, card_univ, ← hn_def, nsmul_eq_mul, nsmul_eq_mul, hh_def]
          field_simp
  -- the net, numbered
  let e := N.equivFin
  have h1N : (1 : Op (Fin 2) q) ∈ N := mem_insert_self _ _
  let gate : Fin N.card → Op (Fin 2) q := fun t => (e.symm t : Op (Fin 2) q)
  let idx : Op (Fin 2) q → Fin N.card := fun g =>
    if hg : g ∈ unitary (Op (Fin 2) q) ∧ g ≠ 1 then
      e ⟨rep (ρ g), mem_insert_of_mem (mem_image_of_mem _ (hρ_mem g hg.1))⟩
    else e ⟨1, h1N⟩
  have hidx1 : gate (idx 1) = 1 := by
    simp only [gate, idx, ne_eq, not_true_eq_false, and_false, dite_false, Equiv.symm_apply_apply]
  have hgate_idx (g) (hg : g ∈ unitary (Op (Fin 2) q)) : ‖g - gate (idx g)‖ ≤ δ := by
    by_cases h1 : g = 1
    · subst h1
      rw [hidx1, sub_self, norm_zero]
      exact hδ.le
    · simp only [gate, idx, dif_pos (show g ∈ unitary (Op (Fin 2) q) ∧ g ≠ 1 from ⟨hg, h1⟩),
        Equiv.symm_apply_apply]
      exact hclose _ _ (hrep_spec g hg).symm
  -- the numbers of modulus at most one, and their splitting into two phases
  let num : Op (Fin 2) q → Label (Fin 2) q → ℂ := fun g l =>
    if g ∈ unitary (Op (Fin 2) q) then labelCoeff (g - gate (idx g)) l / δ else 0
  have hnum (g l) : ‖num g l‖ ≤ 1 := by
    simp only [num]
    split_ifs with hg
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le, div_le_one hδ]
      exact (norm_labelCoeff_le _ _).trans (hgate_idx g hg)
    · simp
  let coef : Op (Fin 2) q → Label (Fin 2) q → Bool → ℂ := fun g l s =>
    if s then (phaseSplit (num g l)).1 else (phaseSplit (num g l)).2
  have hcoef (g l) : ∑ s, coef g l s = 2 * num g l := by
    rw [Fintype.sum_bool]
    exact phaseSplit_add (hnum g l)
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  refine ⟨⟨N.card, gate, fun t => hN_mem _ (e.symm t).2, idx, coef, fun g l s => ?_, fun g hg => ?_, hidx1,
    fun l => ?_⟩, ?_⟩
  · cases s
    · exact norm_phaseSplit_snd _
    · exact norm_phaseSplit_fst _
  · have e1 : ∑ l, ∑ s, coef g l s • weylAll l = (2 / (δ : ℂ)) • (g - gate (idx g)) := by
      simp only [← Finset.sum_smul, hcoef, num, if_pos hg]
      conv_rhs => rw [← sum_labelCoeff_smul (g - gate (idx g))]
      rw [Finset.smul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [smul_smul]
      congr 1
      field_simp
    rw [e1, smul_smul]
    push_cast
    rw [show (δ : ℂ) / 2 * (2 / δ) = 1 by field_simp, one_smul, add_sub_cancel]
  · have h2 := hcoef 1 l
    rw [Fintype.sum_bool] at h2
    rw [h2]
    simp only [num, if_pos (one_mem _), hidx1, sub_self]
    simp [labelCoeff]
  · -- the size
    have hcard : (N.card : ℝ) ≤ ((2 * M + 1).toNat : ℝ) ^ (2 * n ^ 2) + 1 := by
      have h1 : N.card ≤ (Pset.image rep).card + 1 := card_insert_le _ _
      have h2 : (Pset.image rep).card ≤ Pset.card := card_image_le
      have h3 : Pset.card = ((2 * M + 1).toNat) ^ (2 * n ^ 2) := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_prod, ← hn_def, card_product,
          Int.card_Icc, show M + 1 - -M = 2 * M + 1 by ring, ← sq, ← pow_mul]
        ring_nf
      exact_mod_cast (h1.trans (Nat.add_le_add_right (h2.trans h3.le) 1))
    have hM1 : ((2 * M + 1).toNat : ℝ) ≤ 7 * (n ^ 2 / δ) := by
      have h1 : ((2 * M + 1).toNat : ℝ) = 2 * (M : ℝ) + 1 := by
        rw [show ((2 * M + 1).toNat : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
        push_cast; ring
      have h2 : (M : ℝ) < 1 / h + 1 := Int.ceil_lt_add_one _
      have h3 : 1 / h = 2 * (n ^ 2 / δ) := by rw [hh_def, one_div_div]; ring
      have h4 : (1 : ℝ) ≤ n ^ 2 / δ := by
        rw [le_div_iff₀ hδ, one_mul]; nlinarith
      rw [h1]
      linarith
    have hx : (1 : ℝ) ≤ n ^ 2 / δ := by
      rw [le_div_iff₀ hδ, one_mul]; nlinarith
    have h78 : (7 : ℝ) ^ (2 * n ^ 2) + 1 ≤ 8 ^ (2 * n ^ 2) := by
      have := Nat.pow_lt_pow_left (by norm_num : 7 < 8) (show 2 * n ^ 2 ≠ 0 by positivity)
      exact_mod_cast this
    have hxk : (1 : ℝ) ≤ (n ^ 2 / δ) ^ (2 * n ^ 2) := one_le_pow₀ hx
    calc (N.card : ℝ) ≤ ((2 * M + 1).toNat : ℝ) ^ (2 * n ^ 2) + 1 := hcard
      _ ≤ (7 * (n ^ 2 / δ)) ^ (2 * n ^ 2) + 1 := by gcongr
      _ ≤ (8 * (n ^ 2 / δ)) ^ (2 * n ^ 2) := by
          rw [mul_pow, mul_pow]
          nlinarith
      _ = (((8 * n ^ 2 : ℕ) : ℝ) / δ) ^ (2 * n ^ 2) := by push_cast; ring_nf

/-! ### The interpreter -/

section Interpreter
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

/-- The gate `g` on the wires `u`, `v`; nothing if `u = v`. -/
def wireGate (u v : W) (g : Op (Fin 2) q) : Op W q :=
  if h : u = v then 1 else extendOp (pair u v h) g

/-- **The operator of a description.** The entry `e i = some (u, v, t)` applies `G t` on the wires
`u`, `v`, and `none` applies nothing. The entry `0` acts first. -/
def runDesc {ι : Type*} {s : ℕ} (G : ι → Op (Fin 2) q) (e : Fin s → Option (W × W × ι)) : Op W q :=
  (List.ofFn fun i : Fin s => match e (Fin.rev i) with
    | none => 1
    | some (u, v, t) => wireGate u v (G t)).prod

/-- The depth of the interpreter: `s` entries, `n` wires, `r` gates, `c` digits per entry. -/
def interpDepth (q n r s c : ℕ) : ℕ := s * (n ^ 2 * r * (3 * synthDepth q (c + 2)))

/-- **The interpreter.** One fixed free circuit on the wires and the `s` entries of a description
applies the described circuit, for every description. -/
theorem exists_interpreter {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (G : ι → Op (Fin 2) q) (hG : ∀ t, G t ∈ unitary (Op (Fin 2) q))
    (dec : Word E q → Option (W × W × ι)) (s : ℕ) :
    HasBlock (interpDepth q (Fintype.card W) (Fintype.card ι) s (Fintype.card E)) 0 1
      (GibbsDepth.choice fun x : Word (Fin s × E) q => runDesc G fun i => dec fun e => x (i, e)) := by
  classical
  -- the operator of one entry
  let E0 : Option (W × W × ι) → Op W q := fun o => match o with
    | none => 1
    | some (u, v, t) => wireGate u v (G t)
  let taus : List (W × W × ι) := (univ : Finset (W × W × ι)).toList
  -- one controlled gate for every possible value of the entry `k`
  let P (k : Fin s) (τ : W × W × ι) : Word (W ⊕ (Fin s × E)) q → Prop :=
    fun y => dec (fun e => y (.inr (k, e))) = some τ
  let Ck (k : Fin s) (τ : W × W × ι) : Op (W ⊕ (Fin s × E)) q :=
    controlled (P k τ) (extendOp Function.Embedding.inl (E0 (some τ)))
  -- a controlled operation is a choice
  have hA (k : Fin s) (τ : W × W × ι) : Ck k τ = GibbsDepth.choice fun x : Word (Fin s × E) q =>
      if dec (fun e => x (k, e)) = some τ then E0 (some τ) else 1 := by
    refine choice_ext fun v v' r r' => ?_
    simp only [Ck, controlled, P]
    have hext : extendOp (Function.Embedding.inl : W ↪ W ⊕ (Fin s × E)) (E0 (some τ)) (Sum.elim v r)
        (Sum.elim v' r') = if r = r' then E0 (some τ) v v' else 0 := by
      rw [extendOp_apply]
      refine WordPhase.ite_congr' ⟨fun h => funext fun x => h (.inr x) (by simp), fun h y hy => ?_⟩ rfl rfl
      rcases y with y | y
      · exact absurd (mem_map_of_mem _ (mem_univ y)) hy
      · exact congrFun h y
    have hone : (1 : Op (W ⊕ (Fin s × E)) q) (Sum.elim v r) (Sum.elim v' r') =
        if r = r' then (1 : Op W q) v v' else 0 := by
      rw [one_apply, one_apply]
      by_cases hr : r = r'
      · subst hr
        by_cases hv : v = v'
        · subst hv; simp
        · rw [if_neg (fun h => hv (BlockRegisters.elim_injective_iff.mp h).1), if_pos rfl, if_neg hv]
      · rw [if_neg (fun h => hr (BlockRegisters.elim_injective_iff.mp h).2), if_neg hr]
    simp only [Sum.elim_inr]
    rw [hext, hone]
    by_cases h1 : dec (fun e => r (k, e)) = some τ
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
  -- the product over all values of the entry is the operator of the entry
  have hB (k : Fin s) (x : Word (Fin s × E) q) :
      (taus.map fun τ => if dec (fun e => x (k, e)) = some τ then E0 (some τ) else 1).prod =
        E0 (dec fun e => x (k, e)) := by
    have key : ∀ l : List (W × W × ι), l.Nodup → (l.map fun τ =>
        if dec (fun e => x (k, e)) = some τ then E0 (some τ) else 1).prod =
          if ∃ τ ∈ l, dec (fun e => x (k, e)) = some τ then E0 (dec fun e => x (k, e)) else 1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons τ l ih =>
        obtain ⟨hτ, hl'⟩ := List.nodup_cons.mp hl
        rw [List.map_cons, List.prod_cons, ih hl']
        by_cases h1 : dec (fun e => x (k, e)) = some τ
        · have h2 : ¬ ∃ τ' ∈ l, dec (fun e => x (k, e)) = some τ' := by
            rintro ⟨τ', hτ', h3⟩
            rw [h1] at h3
            exact hτ (Option.some_injective _ h3 ▸ hτ')
          rw [if_pos h1, if_neg h2, if_pos ⟨τ, List.mem_cons_self, h1⟩, mul_one, h1]
        · rw [if_neg h1, one_mul]
          refine if_congr ⟨fun ⟨τ', h3, h4⟩ => ⟨τ', List.mem_cons_of_mem _ h3, h4⟩,
            fun ⟨τ', h3, h4⟩ => ?_⟩ rfl rfl
          rcases List.mem_cons.mp h3 with rfl | h3
          · exact absurd h4 h1
          · exact ⟨τ', h3, h4⟩
    rw [key taus (nodup_toList _)]
    split_ifs with h
    · rfl
    · cases hd : dec fun e => x (k, e) with
      | none => rfl
      | some τ => exact absurd ⟨τ, mem_toList.mpr (mem_univ _), hd⟩ h
  -- products of choices
  have hprod (l : List (Word (Fin s × E) q → Op W q)) :
      (l.map fun f => GibbsDepth.choice f).prod = GibbsDepth.choice l.prod := by
    rw [← choiceHom_apply, map_list_prod]
    rfl
  have h1 (k : Fin s) : (taus.map (Ck k)).prod = GibbsDepth.choice fun x : Word (Fin s × E) q =>
      E0 (dec fun e => x (k, e)) := by
    have e2 : taus.map (Ck k) = (taus.map fun τ (x : Word (Fin s × E) q) =>
        if dec (fun e => x (k, e)) = some τ then E0 (some τ) else 1).map fun f => GibbsDepth.choice f := by
      rw [List.map_map]
      exact List.map_congr_left fun τ _ => hA k τ
    rw [e2, hprod]
    congr 1
    funext x
    rw [Pi.list_prod_apply, List.map_map, ← hB k x]
    rfl
  have e1 : (GibbsDepth.choice fun x : Word (Fin s × E) q => runDesc G fun i => dec fun e => x (i, e)) =
      (List.ofFn fun i : Fin s => (taus.map (Ck (Fin.rev i))).prod).prod := by
    have e3 : (List.ofFn fun i : Fin s => (taus.map (Ck (Fin.rev i))).prod) =
        (List.ofFn fun i : Fin s => fun x : Word (Fin s × E) q => E0 (dec fun e => x (Fin.rev i, e))).map
          fun f => GibbsDepth.choice f := by
      rw [List.map_ofFn]
      exact List.ofFn_inj.mpr (funext fun i => h1 (Fin.rev i))
    rw [e3, hprod]
    congr 1
    funext x
    rw [Pi.list_prod_apply, List.map_ofFn]
    rfl
  -- the circuit
  have hC (k : Fin s) (τ : W × W × ι) :
      FreeDepthOn univ (3 * synthDepth q (Fintype.card E + 2)) (Ck k τ) := by
    obtain ⟨u, v, t⟩ := τ
    by_cases huv : u = v
    · have : Ck k (u, v, t) = 1 := by
        simp only [Ck, E0, wireGate, dif_pos huv, map_one, controlled_one]
      rw [this]
      exact FreeDepthOn.one _ _
    · let ι2 : Fin 2 ↪ W ⊕ (Fin s × E) := (pair u v huv).trans Function.Embedding.inl
      have hU : extendOp (Function.Embedding.inl : W ↪ W ⊕ (Fin s × E)) (E0 (some (u, v, t))) =
          extendOp ι2 (G t) := by
        simp only [E0, wireGate, dif_neg huv, ι2, extendOp_trans]
      have hg := FreeDepthOn.gate (Z := (univ : Finset (Fin 2)).map ι2) (U := extendOp ι2 (G t))
        (by rw [card_map, card_univ, Fintype.card_fin]) (supportedOn_extendOp _ (SupportedOn.univ _))
        (extendOp_unitary _ (hG t))
      let Sk : Finset (W ⊕ (Fin s × E)) := univ.map ⟨fun e => .inr (k, e), fun e e' h => by
        simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h; exact h⟩
      have hP : ReadsOn Sk (P k (u, v, t)) := fun y y' hy => by
        have : (fun e => y (.inr (k, e))) = fun e => y' (.inr (k, e)) :=
          funext fun e => hy _ (mem_map_of_mem _ (mem_univ e))
        simp only [P, this]
      have hd : Disjoint Sk ((univ : Finset (Fin 2)).map ι2) := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        obtain ⟨e, -, rfl⟩ := mem_map.mp hy
        obtain ⟨i, -, h⟩ := mem_map.mp hy'
        cases h
      have h2 := hg.controlled hP hd
      simp only [card_map, card_univ, Fintype.card_fin, one_mul] at h2
      have h3 : Ck k (u, v, t) = controlled (P k (u, v, t)) (extendOp ι2 (G t)) := by
        simp only [Ck, hU]
      have hS : #Sk = Fintype.card E := by simp only [Sk, card_map, card_univ]
      rw [h3]
      exact h2.mono (subset_univ _) (Nat.mul_le_mul_left _ (synthDepth_mono (by omega)))
  have hD : FreeDepthOn univ (interpDepth q (Fintype.card W) (Fintype.card ι) s (Fintype.card E))
      (List.ofFn fun i : Fin s => (taus.map (Ck (Fin.rev i))).prod).prod := by
    have h4 (k : Fin s) : FreeDepthOn univ (taus.length * (3 * synthDepth q (Fintype.card E + 2)))
        (taus.map (Ck k)).prod := by
      have := FreeDepthOn.list_prod (l := taus.map (Ck k)) fun U hU => by
        obtain ⟨τ, -, rfl⟩ := List.mem_map.mp hU
        exact hC k τ
      rwa [List.length_map] at this
    have h5 := FreeDepthOn.list_prod (l := List.ofFn fun i : Fin s => (taus.map (Ck (Fin.rev i))).prod)
      fun U hU => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hU
        exact h4 _
    rw [List.length_ofFn, length_toList, card_univ, Fintype.card_prod, Fintype.card_prod] at h5
    refine h5.mono_depth (le_of_eq ?_)
    unfold interpDepth
    ring
  rw [e1]
  exact HasBlock.of_circuit hD.free

/-! ### Circuits with real gates -/

/-- The operator of a circuit with the two-spin gates `g i` on the wires `u i`, `v i`; the gate `0`
acts first. -/
def runGates {s : ℕ} (u v : Fin s → W) (g : Fin s → Op (Fin 2) q) : Op W q :=
  (List.ofFn fun i : Fin s => wireGate (u (Fin.rev i)) (v (Fin.rev i)) (g (Fin.rev i))).prod

variable {δ : ℝ}

/-- The choices at one gate: the net gate, or a Weyl label with one of the two phases. -/
abbrev Choice (q : ℕ) := Option (Label (Fin 2) q × Bool)

/-- The gate that the interpreter applies for the choice `o`: the net gate, or a Weyl operator. -/
def GateNet.choose (N : GateNet q δ) (g : Op (Fin 2) q) : Choice q → Op (Fin 2) q
  | none => N.gate (N.idx g)
  | some (l, _) => weylAll l

/-- The number that goes with the choice `o`. -/
def GateNet.weight (N : GateNet q δ) (g : Op (Fin 2) q) : Choice q → ℂ
  | none => 1
  | some (l, s) => ((δ / 2 : ℝ) : ℂ) * N.coef g l s

theorem GateNet.sum_weight_smul_choose (N : GateNet q δ) {g : Op (Fin 2) q}
    (hg : g ∈ unitary (Op (Fin 2) q)) : ∑ o, N.weight g o • N.choose g o = g := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [GateNet.weight, GateNet.choose, one_smul, SemigroupAction.mul_smul, ← Finset.smul_sum]
  exact (N.decomp g hg).symm

/-- **Expansion of a circuit with real gates** into circuits with gates from the net and Weyl
operators, which are digital data for the interpreter. -/
theorem GateNet.runGates_eq_sum (N : GateNet q δ) {s : ℕ} (u v : Fin s → W) (huv : ∀ i, u i ≠ v i)
    (g : Fin s → Op (Fin 2) q) (hg : ∀ i, g i ∈ unitary (Op (Fin 2) q)) :
    runGates u v g = ∑ l : Fin s → Choice q,
      (∏ i, N.weight (g i) (l i)) • runGates u v fun i => N.choose (g i) (l i) := by
  have h1 : runGates u v g = (List.ofFn fun i : Fin s => ∑ o, N.weight (g (Fin.rev i)) o •
      wireGate (u (Fin.rev i)) (v (Fin.rev i)) (N.choose (g (Fin.rev i)) o)).prod := by
    unfold runGates
    congr 1
    refine List.ofFn_inj.mpr (funext fun i => ?_)
    have h2 := N.sum_weight_smul_choose (hg (Fin.rev i))
    conv_lhs => rw [← h2]
    simp only [wireGate, dif_neg (huv (Fin.rev i)), map_sum, map_smul]
  rw [h1, list_ofFn_prod_sum,
    ← (Equiv.arrowCongr (Fin.revPerm : Equiv.Perm (Fin s)) (Equiv.refl _)).sum_comp]
  refine sum_congr rfl fun l _ => ?_
  rw [list_ofFn_prod_smul]
  congr 1
  exact Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp [Equiv.arrowCongr]

/-- **The total weight** of the expansion is `(1 + q⁴ δ)^s`. -/
theorem GateNet.sum_weight_le (N : GateNet q δ) (hδ : 0 ≤ δ) {s : ℕ} (g : Fin s → Op (Fin 2) q) :
    ∑ l : Fin s → Choice q, ∏ i, ‖N.weight (g i) (l i)‖ ≤ (1 + (q : ℝ) ^ 4 * δ) ^ s := by
  rw [← Fintype.prod_sum (fun i o => ‖N.weight (g i) o‖)]
  calc ∏ i, ∑ o, ‖N.weight (g i) o‖ ≤ ∏ _i : Fin s, (1 + (q : ℝ) ^ 4 * δ) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun _ _ => norm_nonneg _) fun i _ => le_of_eq ?_
        rw [Fintype.sum_option, Fintype.sum_prod_type]
        simp only [GateNet.weight, norm_one, norm_mul, Complex.norm_real, N.norm_coef, mul_one,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ δ / 2), Fintype.sum_bool]
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring
    _ = (1 + (q : ℝ) ^ 4 * δ) ^ s := by rw [prod_const, card_univ, Fintype.card_fin]

theorem GateNet.choose_mem (N : GateNet q δ) (g : Op (Fin 2) q) (o : Choice q) :
    N.choose g o ∈ unitary (Op (Fin 2) q) := by
  cases o with
  | none => exact N.gate_mem _
  | some l => exact weylAll_mem_unitary l.1

end Interpreter

/-! ### Scalars with multiplicity -/

section Scalars
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- The number with the base-`q` digits `x`, least significant first. -/
def digitVal {K : ℕ} (x : Word (Fin K) q) : ℕ := ∑ j, (x j : ℕ) * q ^ (j : ℕ)

/-- **Powers with multiplicity.** `r ^ m` for the number `m` stored in base `q` on `K` digits, at
scale one: the digit `j` controls a one-spin rotation with the fixed blank matrix element
`r ^ (q ^ j · digit)`. -/
theorem HasBlock.pow_digits (hq : 2 ≤ q) {r : ℂ} (hr : ‖r‖ ≤ 1) (K : ℕ) :
    HasBlock (K * synthDepth q 2) K 1
      (GibbsDepth.choice fun x : Word (Fin K) q => r ^ digitVal x • (1 : Op V q)) := by
  have h := HasBlock.letter_prod (V := V) (G := Fin K) hq (u := fun j a => r ^ ((a : ℕ) * q ^ (j : ℕ)))
    fun j a => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr
  rw [Fintype.card_fin] at h
  convert h using 4 with x
  rw [digitVal, prod_pow_eq_pow_sum]

/-- **Multiplicities.** A product of entries of a table is the product of the entries to the powers of
their multiplicities. -/
theorem prod_eq_prod_pow_count {ι Γ : Type*} [Fintype ι] [Fintype Γ] [DecidableEq Γ] (κ : ι → Γ)
    (a : Γ → ℂ) : ∏ i, a (κ i) = ∏ γ, a γ ^ #{i | κ i = γ} := by
  rw [prod_comp a κ]
  refine prod_subset (subset_univ _) fun γ _ hγ => ?_
  have h0 : #{i ∈ univ | κ i = γ} = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ h => hγ (h ▸ mem_image_of_mem κ (mem_univ i)))
  rw [h0, pow_zero]

end Scalars

end GibbsDepth
