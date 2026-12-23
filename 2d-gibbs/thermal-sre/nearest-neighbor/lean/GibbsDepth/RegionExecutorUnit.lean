import GibbsDepth.RegionExecutorLoad
import GibbsDepth.RegionExecutorDigit

/-!
# One unit of the region executor: the interpreter with a loaded record

A unit has a register `R`, `b` load spins for the record and `p` blanks. The interpreter runs a description of
`s`
entries on the wires `R ⊕ (Fin b ⊕ Fin p)`; the record is loaded from the out register (`HasBlock.of_loaded`).
The
matrix element between the loaded record and blanks is `unitOp`, and `unit_block` is its block, as a family
over the
description and the record.

The net expansion of a circuit with real gates is an average over the choices with the law `choiceLaw`,
normalized
by `1 + q⁴ δ`, with the phases `GateNet.phase` (`GateNet.lcu_runGates`).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

/-! ### The net expansion as an average -/

section LCU
variable {q : ℕ} [NeZero q] {δ : ℝ}

/-- The law of a choice before normalization: `1` for the net gate, `δ / 2` for a Weyl operator with a phase.
-/
def choiceLaw (q : ℕ) (δ : ℝ) : Choice q → ℝ
  | none => 1
  | some _ => δ / 2

/-- The phase of a choice. -/
def GateNet.phase (N : GateNet q δ) (g : Op (Fin 2) q) : Choice q → ℂ
  | none => 1
  | some (l, s) => N.coef g l s

theorem GateNet.weight_eq (N : GateNet q δ) (g : Op (Fin 2) q) (o : Choice q) :
    N.weight g o = (choiceLaw q δ o : ℂ) * N.phase g o := by
  rcases o with _ | ⟨l, s⟩
  · simp [GateNet.weight, choiceLaw, GateNet.phase]
  · simp [GateNet.weight, choiceLaw, GateNet.phase]

theorem sum_choiceLaw (δ : ℝ) : ∑ o, choiceLaw q δ o = 1 + (q : ℝ) ^ 4 * δ := by
  rw [Fintype.sum_option]
  simp only [choiceLaw, sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast; ring

theorem choiceLaw_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (o : Choice q) : 0 ≤ choiceLaw q δ o := by
  rcases o with _ | _
  · simp [choiceLaw]
  · simp only [choiceLaw]; positivity

/-- **The expansion of a circuit with real gates as an average** over the choices with the law `choiceLaw`. -/
theorem GateNet.lcu_runGates (N : GateNet q δ) {W : Type*} [Fintype W] [DecidableEq W] {s : ℕ}
    (u v : Fin s → W) (huv : ∀ i, u i ≠ v i) (g : Fin s → Op (Fin 2) q)
    (hg : ∀ i, g i ∈ unitary (Op (Fin 2) q)) :
    ∑ l : Fin s → Choice q, ((∏ i, choiceLaw q δ (l i) / (1 + (q : ℝ) ^ 4 * δ) : ℝ) : ℂ) •
      ((∏ i, N.phase (g i) (l i)) • runGates u v fun i => N.choose (g i) (l i)) =
    ((((1 + (q : ℝ) ^ 4 * δ) ^ s)⁻¹ : ℝ) : ℂ) • runGates u v g := by
  rw [N.runGates_eq_sum u v huv g hg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  simp only [GateNet.weight_eq, Finset.prod_mul_distrib, div_eq_mul_inv, Finset.prod_const, card_univ,
    Fintype.card_fin]
  push_cast
  ring

end LCU

/-! ### Gates along embeddings of the wires -/

section Wires
variable {q : ℕ} [NeZero q] {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

theorem wireGate_extendOp (ψ : W ↪ W') (a c : W) (g : Op (Fin 2) q) :
    wireGate (ψ a) (ψ c) g = extendOp ψ (wireGate a c g) := by
  by_cases h : a = c
  · subst h; rw [wireGate, dif_pos rfl, wireGate, dif_pos rfl, map_one]
  · have h' : ψ a ≠ ψ c := ψ.injective.ne h
    have e : LabelCut.pair (ψ a) (ψ c) h' = (LabelCut.pair a c h).trans ψ := by
      ext i
      fin_cases i <;> rfl
    rw [wireGate, dif_neg h', wireGate, dif_neg h, e, extendOp_trans]

theorem runGates_extendOp (ψ : W ↪ W') {s : ℕ} (u v : Fin s → W) (g : Fin s → Op (Fin 2) q) :
    runGates (fun i => ψ (u i)) (fun i => ψ (v i)) g = extendOp ψ (runGates u v g) := by
  rw [runGates, runGates, map_list_prod, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.mpr (funext fun i => ?_)
  exact wireGate_extendOp ψ _ _ _

theorem runDesc_some {ι : Type*} (G : ι → Op (Fin 2) q) {s : ℕ} (u v : Fin s → W) (t : Fin s → ι) :
    runDesc G (fun i => some (u i, v i, t i)) = runGates u v fun i => G (t i) := rfl

end Wires

/-! ### The block of a unit -/

section Unit
variable {q : ℕ} [NeZero q] {R ι E : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
  [Fintype E] [DecidableEq E] {b p s : ℕ}

/-- The record is loaded and the blanks are blank: the register as a part of the wires of a unit. -/
def unitLoad (R : Type*) [Fintype R] [DecidableEq R] (p : ℕ) (w : Word (Fin b) q) :
    Matrix (Word (R ⊕ (Fin b ⊕ Fin p)) q) (Word R q) ℂ :=
  addWord Function.Embedding.inl (Sum.elim 0 (Sum.elim w 0))

/-- **The operator of a unit** for the description `x` and the record `w`. -/
def unitOp (G : ι → Op (Fin 2) q)
    (dec : Word E q → Option ((R ⊕ (Fin b ⊕ Fin p)) × (R ⊕ (Fin b ⊕ Fin p)) × ι))
    (x : Word (Fin s × E) q) (w : Word (Fin b) q) : Op R q :=
  (unitLoad R p w)ᴴ * runDesc G (fun i => dec fun e => x (i, e)) * unitLoad R p w

/-- **The block of a unit**: a family over the description and the record. -/
theorem unit_block (G : ι → Op (Fin 2) q) (hG : ∀ t, G t ∈ unitary (Op (Fin 2) q))
    (dec : Word E q → Option ((R ⊕ (Fin b ⊕ Fin p)) × (R ⊕ (Fin b ⊕ Fin p)) × ι)) (s : ℕ) :
    HasBlock (interpDepth q (Fintype.card (R ⊕ (Fin b ⊕ Fin p))) (Fintype.card ι) s (Fintype.card E) + 2)
      (b + p) 1 (choice fun o : Word ((Fin s × E) ⊕ Fin b) q =>
        unitOp G dec (fun c => o (.inl c)) fun k => o (.inr k)) := by
  classical
  obtain ⟨-, U, hU, hUe⟩ := exists_interpreter G hG dec s
  -- the spins of the interpreter as the spins of `of_loaded`
  let fw : (R ⊕ (Fin b ⊕ Fin p)) ⊕ (Fin s × E) → (((R ⊕ (Fin s × E)) ⊕ Fin b) ⊕ Fin p) :=
    Sum.elim (Sum.elim (fun r => .inl (.inl (.inl r))) (Sum.elim (fun k => .inl (.inr k)) fun j => .inr j))
      fun c => .inl (.inl (.inr c))
  have hfw : Function.Injective fw := by
    intro y y' h
    rcases y with (y | y | y) | y <;> rcases y' with (y' | y' | y') | y' <;> simp_all [fw]
  let f : ((R ⊕ (Fin b ⊕ Fin p)) ⊕ (Fin s × E)) ⊕ Fin 0 ↪ (((R ⊕ (Fin s × E)) ⊕ Fin b) ⊕ Fin p) :=
    ⟨Sum.elim fw fun z => z.elim0, by
      intro y y' h
      rcases y with y | z
      · rcases y' with y' | z'
        · exact congrArg Sum.inl (hfw h)
        · exact z'.elim0
      · exact z.elim0⟩
  have hf : ∀ y, ∃ y', f y' = y := by
    intro y
    rcases y with ((r | c) | k) | j
    · exact ⟨.inl (.inl (.inl r)), rfl⟩
    · exact ⟨.inl (.inr c), rfl⟩
    · exact ⟨.inl (.inl (.inr (.inl k))), rfl⟩
    · exact ⟨.inl (.inl (.inr (.inr j))), rfl⟩
  have hM := hU.along f
  have hoff : ∀ a a' : Word (((R ⊕ (Fin s × E)) ⊕ Fin b) ⊕ Fin p) q, AgreeOff (univ.map f) a a' :=
    fun a a' y hy => absurd (mem_map.mpr ⟨(hf y).choose, mem_univ _, (hf y).choose_spec⟩) hy
  -- the family of `of_loaded`
  let G' : Word (Fin b) q → Op (R ⊕ (Fin s × E)) q := fun w => choice fun x => unitOp G dec x w
  have h1 := HasBlock.of_loaded hM (G := G') one_pos fun o i j => by
    rw [extendOp_apply, if_pos (hoff _ _)]
    obtain ⟨iR, iC, rfl⟩ : ∃ iR iC, i = Sum.elim iR iC :=
      ⟨fun r => i (.inl r), fun c => i (.inr c), funext fun y => by rcases y with y | y <;> rfl⟩
    obtain ⟨jR, jC, rfl⟩ : ∃ jR jC, j = Sum.elim jR jC :=
      ⟨fun r => j (.inl r), fun c => j (.inr c), funext fun y => by rcases y with y | y <;> rfl⟩
    have e1 (vR : Word R q) (vC : Word (Fin s × E) q) :
        (fun y => (Sum.elim (Sum.elim (Sum.elim vR vC) o) 0 : Word (((R ⊕ (Fin s × E)) ⊕ Fin b) ⊕ Fin p) q)
          (f y)) = fillWord Function.Embedding.inl 0 (Sum.elim (Sum.elim vR (Sum.elim o 0)) vC) := by
      funext y
      rw [fillWord_inl]
      rcases y with ((r | k | j) | c) | z
      · rfl
      · rfl
      · rfl
      · rfl
      · exact z.elim0
    rw [e1, e1]
    have h2 := congrFun (congrFun hUe (Sum.elim (Sum.elim iR (Sum.elim o 0)) iC))
      (Sum.elim (Sum.elim jR (Sum.elim o 0)) jC)
    rw [blankIn, addWord_star_mul_mul, submatrix_apply] at h2
    rw [h2, Matrix.smul_apply, choice_elim, smul_eq_mul, Complex.ofReal_one, inv_one, one_mul, one_mul]
    simp only [G', choice_elim]
    split_ifs with hC
    · rw [unitOp, unitLoad, addWord_star_mul_mul, submatrix_apply, fillWord_inl, fillWord_inl]
      rfl
    · rfl
  have h3 := h1.extend (Equiv.sumAssoc R (Fin s × E) (Fin b)).toEmbedding
  have e2 : choice G' = choice fun w => choice fun x => (fun o : Word ((Fin s × E) ⊕ Fin b) q =>
      unitOp G dec (fun c => o (.inl c)) fun k => o (.inr k)) (Sum.elim x w) := rfl
  rw [e2, Fintype.card_fin] at h3
  have e3 := choice_choice (V := R)
    (fun o : Word ((Fin s × E) ⊕ Fin b) q => unitOp G dec (fun c => o (.inl c)) fun k => o (.inr k))
  rw [← e3]
  exact h3

end Unit

/-! ### A unit that runs a processor -/

namespace Exec
open RegionExecutorDigit

section ProcUnit
variable {L q b T S : ℕ} [NeZero L] [NeZero q] {δ : ℝ} {R : Type*} [Fintype R] [DecidableEq R]

/-- The instructions of the interpreter: the gates of the net and the Weyl operators on two spins. -/
def instrGate (N : GateNet q δ) : Fin N.size ⊕ Label (Fin 2) q → Op (Fin 2) q
  | .inl t => N.gate t
  | .inr l => weylAll l

theorem instrGate_mem (N : GateNet q δ) (t : Fin N.size ⊕ Label (Fin 2) q) :
    instrGate N t ∈ unitary (Op (Fin 2) q) := by
  rcases t with t | l
  · exact N.gate_mem t
  · exact weylAll_mem_unitary l

/-- The instruction for a gate and a choice. -/
def instr (N : GateNet q δ) (g : Op (Fin 2) q) : Choice q → Fin N.size ⊕ Label (Fin 2) q
  | none => .inl (N.idx g)
  | some (l, _) => .inr l

theorem instrGate_instr (N : GateNet q δ) (g : Op (Fin 2) q) (o : Choice q) :
    instrGate N (instr N g o) = N.choose g o := by
  rcases o with _ | ⟨l, s⟩ <;> rfl

/-- The wires of a processor as wires of a unit, for an embedding of its ball into the register. -/
def procUnitEmb {Q : Finset (Site L)} {x : Site L} (ψ : (nbhd {x} S ∩ Q : Finset (Site L)) ↪ R) :
    ProcW Q x b S ↪ R ⊕ (Fin b ⊕ Fin (S + 2)) :=
  ⟨Sum.elim (Sum.elim (fun y => .inl (ψ y)) fun k => .inr (.inl k)) fun j => .inr (.inr (finSumFinEquiv j)),
    by
      intro y y' h
      rcases y with (y | y) | y <;> rcases y' with (y' | y') | y' <;>
        simp_all [ψ.injective.eq_iff, finSumFinEquiv.injective.eq_iff]⟩

/-- **Loading commutes with the extension** of the wires of a processor to the wires of a unit. -/
theorem unitLoad_extendOp {Q : Finset (Site L)} {x : Site L} (ψ : (nbhd {x} S ∩ Q : Finset (Site L)) ↪ R)
    (M : Op (ProcW Q x b S) q) (w : Word (Fin b) q) :
    (unitLoad R (S + 2) w)ᴴ * extendOp (procUnitEmb ψ) M * unitLoad R (S + 2) w =
      extendOp ψ ((loadIn Q x S w)ᴴ * M * loadIn Q x S w) := by
  classical
  ext i j
  rw [unitLoad, addWord_star_mul_mul, submatrix_apply, extendOp_apply, extendOp_apply, loadIn,
    addWord_star_mul_mul, submatrix_apply, fillWord_inl, fillWord_inl]
  -- the words on the wires of the processor
  have hw (v : Word R q) : (fun y => (Sum.elim v fun z => (Sum.elim 0 (Sum.elim w 0) :
      Word (R ⊕ (Fin b ⊕ Fin (S + 2))) q) (Sum.inr z) : Word (R ⊕ (Fin b ⊕ Fin (S + 2))) q)
        (procUnitEmb ψ y)) =
      fillWord (Function.Embedding.inl.trans Function.Embedding.inl) (Sum.elim (Sum.elim 0 w) 0 :
        Word (ProcW Q x b S) q) (fun y => v (ψ y)) := by
    funext y
    rcases y with (y | k) | k
    · exact (fillWord_apply (Function.Embedding.inl.trans Function.Embedding.inl)
        (Sum.elim (Sum.elim 0 w) 0 : Word (ProcW Q x b S) q) (fun y => v (ψ y)) y).symm
    · exact (fillWord_off (Function.Embedding.inl.trans Function.Embedding.inl)
        (Sum.elim (Sum.elim 0 w) 0 : Word (ProcW Q x b S) q) (fun y => v (ψ y)) (y := Sum.inl (Sum.inr k))
        fun z hz => by simp at hz).symm
    · exact (fillWord_off (Function.Embedding.inl.trans Function.Embedding.inl)
        (Sum.elim (Sum.elim 0 w) 0 : Word (ProcW Q x b S) q) (fun y => v (ψ y)) (y := Sum.inr k)
        fun z hz => by simp at hz).symm
  rw [hw, hw]
  refine WordPhase.ite_congr' ?_ rfl rfl
  constructor
  · intro h y hy
    exact h (.inl y) fun h' => hy (by
      obtain ⟨z, -, hz⟩ := mem_map.mp h'
      rcases z with (z | z) | z <;> simp [procUnitEmb] at hz
      exact mem_map.mpr ⟨z, mem_univ _, hz⟩)
  · intro h y hy
    rcases y with y | y
    · exact h y fun h' => hy (by
        obtain ⟨z, -, rfl⟩ := mem_map.mp h'
        exact mem_map.mpr ⟨.inl (.inl z), mem_univ _, rfl⟩)
    · exfalso
      rcases y with k | k
      · exact hy (mem_map.mpr ⟨.inl (.inr k), mem_univ _, rfl⟩)
      · exact hy (mem_map.mpr ⟨.inr (finSumFinEquiv.symm k), mem_univ _, by simp [procUnitEmb]⟩)

end ProcUnit

end Exec

end GibbsDepth

namespace GibbsDepth
namespace Exec

section ProcUnitLCU
variable {L q b T S : ℕ} [NeZero L] [NeZero q] {δ : ℝ} {R : Type*} [Fintype R] [DecidableEq R]
  {E : Type*} [Fintype E] [DecidableEq E]

/-- **A unit runs a processor, on average.** If the description for the choices `l` decodes to the gates of a
circuit on the wires of a processor, with the instructions of the choices, then the average over the choices
of the
phase times the operator of the unit is the operator of the circuit, divided by `(1 + q⁴ δ) ^ s`. -/
theorem unitOp_lcu (N : GateNet q δ) {Q : Finset (Site L)} {x : Site L}
    (ψ : (nbhd {x} S ∩ Q : Finset (Site L)) ↪ R) {s : ℕ} (u v : Fin s → ProcW Q x b S) (huv : ∀ i, u i ≠ v i)
    (g : Fin s → Op (Fin 2) q) (hg : ∀ i, g i ∈ unitary (Op (Fin 2) q))
    (dec : Word E q → Option ((R ⊕ (Fin b ⊕ Fin (S + 2))) × (R ⊕ (Fin b ⊕ Fin (S + 2))) ×
      (Fin N.size ⊕ Label (Fin 2) q)))
    (desc : (Fin s → Choice q) → Word (Fin s × E) q)
    (hdesc : ∀ l i, dec (fun e => desc l (i, e)) =
      some (procUnitEmb ψ (u i), procUnitEmb ψ (v i), instr N (g i) (l i)))
    (w : Word (Fin b) q) :
    ∑ l : Fin s → Choice q, ((∏ i, choiceLaw q δ (l i) / (1 + (q : ℝ) ^ 4 * δ) : ℝ) : ℂ) •
      ((∏ i, N.phase (g i) (l i)) • unitOp (instrGate N) dec (desc l) w) =
    ((((1 + (q : ℝ) ^ 4 * δ) ^ s)⁻¹ : ℝ) : ℂ) •
      extendOp ψ ((loadIn Q x S w)ᴴ * runGates u v g * loadIn Q x S w) := by
  have h1 (l : Fin s → Choice q) : unitOp (instrGate N) dec (desc l) w = extendOp ψ ((loadIn Q x S w)ᴴ *
      runGates u v (fun i => N.choose (g i) (l i)) * loadIn Q x S w) := by
    have e1 : (fun i => dec fun e => desc l (i, e)) =
        fun i => some (procUnitEmb ψ (u i), procUnitEmb ψ (v i), instr N (g i) (l i)) := funext (hdesc l)
    have e2 : (fun i => instrGate N (instr N (g i) (l i))) = fun i => N.choose (g i) (l i) :=
      funext fun i => instrGate_instr N _ _
    rw [unitOp, e1, runDesc_some, e2, runGates_extendOp, unitLoad_extendOp]
  calc _ = ∑ l : Fin s → Choice q, ((∏ i, choiceLaw q δ (l i) / (1 + (q : ℝ) ^ 4 * δ) : ℝ) : ℂ) •
        ((∏ i, N.phase (g i) (l i)) • extendOp ψ ((loadIn Q x S w)ᴴ *
          runGates u v (fun i => N.choose (g i) (l i)) * loadIn Q x S w)) := by simp_rw [h1]
    _ = extendOp ψ ((loadIn Q x S w)ᴴ * (∑ l : Fin s → Choice q,
        ((∏ i, choiceLaw q δ (l i) / (1 + (q : ℝ) ^ 4 * δ) : ℝ) : ℂ) •
          ((∏ i, N.phase (g i) (l i)) • runGates u v fun i => N.choose (g i) (l i))) * loadIn Q x S w) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul]
    _ = _ := by
      rw [N.lcu_runGates u v huv g hg, Matrix.mul_smul, Matrix.smul_mul, map_smul]

/-- **A unit runs the processor of a site, on average**: `θ` times the operator of the record. -/
theorem unitOp_lcu_proc {X : PathSum (Rec b q) (Site L) q} {Q : Finset (Site L)}
    {loc : Word (Fin b) q → Site L}
    (hX : X.Small T S Q loc) (N : GateNet q δ) (x : Site L) (ψ : (nbhd {x} S ∩ Q : Finset (Site L)) ↪ R)
    (dec : Word E q → Option ((R ⊕ (Fin b ⊕ Fin (S + 2))) × (R ⊕ (Fin b ⊕ Fin (S + 2))) ×
      (Fin N.size ⊕ Label (Fin 2) q)))
    (desc : (Fin (gateCount T b S) → Choice q) → Word (Fin (gateCount T b S) × E) q)
    (hdesc : ∀ l i, dec (fun e => desc l (i, e)) = some (procUnitEmb ψ (procGates hX x i).1,
      procUnitEmb ψ (procGates hX x i).2.1, instr N (procGates hX x i).2.2 (l i)))
    (w : Word (Fin b) q) :
    ∑ l : Fin (gateCount T b S) → Choice q, ((∏ i, choiceLaw q δ (l i) / (1 + (q : ℝ) ^ 4 * δ) : ℝ) : ℂ) •
      ((∏ i, N.phase (procGates hX x i).2.2 (l i)) • unitOp (instrGate N) dec (desc l) w) =
    ((((1 + (q : ℝ) ^ 4 * δ) ^ gateCount T b S)⁻¹ : ℝ) : ℂ) • extendOp ψ (procOp hX x w) := by
  rw [unitOp_lcu N ψ _ _ (procGates_ne hX x) _ (procGates_mem hX x) dec desc hdesc w, procGates_load]

end ProcUnitLCU

end Exec
end GibbsDepth
