import LocalExpectations.BranchLists
import LocalExpectations.PitchBounds

/-!
# The precision of the rounded interaction, explicitly

In BranchLists.lean the measurement belongs to a rounded interaction `H'`, and the rounding must have a
precision `ε₀` that depends on the cell size `s` and on the strength `b`. This file gives a lower bound:
`ε₀ ≥ e^(-s^j)`, where the exponent `j` depends only on the range and on the numbers of colours. So only `s^j`
digits of the interaction matter for the measurement, and this enters the temperature dependence of Theorem 1.

* `ExpPowerLE`: bounds by exponentials of powers, as `PowerLE` in PitchBounds.lean.
* `BranchListsSized.exp_roundingConst`: the constant for the sizes of the rounding gates (RoundingLayers.lean)
  is at most `e^(s^j)`, if `1 + b ≤ log s`. It contains the exponential of `e^(C b)`, and this is a power of
  `s`.
* `exists_branchCorrections_sized`, `exists_branch_decay_ops_sized`, `exists_branch_clusters_sized`: the three
  theorems of BranchLists.lean with this bound. The proofs are the same.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly GibbsDepth.Restoration
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

/-! ### Bounds by exponentials of powers -/

/-- `f i ≤ e^((m i)^e)` for all `i`, with one exponent `e`. -/
def ExpPowerLE {ι : Type*} (m : ι → ℕ) (f : ι → ℝ) : Prop := ∃ e : ℕ, ∀ i, f i ≤ Real.exp ((m i : ℝ) ^ e)

namespace ExpPowerLE
variable {ι : Type*} {m : ι → ℕ} {f g : ι → ℝ}

theorem mono (h : ExpPowerLE m g) (hfg : ∀ i, f i ≤ g i) : ExpPowerLE m f := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun i => (hfg i).trans (he i)⟩

theorem exp (h : PowerLE m f) : ExpPowerLE m fun i => Real.exp (f i) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun i => Real.exp_le_exp.mpr (he i)⟩

theorem of_power (h : PowerLE m f) : ExpPowerLE m f :=
  (exp h).mono fun i => by linarith [Real.add_one_le_exp (f i)]

theorem common (hm : ∀ i, 2 ≤ m i) (hf : ExpPowerLE m f) (hg : ExpPowerLE m g) :
    ∃ e : ℕ, ∀ i, f i ≤ Real.exp ((m i : ℝ) ^ e) ∧ g i ≤ Real.exp ((m i : ℝ) ^ e) := by
  obtain ⟨e₁, h₁⟩ := hf
  obtain ⟨e₂, h₂⟩ := hg
  have h : ∀ i, (1 : ℝ) ≤ m i := fun i => by exact_mod_cast (one_le_two.trans (hm i))
  exact ⟨max e₁ e₂, fun i =>
    ⟨(h₁ i).trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ (h i) (le_max_left _ _))),
      (h₂ i).trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ (h i) (le_max_right _ _)))⟩⟩

theorem two_mul_le (hm : ∀ i, 2 ≤ m i) (e : ℕ) (i : ι) : 2 * (m i : ℝ) ^ e ≤ (m i : ℝ) ^ (e + 1) := by
  have h2 : (2 : ℝ) ≤ m i := by exact_mod_cast hm i
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

theorem mul (hm : ∀ i, 2 ≤ m i) (hf : ExpPowerLE m f) (hg : ExpPowerLE m g) (hg0 : ∀ i, 0 ≤ g i) :
    ExpPowerLE m fun i => f i * g i := by
  obtain ⟨e, he⟩ := hf.common hm hg
  refine ⟨e + 1, fun i => ?_⟩
  calc f i * g i ≤ Real.exp ((m i : ℝ) ^ e) * Real.exp ((m i : ℝ) ^ e) :=
        mul_le_mul (he i).1 (he i).2 (hg0 i) (Real.exp_pos _).le
    _ = Real.exp (2 * (m i : ℝ) ^ e) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (two_mul_le hm e i)

theorem add (hm : ∀ i, 2 ≤ m i) (hf : ExpPowerLE m f) (hg : ExpPowerLE m g) :
    ExpPowerLE m fun i => f i + g i := by
  obtain ⟨e, he⟩ := hf.common hm hg
  refine ⟨e + 1, fun i => ?_⟩
  have h1 : (1 : ℝ) ≤ (m i : ℝ) ^ e := one_le_pow₀ (by exact_mod_cast one_le_two.trans (hm i))
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc f i + g i ≤ 2 * Real.exp ((m i : ℝ) ^ e) := by linarith [(he i).1, (he i).2]
    _ ≤ Real.exp 1 * Real.exp ((m i : ℝ) ^ e) := by gcongr
    _ = Real.exp (1 + (m i : ℝ) ^ e) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [two_mul_le hm e i])

end ExpPowerLE

/-! ### The precision of the rounded interaction -/

namespace BranchListsSized
open RoundingLayers

/-- The cell sizes and the strengths that occur. -/
abbrev Scale := {x : ℕ × ℝ // 0 ≤ x.2 ∧ 1 + x.2 ≤ Real.log x.1}

/-- The cell size. -/
def cell (i : Scale) : ℕ := i.1.1

theorem two_le_cell (i : Scale) : 2 ≤ cell i := by
  obtain ⟨⟨s, b⟩, hb, hs⟩ := i
  change 2 ≤ s
  by_contra h
  have h1 : s = 0 ∨ s = 1 := by omega
  rcases h1 with rfl | rfl <;> simp at hs <;> linarith

theorem power_strength : PowerLE cell fun i => i.1.2 := by
  refine PowerLE.self.mono fun i => ?_
  obtain ⟨⟨s, b⟩, hb, hs⟩ := i
  change b ≤ (s : ℝ)
  have h2 : (0 : ℝ) < s := by exact_mod_cast (two_le_cell ⟨⟨s, b⟩, hb, hs⟩ : 2 ≤ s).trans_lt' two_pos
  have h1 := Real.log_le_sub_one_of_pos h2
  dsimp only at hs
  linarith

/-- An exponential of the strength is a power of the cell size. -/
theorem power_exp_strength (a : ℝ) : PowerLE cell fun i => Real.exp (a * i.1.2) := by
  refine ⟨⌈a⌉₊, fun i => ?_⟩
  obtain ⟨⟨s, b⟩, hb, hs⟩ := i
  change Real.exp (a * b) ≤ (s : ℝ) ^ ⌈a⌉₊
  have h2 : (0 : ℝ) < s := by exact_mod_cast (two_le_cell ⟨⟨s, b⟩, hb, hs⟩ : 2 ≤ s).trans_lt' two_pos
  dsimp only at hs hb
  have h1 : (s : ℝ) ^ ⌈a⌉₊ = Real.exp (⌈a⌉₊ * Real.log s) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log h2, Real.rpow_natCast]
  rw [h1]
  refine Real.exp_le_exp.mpr (mul_le_mul (Nat.le_ceil a) (by linarith) hb (Nat.cast_nonneg _))

variable (M : ℕ)

theorem power_cellBound : PowerLE cell fun i => cellBound M (cell i) :=
  ((PowerLE.const_mul two_le_cell (7 * M) PowerLE.self fun _ => Nat.cast_nonneg _).pow
    (fun _ => by positivity) 2).mono fun i => by rw [cellBound, mul_assoc]

theorem power_genConst : PowerLE cell fun i => genConst M (cell i) := by
  have h1 := power_cellBound M
  have h0 : ∀ i, 0 ≤ cellBound M (cell i) := fun i => cellBound_nonneg _ _
  have h2 := (h1.add two_le_cell (PowerLE.const two_le_cell 2)).const_mul two_le_cell 2
    fun i => by have := h0 i; positivity
  exact ((PowerLE.const two_le_cell flowConst).add two_le_cell (h2.const_mul two_le_cell secondConst
    fun i => by have := h0 i; positivity)).mono fun i => by rw [genConst]

/-- **The constant for the rounding gates** is at most the exponential of a power of the cell size. -/
theorem exp_roundingConst : ExpPowerLE cell fun i => roundingConst M (cell i) i.1.2 := by
  have hm := two_le_cell
  have hf := flowConst_nonneg
  have hpos : ∀ x : ℝ, 0 ≤ Real.exp x := fun x => (Real.exp_pos x).le
  have hb0 : ∀ i : Scale, 0 ≤ i.1.2 := fun i => i.2.1
  have hb1 : ∀ i : Scale, 0 ≤ 1 + i.1.2 := fun i => by linarith [hb0 i]
  have hc0 : ∀ i, 0 ≤ cellBound M (cell i) := fun i => cellBound_nonneg _ _
  have hcb0 : ∀ i : Scale, 0 ≤ cellBound M (cell i) * i.1.2 := fun i => mul_nonneg (hc0 i) (hb0 i)
  have hg0 : ∀ i, 0 ≤ genConst M (cell i) := fun i => genConst_nonneg _ _
  have two : ExpPowerLE cell fun _ => (2 : ℝ) := .of_power (PowerLE.const hm 2)
  have pc := power_cellBound M
  have pg := power_genConst M
  have pcb : PowerLE cell fun i => cellBound M (cell i) * i.1.2 := pc.mul power_strength hc0 hb0
  have pfcb : PowerLE cell fun i => flowConst * (cellBound M (cell i) * i.1.2) := pcb.const_mul hm _ hcb0
  have p1b : PowerLE cell fun i => 1 + i.1.2 := (PowerLE.const hm 1).add hm power_strength
  -- the constant for the change of a step
  have s1 : ExpPowerLE cell fun i => Real.exp (flowConst * i.1.2) := .of_power (power_exp_strength flowConst)
  have s2 : PowerLE cell fun i => Real.exp (4 * (flowConst * i.1.2)) :=
    (power_exp_strength (4 * flowConst)).mono fun i => by rw [mul_assoc]
  have s3 : PowerLE cell fun i => genConst M (cell i) * (1 + i.1.2) := pg.mul p1b hg0 hb1
  have s4 : ExpPowerLE cell fun i => Real.exp (4 * (flowConst * i.1.2)) * genConst M (cell i) :=
    .of_power (s2.mul pg (fun _ => hpos _) hg0)
  have s5 : ExpPowerLE cell fun i => Real.exp (Real.exp (4 * (flowConst * i.1.2)) *
      (genConst M (cell i) * (1 + i.1.2))) :=
    .exp (s2.mul s3 (fun _ => hpos _) fun i => mul_nonneg (hg0 i) (hb1 i))
  have hstep : ExpPowerLE cell fun i => stepConst M (cell i) i.1.2 :=
    s1.mul hm (s4.mul hm s5 fun _ => hpos _) fun i => mul_nonneg (mul_nonneg (hpos _) (hg0 i)) (hpos _)
  -- the constant for the change of a block
  have b1 : ExpPowerLE cell fun i => Real.exp (2 * (flowConst * (cellBound M (cell i) * i.1.2))) :=
    .exp (pfcb.const_mul hm 2 fun i => mul_nonneg hf (hcb0 i))
  have b2 : ExpPowerLE cell fun i => 2 * Real.exp (flowConst * (cellBound M (cell i) * i.1.2)) :=
    two.mul hm (.exp pfcb) fun _ => hpos _
  have b3 : ExpPowerLE cell fun i => cellBound M (cell i) * (1 + i.1.2) := .of_power (pc.mul p1b hc0 hb1)
  have hblock : ExpPowerLE cell fun i => blockConst M (cell i) i.1.2 :=
    (b1.mul hm (hstep.mul hm b3 fun i => mul_nonneg (hc0 i) (hb1 i)) fun i =>
      mul_nonneg (stepConst_nonneg _ _ _) (mul_nonneg (hc0 i) (hb1 i))).mul hm b2 fun i => by positivity
  -- the constant for the change of a cell
  have c1 : ExpPowerLE cell fun i => cellBound M (cell i) * Real.exp (2 * (cellBound M (cell i) * i.1.2)) :=
    (ExpPowerLE.of_power pc).mul hm (.exp (pcb.const_mul hm 2 hcb0)) fun _ => hpos _
  have hcell : ExpPowerLE cell fun i => cellConst M (cell i) i.1.2 :=
    c1.mul hm (two.mul hm (.exp pcb) fun _ => hpos _) fun i => by positivity
  have hbase : ExpPowerLE cell fun i => baseConst M (cell i) i.1.2 :=
    (hblock.add hm hcell).add hm (.of_power (PowerLE.const hm (2 * Real.exp 1)))
  -- the number of the gates and the cost of the moves
  have hs0 : ∀ i, (0 : ℝ) ≤ cell i := fun i => Nat.cast_nonneg _
  have sq : ∀ a : ℕ, PowerLE cell fun i => ((a * cell i : ℝ) + 1) ^ 2 := fun a =>
    ((PowerLE.self.const_mul hm a hs0).add hm (PowerLE.const hm 1)).pow
      (fun i => by have := hs0 i; positivity) 2
  have n1 : PowerLE cell fun i => (((2 * (roundingDiam M * cell i) + 1) ^ 2 + 1 : ℕ) : ℝ) :=
    ((sq (2 * roundingDiam M)).add hm (PowerLE.const hm 1)).mono fun i => by
      push_cast; exact le_of_eq (by ring)
  have n2 : PowerLE cell fun i => ((385 * ((2 * (3 * (M * cell i)) + 1) ^ 2 *
      (2 * (385 * (3 * (M * cell i))) + 1) ^ 2) : ℕ) : ℝ) :=
    (((sq (6 * M)).mul (sq (2310 * M)) (fun i => by positivity) fun i => by positivity).const_mul hm 385
      fun i => by positivity).mono fun i => by push_cast; exact le_of_eq (by ring)
  have h1 : ∀ i : Scale, 0 ≤ (flowConst + 1) * (cellBound M (cell i) * i.1.2) := fun i =>
    mul_nonneg (by linarith) (hcb0 i)
  have hmove : PowerLE cell fun i => 2 * moveCost 385 (3 * (M * cell i))
      ((flowConst + 1) * (cellBound M (cell i) * i.1.2)) :=
    (n2.mul (pcb.const_mul hm _ hcb0) (fun i => Nat.cast_nonneg _) h1).const_mul hm 2 fun i =>
      mul_nonneg (Nat.cast_nonneg _) (h1 i)
  exact (ExpPowerLE.of_power n1).mul hm (hbase.mul hm (.exp hmove) fun _ => hpos _) fun i =>
    mul_nonneg (baseConst_nonneg (hb0 i)) (hpos _)

/-- **The precision is not too small.** Here `t = log (1 + e^{-c s log s})` is the allowed logarithm of a
rounding gate. -/
theorem exists_precision_ge (r₀ : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ j : ℕ, ∀ (s : ℕ) (b : ℝ), 0 ≤ b → 1 + b ≤ Real.log s → Real.exp (-(s : ℝ) ^ j) ≤
      min 1 (Real.log (1 + Real.exp (-(c * (s * Real.log s)))) / (|roundingConst M s b| + 1)) /
        2 ^ (2 * r₀ + 1) ^ 2 := by
  have hm := two_le_cell
  have ps : PowerLE cell fun i => (cell i : ℝ) := PowerLE.self
  have h1 : ExpPowerLE cell fun i => Real.exp (c * (cell i * cell i)) :=
    ExpPowerLE.exp ((ps.mul ps (fun _ => Nat.cast_nonneg _) fun _ => Nat.cast_nonneg _).const_mul hm c
      fun i => by positivity)
  have h2 : ExpPowerLE cell fun i => roundingConst M (cell i) i.1.2 + 1 :=
    (exp_roundingConst M).add hm (ExpPowerLE.of_power (PowerLE.const hm 1))
  have hA : ∀ i : Scale, 0 ≤ roundingConst M (cell i) i.1.2 := fun i => roundingConst_nonneg i.2.1
  obtain ⟨j, hj⟩ := (ExpPowerLE.of_power (PowerLE.const hm (2 * 2 ^ (2 * r₀ + 1) ^ 2))).mul hm
    (h2.mul hm h1 fun _ => (Real.exp_pos _).le) fun i => mul_nonneg (by linarith [hA i]) (Real.exp_pos _).le
  refine ⟨j, fun s b hb hs => ?_⟩
  have h3 := hj ⟨(s, b), hb, hs⟩
  have h4 := hA ⟨(s, b), hb, hs⟩
  have h5 : 2 ≤ s := two_le_cell ⟨(s, b), hb, hs⟩
  change 2 * 2 ^ (2 * r₀ + 1) ^ 2 * ((roundingConst M s b + 1) * Real.exp (c * (s * s))) ≤
    Real.exp ((s : ℝ) ^ j) at h3
  change 0 ≤ roundingConst M s b at h4
  rw [abs_of_nonneg h4]
  obtain ⟨A, hA'⟩ : ∃ A, A = roundingConst M s b := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 ^ (2 * r₀ + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hA'] at h3 h4 ⊢
  rw [← hN] at h3 ⊢
  have hN0 : 0 < N := by rw [hN]; positivity
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hlog : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hlog' : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  -- the allowed size of a gate
  obtain ⟨y, hy⟩ : ∃ y, y = c * (s * Real.log s) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hyc : y ≤ c * (s * s) := by rw [hy]; gcongr
  rw [← hy]
  have ht : Real.exp (-y) / 2 ≤ Real.log (1 + Real.exp (-y)) := by
    have h6 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h7 := Real.exp_pos (-y)
    have h8 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + Real.exp (-y))
    refine le_trans ?_ h8
    have h9 : 1 - (1 + Real.exp (-y))⁻¹ = Real.exp (-y) / (1 + Real.exp (-y)) := by field_simp; ring
    rw [h9]
    exact div_le_div_of_nonneg_left h7.le (by linarith) (by linarith)
  have h6 : 2 * N * ((A + 1) * Real.exp y) ≤ Real.exp ((s : ℝ) ^ j) := by
    refine le_trans ?_ h3
    gcongr
  have hyy : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE : Real.exp (-(s : ℝ) ^ j) * Real.exp ((s : ℝ) ^ j) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he0 := Real.exp_pos (-(s : ℝ) ^ j)
  have h7 : Real.exp (-(s : ℝ) ^ j) * (2 * N * ((A + 1) * Real.exp y)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h6 he0.le).trans_eq hE
  have h8 : 1 ≤ Real.exp y := Real.one_le_exp hy0
  rw [le_div_iff₀ hN0]
  refine le_min ?_ ?_
  · have h9 : N ≤ 2 * N * ((A + 1) * Real.exp y) := by
      have h10 : 1 ≤ (A + 1) * Real.exp y := one_le_mul_of_one_le_of_one_le (by linarith) h8
      nlinarith
    exact (mul_le_mul_of_nonneg_left h9 he0.le).trans h7
  · rw [le_div_iff₀ (by linarith)]
    refine le_trans ?_ ht
    rw [le_div_iff₀ two_pos]
    calc Real.exp (-(s : ℝ) ^ j) * N * (A + 1) * 2
        = Real.exp (-(s : ℝ) ^ j) * (2 * N * ((A + 1) * Real.exp y)) * Real.exp (-y) := by
          calc _ = Real.exp (-(s : ℝ) ^ j) * (2 * N * (A + 1)) * 1 := by ring
            _ = Real.exp (-(s : ℝ) ^ j) * (2 * N * (A + 1)) * (Real.exp y * Real.exp (-y)) := by rw [hyy]
            _ = _ := by ring
      _ ≤ 1 * Real.exp (-y) := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
      _ = _ := one_mul _

end BranchListsSized

open BranchListsSized

/-! ### The theorems on the branches with an explicit precision -/

/-- **The corrections are small.** The constants `K`, `C₀`, `c` depend only on the range and on `M`. For every
cell size `s` and every bound `b` there is a precision `ε₀`: if the terms of `H` and `H'` differ by at most
`ε₀`, then the corrections form a list as in Lemma 4, and all of them are close to the identity. This is
`exists_branchCorrections` with a lower bound for `ε₀`. -/
theorem exists_branchCorrections_sized (r₀ M : ℕ) : ∃ (K j : ℕ) (C₀ c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ (s : ℕ) (b : ℝ), C₀ * (1 + b) ≤ Real.log s → ∃ ε₀ : ℝ, Real.exp (-(s : ℝ) ^ j) ≤ ε₀ ∧
      ∀ {L q : ℕ} [NeZero L] [NeZero q] {b₁ b₂ : ℝ}
      (H : Interaction L q r₀ b₁) (H' : Interaction L q r₀ b₂) (G : Scales L r₀), b₁ ≤ b → b₂ ≤ b → G.M = M →
      G.s = s → (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
        PreparationList Site.dist K correctionCount s c (branchCorrections G H H') ∧
        ∀ p ∈ branchCorrections G H H', ∀ g ∈ p.2, g.size ≤ Real.exp (-(c * (p.1 * Real.log p.1))) := by
  obtain ⟨C₁, K₁, c₁, hC₁, hc₁, h₁⟩ := thermal_list_of_scales r₀ M
  obtain ⟨C₂, K₂, c₂, hC₂, hc₂, h₂⟩ := oriented_base r₀ M
  obtain ⟨j, hj⟩ := exists_precision_ge M r₀ (lt_min hc₁ hc₂)
  refine ⟨K₁ + K₂ + roundingDiam M, j, max C₁ C₂, min c₁ c₂, hC₁.trans (le_max_left _ _), lt_min hc₁ hc₂,
    fun s b hs => ?_⟩
  by_cases hb : 0 ≤ b
  swap
  · -- there is no interaction with a negative bound
    exact ⟨1, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)), fun H _ _ hb₁ _ _ _ _ =>
      absurd ((strength_nonneg H).trans hb₁) hb⟩
  have hj := hj s b hb ((le_mul_of_one_le_left (by linarith) (hC₁.trans (le_max_left _ _))).trans hs)
  set c := min c₁ c₂ with hc
  set A := RoundingLayers.roundingConst M s b with hA
  set t := Real.log (1 + Real.exp (-(c * (s * Real.log s)))) with ht
  have ht0 : 0 < t := Real.log_pos (by linarith [Real.exp_pos (-(c * (s * Real.log s)))])
  set N : ℝ := 2 ^ (2 * r₀ + 1) ^ 2 with hN
  have hN0 : 0 < N := by positivity
  refine ⟨min 1 (t / (|A| + 1)) / N, hj, ?_⟩
  intro L q _ _ b₁ b₂ H H' G hb₁ hb₂ hM hGs hd
  have hb₁0 := strength_nonneg H
  have hb₂0 := strength_nonneg H'
  have hs₁ : C₁ * (1 + b₁) ≤ Real.log G.s := by
    rw [hGs]
    exact (mul_le_mul (le_max_left _ _) (by linarith) (by linarith)
      (by linarith [le_max_left C₁ C₂])).trans hs
  have hs₂ : C₂ * (1 + b₂) ≤ Real.log G.s := by
    rw [hGs]
    exact (mul_le_mul (le_max_right _ _) (by linarith) (by linarith)
      (by linarith [le_max_right C₁ C₂])).trans hs
  obtain ⟨-, h₃, -⟩ := h₁ H G hM hs₁
  obtain ⟨-, ⟨h₄, h₅⟩, -, -⟩ := h₂ H' G hM hs₂
  have hlen : ∀ j, 0 ≤ (G.len j : ℝ) * Real.log (G.len j) := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast G.len_pos j))
  have hs0 : 0 ≤ (G.s : ℝ) * Real.log G.s := by have := hlen 0; rwa [G.len_zero] at this
  -- the sizes of the three kinds of gates
  have hw₁ : ∀ j < G.p, ∀ g ∈ (G.lengthLayers H j).flatten,
      g.size ≤ Real.exp (-(c * (G.len j * Real.log (G.len j)))) := fun j hj g hg => by
    refine ((h₃ j hj).2.1 g hg).trans (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (hlen j)
    rw [hc]; linarith
  have hw₂ : ∀ g ∈ (G.physLayers H' 0).flatten, g.size ≤ Real.exp (-(c * (G.s * Real.log G.s))) :=
    fun g hg => by
    refine (h₅ g hg).trans (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hs0
    rw [hc]; linarith
  have hclose : Close H H' (min 1 (t / (|A| + 1))) := by
    have h := Close.of_terms hd
    rwa [← hN, mul_div_cancel₀ _ hN0.ne'] at h
  have hw₃ : ∀ g ∈ (roundingLayers G H H').flatten, g.size ≤ Real.exp (-(c * (G.s * Real.log G.s))) :=
    fun g hg => by
    refine (RoundingLayers.size_roundingLayers G hb₁ hb₂ hclose (min_le_left _ _) g hg).trans ?_
    have h₆ : RoundingLayers.roundingConst G.M G.s b * min 1 (t / (|A| + 1)) ≤ t := by
      rw [hM, hGs, ← hA]
      calc A * min 1 (t / (|A| + 1)) ≤ |A| * (t / (|A| + 1)) :=
            mul_le_mul (le_abs_self A) (min_le_right _ _) (le_min zero_le_one (by positivity)) (abs_nonneg A)
        _ ≤ (|A| + 1) * (t / (|A| + 1)) := by gcongr; linarith
        _ = t := mul_div_cancel₀ _ (by positivity)
    have h₇ := Real.exp_le_exp.mpr h₆
    have h₈ : Real.exp t = 1 + Real.exp (-(c * (s * Real.log s))) := Real.exp_log (by positivity)
    rw [h₈, hGs] at h₇
    rw [hGs]
    linarith
  have hw₄ : ∀ g ∈ (roundingLayers G H H' ++ G.physLayers H' 0).flatten,
      g.size ≤ Real.exp (-(c * (G.s * Real.log G.s))) := fun g hg => by
    rw [List.flatten_append, List.mem_append] at hg
    exact hg.elim (hw₃ g) (hw₂ g)
  -- the two parts of the list
  have p₁ : PreparationList Site.dist (K₁ + K₂ + roundingDiam M) (2 * 256) G.s c
      (stageList G.len (G.lengthLayers H) G.p) :=
    preparationList_stageList (fun j _ => by
      rw [G.len_succ]; exact Nat.mul_le_mul_right _ (le_trans (by norm_num) G.hM)) (fun j _ => G.s_le_len j)
      (fun j hj => (h₃ j hj).1.mono le_rfl (Nat.mul_le_mul_right _ (by omega))) hw₁
  have p₂ : IsBranch (385 * 16 + 256) ((K₁ + K₂ + roundingDiam M) * G.s)
      (Real.exp (-(c * (G.s * Real.log G.s)))) (roundingLayers G H H' ++ G.physLayers H' 0) := by
    refine ⟨((layered_roundingLayers G H H').mono le_rfl ?_).append (h₄.mono le_rfl ?_), fun g hg =>
      Or.inr (hw₄ g hg)⟩
    · rw [hM]; exact Nat.mul_le_mul_right _ (by omega)
    · exact Nat.mul_le_mul_right _ (by omega)
  have hP := p₁.append_branch p₂
  refine ⟨hGs ▸ hP, fun p hp g hg => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨j, hj, e, hl⟩ := mem_stageList hp
    rw [e]
    exact hw₁ j hj g (List.mem_flatten.mpr ⟨_, hl, hg⟩)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact hw₄ g (List.mem_flatten.mpr ⟨_, hl, hg⟩)

open BranchVector

/-- **Lemma 4 for the branches of the measurement.** Let `k` be the number of layers of the label patterns.
There are numbers `Q`, `C₀`, `c` that depend only on the range `R` and on `k`, and for every cell size `s` and
every bound `b` there is a precision `ε₀`, such that the following holds. Let `H'` be a rounding of `H` with
this precision, and let `Bs` be the layers of a pattern, of diameter at most `ρ` and with small changes of
size at most `η`. If `η` and `e^{-c s log s}` are at most the inverse of `ξ = Q ρ⁹`, then in the vector
prepared by any ordered part of the list `branchOps G H H' Bs` the correlations decay with the length `ξ`.
This is `exists_branch_decay_ops` with a lower bound for `ε₀`. -/
theorem exists_branch_decay_ops_sized (R k : ℕ) : ∃ (Q j : ℕ) (C₀ c : ℝ), 1 ≤ Q ∧ 1 ≤ C₀ ∧ 0 < c ∧
    ∀ (s : ℕ) (b : ℝ), C₀ * (1 + b) ≤ Real.log s → ∃ ε₀ : ℝ,
      Real.exp (-(s : ℝ) ^ j) ≤ ε₀ ∧
      ∀ {L q : ℕ} [NeZero L] [NeZero q] {b₁ b₂ : ℝ} (H : Interaction L q R b₁) (H' : Interaction L q R b₂)
        (G : Scales L R), b₁ ≤ b → b₂ ≤ b → G.M = 10000 → G.s = s → (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
      (GibbsDepth.gibbsRoot H.energy * (frame G H)ᴴ =
        gprod ((branchCorrections G H H').map Prod.snd).flatten * G.tiltAmp H') ∧
      ∀ {ρ : ℕ} {η : ℝ} {Bs : List (List (Gate (Spins L) q))}, PatternLayers k ρ η Bs → 1 ≤ ρ → 0 ≤ η →
        (Q * ρ ^ 9 : ℕ) * η ≤ 1 → (Q * ρ ^ 9 : ℕ) * Real.exp (-(c * (s * Real.log s))) ≤ 1 →
        ∀ {gs : List (Gate (Spins L) q)}, gs.Sublist (branchOps G H H' Bs) → ∀ (w : Word (Spins L) q)
          {X Y : Finset (Spins L)} {A B : Op (Spins L) q} {l : ℕ}, SupportedOn X A → SupportedOn Y B →
          (∀ x ∈ X, ∀ y ∈ Y, l ≤ Site.dist (Spins.pos x) (Spins.pos y)) →
          ‖vecCov (gprod gs *ᵥ Pi.single w 1) A B‖ ≤
            5 * #X * #Y * ‖A‖ * ‖B‖ * Real.exp (-(l / (Q * ρ ^ 9 : ℕ))) := by
  obtain ⟨K, j, C₁, c, hC₁, hc, h₁⟩ := exists_branchCorrections_sized R 10000
  obtain ⟨C₂, hC₂, h₂⟩ := root_mul_frame_rounded R 10000
  obtain ⟨s₀, hs₀, h₃⟩ := exists_branch_decay_torus.{0} hc
  have hQ := BranchDecay.one_le_branchConst (K := K) (M := correctionCount) (k := k) (D := 4 * 4) (dim := 2)
  refine ⟨BranchDecay.branchConst K correctionCount k (4 * 4) 2, j, max (max C₁ C₂) s₀, c / 2, hQ,
    hC₁.trans ((le_max_left _ _).trans (le_max_left _ _)), half_pos hc, fun s b hs => ?_⟩
  set C₀ := max (max C₁ C₂) (s₀ : ℝ) with hC₀
  have hC₁₀ : C₁ ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂₀ : C₂ ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  by_cases hb : 0 ≤ b
  swap
  · -- there is no interaction with a negative bound
    exact ⟨1, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)), fun H _ _ hb₁ _ _ _ _ =>
      absurd ((strength_nonneg H).trans hb₁) hb⟩
  have hs₁ : C₁ * (1 + b) ≤ Real.log s := (mul_le_mul_of_nonneg_right hC₁₀ (by linarith)).trans hs
  obtain ⟨ε₀, hε₀, h₄⟩ := h₁ s b hs₁
  refine ⟨ε₀, hε₀, fun {L q} _ _ {b₁ b₂} H H' G hb₁ hb₂ hM hGs hd => ⟨?_, ?_⟩⟩
  · refine h₂ H H' G hM ?_
    rw [hGs]
    have hb₂0 := strength_nonneg H'
    exact (mul_le_mul hC₂₀ (by linarith) (by linarith) (by linarith)).trans hs
  · intro ρ η Bs hB hρ hη h₅ h₆ gs hgs w X Y A B l hA hB' hl
    obtain ⟨h₇, h₈⟩ := h₄ H H' G hb₁ hb₂ hM hGs hd
    have hs₂ : s₀ ≤ s := by
      have h₉ : (s₀ : ℝ) ≤ Real.log s := by
        calc (s₀ : ℝ) ≤ C₀ := le_max_right _ _
          _ ≤ C₀ * (1 + b) := le_mul_of_one_le_right (by linarith) (by linarith)
          _ ≤ _ := hs
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, Nat.cast_zero, Real.log_zero] at h₉
        have : s₀ ≤ 0 := by exact_mod_cast h₉
        omega
      · have h₁₀ := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr h : (0 : ℝ) < s)
        have : (s₀ : ℝ) ≤ s := by linarith
        exact_mod_cast this
    exact h₃ (fun x => (Spins.card_pos x).le) hs₂ hρ hη (hB.branchList h₇ h₈) h₅ h₆ hgs w hA hB' hl

/-- **Decay of correlations in the branches**, for operators on the registers and for operators on the sites.
The numbers `Q`, `C₀`, `c` depend only on the range `R` and on the numbers `c₁`, `c₂` of colors of the two
passes. The precision `ε₀` depends also on the cell size `s` and on the bound `b`. The interaction `H'` is a
rounding of `H`, the passes `D`, `C` belong to the oriented amplitude of `H'`, and `N` are the operations of a
label pattern `𝒬`. The decay length is `Q ρ⁹`, where `ρ` bounds the diameters of the regions of the passes.
The last four conditions say that `Q ρ⁹` times the errors of the passes and of the corrections is at most one.
This is `exists_branch_clusters` with a lower bound for `ε₀`. -/
theorem exists_branch_clusters_sized (R c₁ c₂ : ℕ) : ∃ (Q j : ℕ) (C₀ c : ℝ), 1 ≤ Q ∧ 1 ≤ C₀ ∧ 0 < c ∧
    ∀ (s : ℕ) (b : ℝ), C₀ * (1 + b) ≤ Real.log s → ∃ ε₀ : ℝ,
      Real.exp (-(s : ℝ) ^ j) ≤ ε₀ ∧
      ∀ {L q : ℕ} [NeZero L] [NeZero q] {b₁ b₂ : ℝ} (H : Interaction L q R b₁) (H' : Interaction L q R b₂)
        (G : Scales L R), b₁ ≤ b → b₂ ≤ b → G.M = 10000 → G.s = s → (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
      ∀ {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ} {ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ}
        {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v} {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ}
        (𝒬 : Pattern C ζ₁ ζ₂) (N : Matrix (Word (Site L) q) (Word (Reg L) q) ℂ), 𝒬.matrix = G.tiltAmp H' * N →
        (∀ v, DiamLE (D.region v) ρ) → (∀ e, DiamLE (C.region e) ρ) → 1 ≤ ρ →
        (Q * ρ ^ 9 : ℕ) * (6 * η) ≤ 1 → (Q * ρ ^ 9 : ℕ) * (ζ₁ * Real.exp Λ₁) ≤ 1 →
        (Q * ρ ^ 9 : ℕ) * (ζ₂ * Real.exp Λ₂) ≤ 1 → (Q * ρ ^ 9 : ℕ) * Real.exp (-(c * (s * Real.log s))) ≤ 1 →
          Clusters (Prod.fst : Reg L → Site L) (Q * ρ ^ 9 : ℕ) (branchMatrix G H N)ᴴ ∧
          Clusters (id : Site L → Site L) (Q * ρ ^ 9 : ℕ) (branchMatrix G H N) := by
  obtain ⟨Q₀, j, C₀, c, hQ₀, hC₀, hc, h₁⟩ := exists_branch_decay_ops_sized R (c₁ + c₂ + 6)
  refine ⟨5 * Q₀, j, C₀, c, by omega, hC₀, hc, fun s b hs => ?_⟩
  obtain ⟨ε₀, hε₀, h₂⟩ := h₁ s b hs
  refine ⟨ε₀, hε₀, ?_⟩
  intro L q _ _ b₁ b₂ H H' G hb₁ hb₂ hM hGs hd n _ sq δ₁ Λ₁ δ₂ Λ₂ η ρ D exc ξ C ζ₁ ζ₂ 𝒬 N hN hr₁ hr₂ hρ
    k₁ k₂ k₃ k₄
  obtain ⟨h₃, h₄⟩ := h₂ H H' G hb₁ hb₂ hM hGs hd
  set Ξ : ℕ := Q₀ * ρ ^ 9 with hΞ
  have hΞ1 : 1 ≤ Ξ := Nat.mul_pos hQ₀ (Nat.pow_pos hρ)
  have hΞ0 : (0 : ℝ) < Ξ := by exact_mod_cast hΞ1
  have e : ((5 * Q₀ * ρ ^ 9 : ℕ) : ℝ) = 5 * Ξ := by rw [hΞ]; push_cast; ring
  rw [e] at k₁ k₂ k₃ k₄ ⊢
  have key : ∀ {x : ℝ}, 5 * (Ξ : ℝ) * x ≤ 1 → x ≤ (Ξ : ℝ)⁻¹ := fun {x} hx => by
    rw [← one_div, le_div_iff₀ hΞ0]
    rcases le_total x 0 with h0 | h0
    · nlinarith
    · nlinarith
  obtain ⟨a, Bs, ha, hlen, hBs, hv⟩ := 𝒬.exists_layers hr₁ hr₂ (key k₁) (key k₂) (key k₃)
  have hB : PatternLayers (c₁ + c₂ + 6) ρ (Ξ : ℝ)⁻¹ Bs := ⟨hlen, fun l hl => (hBs l hl).1,
    fun l hl g hg => ((hBs l hl).2 g hg).1, fun l hl g hg => ((hBs l hl).2 g hg).2⟩
  have hvec := asVector_branchMatrix h₃ 𝒬 hN hv
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  -- the decay for operators of norm at most one on images of sets
  have decay : ∀ (X Y : Finset (Spins L)) (F F' : Op (Spins L) q) (d : ℕ), SupportedOn X F →
      SupportedOn Y F' →
      ‖F‖ ≤ 1 → ‖F'‖ ≤ 1 → (∀ x ∈ X, ∀ y ∈ Y, d ≤ Site.dist (Spins.pos x) (Spins.pos y)) →
      ‖vecCov (asVector (branchMatrix G H N)) F F'‖ ≤ 5 * Ξ * #X * #Y * Real.exp (-(d / (5 * Ξ))) := by
    intro X Y F F' d hF hF' hF1 hF1' hd'
    rw [hvec, vecCov_smul ha']
    refine (h₄ hB hρ (inv_nonneg.mpr hΞ0.le) (mul_inv_cancel₀ hΞ0.ne').le ?_ (List.Sublist.refl _) 0
      hF hF' hd').trans ?_
    · have := Real.exp_pos (-(c * (s * Real.log s)))
      nlinarith
    · have h₅ : (1 : ℝ) ≤ Ξ := by exact_mod_cast hΞ1
      have h₆ : (d : ℝ) / (5 * Ξ) ≤ d / Ξ := by
        gcongr
        linarith
      calc 5 * (#X : ℝ) * #Y * ‖F‖ * ‖F'‖ * Real.exp (-(d / (Ξ : ℕ)))
          ≤ 5 * (#X : ℝ) * #Y * 1 * 1 * Real.exp (-(d / (5 * Ξ))) := by gcongr
        _ = 5 * 1 * #X * #Y * Real.exp (-(d / (5 * Ξ))) := by ring
        _ ≤ _ := by gcongr
  constructor
  · refine BranchLists.clusters_cols fun X Y F F' d hF hF' hF1 hF1' hd' => ?_
    have h₅ := decay (X.map Function.Embedding.inr) (Y.map Function.Embedding.inr) _ _ d
      (supportedOn_extendOp Function.Embedding.inr hF) (supportedOn_extendOp Function.Embedding.inr hF')
      ((norm_extendOp _ F).le.trans hF1) ((norm_extendOp _ F').le.trans hF1') (by
        intro x hx y hy
        obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
        exact hd' x' hx' y' hy')
    rwa [card_map, card_map] at h₅
  · refine BranchLists.clusters_rows fun X Y F F' d hF hF' hF1 hF1' hd' => ?_
    have h₅ := decay (X.map Function.Embedding.inl) (Y.map Function.Embedding.inl) _ _ d
      (supportedOn_extendOp Function.Embedding.inl hF) (supportedOn_extendOp Function.Embedding.inl hF')
      ((norm_extendOp _ F).le.trans hF1) ((norm_extendOp _ F').le.trans hF1') (by
        intro x hx y hy
        obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
        exact hd' x' hx' y' hy')
    rwa [card_map, card_map] at h₅

end LocalExpectations
