import LocalExpectations.QueryProgram
import LocalExpectations.StepPrograms

/-!
# The programs of Proposition 2 for one torus

`Rules.exists_implementation`: rules for one torus with the accuracy `η` give programs as in
`Implementation.Correct`, with an accuracy that is worse by a constant factor.

* The preprocessing writes the tables of the interpreter for the steps and for the queries. It does not toss
  coins, and the first label is arbitrary.
* A step is the routine of StepPrograms.lean with the circuits `Rules.exists_prob` for the conditional
  probabilities.
* A query is the program of QueryProgram.lean.
* `Rules.exists_places` is the layout of the memory: the input, the label, the numbers of a query, then a
  workspace, and then the tables.
* `Rules.prepareCost`, `Rules.stepCost`, `Rules.queryCost` are explicit bounds for the numbers of bit
  operations.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

open Source FixedPoint Program

/-! ### Interactions with the same energy -/

theorem gibbsEnergy_congr {V : Type*} [Fintype V] [DecidableEq V] {K K' : Op V 2} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (h : K = K') : gibbsEnergy K hK = gibbsEnergy K' hK' := by
  subst h
  rfl

theorem heis_congr {V : Type*} [Fintype V] [DecidableEq V] {K K' : Op V 2} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (h : K = K') (t : ℝ) : heis K hK t = heis K' hK' t := by
  subst h
  rfl

/-- The conclusion of Proposition 1 depends only on the energy. -/
theorem GoodMeasurement.of_energy_eq {L R d : ℕ} [NeZero L] {b b' Λ : ℝ} {H : Interaction L 2 R b}
    {H' : Interaction L 2 R b'} {ℳ : Measurement (Word (Site L) 2) (Fin d) (Fin 2)}
    (hℳ : GoodMeasurement H' Λ ℳ) (h : H'.energy = H.energy) : GoodMeasurement H Λ ℳ where
  law_ge z := by
    rw [gibbsEnergy_congr (energy_isHermitian H) (energy_isHermitian H') h.symm]
    exact hℳ.law_ge z
  comparison t ht := by
    rw [gibbsEnergy_congr (energy_isHermitian H) (energy_isHermitian H') h.symm,
      heis_congr (energy_isHermitian H) (energy_isHermitian H') h.symm]
    exact hℳ.comparison t ht

namespace Rules
variable {L R k : ℕ} [NeZero L] {b : ℝ} {p : ℕ} {Λ η : ℝ} {𝓡 : Rules L R k b p Λ η}
  {lay : Layout L R k (width b p)} {label : Fin 𝓡.d → ℕ} {N₀ N : ℕ}

/-- **Circuits for the conditional probabilities.** -/
theorem exists_prob (h : 𝓡.Below lay label N₀) (hη : η ≤ 1) (f : Fin 𝓡.d) :
    ∃ n : Mem → ℕ, NatSize (Source.mem N₀) (𝓡.cost + 9 * (𝓡.prec + 1)) n ∧ (∀ m, n m ≤ 2 ^ 𝓡.prec) ∧
      ∀ v : Admissible lay,
        |(n v.m : ℝ) / 2 ^ 𝓡.prec - 𝓡.condProb 𝓡.measurement f (𝓡.inputOf label v)| ≤ 𝓡.eps := by
  obtain ⟨num, den, hnum, hden, h1⟩ := 𝓡.rules.update f
  have hv (v : Admissible lay) := inputOf_valid (𝓡 := 𝓡) (label := label) v
  have h2 (v : Admissible lay) := (h1 _ (hv v)).1
  have h3 (v : Admissible lay) := (h1 _ (hv v)).2
  have h4 (v : Admissible lay) : |(num (𝓡.inputOf label v)).re| ≤ 2 ^ 2 * (den (𝓡.inputOf label v)).re := by
    have h6 : 0 < (den (𝓡.inputOf label v)).re := by linarith [h2 v]
    have h7 := abs_le.mp (h3 v)
    have h8 := condProb_nonneg (hv v) f
    have h9 := condProb_le_one (hv v) f
    have h10 : |(num (𝓡.inputOf label v)).re / (den (𝓡.inputOf label v)).re| ≤ 2 ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [h7.1, h7.2]
    rwa [abs_div, abs_of_pos h6, div_le_iff₀ h6] at h10
  obtain ⟨n, h5, h6, h7⟩ := hnum.exists_probability (k := 2) (p := 𝓡.q) hden 𝓡.sizes (ι :=
      𝓡.inputOf label) h.wire_fst
    h.wire_snd (fun v => by linarith [h2 v]) h4
  have hlt : 2 ^ 𝓡.prec < 2 ^ (𝓡.prec + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  obtain ⟨n', h8, h9, h10⟩ := h5.extend_mem (w := 𝓡.prec + 1) fun v => (h6 v).trans_lt hlt
  refine ⟨fun m => min (n' m) (2 ^ 𝓡.prec), (NatSize.min h8 (NatSize.const _ _) (w := 𝓡.prec + 1) h9
    fun _ => hlt).mono (by rw [cost]; omega), fun m => min_le_right _ _, fun v => ?_⟩
  have h11 : min (n' v.m) (2 ^ 𝓡.prec) = n v := by
    rw [h10]
    exact min_eq_left (h6 v)
  change |((min (n' v.m) (2 ^ 𝓡.prec) : ℕ) : ℝ) / 2 ^ 𝓡.prec - _| ≤ _
  rw [h11]
  have h12 := h7 v _ (condProb_nonneg (hv v) f) (condProb_le_one (hv v) f)
  have h13 := h3 v
  rw [abs_sub_comm] at h13
  exact h12.trans (add_le_add h13 le_rfl)

/-! ### The memory -/

/-- The number of digits of the input. -/
def inputDigits (L R k w : ℕ) [NeZero L] : ℕ := Fintype.card (Entry L R k) * w + 2 * k * L.size

/-- The number of other addresses for a query. -/
def queryAddresses (𝓡 : Rules L R k b p Λ η) (o : ℕ) : ℕ :=
  2 ^ k * (2 * 4 ^ k * (𝓡.prec + 4)) + (rowBitsCard L k o + (𝓡.outDigits + 2 * k + 3))

/-- **The layout of the memory**: the input, the label, and the numbers for a query. -/
theorem exists_places (𝓡 : Rules L R k b p Λ η) (o : ℕ) :
    ∃ (lay : Layout L R k (width b p)) (label : Fin 𝓡.d → ℕ), Function.Injective label ∧
      (∀ e i f, lay.entry e i ≠ label f) ∧ (∀ c i f, lay.coord c i ≠ label f) ∧
      𝓡.Below lay label (inputDigits L R k (width b p) + 𝓡.d) ∧
      Nonempty (QueryPlaces 𝓡 o (inputDigits L R k (width b p) + 𝓡.d)
        (inputDigits L R k (width b p) + 𝓡.d + 𝓡.queryAddresses o)) := by
  have hc1 : Fintype.card ((Entry L R k × Fin (width b p)) ⊕ ((Fin k × Bool) × Fin L.size)) =
      inputDigits L R k (width b p) := by
    rw [Fintype.card_sum, Fintype.card_prod (Entry L R k) (Fin (width b p)),
      Fintype.card_prod (Fin k × Bool) (Fin L.size), Fintype.card_prod (Fin k) Bool, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, inputDigits]
    ring
  have hc2 : Fintype.card ((Finset (Fin k) × Part k × Fin (𝓡.prec + 4)) ⊕ (RowBit L k o ⊕
      Fin (𝓡.outDigits + 2 * k + 3))) = 𝓡.queryAddresses o := by
    rw [Fintype.card_sum, Fintype.card_sum, card_rowBit, Fintype.card_prod, Fintype.card_prod (Part k),
        card_part,
      Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, queryAddresses]
  let e₁ := Fintype.equivFinOfCardEq hc1
  let e₂ := Fintype.equivFinOfCardEq hc2
  set nI := inputDigits L R k (width b p)
  have hlt₁ (x) : (e₁ x : ℕ) < nI := (e₁ x).isLt
  have hlt₂ (x) : (e₂ x : ℕ) < 𝓡.queryAddresses o := (e₂ x).isLt
  refine ⟨⟨fun e i => e₁ (.inl (e, i)), fun c i => e₁ (.inr (c, i)), ?_⟩, fun f => nI + f, fun f f' h =>
      ?_, fun e i f => ?_,
    fun c i f => ?_, ⟨fun e i => ?_, fun c i => ?_, fun f => ?_⟩,
        ⟨⟨fun g c i => nI + 𝓡.d + e₂ (.inl (g, c, i)),
      fun x => nI + 𝓡.d + e₂ (.inr (.inl x)), fun i => nI + 𝓡.d + e₂ (.inr (.inr i)), ?_, fun g c i =>
          Nat.le_add_right _ _,
      fun g c i => Nat.add_lt_add_left (hlt₂ _) _, fun x => Nat.le_add_right _ _, fun x =>
          Nat.add_lt_add_left (hlt₂ _) _,
      fun i => Nat.le_add_right _ _, fun i => Nat.add_lt_add_left (hlt₂ _) _⟩⟩⟩
  · have h1 : Sum.elim (Function.uncurry fun e i => ((e₁ (.inl (e, i)) : Fin nI) : ℕ))
        (Function.uncurry fun c i => ((e₁ (.inr (c, i)) : Fin nI) : ℕ)) = fun x => ((e₁ x : Fin nI) : ℕ) := by
      funext x
      rcases x with ⟨e, i⟩ | ⟨c, i⟩ <;> rfl
    rw [h1]
    exact fun x y h => e₁.injective (Fin.ext h)
  · exact Fin.ext (Nat.add_left_cancel h)
  · have := hlt₁ (.inl (e, i)); dsimp only; omega
  · have := hlt₁ (.inr (c, i)); dsimp only; omega
  · exact (hlt₁ _).trans_le (Nat.le_add_right _ _)
  · exact (hlt₁ _).trans_le (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_left f.isLt _
  · have h1 : (Sum.elim (fun q : Finset (Fin k) × Part k × Fin (𝓡.prec + 4) =>
      nI + 𝓡.d + e₂ (.inl (q.1, q.2.1, q.2.2)))
        (Sum.elim (fun x => nI + 𝓡.d + e₂ (.inr (.inl x))) fun i => nI + 𝓡.d + e₂ (.inr (.inr i)))) =
          fun x => nI + 𝓡.d + ((e₂ x : Fin (𝓡.queryAddresses o)) : ℕ) := by
      funext x
      rcases x with ⟨g, c, i⟩ | x | i <;> rfl
    rw [h1]
    exact fun x y h => e₂.injective (Fin.ext (Nat.add_left_cancel h))

end Rules

namespace Rules
variable {L R k : ℕ} [NeZero L] {b : ℝ} {p : ℕ} {Λ η : ℝ} (𝓡 : Rules L R k b p Λ η)

/-! ### The numbers of the programs -/

/-- The number of digits of an offset. -/
def offsetBits : ℕ := (2 * 𝓡.D).size
/-- The number of digits for the calculations with positions. -/
def posBits : ℕ := (2 * L + 𝓡.D + k * L + k).size
/-- The number of digits for the number of a digit of the label. -/
def labelBits : ℕ := 𝓡.d.size
/-- The input and the label are stored below this address. -/
def lowEnd : ℕ := inputDigits L R k (width b p) + 𝓡.d
/-- The numbers of a query are stored below this address. -/
def highEnd : ℕ := 𝓡.lowEnd + 𝓡.queryAddresses 𝓡.offsetBits
/-- The number of instructions for a step, in the interpreter. -/
def stepSize : ℕ := 𝓡.cost + 9 * (𝓡.prec + 1) + 7 * 𝓡.prec + 11
/-- The first address after the workspace. The tables start here. -/
def workEnd : ℕ := 𝓡.highEnd + 𝓡.rowSize + 𝓡.stepSize + 𝓡.labelBits
/-- The number of digits of an address, without the tables. -/
def addrBits : ℕ := 𝓡.workEnd.size
/-- The number of bits in a row of the table for the queries. -/
def rowBitsNum : ℕ := rowBitsCard L k 𝓡.offsetBits

/-- The costs of the four programs, and the number of digits of a result. -/
def prepareCost : ℕ := 𝓡.stepSize * (𝓡.addrBits + 3) ^ 2 * 2 ^ 𝓡.labelBits +
  𝓡.rowSize * (𝓡.addrBits + 3) ^ 2 * 2 ^ 𝓡.rowBitsNum
def stepCost : ℕ := 𝓡.stepSize * (8 * (𝓡.addrBits + 3) ^ 2 * (𝓡.labelBits + 1)) +
  (𝓡.labelBits + 𝓡.q) * (14 * (𝓡.labelBits + 2) + 1) + 4 * 𝓡.labelBits + 4
def queryCost : ℕ := 2 ^ k * (2 * k * (45 * 𝓡.posBits ^ 2) + 2 * 𝓡.rowBitsNum + 2 +
    (𝓡.rowSize * (8 * (𝓡.addrBits + 3) ^ 2 * (𝓡.rowBitsNum + 1)) + 2 * 𝓡.rowBitsNum + 2)) +
  (finalCost k (𝓡.outDigits + 𝓡.posBits + 2 * k + 4) + 2 * (𝓡.outDigits + 2 * k + 3) + 2)

variable {𝓡}

/-- **The programs for one torus.** If the accuracy of the rules is better than `η'` by a constant factor,
then there are programs with the accuracy `η'` as in Proposition 2. -/
theorem exists_implementation {η' : ℝ} (hη' : η' ≤ 1 / 4) (hε : 64 * 8 ^ k * 𝓡.eps ≤ η') :
    ∃ 𝓘 : Implementation L R k (width b p), 𝓘.Correct p b Λ η' ∧ 𝓘.prepare.cost ≤ 𝓡.prepareCost ∧
      𝓘.step.cost ≤ 𝓡.stepCost ∧ 𝓘.query.cost ≤ 𝓡.queryCost ∧ 𝓘.result.length = 𝓡.outDigits + 2 * k + 3 ∧
      𝓘.digits = 𝓡.outDigits := by
  have hε0 := 𝓡.eps_pos
  have h8 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
  have hε1 : 64 * 𝓡.eps ≤ η' := le_trans (by nlinarith) hε
  have hη : η ≤ 1 := by
    have h1 : η ≤ 𝓡.eps := by rw [eps]; exact le_add_of_nonneg_right (by positivity)
    linarith
  have hq : (1 : ℝ) / 2 ^ 𝓡.q ≤ 𝓡.eps := by
    have := 𝓡.eta_pos
    rw [eps]
    linarith
  obtain ⟨lay, label, hlabel, hne1, hne2, hbelow, ⟨pl⟩⟩ := 𝓡.exists_places 𝓡.offsetBits
  change 𝓡.Below lay label 𝓡.lowEnd at hbelow
  change QueryPlaces 𝓡 𝓡.offsetBits 𝓡.lowEnd 𝓡.highEnd at pl
  have hN₀ : 𝓡.lowEnd ≤ 𝓡.highEnd := Nat.le_add_right _ _
  have hw : 𝓡.workEnd ≤ 2 ^ 𝓡.addrBits := (Nat.lt_size_self _).le
  have hd : 𝓡.d ≤ 2 ^ 𝓡.labelBits := (Nat.lt_size_self _).le
  -- the routine for a step
  choose pr hpr1 hpr2 hpr3 using fun f => exists_prob (𝓡 := 𝓡) hbelow hη f
  obtain ⟨R₁, h1, h2, h3⟩ := exists_step_routine (label := label) hlabel hbelow.label hpr1 hpr2 (N₁ :=
      𝓡.workEnd)
    (B := 𝓡.workEnd) (l := 𝓡.labelBits) (r₁ := 𝓡.labelBits + 𝓡.q) (by rw [workEnd, stepSize]; omega) hw
        le_rfl hd
    (by rw [workEnd]; omega)
  -- the program for a query
  have hpos := Nat.lt_size_self (2 * L + 𝓡.D + k * L + k)
  obtain ⟨R₂, Q, h4, h5, h6⟩ := exists_query hbelow hN₀ hη (o := 𝓡.offsetBits) (Nat.lt_size_self _) pl (W :=
      𝓡.posBits)
    (by rw [posBits]; omega) (by rw [posBits]; omega) (by rw [posBits]; omega) (hε.trans (by linarith))
    (N₁ := 𝓡.workEnd) (B := R₁.top) (w := 𝓡.addrBits) (by rw [workEnd]; omega) hw R₁.le_top
  let 𝓘 : Implementation L R k (width b p) :=
    { d := 𝓡.d
      d_pos := 𝓡.d_pos
      input := lay
      label := label
      result := List.ofFn pl.out
      digits := 𝓡.outDigits
      prepare := R₁.init ++ R₂.init
      step := R₁.run
      query := Q }
  refine ⟨𝓘, fun H x A h0 hx hA hA2 m hm => ?_, ?_, h2, h5, List.length_ofFn, rfl⟩
  swap
  · change Program.cost (R₁.init ++ R₂.init) ≤ _
    rw [cost_append]
    exact Nat.add_le_add h1 h4
  -- the memory after the preprocessing
  obtain ⟨m', hm'1, hm'2, hm'3, hm'4⟩ := R₁.law_init_append R₂ m
  have hlow : 𝓡.lowEnd ≤ 𝓡.workEnd := by rw [workEnd]; omega
  have hm' : Holds lay p 0 H x A m' := hm.congr (fun e i => hm'4 _ ((hbelow.entry e i).trans_le hlow))
    fun c i => hm'4 _ ((hbelow.coord c i).trans_le hlow)
  -- the measurement
  set ℳ := 𝓡.measurement (𝓡.digits (𝓡.read lay label m')) with hℳdef
  have hin (s : Mem) (hs : Holds lay p 0 H x A s) : 𝓡.IsInput H (𝓡.read lay label s) :=
      InputShape.isInput_read h0 hs
  have hℳ : GoodMeasurement H Λ ℳ := (𝓡.good _ ⟨H, hin m' hm'⟩).of_energy_eq (hin m' hm').energy_eq
  let valid : Set Mem := {s | s ∈ R₁.ok ∧ s ∈ R₂.ok ∧ (∀ e i, s (lay.entry e i) = m' (lay.entry e i)) ∧
    ∀ c i, s (lay.coord c i) = m' (lay.coord c i)}
  have hhold (s : Mem) (hs : s ∈ valid) : Holds lay p 0 H x A s := hm'.congr hs.2.2.1 hs.2.2.2
  have hdig (s : Mem) (hs : s ∈ valid) : 𝓡.digits (𝓡.read lay label s) = 𝓡.digits (𝓡.read lay label m') :=
    funext fun e => funext fun i => by rw [InputShape.digits_read, InputShape.digits_read, hs.2.2.1]
  have hE (s : Mem) (hs : s ∈ valid) : gibbsEnergy (𝓡.ham.H (𝓡.read lay label s)).energy
      (energy_isHermitian _) =
      gibbsEnergy H.energy (energy_isHermitian H) := gibbsEnergy_congr _ _ (hin s (hhold s hs)).energy_eq
  let adm (s : Mem) (hs : s ∈ valid) : Admissible lay := ⟨s, H, x, A, h0, hx, hA2, hhold s hs⟩
  -- the input does not change
  have hkeep {s t : Mem} (hs : s ∈ valid) (ht1 : t ∈ R₁.ok) (ht2 : t ∈ R₂.ok)
      (ht : ∀ a < 𝓡.lowEnd, (∀ f, a ≠ label f) → t a = s a) : t ∈ valid :=
    ⟨ht1, ht2, fun e i => (ht _ (hbelow.entry e i) (hne1 e i)).trans (hs.2.2.1 e i),
      fun c i => (ht _ (hbelow.coord c i) (hne2 c i)).trans (hs.2.2.2 c i)⟩
  have hprep : 𝓘.prepare.law m = PMF.pure m' := hm'3
  rw [hprep, prob_pure_of_mem]
  · norm_num
  refine ⟨ℳ, hℳ, valid, ⟨fun s hs s' hs' => ?_, fun s hs => ?_, fun s hs s' hs' => ?_, fun s hs => ?_⟩,
      hm'1, hm'2,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · -- a step stays in the set
    exact hkeep hs (R₁.run_mem s hs.1 s' hs') (R₁.mem_ok_of_run R₂ hs.2.1 hs') ((h3 s hs.1).1 s' hs').1
  · -- the law of a step
    have h7 := (h3 s hs.1).2 hℳ.law_pos (δ := 𝓡.eps) fun f => by
      have h8 := hpr3 f (adm s hs)
      rw [InputShape.condProb, InputShape.weights] at h8
      change |(pr f s : ℝ) / 2 ^ 𝓡.prec - heatBath ((𝓡.measurement (𝓡.digits (𝓡.read lay label s))).law
        (gibbsEnergy (𝓡.ham.H (𝓡.read lay label s)).energy (energy_isHermitian _))) f
        (𝓡.label (𝓡.read lay label s)) 1| ≤ 𝓡.eps at h8
      rw [hdig s hs, hE s hs] at h8
      exact h8
    refine h7.trans ?_
    have h8 : (𝓡.d : ℝ) / 2 ^ (𝓡.labelBits + 𝓡.q) ≤ 1 / 2 ^ 𝓡.q := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, one_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
    linarith
  · -- a query stays in the set
    obtain ⟨h7, h8, h9, -⟩ := h6 (adm s hs) hs.2.1 s' hs'
    refine ⟨hkeep hs (R₁.mem_ok_of_eq le_rfl hs.1 h9) h7 fun a ha _ => h8 a ha, funext fun f => ?_⟩
    change (if s' (label f) then (1 : Fin 2) else 0) = if s (label f) then 1 else 0
    rw [h8 _ (hbelow.label f)]
  · -- the result of a query
    refine abs_expect_sub_const_le fun s' hs' => ?_
    obtain ⟨-, -, -, h7⟩ := h6 (adm s hs) hs.2.1 s' hs'
    rw [meanOf, inputOf, InputShape.branchMean] at h7
    change |s'.fixed 𝓡.outDigits (List.ofFn pl.out) -
        (trace ((𝓡.measurement (𝓡.digits (𝓡.read lay label s))).branch
      (gibbsEnergy (𝓡.ham.H (𝓡.read lay label s)).energy (energy_isHermitian _))
          (𝓡.label (𝓡.read lay label s)) *
        observable x A)).re| ≤ 64 * 8 ^ k * 𝓡.eps at h7
    rw [hdig s hs, hE s hs] at h7
    exact h7.trans hε

end Rules

end LocalExpectations
