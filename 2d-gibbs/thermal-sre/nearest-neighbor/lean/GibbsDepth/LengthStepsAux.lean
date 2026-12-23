import GibbsDepth.ScaleSteps
import GibbsDepth.Corollary1
import GibbsDepth.FewBodyGram
import GibbsDepth.Resolved
import GibbsDepth.MakingRoomAux

/-!
# Preparations for the iteration over lengths (Proposition 1)

The facts used in `LengthSteps.lean` that do not depend on the change of scale.

* `LengthSteps.scaled`: the interaction `β H` without its scalar term, of strength `β J`.
* `LengthSteps.ampProd`: the common amplitude `V_n` with the corrections of the first `n` lengths. It has
  polynomial radii and costs, `Facts.localCost`.
* `Facts.exists_tail`: the corrections beyond the target length are one factor close to the identity.
* `LengthSteps.branchSum_of_weakForms`: the change of scale for all branches of a resolution, with the
  unitary frames regrouped by Lemma 2.
* `LengthSteps.lengths_induction`: the sequence of lengths of Eq. (407).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace LengthSteps

/-! ### Reduction to one interaction -/

section Reduce
variable {L q r₀ : ℕ} [NeZero L] {J : ℝ}

/-- The interaction `β H` without its scalar term. Its strength is `β J`. -/
def scaled (H : Interaction L q r₀ J) {β : ℝ} (hβ : 0 ≤ β) : Interaction L q r₀ (β * J) where
  term Z := (β : ℂ) • H.dropScalar.term Z
  hermitian Z := by
    rw [IsHermitian, conjTranspose_smul, (H.dropScalar.hermitian Z).eq, Complex.star_def,
      Complex.conj_ofReal]
  support Z := (H.dropScalar.support Z).smul _
  range Z h := H.dropScalar.range Z fun h0 => h (by rw [h0, smul_zero])
  strength i := by
    have e : ∀ Z, ‖(β : ℂ) • H.dropScalar.term Z‖ = β * ‖H.dropScalar.term Z‖ := fun Z => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
    rw [sum_congr rfl fun Z _ => e Z, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (H.dropScalar.strength i) hβ

theorem scaled_term_empty (H : Interaction L q r₀ J) {β : ℝ} (hβ : 0 ≤ β) :
    (scaled H hβ).term ∅ = 0 := by
  change (β : ℂ) • H.dropScalar.term ∅ = 0
  rw [H.dropScalar_term_empty, smul_zero]

theorem scaled_energy (H : Interaction L q r₀ J) {β : ℝ} (hβ : 0 ≤ β) :
    (scaled H hβ).energy = (β : ℂ) • H.dropScalar.energy := by
  rw [Interaction.energy, Interaction.energy, smul_sum]
  rfl

/-- The scalar term multiplies the Gibbs operator by a positive number. -/
theorem exp_scaled [NeZero q] (H : Interaction L q r₀ J) {β : ℝ} (hβ : 0 ≤ β) : ∃ t : ℝ, 0 < t ∧
    NormedSpace.exp (-((β : ℂ) • H.energy)) = (t : ℂ) • NormedSpace.exp (-(scaled H hβ).energy) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, H.term ∅ = c • 1 := ⟨_, (H.support ∅).eq_smul_one⟩
  have hcr : (c.re : ℂ) = c := by
    have h1 := H.hermitian ∅
    rw [hc, IsHermitian, conjTranspose_smul, conjTranspose_one] at h1
    have h2 := congrFun (congrFun h1 (0 : Word (Site L) q)) 0
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h2
    exact Complex.conj_eq_iff_re.mp h2
  refine ⟨Real.exp (-(β * c.re)), Real.exp_pos _, ?_⟩
  rw [scaled_energy, Complex.ofReal_exp]
  push_cast
  rw [hcr]
  set E := H.dropScalar.energy
  have e₁ : -((β : ℂ) • H.energy) = -((β : ℂ) • E) + (-(β * c)) • (1 : Op (Site L) q) := by
    rw [H.dropScalar_energy, hc, smul_add, smul_smul, neg_add, neg_smul]
  have e₂ : NormedSpace.exp ((-(β * c)) • (1 : Op (Site L) q)) = Complex.exp (-(β * c)) • 1 := by
    rw [show (-(β * c)) • (1 : Op (Site L) q) = diagonal fun _ => (-(β * c)) by
      ext i j; simp [diagonal_apply, one_apply], Matrix.exp_diagonal]
    ext i j
    simp [diagonal_apply, one_apply, Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [e₁, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), e₂, Matrix.mul_smul,
    Matrix.mul_one]

end Reduce

/-- A positive multiple of a branch sum is a branch sum. -/
theorem branchSum_smul {L q : ℕ} [NeZero L] {k r : ℕ} {η t : ℝ} {A : Op (Site L) q} (ht : 0 ≤ t)
    (h : BranchSum k r η A) : BranchSum k r η ((t : ℂ) • A) := by
  have h1 := branchSum_sum (E := Unit) (p := fun _ => t) (fun _ => ht) (A := fun _ => A) fun _ => h
  simpa using h1

/-! ### The common amplitudes -/

section Amplitudes
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (G : Scales L r₀) (H : Interaction L q r₀ b)

/-- The layers of the common amplitude with the first `n` corrections, the largest length on the left. -/
def ampLayers : ℕ → List (List (Gate (Site L) q))
  | 0 => G.initLayers H
  | n + 1 => G.lengthLayers H n ++ ampLayers n

/-- The common amplitude with the first `n` corrections, `V_n = D_n ⋯ D_1 V`. -/
def ampProd (n : ℕ) : Op (Site L) q := gprod (ampLayers G H n).flatten

theorem ampProd_zero : ampProd G H 0 = gprod (G.initLayers H).flatten := rfl

theorem ampProd_succ (n : ℕ) :
    ampProd G H (n + 1) = gprod (G.lengthLayers H n).flatten * ampProd G H n := by
  rw [ampProd, ampLayers, List.flatten_append, gprod_append, ampProd]

theorem ampProd_eq (n : ℕ) :
    ampProd G H n = G.transfer H n * gprod (G.initLayers H).flatten := by
  induction n with
  | zero => simp [ampProd_zero, Scales.transfer]
  | succ n ih => rw [ampProd_succ, ih, G.transfer_succ, Matrix.mul_assoc]

theorem thermalProd_succ {L q : ℕ} [NeZero L] (p : ℕ) (D : ℕ → List (List (Gate (Site L) q))) :
    thermalProd (p + 1) D = gprod (D p).flatten * thermalProd p D := by
  rw [thermalProd, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.prod_cons, thermalProd]

theorem thermalProd_zero {L q : ℕ} [NeZero L] (D : ℕ → List (List (Gate (Site L) q))) :
    thermalProd 0 D = 1 := by simp [thermalProd]

/-- The corrections from the stage `n` on, applied to the amplitude `V_n`. -/
theorem thermalProd_mul_ampProd (n p : ℕ) :
    thermalProd p (fun i => G.lengthLayers H (n + i)) * ampProd G H n = ampProd G H (n + p) := by
  induction p with
  | zero => rw [thermalProd_zero, Matrix.one_mul, add_zero]
  | succ p ih => rw [thermalProd_succ, Matrix.mul_assoc, ih, ← add_assoc, ampProd_succ]

/-! #### Lengths -/

omit [NeZero L] in
theorem sum_len_le (n : ℕ) : ∑ j ∈ range (n + 1), G.len j ≤ 2 * G.len n := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [sum_range_succ]
    have h := G.len_succ n
    have h2 : 2 * G.len n ≤ G.M * G.len n := Nat.mul_le_mul_right _ (le_trans (by norm_num) G.hM)
    omega

omit [NeZero L] in
theorem sum_len_le_of {n y : ℕ} (hy : ∀ j < n, G.len j ≤ y) : ∑ j ∈ range n, G.len j ≤ 2 * y := by
  cases n with
  | zero => simp
  | succ n => exact (sum_len_le G n).trans (Nat.mul_le_mul_left 2 (hy n (Nat.lt_succ_self n)))

omit [NeZero L] in
theorem le_of_len_le {n y : ℕ} (hy : ∀ j < n, G.len j ≤ y) : n ≤ y := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ G.M ^ n := Nat.pow_le_pow_left (le_trans (by norm_num) G.hM) n
    have h3 : G.M ^ n ≤ G.len n := Nat.le_mul_of_pos_right _ G.s_pos
    have h4 := hy n (Nat.lt_succ_self n)
    omega

theorem length_ampLayers_le {n : ℕ} (hi : (G.initLayers H).length ≤ 256)
    (hl : ∀ j < n, (G.lengthLayers H j).length ≤ 256) :
    (ampLayers G H n).length ≤ 256 * (n + 1) := by
  induction n with
  | zero => simpa [ampLayers] using hi
  | succ n ih =>
    rw [ampLayers, List.length_append]
    have h1 := ih fun j hj => hl j (hj.trans (Nat.lt_succ_self n))
    have h2 := hl n (Nat.lt_succ_self n)
    omega

theorem totalDiam_ampLayers {n C : ℕ} (hi : Layered 256 (C * G.s) (G.initLayers H))
    (hl : ∀ j < n, Layered 256 (C * G.len j) (G.lengthLayers H j)) :
    TotalDiamLE Gate.supp (ampLayers G H n) (256 * (C * (G.s + ∑ j ∈ range n, G.len j))) := by
  induction n with
  | zero => simpa [ampLayers] using hi.totalDiamLE
  | succ n ih =>
    have h1 := ih fun j hj => hl j (hj.trans (Nat.lt_succ_self n))
    have h2 := (hl n (Nat.lt_succ_self n)).totalDiamLE
    refine (h2.append h1).mono (le_of_eq ?_)
    rw [sum_range_succ]; ring

theorem disjointLayer_ampLayers {n C : ℕ} (hi : Layered 256 (C * G.s) (G.initLayers H))
    (hl : ∀ j < n, Layered 256 (C * G.len j) (G.lengthLayers H j)) :
    ∀ l ∈ ampLayers G H n, DisjointLayer l := by
  induction n with
  | zero => exact fun l hl' => (hi.2 l hl').1
  | succ n ih =>
    intro l hl'
    rw [ampLayers, List.mem_append] at hl'
    rcases hl' with h | h
    · exact ((hl n (Nat.lt_succ_self n)).2 l h).1
    · exact ih (fun j hj => hl j (hj.trans (Nat.lt_succ_self n))) l h

theorem mem_ampLayers {n : ℕ} {g : Gate (Site L) q} (hg : g ∈ (ampLayers G H n).flatten) :
    g ∈ (G.initLayers H).flatten ∨ ∃ j < n, g ∈ (G.lengthLayers H j).flatten := by
  induction n with
  | zero => exact Or.inl hg
  | succ n ih =>
    rw [ampLayers, List.flatten_append, List.mem_append] at hg
    rcases hg with h | h
    · exact Or.inr ⟨n, Nat.lt_succ_self n, h⟩
    · rcases ih h with h | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self n), h⟩

end Amplitudes

/-- In disjoint layers at most `#Z` gates per layer meet `Z`. -/
theorem length_filter_meet_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {ls : List (List (Gate V q))} (h : ∀ l ∈ ls, DisjointLayer l) (Z : Finset V) :
    (ls.flatten.filter fun g => decide (¬ Disjoint g.supp Z)).length ≤ ls.length * #Z := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.flatten_cons, List.filter_append, List.length_append, List.length_cons, add_mul, one_mul,
      add_comm]
    refine add_le_add (ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')) ?_
    refine length_le_card_of_pairwise_disjoint (S := Gate.supp)
      ((h l List.mem_cons_self).sublist List.filter_sublist) fun g hg => ?_
    simpa using (List.mem_filter.mp hg).2

/-! ### Proposition 5 for given scales -/

/-- The facts of Proposition 5 that are used in the iteration. -/
structure Facts {L q r₀ : ℕ} [NeZero L] {b : ℝ} (C : ℕ) (c : ℝ) (G : Scales L r₀)
    (H : Interaction L q r₀ b) : Prop where
  init : Layered 256 (C * G.s) (G.initLayers H)
  init_cost : ∀ g ∈ (G.initLayers H).flatten, g.CostLE (C * (1 + b) * G.s ^ 2)
  layered : ∀ j < G.p, Layered 256 (C * G.len j) (G.lengthLayers H j)
  size : ∀ j < G.p, ∀ g ∈ (G.lengthLayers H j).flatten,
    g.size ≤ Real.exp (-c * (G.len j * Real.log (G.len j)))
  count : ∀ j < G.p, ∀ (A : Finset (Site L)) (d : ℕ), DiamLE A d →
    ((G.lengthLayers H j).flatten.filter fun g => decide (¬ Disjoint g.supp A)).length ≤
      C * (1 + d / G.len j) ^ 2
  exp_eq : NormedSpace.exp (-H.energy) = ampProd G H G.p * (ampProd G H G.p)ᴴ

/-- Proposition 5 gives these facts for an interaction without scalar term. -/
theorem exists_facts (r₀ M : ℕ) : ∃ (C₀ : ℝ) (C : ℕ) (c : ℝ), 1 ≤ C₀ ∧ 1 ≤ C ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      H.term ∅ = 0 → C₀ * (1 + b) ≤ Real.log G.s → Facts C c G H := by
  obtain ⟨C₀, C, c, hC₀, hc, h⟩ := thermal_list_of_scales r₀ M
  refine ⟨C₀, C + 1, c, hC₀, Nat.succ_le_succ (Nat.zero_le _), hc, fun {L q} _ {b} H G hM h0 hs => ?_⟩
  obtain ⟨⟨h1, h2, -⟩, h3, h4⟩ := h H G hM hs
  have hb : 0 ≤ 1 + b := by linarith [H.strength_nonneg]
  refine ⟨h1.mono le_rfl (Nat.mul_le_mul_right _ (Nat.le_succ C)), fun g hg => ?_, fun j hj =>
    (h3 j hj).1.mono le_rfl (Nat.mul_le_mul_right _ (Nat.le_succ C)), fun j hj => (h3 j hj).2.1,
    fun j hj A d hA => ((h3 j hj).2.2.2 A d hA).trans (Nat.mul_le_mul_right _ (Nat.le_succ C)), ?_⟩
  · refine (h2 g hg).mono ?_
    rw [h0, norm_zero, add_zero]
    push_cast
    have : 0 ≤ (1 + b) * (G.s : ℝ) ^ 2 := by positivity
    nlinarith
  · rw [h4, ampProd_eq, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

section Consequences
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {C : ℕ} {c : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b}

omit [NeZero L] in
theorem len_add (G : Scales L r₀) (n i : ℕ) : G.M ^ i * G.len n = G.len (n + i) := by
  rw [Scales.len, Scales.len, pow_add]; ring

/-- The corrections from the stage `n` on, as the thermal layers of the next step. -/
theorem Facts.thermalLayers (h : Facts C c G H) {n p : ℕ} (hnp : n + p ≤ G.p) :
    ThermalLayers (C : ℝ) c G.M (G.len n) p (fun i => G.lengthLayers H (n + i)) := by
  refine ⟨fun j hj => ?_, fun j hj g hg => ?_, fun j hj A d hA => ?_⟩
  · have h1 := h.layered (n + j) (by omega)
    rw [len_add, ← Nat.cast_mul, Nat.ceil_natCast]
    exact h1
  · rw [len_add]; exact h.size (n + j) (by omega) g hg
  · have h1 := h.count (n + j) (by omega) A d hA
    have h2 : ((d / G.len (n + j) : ℕ) : ℝ) ≤ (d : ℝ) / (G.len (n + j) : ℕ) := Nat.cast_div_le
    rw [len_add]
    refine (Nat.cast_le (α := ℝ)).mpr h1 |>.trans ?_
    push_cast
    gcongr

theorem thermalLayers_zero (C c : ℝ) (M s : ℕ) (D : ℕ → List (List (Gate (Site L) q))) :
    ThermalLayers C c M s 0 D :=
  ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j),
    fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-- The common amplitude through the length `y` has polynomial radii and costs. -/
theorem Facts.localCost (h : Facts C c G H) (hc : 0 ≤ c) {n y : ℕ} (hn : n ≤ G.p) (hs : G.s ≤ y)
    (hy : ∀ j < n, G.len j ≤ y) :
    LocalCost (768 * C * y) ((256 * (y + 1) * (2 * (768 * C * y) + 1) ^ 2 : ℕ) *
      (C * (1 + b) * (y : ℝ) ^ 2 + 1)) (ampLayers G H n).flatten := by
  have hb := H.strength_nonneg
  have hl : ∀ j < n, Layered 256 (C * G.len j) (G.lengthLayers H j) := fun j hj =>
    h.layered j (hj.trans_le hn)
  have htot : TotalDiamLE Gate.supp (ampLayers G H n) (768 * C * y) := by
    refine (totalDiam_ampLayers G H h.init hl).mono ?_
    have h1 := sum_len_le_of G hy
    calc 256 * (C * (G.s + ∑ j ∈ range n, G.len j)) ≤ 256 * (C * (y + 2 * y)) := by gcongr
      _ = 768 * C * y := by ring
  have hκ : 0 ≤ (C : ℝ) * (1 + b) * (y : ℝ) ^ 2 := by positivity
  refine ⟨htot.cone_subset, htot.cone_reverse_subset, fun _ => C * (1 + b) * (y : ℝ) ^ 2 + 1,
    fun g hg => ⟨by linarith, ?_⟩, fun Z hZ => ?_⟩
  · rcases mem_ampLayers G H hg with hg | ⟨j, hj, hg⟩
    · refine (h.init_cost g hg).mono ?_
      have h1 : (C : ℝ) * (1 + b) * (G.s : ℝ) ^ 2 ≤ C * (1 + b) * (y : ℝ) ^ 2 := by
        have : (G.s : ℝ) ≤ y := by exact_mod_cast hs
        gcongr
      linarith
    · refine g.costLE_size.mono (((h.size j (hj.trans_le hn) g hg).trans ?_).trans
        (le_add_of_nonneg_left hκ))
      rw [Real.exp_le_one_iff]
      have h1 : (1 : ℝ) ≤ G.len j := by exact_mod_cast G.len_pos j
      have h2 := Real.log_nonneg h1
      have h3 : 0 ≤ (G.len j : ℝ) * Real.log (G.len j) := by positivity
      nlinarith
  · rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by linarith)
    refine (length_filter_meet_le (disjointLayer_ampLayers G H h.init hl) Z).trans ?_
    refine Nat.mul_le_mul ?_ ?_
    · refine (length_ampLayers_le G H h.init.1 fun j hj => (hl j hj).1).trans ?_
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_of_len_le G hy))
    · have h1 := MakingRoom.card_nbhd_le_of_diamLE hZ 0
      rw [nbhd_zero, add_zero] at h1
      exact h1

end Consequences

/-! ### The corrections beyond the target length -/

section Tail
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {C : ℕ} {c : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b}

omit [NeZero L] in
theorem mul_le_len_add (G : Scales L r₀) {n x : ℕ} (hx : x ≤ G.len n) (i : ℕ) :
    (i + 1) * x ≤ G.len (n + i) := by
  have h1 : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
  have h2 : 2 ^ i ≤ G.M ^ i := Nat.pow_le_pow_left (le_trans (by norm_num) G.hM) i
  calc (i + 1) * x ≤ G.M ^ i * G.len n := Nat.mul_le_mul (h1.trans h2) hx
    _ = G.len (n + i) := by rw [Scales.len, Scales.len, pow_add]; ring

/-- The gates of the corrections from the stage `n` on. -/
def tailGates (G : Scales L r₀) (H : Interaction L q r₀ b) (n : ℕ) : ℕ → List (Gate (Site L) q)
  | 0 => []
  | p + 1 => (G.lengthLayers H (n + p)).flatten ++ tailGates G H n p

theorem gprod_tailGates (n p : ℕ) :
    gprod (tailGates G H n p) = thermalProd p (fun i => G.lengthLayers H (n + i)) := by
  induction p with
  | zero => rw [thermalProd_zero]; rfl
  | succ p ih => rw [tailGates, gprod_append, ih, thermalProd_succ]

/-- The total size of the gates of the corrections beyond the length `x`, without scalar gates. -/
theorem Facts.sum_tail_le (h : Facts C c G H) (hc : 0 < c) {n p x : ℕ} (hnp : n + p ≤ G.p)
    (hx1 : 1 ≤ x) (hx : 0 < p → x ≤ G.len n) :
    (((tailGates G H n p).filter fun g => decide g.supp.Nonempty).map Gate.size).sum ≤
      4 * C * (L : ℝ) ^ 2 * ∑ i ∈ range p, Real.exp (-c * (x * Real.log x)) ^ (i + 1) := by
  induction p with
  | zero => simp [tailGates]
  | succ p ih =>
    have hx' := hx (Nat.succ_pos p)
    have h1 := ih (by omega) fun _ => hx'
    rw [tailGates, List.filter_append, List.map_append, List.sum_append, sum_range_succ, mul_add, add_comm]
    refine add_le_add h1 ?_
    have hL : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
    have hr := mul_le_len_add G hx' p
    set r := G.len (n + p) with hrdef
    have hr1 : 1 ≤ r := G.len_pos _
    have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    have hrr : ((p : ℝ) + 1) * x ≤ r := by exact_mod_cast hr
    have hxr : (x : ℝ) ≤ r := le_trans (le_mul_of_one_le_left (by linarith) (by
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      linarith)) hrr
    have hsize : ∀ g ∈ (G.lengthLayers H (n + p)).flatten,
        g.size ≤ Real.exp (-c * (x * Real.log x)) ^ (p + 1) := fun g hg => by
      refine (h.size (n + p) (by omega) g hg).trans ?_
      rw [← Real.exp_nat_mul, Real.exp_le_exp, ← hrdef]
      have hlog : Real.log x ≤ Real.log r := Real.log_le_log (by linarith) hxr
      have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1'
      have h2 : ((p : ℝ) + 1) * x * Real.log x ≤ r * Real.log r :=
        mul_le_mul hrr hlog hlogx (by linarith)
      push_cast
      nlinarith
    have hcount : (((G.lengthLayers H (n + p)).flatten.filter fun g => decide g.supp.Nonempty).length : ℝ) ≤
        4 * C * (L : ℝ) ^ 2 := by
      have h2 := h.count (n + p) (by omega) univ L (diamLE_self _)
      have h3 : ((G.lengthLayers H (n + p)).flatten.filter fun g => decide g.supp.Nonempty) =
          ((G.lengthLayers H (n + p)).flatten.filter fun g => decide (¬ Disjoint g.supp univ)) := by
        refine List.filter_congr fun g _ => ?_
        rw [decide_eq_decide, not_disjoint_iff_nonempty_inter, inter_univ]
      rw [h3]
      refine (Nat.cast_le (α := ℝ)).mpr h2 |>.trans ?_
      have h4 : ((L / G.len (n + p) : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.div_le_self _ _
      push_cast at h4 ⊢
      have h5 : (1 + ((L / G.len (n + p) : ℕ) : ℝ)) ^ 2 ≤ (2 * L) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc (C : ℝ) * (1 + ((L / G.len (n + p) : ℕ) : ℝ)) ^ 2 ≤ C * (2 * L) ^ 2 :=
            mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
        _ = 4 * C * (L : ℝ) ^ 2 := by ring
    calc _ ≤ (((G.lengthLayers H (n + p)).flatten.filter fun g => decide g.supp.Nonempty).map
            fun _ => Real.exp (-c * (x * Real.log x)) ^ (p + 1)).sum :=
          List.sum_le_sum fun g hg => hsize g (List.mem_of_mem_filter hg)
      _ = (((G.lengthLayers H (n + p)).flatten.filter fun g => decide g.supp.Nonempty).length : ℝ) *
            Real.exp (-c * (x * Real.log x)) ^ (p + 1) := by
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

/-- **The corrections beyond the length `x`** form one factor that is close to the identity. Gates
without support are scalars, and they are moved into the weight `t`. -/
theorem Facts.exists_tail [NeZero q] (h : Facts C c G H) (hc : 0 < c) {n x : ℕ} (hn : n ≤ G.p)
    (hx1 : 1 ≤ x) (hx : n < G.p → x ≤ G.len n)
    (hsmall : 8 * (C + 1) * Real.exp (-(c / 2) * (x * Real.log x)) ≤ 1) :
    ∃ (T Ti : Op (Site L) q) (t : ℝ), 0 < t ∧ Ti * T = 1 ∧
      ‖Ti - 1‖ ≤ Real.exp ((L : ℝ) ^ 2 * Real.exp (-(c / 2) * (x * Real.log x))) - 1 ∧
      NormedSpace.exp (-H.energy) = T * ((t : ℂ) • (ampProd G H n * (ampProd G H n)ᴴ)) * Tᴴ := by
  classical
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨a, ha, haT⟩ := BlockEnsemble.gprod_eq_smul_filter (tailGates G H n p)
  set l := (tailGates G H n p).filter fun g => decide g.supp.Nonempty with hl
  refine ⟨gprod l, ginv l, Complex.normSq a, Complex.normSq_pos.mpr ha, ginv_mul_gprod l, ?_, ?_⟩
  · refine (norm_ginv_sub_one_le l).trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
    refine (h.sum_tail_le hc (n := n) (p := p) (x := x) (by omega) hx1 fun h0 => hx (by omega)).trans ?_
    set u := Real.exp (-(c / 2) * (x * Real.log x)) with hu
    have hu0 : 0 < u := Real.exp_pos _
    have e : Real.exp (-c * (x * Real.log x)) = u * u := by rw [hu, ← Real.exp_add]; congr 1; ring
    rw [e]
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have hu8 : u ≤ 1 / 8 := by nlinarith
    have hgeom : ∑ i ∈ range p, (u * u) ^ (i + 1) ≤ 2 * (u * u) := by
      have h1 : u * u ≤ 1 / 2 := by nlinarith
      have h2 : ∑ i ∈ range p, (u * u) ^ (i + 1) = (u * u) * ∑ i ∈ range p, (u * u) ^ i := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
      rw [h2, mul_comm 2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ i ∈ range p, (u * u) ^ i ≤ ∑ i ∈ range p, (1 / 2 : ℝ) ^ i :=
            sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) h1 i
        _ ≤ 2 := by
            have := sum_geometric_two_le p
            simpa using this
    have hL : 0 ≤ (L : ℝ) ^ 2 := by positivity
    calc 4 * C * (L : ℝ) ^ 2 * ∑ i ∈ range p, (u * u) ^ (i + 1) ≤ 4 * C * (L : ℝ) ^ 2 * (2 * (u * u)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (L : ℝ) ^ 2 * u * (8 * C * u) := by ring
      _ ≤ (L : ℝ) ^ 2 * u * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = _ := mul_one _
  · have h1 : ampProd G H G.p = a • (gprod l * ampProd G H n) := by
      rw [hp, ← thermalProd_mul_ampProd, ← gprod_tailGates, haT, Matrix.smul_mul]
    have h2 : ((Complex.normSq a : ℝ) : ℂ) = a * star a := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [h.exp_eq, h1, conjTranspose_smul, conjTranspose_mul, h2]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm]

end Tail

/-! ### Regrouping, and the change of scale for all branches -/

section Regroup
variable {L q : ℕ} [NeZero L]

/-- A unitary frame of `k` layers of diameter `r`, regrouped by Lemma 2 into three layers. -/
theorem exists_three_layers {k r R : ℕ} {us : List (List (Gate (Site L) q))} (hus : Layered k r us)
    (hu : ∀ g ∈ us.flatten, g.IsUnitary) (hR : 24 * (1 + k * r) ≤ R) :
    ∃ ls : List (List (Gate (Site L) q)), Layered 3 R ls ∧ (∀ g ∈ ls.flatten, g.IsUnitary) ∧
      gprod ls.flatten = gprod us.flatten := by
  have hlay : List.Forall₂ (fun U r => IsBlockLayer (L := L) (q := q) r U) (us.map gprod)
      (us.map fun _ => r) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro l hl
    exact BlockEnsemble.isBlockLayer_gprod (hus.2 l hl).1 (hus.2 l hl).2 fun g hg =>
      hu g (List.mem_flatten.mpr ⟨l, hl, hg⟩)
  obtain ⟨B₁, B₂, B₃, h₁, h₂, h₃, hB⟩ := box_grouping hlay
  have hsum : (us.map fun _ => r).sum ≤ k * r := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right r hus.1
  have hD : 2 * (12 * (1 + (us.map fun _ => r).sum)) ≤ R := by omega
  obtain ⟨l₁, d₁, g₁, e₁⟩ := exists_gates_of_isBlockLayer (h₁.isBlockLayer.mono hD)
  obtain ⟨l₂, d₂, g₂, e₂⟩ := exists_gates_of_isBlockLayer (h₂.isBlockLayer.mono hD)
  obtain ⟨l₃, d₃, g₃, e₃⟩ := exists_gates_of_isBlockLayer (h₃.isBlockLayer.mono hD)
  refine ⟨[l₁, l₂, l₃], ⟨le_rfl, fun l hl => ?_⟩, fun g hg => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨d₁, fun g hg => (g₁ g hg).1⟩
    · exact ⟨d₂, fun g hg => (g₂ g hg).1⟩
    · exact ⟨d₃, fun g hg => (g₃ g hg).1⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hg
    rcases hg with hg | hg | hg
    · exact (g₁ g hg).2
    · exact (g₂ g hg).2
    · exact (g₃ g hg).2
  · rw [gprod_flatten us, hB]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, gprod_append, e₁, e₂, e₃,
      Matrix.mul_assoc]

/-- The change of scale applied to every branch of a resolution into weak forms. The unitary frames of the
branches become three layers. -/
theorem branchSum_of_weakForms [NeZero q] {C c c' δ : ℝ} {C' X k₁ y : ℕ} {A : Op (Site L) q}
    (hch : ∀ l : List (WGate L q), WeakForm C c X l →
      ∀ (w : Word (Site L) q) (R : Finset (Site L)) (δ : ℝ),
        Real.exp (-(X : ℝ) ^ (1 / 20 : ℝ)) ≤ δ → δ ≤ 1 →
        (∀ x, ∃ r ∈ R, (Site.dist x r : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ)) →
        BranchSum 100 (C' * X) (Real.exp (-c' * X * Real.log X))
          (wprod l * productOp (noisyDens δ w R) * (wprod l)ᴴ))
    (hC' : 1 ≤ C') (hky : 24 * (1 + k₁ * y) ≤ X)
    (hδ : Real.exp (-(X : ℝ) ^ (1 / 20 : ℝ)) ≤ δ) (hδ1 : δ ≤ 1)
    {Z : Type} [Fintype Z] {p : Z → ℝ} (hp : ∀ z, 0 ≤ p z) {us : Z → List (List (Gate (Site L) q))}
    (hus : ∀ z, Layered k₁ y (us z)) (huu : ∀ z, ∀ g ∈ (us z).flatten, g.IsUnitary)
    {l : Z → List (WGate L q)} (hl : ∀ z, WeakForm C c X (l z)) {w : Z → Word (Site L) q}
    {R : Z → Finset (Site L)}
    (hR : ∀ z x, ∃ r ∈ R z, (Site.dist x r : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ))
    (hA : A = ∑ z, (p z : ℂ) • (gprod (us z).flatten * wprod (l z) *
      productOp (noisyDens δ (w z) (R z)) * (gprod (us z).flatten * wprod (l z))ᴴ)) :
    BranchSum 103 (C' * X) (Real.exp (-c' * (X * Real.log X))) A := by
  rw [hA]
  refine branchSum_sum hp fun z => ?_
  have hX : X ≤ C' * X := Nat.le_mul_of_pos_left X hC'
  obtain ⟨ls, h1, h2, h3⟩ := exists_three_layers (hus z) (huu z) (hky.trans hX)
  have h4 := (hch (l z) (hl z) (w z) (R z) δ hδ hδ1 (hR z)).conj h1 fun g hg => Or.inl (h2 g hg)
  rw [h3] at h4
  rw [conjTranspose_mul, show -c' * (X * Real.log X) = -c' * X * Real.log X by ring]
  simp only [Matrix.mul_assoc] at h4 ⊢
  exact h4

end Regroup

/-! ### The corrections through a given length -/

section Cut
variable {L r₀ : ℕ} (G : Scales L r₀)

/-- The number of corrections with length at most `y`. -/
def cut (y : ℕ) : ℕ := Nat.findGreatest (fun n => ∀ j < n, G.len j ≤ y) G.p

theorem cut_le (y : ℕ) : cut G y ≤ G.p := Nat.findGreatest_le _

theorem len_le_of_lt_cut {y : ℕ} : ∀ j < cut G y, G.len j ≤ y :=
  Nat.findGreatest_spec (P := fun n => ∀ j < n, G.len j ≤ y) (Nat.zero_le _)
    fun j hj => absurd hj (Nat.not_lt_zero j)

theorem lt_len_cut {y : ℕ} (h : cut G y < G.p) : y < G.len (cut G y) := by
  by_contra h1
  push Not at h1
  refine Nat.findGreatest_is_greatest (P := fun n => ∀ j < n, G.len j ≤ y)
    (Nat.lt_succ_self (cut G y)) h fun j hj => ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h2 | h2
  · exact len_le_of_lt_cut G j h2
  · rw [h2]; exact h1

theorem cut_mono {y y' : ℕ} (h : y ≤ y') : cut G y ≤ cut G y' :=
  Nat.le_findGreatest (cut_le G y) fun j hj => (len_le_of_lt_cut G j hj).trans h

end Cut

/-! ### The sequence of lengths, Eq. (407) -/

/-- **The sequence of lengths.** One step reaches every length up to `y₀ ^ (p₁ ^ 2)` from `y₀`. For a longer
target `x` take the largest `y` with `y ^ p₁ ≤ x`. It is again above `y₀ ^ p₁`, and `x ≤ y ^ (2 p₁)`. -/
theorem lengths_induction {P : ℕ → Prop} {y₀ p₁ : ℕ} (hy₀ : 2 ≤ y₀) (hp₁ : 2 ≤ p₁)
    (first : ∀ x, y₀ ^ p₁ ≤ x → x ≤ y₀ ^ p₁ ^ 2 → P x)
    (next : ∀ y x, y₀ ^ p₁ ≤ y → y ^ p₁ ≤ x → x ≤ y ^ (2 * p₁) → P y → P x) (x : ℕ)
    (hx : y₀ ^ p₁ ≤ x) : P x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    set r := Nat.findGreatest (fun r => r ^ p₁ ≤ x) x with hr
    have h0 : (0 : ℕ) ^ p₁ ≤ x := by rw [zero_pow (by omega)]; exact Nat.zero_le _
    have h1 : r ^ p₁ ≤ x := Nat.findGreatest_spec (P := fun r => r ^ p₁ ≤ x) (Nat.zero_le _) h0
    have h2 : x < (r + 1) ^ p₁ := by
      by_contra h
      push Not at h
      have h3 : r + 1 ≤ x := (Nat.le_self_pow (by omega) _).trans h
      exact Nat.findGreatest_is_greatest (P := fun r => r ^ p₁ ≤ x) (Nat.lt_succ_self r) h3 h
    have h4 : y₀ ≤ r := Nat.le_findGreatest ((Nat.le_self_pow (by omega) _).trans hx) hx
    rcases lt_or_ge r (y₀ ^ p₁) with h | h
    · refine first x hx (h2.le.trans ?_)
      rw [sq, pow_mul]
      exact Nat.pow_le_pow_left h p₁
    · have hr2 : 2 ≤ r := hy₀.trans h4
      have hrr : r + 1 ≤ r ^ 2 := by nlinarith
      have hrx : r < x := by
        have h5 : r ^ 2 ≤ r ^ p₁ := Nat.pow_le_pow_right (by omega) hp₁
        omega
      refine next r x h h1 (h2.le.trans ?_) (ih r hrx h)
      rw [pow_mul]
      exact Nat.pow_le_pow_left hrr p₁

/-- The weak changes of an old length are below the power of the new one that is needed. -/
theorem exp_rlogr_le {κ : ℝ} {y x e : ℕ} (hy : 1 ≤ y) (hx1 : 1 ≤ x) (hx : x ≤ y ^ e)
    (hκ : 110 * e ≤ κ * y) :
    Real.exp (-κ * (y * Real.log y)) ≤ (x : ℝ) ^ (-110 : ℝ) := by
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hlog : Real.log x ≤ e * Real.log y := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hx)
  have hlogy := Real.log_nonneg hy1
  rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_right hκ hlogy
  nlinarith

/-- `s log s ≤ r log r` for `1 ≤ s ≤ r`, in exponential form. -/
theorem exp_rlogr_anti {κ : ℝ} (hκ : 0 ≤ κ) {s r : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    Real.exp (-κ * (r * Real.log r)) ≤ Real.exp (-κ * (s * Real.log s)) := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
  have h1 : (s : ℝ) * Real.log s ≤ r * Real.log r :=
    mul_le_mul hsr' (Real.log_le_log (by linarith) hsr') (Real.log_nonneg hs1) (by linarith)
  rw [Real.exp_le_exp]
  nlinarith

/-- The first step: the weak changes `m ^ (-a)` of Theorem 2 are small enough. -/
theorem inv_pow_le {m x a e : ℕ} (hm : 1 ≤ m) (hx1 : 1 ≤ x) (hx : x ≤ m ^ e) (ha : 110 * e ≤ a) :
    ((m : ℝ) ^ a)⁻¹ ≤ (x : ℝ) ^ (-110 : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have e1 : (x : ℝ) ^ (-110 : ℝ) = ((x : ℝ) ^ 110)⁻¹ := by
    rw [Real.rpow_neg (by linarith)]
    congr 1
    exact_mod_cast Real.rpow_natCast (x : ℝ) 110
  rw [e1]
  refine inv_anti₀ (by positivity) ?_
  calc (x : ℝ) ^ 110 ≤ ((m : ℝ) ^ e) ^ 110 := pow_le_pow_left₀ (by linarith) (by exact_mod_cast hx) _
    _ = (m : ℝ) ^ (110 * e) := by rw [← pow_mul, mul_comm]
    _ ≤ (m : ℝ) ^ a := pow_le_pow_right₀ hm1 ha

/-- The first step: the corrections of all lengths from the cell size on are small enough. -/
theorem exp_slogs_le {κ : ℝ} {m s x e : ℕ} {a : ℕ} (hκ : 0 < κ) (hm : 1 ≤ m) (hx1 : 1 ≤ x)
    (hx : x ≤ m ^ e) (ha : 110 * e / κ ≤ a) (hs : a * Real.log m ≤ s * Real.log s) :
    Real.exp (-κ * (s * Real.log s)) ≤ (x : ℝ) ^ (-110 : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hlog : Real.log x ≤ e * Real.log m := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hx)
  have hlogm := Real.log_nonneg hm1
  rw [div_le_iff₀ hκ] at ha
  rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_right ha hlogm
  have h2 := mul_le_mul_of_nonneg_left hs hκ.le
  nlinarith

/-- The polynomial bounds for the common amplitude: with `768 C y` for the radius of its cones, the cost
on a cone is at most `y ^ 9`. -/
theorem cost_poly {C y : ℕ} {b : ℝ} (hb : 0 ≤ b) (hby : 1 + b ≤ y) (hC : 1 ≤ C) (hy : 9216 * C ≤ y) :
    ((768 * C * y : ℕ) : ℝ) ≤ (y : ℝ) ^ 9 ∧
    ((256 * (y + 1) * (2 * (768 * C * y) + 1) ^ 2 : ℕ) : ℝ) * (C * (1 + b) * (y : ℝ) ^ 2 + 1) ≤
      (y : ℝ) ^ 9 := by
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hy' : 9216 * (C : ℝ) ≤ y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have h1 : 768 * (C : ℝ) * y ≤ (y : ℝ) ^ 2 := by nlinarith
  have hy2 : (1 : ℝ) ≤ (y : ℝ) ^ 2 := one_le_pow₀ hy1
  constructor
  · push_cast
    exact h1.trans (pow_le_pow_right₀ hy1 (by norm_num))
  · push_cast
    have h2 : (2 * (768 * (C : ℝ) * y) + 1) ^ 2 ≤ (3 * (y : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : 256 * ((y : ℝ) + 1) ≤ 512 * y := by linarith
    have h4 : (C : ℝ) * (1 + b) * (y : ℝ) ^ 2 + 1 ≤ 2 * C * (y : ℝ) ^ 3 := by
      have h5 : (C : ℝ) * (1 + b) * (y : ℝ) ^ 2 ≤ C * y * (y : ℝ) ^ 2 := by gcongr
      have h6 : (1 : ℝ) ≤ C * (y : ℝ) ^ 3 := by
        have : (1 : ℝ) ≤ (y : ℝ) ^ 3 := one_le_pow₀ hy1
        nlinarith
      nlinarith
    calc 256 * ((y : ℝ) + 1) * (2 * (768 * C * y) + 1) ^ 2 * (C * (1 + b) * (y : ℝ) ^ 2 + 1)
        ≤ 512 * y * (3 * (y : ℝ) ^ 2) ^ 2 * (2 * C * (y : ℝ) ^ 3) := by gcongr
      _ = 9216 * C * (y : ℝ) ^ 8 := by ring
      _ ≤ y * (y : ℝ) ^ 8 := by gcongr
      _ = (y : ℝ) ^ 9 := by ring

end LengthSteps
end GibbsDepth
