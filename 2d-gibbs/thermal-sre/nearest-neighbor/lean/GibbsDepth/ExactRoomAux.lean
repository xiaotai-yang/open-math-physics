import GibbsDepth.ScaleCircuits

/-!
# Exact blocks on a region, for making room with exact data

Tools for `ExactRoom.lean` (part H2 of the change of scale with circuits). All blocks are exact, with the depth
`F T` and the work `T` counted separately, as in `ExactData`.

* `ExactRoom.ExOn S F T α A`: `A = embed S B` with an exact block of `B` at the scale `α`. Products, sums (one flat sum,
  so that the depth stays polynomial), larger regions, conjugation by circuits, exact synthesis on few spins.
* `ExactRoom.exactData_of`: `g - 1 = Y (1 + R)⁻¹` with `ExOn` data gives `ExactData`.
* `ExactRoom.exists_conj_pair`: **the conjugation of a gate by a list of gates whose inverses are only known through
  approximations.** For the gates `h₁, …, hₘ` of the cone, let `Q_i ≈ h_i` with exact blocks of `h_i⁻¹` and `Q_i`
  and a small block of `h_i⁻¹ Q_i - 1`. With `E₀ = Q₁ ⋯ Qₘ`,
  `h⁻¹ (k - 1) h = Y (1 + R)⁻¹`, `Y = h⁻¹ (k - 1) E₀`, `R = h⁻¹ E₀ - 1`, and `R` is one sum of `m` products
  (telescoping), so it has a block at a small scale. This replaces exact blocks of the inverses of rounded gates,
  which do not exist (`InverseBlocks.lean` does not formalize Lemma 34).
* `ExactRoom.oneAddGate`, `ExactRoom.rnd`: the rounding of a gate with an approximate block of `g - 1`; the truncated
  Neumann series is the approximate inverse, `ExactRoom.pairData_oneAddGate`.
* `ExactRoom.ExactData.conj`: conjugation by frame gates with exact circuits keeps exact data.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Blocks WordPhase GateBlocks

namespace ExactRoom

/-! ### Exact blocks on a region -/

section ExOn
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
  {S S' : Finset V} {F T T' T₁ T₂ : ℕ} {α α' α₁ α₂ : ℝ} {A A₁ A₂ : Op V q}

/-- `A = embed S B` for an operator `B` on the spins of `S` with an exact block at the scale `α`, depth `F T` and
work `T`. -/
def ExOn (S : Finset V) (F T : ℕ) (α : ℝ) (A : Op V q) : Prop :=
  ∃ B : Op S q, HasBlock (F * T) T α B ∧ embed S B = A

namespace ExOn

theorem pos (h : ExOn S F T α A) : 0 < α := by
  obtain ⟨B, h1, -⟩ := h
  exact h1.pos

theorem norm_le (h : ExOn S F T α A) : ‖A‖ ≤ α := by
  obtain ⟨B, h1, rfl⟩ := h
  rw [norm_embed]
  exact h1.norm_le

theorem supportedOn (h : ExOn S F T α A) : SupportedOn S A := by
  obtain ⟨B, -, rfl⟩ := h
  exact supportedOn_embed S B

theorem mono (h : ExOn S F T α A) (hT : T ≤ T') : ExOn S F T' α A := by
  obtain ⟨B, h1, h2⟩ := h
  exact ⟨B, h1.mono (Nat.mul_le_mul_left F hT) hT, h2⟩

theorem mono_scale (hq : 2 ≤ q) (hF : 1 ≤ F) (h : ExOn S F T α A) (hα : α ≤ α') :
    ExOn S F (T + 1) α' A := by
  obtain ⟨B, h1, h2⟩ := h
  refine ⟨B, (h1.mono_scale hq hα).mono ?_ le_rfl, h2⟩
  rw [mul_add, mul_one]
  omega

theorem mul (h₁ : ExOn S F T₁ α₁ A₁) (h₂ : ExOn S F T₂ α₂ A₂) :
    ExOn S F (T₁ + T₂) (α₁ * α₂) (A₁ * A₂) := by
  obtain ⟨B₁, h1, rfl⟩ := h₁
  obtain ⟨B₂, h2, rfl⟩ := h₂
  exact ⟨B₁ * B₂, by rw [mul_add]; exact h1.mul h2, map_mul _ _ _⟩

theorem one (S : Finset V) (F : ℕ) : ExOn S F 0 1 (1 : Op V q) :=
  ⟨1, by rw [mul_zero]; exact HasBlock.one, map_one _⟩

/-- Ordered products. -/
theorem list_prod {ι : Type*} {l : List ι} {B : ι → Op V q} {Tf : ι → ℕ} {β : ι → ℝ}
    (h : ∀ i ∈ l, ExOn S F (Tf i) (β i) (B i)) :
    ExOn S F (l.map Tf).sum (l.map β).prod (l.map B).prod := by
  induction l with
  | nil => simpa using one (q := q) S F
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- A larger region. -/
theorem mono_region (h : ExOn S F T α A) (hS : S ⊆ S') : ExOn S' F T α A := by
  obtain ⟨B, h1, rfl⟩ := h
  exact ⟨_, h1.extend (Subtype.impEmbedding (· ∈ S) (· ∈ S') hS), KernelPhase.embed_extendOp hS B⟩

/-- **Conjugation by circuits** on the region costs their depth, and no work. -/
theorem circuit_mul_mul (h : ExOn S F T α A) {U U' : Op V q} {d : ℕ}
    (hU : FreeDepth (d * F) (restrict S U)) (hU' : FreeDepth (d * F) (restrict S U'))
    (hsU : SupportedOn S U) (hsU' : SupportedOn S U') : ExOn S F (T + 2 * d) α (U * A * U') := by
  obtain ⟨B, h1, rfl⟩ := h
  refine ⟨restrict S U * B * restrict S U', ((h1.circuit_mul hU).mul_circuit hU').mono
    (le_of_eq (by ring)) (Nat.le_add_right _ _), ?_⟩
  rw [map_mul, map_mul, embed_restrict hsU, embed_restrict hsU']

/-- **Exact synthesis** on few spins needs one work spin. -/
theorem of_norm_le (hq : 2 ≤ q) (hs : SupportedOn S A) (hF : synthDepth q (#S + 1) ≤ F) (hT : 1 ≤ T)
    (hα : 0 < α) (hA : ‖A‖ ≤ α) : ExOn S F T α A := by
  have h := HasBlock.of_norm_le hq (SupportedOn.univ (restrict S A)) hα ((norm_restrict_le S A).trans hA)
  rw [card_univ, Fintype.card_coe] at h
  exact ⟨_, h.mono (hF.trans (Nat.le_mul_of_pos_right F hT)) hT, embed_restrict hs⟩

/-- Multiples. -/
theorem smul (hF : 1 ≤ F) (h : ExOn S F T α A) {c : ℂ} (hc : c ≠ 0) :
    ExOn S F (T + 1) (‖c‖ * α) (c • A) := by
  obtain ⟨B, h1, rfl⟩ := h
  refine ⟨c • B, (h1.smul hc).mono ?_ (Nat.le_succ T), map_smul _ _ _⟩
  rw [mul_add, mul_one]
  omega

theorem neg (hF : 1 ≤ F) (h : ExOn S F T α A) : ExOn S F (T + 1) α (-A) := by
  have h1 := h.smul hF (c := -1) (by norm_num)
  rwa [norm_neg, norm_one, one_mul, neg_one_smul] at h1

end ExOn

end ExOn

/-- **Sums.** One flat sum of blocks with a common factor `F` in the depth; the cost is polynomial in the number
of spins, the number of terms and the total cost of the terms. -/
theorem exists_sum (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset V} {ι : Type} [Fintype ι] {F : ℕ} {Tf : ι → ℕ} {β : ι → ℝ} {B : ι → Op V q} (c : ι → ℂ)
    {α : ℝ}, 1 ≤ F → (∀ i, ExOn S F (Tf i) (β i) (B i)) → 0 < α → ∑ i, ‖c i‖ * β i ≤ α →
      ExOn S F (C * (#S + Fintype.card ι + ∑ i, Tf i + 1) ^ K) α (∑ i, c i • B i) := by
  obtain ⟨C, K, hCK⟩ := SlowBlocks.sum_slow q hq
  refine ⟨C, K, fun {V} _ _ {S} {ι} _ {F Tf β B} c {α} hF h hα hc => ?_⟩
  choose B' hB' hB'e using h
  have h1 := hCK S ι F Tf β B' c α hF hB' hα hc
  rw [Fintype.card_coe] at h1
  refine ⟨_, h1, ?_⟩
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, hB'e]

/-! ### Exact data -/

section Data
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {F T : ℕ} {a : ℝ}

theorem isUnit_one_add {n : Type*} [Fintype n] [DecidableEq n] {r : Matrix n n ℂ} (hr : ‖r‖ < 1) :
    IsUnit (1 + r) := by
  have h : ‖-r‖ < 1 := by rwa [norm_neg]
  have := (Units.oneSub (-r) h).isUnit
  simpa [sub_neg_eq_add] using this

theorem embed_inv {S : Finset V} {M : Op S q} (hM : IsUnit M) : embed S M⁻¹ = (embed S M)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM), map_one]

/-- **Exact data from blocks on the support.** -/
theorem exactData_of {g : Gate V q} {Y R : Op V q} (hY : ExOn g.supp F T a Y) (hR : ExOn g.supp F T a R)
    (ha : a < 1) (h : g.op - 1 = Y * (1 + R)⁻¹) : ExactData F T a g := by
  obtain ⟨y, hy, rfl⟩ := hY
  obtain ⟨r, hr, rfl⟩ := hR
  have hr1 : ‖r‖ < 1 := hr.norm_le.trans_lt ha
  have hu : IsUnit (1 + r) := isUnit_one_add hr1
  refine ⟨y, r, hy, hr, hu, ?_⟩
  rw [h, ← map_one (embed g.supp), ← map_add, ← embed_inv hu, ← map_mul, restrict_embed]

end Data

/-! ### Conjugation by gates whose inverses are approximated -/

section Pair
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- The terms of the telescoping sum for `h⁻¹ Q - 1`, `h = h₁ ⋯ hₘ`, `Q = Q₁ ⋯ Qₘ`:
the term `i` is `(h_{i+1} ⋯ h_m)⁻¹ (h_i⁻¹ Q_i - 1) Q_{i+1} ⋯ Q_m`. -/
def tele (Q : Gate V q → Op V q) : (m : List (Gate V q)) → Fin m.length → Op V q
  | [], i => i.elim0
  | x :: m, i => Fin.cons (α := fun _ => Op V q) (ginv m * (x.inv * Q x - 1) * (m.map Q).prod) (tele Q m) i

theorem ginv_mul_prod_sub_one (Q : Gate V q → Op V q) :
    ∀ m : List (Gate V q), ginv m * (m.map Q).prod - 1 = ∑ i, tele Q m i
  | [] => by simp
  | x :: m => by
    have ih := ginv_mul_prod_sub_one Q m
    have e : (∑ i, tele Q (x :: m) i) = ∑ i : Fin (m.length + 1),
        Fin.cons (α := fun _ => Op V q) (ginv m * (x.inv * Q x - 1) * (m.map Q).prod) (tele Q m) i := rfl
    rw [e, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← ih, ginv_cons, List.map_cons, List.prod_cons]
    noncomm_ring

theorem one_le_prod_map {α : Gate V q → ℝ} : ∀ {m : List (Gate V q)}, (∀ g ∈ m, 1 ≤ α g) →
    1 ≤ (m.map α).prod
  | [], _ => by simp
  | x :: m, h => by
    rw [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (h x List.mem_cons_self)
      (one_le_prod_map fun g hg => h g (List.mem_cons_of_mem x hg))

/-- Blocks of the inverse of a product, of the product of the approximations, and of the terms of the telescoping
sum, on a common region. -/
theorem exOn_ginv {S : Finset V} {F T : ℕ} {α : Gate V q → ℝ} {m : List (Gate V q)}
    (h : ∀ g ∈ m, ExOn S F T (α g) g.inv) : ExOn S F (m.length * T) ((m.map α).prod) (ginv m) := by
  have h1 := ExOn.list_prod (l := m.reverse) (B := Gate.inv) (Tf := fun _ => T) (β := α)
    fun g hg => h g (List.mem_reverse.mp hg)
  rw [List.map_const', List.sum_replicate, List.length_reverse, smul_eq_mul, List.map_reverse,
    List.prod_reverse] at h1
  exact h1

theorem exOn_prod {S : Finset V} {F T : ℕ} {α : Gate V q → ℝ} {Q : Gate V q → Op V q} {m : List (Gate V q)}
    (h : ∀ g ∈ m, ExOn S F T (α g) (Q g)) : ExOn S F (m.length * T) ((m.map α).prod) ((m.map Q).prod) := by
  have h1 := ExOn.list_prod (l := m) (B := Q) (Tf := fun _ => T) (β := α) h
  rwa [List.map_const', List.sum_replicate, smul_eq_mul] at h1

theorem exOn_tele {S : Finset V} {F T : ℕ} {α : Gate V q → ℝ} {ε : ℝ} {Q : Gate V q → Op V q} :
    ∀ {m : List (Gate V q)}, (∀ g ∈ m, 1 ≤ α g ∧ ExOn S F T (α g) g.inv ∧ ExOn S F T (α g) (Q g) ∧
      ExOn S F T ε (g.inv * Q g - 1)) → ∀ i, ∃ β, β ≤ ε * (m.map α).prod ^ 2 ∧
        ExOn S F ((2 * m.length + 1) * T) β (tele Q m i)
  | [], _, i => i.elim0
  | x :: m, h, i => by
    have hm : ∀ g ∈ m, 1 ≤ α g ∧ ExOn S F T (α g) g.inv ∧ ExOn S F T (α g) (Q g) ∧
        ExOn S F T ε (g.inv * Q g - 1) := fun g hg => h g (List.mem_cons_of_mem x hg)
    have hx := h x List.mem_cons_self
    have hε : 0 ≤ ε := hx.2.2.2.pos.le
    have hπ0 : 0 ≤ (m.map α).prod := zero_le_one.trans (one_le_prod_map fun g hg => (hm g hg).1)
    have hπ : (m.map α).prod ≤ ((x :: m).map α).prod := by
      rw [List.map_cons, List.prod_cons]
      exact le_mul_of_one_le_left hπ0 hx.1
    have hT : (2 * m.length + 1) * T ≤ (2 * (x :: m).length + 1) * T :=
      Nat.mul_le_mul_right T (by rw [List.length_cons]; omega)
    have hsq : ε * (m.map α).prod ^ 2 ≤ ε * ((x :: m).map α).prod ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hπ0 hπ 2) hε
    induction i using Fin.cases with
    | zero =>
      have h1 := ((exOn_ginv fun g hg => (hm g hg).2.1).mul hx.2.2.2).mul
        (exOn_prod fun g hg => (hm g hg).2.2.1)
      refine ⟨_, ?_, h1.mono (le_trans (le_of_eq (by ring)) hT)⟩
      have h2 : (m.map α).prod * ε * (m.map α).prod = ε * (m.map α).prod ^ 2 := by ring
      rw [h2]
      exact hsq
    | succ j =>
      obtain ⟨β, hβ, h1⟩ := exOn_tele hm j
      exact ⟨β, hβ.trans hsq, h1.mono hT⟩

/-- **Conjugation by gates whose inverses are approximated.** Let `Q h ≈ h` for the gates `h` in the cone, with exact
blocks of `h⁻¹`, `Q h` and `h⁻¹ Q h - 1`. Then the conjugate of `k` is `1 + Y (1 + R)⁻¹` with exact blocks of `Y` and
`R`: `Y` at the scale `π² a` and `R` at the scale `(m + 1) ε π²`, where `π` is the product of the scales of the `m`
gates in the cone. The cost is polynomial in the number of spins of the cone, `m` and the costs of the data. -/
theorem exists_conj_pair (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, 1 ≤ C ∧ 1 ≤ K ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {F T Tk : ℕ} {α : Gate V q → ℝ} {ε a : ℝ}
      (Q : Gate V q → Op V q) {l : List (Gate V q)} {k : Gate V q}, 1 ≤ F → 0 < ε →
      (∀ h ∈ hit l k.supp, 1 ≤ α h ∧ ExOn h.supp F T (α h) h.inv ∧ ExOn h.supp F T (α h) (Q h) ∧
        ExOn h.supp F T ε (h.inv * Q h - 1)) →
      ExOn k.supp F Tk a (k.op - 1) →
      ∃ Y R : Op V q,
        ExOn (cone l k.supp) F (C * (#(cone l k.supp) + 2 * ((hit l k.supp).length + 1) ^ 2 * (T + Tk + 1)) ^ K)
          (((hit l k.supp).map α).prod ^ 2 * a) Y ∧
        ExOn (cone l k.supp) F (C * (#(cone l k.supp) + 2 * ((hit l k.supp).length + 1) ^ 2 * (T + Tk + 1)) ^ K)
          (((hit l k.supp).length + 1) * ε * ((hit l k.supp).map α).prod ^ 2) R ∧
        (‖R‖ < 1 → (Gate.conj l k).op - 1 = Y * (1 + R)⁻¹) := by
  obtain ⟨C₀, K₀, hsum⟩ := exists_sum q hq
  refine ⟨C₀ + 1, K₀ + 1, by omega, by omega, ?_⟩
  intro V _ _ F T Tk α ε a Q l k hF hε hl hk
  set h := hit l k.supp with hh
  set S := cone l k.supp with hS
  set m := h.length with hm
  set π := (h.map α).prod with hπ
  have hdata : ∀ g ∈ h, 1 ≤ α g ∧ ExOn S F T (α g) g.inv ∧ ExOn S F T (α g) (Q g) ∧
      ExOn S F T ε (g.inv * Q g - 1) := fun g hg => by
    obtain ⟨h1, h2, h3, h4⟩ := hl g hg
    have hs := supp_subset_cone hg
    exact ⟨h1, h2.mono_region hs, h3.mono_region hs, h4.mono_region hs⟩
  have hπ1 : 1 ≤ π := one_le_prod_map fun g hg => (hdata g hg).1
  -- the cost bound
  set N := #S + 2 * (m + 1) ^ 2 * (T + Tk + 1) with hN
  have hbig : ∀ n : ℕ, n ≤ N → n ≤ (C₀ + 1) * N ^ (K₀ + 1) := fun n hn => by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0] at hn; omega
    · calc n ≤ N := hn
        _ ≤ N ^ (K₀ + 1) := Nat.le_self_pow (by omega) N
        _ ≤ (C₀ + 1) * N ^ (K₀ + 1) := Nat.le_mul_of_pos_left _ (by omega)
  -- the operator `Y`
  set E := (h.map Q).prod with hE
  have hY := ((exOn_ginv fun g hg => (hdata g hg).2.1).mul (hk.mono_region (subset_cone l k.supp))).mul
    (exOn_prod fun g hg => (hdata g hg).2.2.1)
  refine ⟨ginv h * (k.op - 1) * E, ginv h * E - 1, ?_, ?_, fun hR => ?_⟩
  · have e : π * a * π = π ^ 2 * a := by ring
    rw [← e]
    refine hY.mono (hbig _ ?_)
    have h1 : h.length * T + Tk + h.length * T ≤ (2 * m + 1) * (T + Tk + 1) := by
      rw [← hm]; nlinarith
    have h2 : (2 * m + 1) * (T + Tk + 1) ≤ 2 * (m + 1) ^ 2 * (T + Tk + 1) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    omega
  · -- the telescoping sum
    rw [ginv_mul_prod_sub_one Q h]
    have ht := fun i => exOn_tele (S := S) (F := F) (T := T) (α := α) (ε := ε) (Q := Q) (m := h) hdata i
    choose β hβ hβ' using ht
    have h1 := hsum (S := S) (ι := Fin m) (Tf := fun _ => (2 * m + 1) * T) (β := β) (B := tele Q h)
      (fun _ => 1) (α := (m + 1) * ε * π ^ 2) hF hβ' (by positivity) (by
        simp only [norm_one, one_mul]
        calc ∑ i, β i ≤ ∑ _i : Fin m, ε * π ^ 2 := sum_le_sum fun i _ => hβ i
          _ = m * (ε * π ^ 2) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (m + 1) * ε * π ^ 2 := by nlinarith [sq_nonneg π])
    simp only [one_smul] at h1
    have hN1 : 1 ≤ N := by
      have : 1 ≤ 2 * (m + 1) ^ 2 * (T + Tk + 1) :=
        Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos m) 2)) (Nat.succ_pos _)
      omega
    refine h1.mono (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left ?_ K₀).trans
      (Nat.pow_le_pow_right hN1 (Nat.le_succ K₀))))
    rw [Fintype.card_fin, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : m + m * ((2 * m + 1) * T) + 1 ≤ 2 * (m + 1) ^ 2 * (T + Tk + 1) := by
      have h3 : m * ((2 * m + 1) * T) ≤ 2 * (m + 1) ^ 2 * T := by nlinarith
      have h4 : m + 1 ≤ 2 * (m + 1) ^ 2 := by nlinarith
      nlinarith
    omega
  · -- the identity
    have hu : IsUnit (ginv h * E) := by
      have := isUnit_one_add hR
      rwa [add_sub_cancel] at this
    have hg : IsUnit (gprod h) := ⟨⟨gprod h, ginv h, gprod_mul_ginv h, ginv_mul_gprod h⟩, rfl⟩
    have hEu : IsUnit E := by
      have e : E = gprod h * (ginv h * E) := by rw [gprod_mul_ginv_mul]
      rw [e]; exact hg.mul hu
    have hinv : (ginv h)⁻¹ = gprod h := Matrix.inv_eq_left_inv (gprod_mul_ginv h)
    rw [Gate.conj_op_sub_one, conj_eq_hit l (k.supp_op.sub (SupportedOn.one _)), ← hh, add_sub_cancel,
      Matrix.mul_inv_rev, hinv]
    have hEE : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det E).mp hEu)
    calc ginv h * (k.op - 1) * gprod h = ginv h * (k.op - 1) * (E * E⁻¹) * gprod h := by rw [hEE, mul_one]
      _ = _ := by simp only [mul_assoc]

end Pair

/-! ### Conjugation by a list read from its last gate -/

/-- **`exists_conj_pair` for `Gate.push`.** The data are now for the gates `g` of the list themselves: exact blocks of
`g` and of an approximation `Q g ≈ g⁻¹`, and a small block of `g Q g - 1`. -/
theorem exists_push_pair (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, 1 ≤ C ∧ 1 ≤ K ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {F T Tk : ℕ} {α : Gate V q → ℝ} {ε a : ℝ}
      (Q : Gate V q → Op V q) {l : List (Gate V q)} {k : Gate V q}, 1 ≤ F → 0 < ε →
      (∀ g ∈ hit l.reverse k.supp, 1 ≤ α g ∧ ExOn g.supp F T (α g) g.op ∧ ExOn g.supp F T (α g) (Q g) ∧
        ExOn g.supp F T ε (g.op * Q g - 1)) →
      ExOn k.supp F Tk a (k.op - 1) →
      ∃ Y R : Op V q,
        ExOn (cone l.reverse k.supp) F
          (C * (#(cone l.reverse k.supp) + 2 * ((hit l.reverse k.supp).length + 1) ^ 2 * (T + Tk + 1)) ^ K)
          (((hit l.reverse k.supp).map α).prod ^ 2 * a) Y ∧
        ExOn (cone l.reverse k.supp) F
          (C * (#(cone l.reverse k.supp) + 2 * ((hit l.reverse k.supp).length + 1) ^ 2 * (T + Tk + 1)) ^ K)
          (((hit l.reverse k.supp).length + 1) * ε * ((hit l.reverse k.supp).map α).prod ^ 2) R ∧
        (‖R‖ < 1 → (Gate.push l k).op - 1 = Y * (1 + R)⁻¹) := by
  obtain ⟨C, K, hC, hK, h⟩ := exists_conj_pair q hq
  refine ⟨C, K, hC, hK, fun {V} _ _ {F T Tk α ε a} Q {l k} hF hε hl hk => ?_⟩
  have e₁ : hit (l.reverse.map Gate.symm) k.supp = (hit l.reverse k.supp).map Gate.symm :=
    hit_map_of_supp_eq Gate.symm (fun _ => rfl) _ _
  have e₂ : cone (l.reverse.map Gate.symm) k.supp = cone l.reverse k.supp :=
    cone_map_of_supp_eq Gate.symm (fun _ => rfl) _ _
  have e₃ : ((hit (l.reverse.map Gate.symm) k.supp).map (α ∘ Gate.symm)).prod =
      ((hit l.reverse k.supp).map α).prod := by
    rw [e₁, List.map_map]
    congr 1
  have e₄ : (hit (l.reverse.map Gate.symm) k.supp).length = (hit l.reverse k.supp).length := by
    rw [e₁, List.length_map]
  obtain ⟨Y, R, hY, hR, hYR⟩ := h (α := α ∘ Gate.symm) (Q ∘ Gate.symm) (l := l.reverse.map Gate.symm) (k := k)
    hF hε (fun g' hg' => by
      rw [e₁] at hg'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      obtain ⟨h1, h2, h3, h4⟩ := hl g hg
      exact ⟨by simpa using h1, h2, by simpa using h3, by simpa using h4⟩) hk
  rw [e₂, e₃, e₄] at hY hR
  refine ⟨Y, R, hY, hR, fun hR' => ?_⟩
  rw [Gate.push_eq_conj]
  exact hYR hR'

/-! ### Rounded gates -/

section Round
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

theorem isUnit_one_add_of_le {n : Type*} [Fintype n] [DecidableEq n] {r : Matrix n n ℂ} (hr : ‖r‖ < 1) :
    IsUnit (1 + r).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add hr)

/-- The gate `1 + B` for an operator `B` on the spins of `S` of norm less than one. -/
def oneAddGate (S : Finset V) (B : Op S q) (hB : ‖B‖ < 1) : Gate V q where
  supp := S
  op := embed S (1 + B)
  inv := embed S (1 + B)⁻¹
  supp_op := supportedOn_embed S _
  supp_inv := supportedOn_embed S _
  op_inv := by rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_one_add_of_le hB), map_one]
  inv_op := by rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_one_add_of_le hB), map_one]

@[simp] theorem oneAddGate_supp (S : Finset V) (B : Op S q) (hB : ‖B‖ < 1) : (oneAddGate S B hB).supp = S := rfl

theorem oneAddGate_op (S : Finset V) (B : Op S q) (hB : ‖B‖ < 1) :
    (oneAddGate S B hB).op = 1 + embed S B := by
  change embed S (1 + B) = _
  rw [map_add, map_one]

/-- The inverse of `1 + B` has norm at most `1 / (1 - ‖B‖)`. -/
theorem norm_inv_one_add_le {n : Type*} [Fintype n] [DecidableEq n] {r : Matrix n n ℂ} (hr : ‖r‖ < 1) :
    ‖(1 + r)⁻¹‖ ≤ 1 / (1 - ‖r‖) := by
  have hu := isUnit_one_add_of_le hr
  have e : (1 + r)⁻¹ = 1 - r * (1 + r)⁻¹ := by
    have h1 : (1 + r) * (1 + r)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
    calc (1 + r)⁻¹ = (1 + r) * (1 + r)⁻¹ - r * (1 + r)⁻¹ := by rw [add_mul, one_mul]; abel
      _ = _ := by rw [h1]
  have h2 : ‖(1 + r)⁻¹‖ ≤ 1 + ‖r‖ * ‖(1 + r)⁻¹‖ := by
    calc ‖(1 + r)⁻¹‖ = ‖1 - r * (1 + r)⁻¹‖ := by rw [← e]
      _ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖r * (1 + r)⁻¹‖ := norm_sub_le _ _
      _ ≤ 1 + ‖r‖ * ‖(1 + r)⁻¹‖ := add_le_add (norm_one_matrix_le) (norm_mul_le _ _)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- The norm of the inverse of a rounded gate. -/
theorem norm_oneAddGate_inv_le (S : Finset V) (B : Op S q) (hB : ‖B‖ ≤ 1 / 2) :
    ‖(oneAddGate S B (by linarith)).inv‖ ≤ 2 := by
  change ‖embed S (1 + B)⁻¹‖ ≤ 2
  rw [norm_embed]
  refine (norm_inv_one_add_le (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The truncated Neumann series, an approximate inverse of `1 + B`. -/
def neumann (S : Finset V) (B : Op S q) (J : ℕ) : Op V q := ∑ j ∈ range J, (-embed S B) ^ j

theorem one_add_mul_neumann (S : Finset V) (B : Op S q) (J : ℕ) :
    (1 + embed S B) * neumann S B J - 1 = -(-embed S B) ^ J := by
  have h2 := mul_neg_geom_sum (-embed S B) J
  rw [sub_neg_eq_add] at h2
  rw [neumann, h2]
  abel

end Round

/-! ### The data of rounded gates and of synthesized gates -/

section Neumann

/-- **The data of a rounded gate.** For `B` with an exact block at a scale `a ≤ 1/2`: blocks of `1 + B` at the scale
`1 + a`, of the truncated Neumann series (`J` terms) at the scale `2`, and of the defect `(1 + B) Q - 1` at the scale
`a ^ J`. -/
theorem exists_neumann (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, 1 ≤ C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {S : Finset V} {F T J : ℕ} {a : ℝ} {B : Op S q},
      1 ≤ F → 0 < a → a ≤ 1 / 2 → HasBlock (F * T) T a B →
      ExOn S F (C * (#S + J + T + 1) ^ K) (1 + a) (1 + embed S B) ∧
      ExOn S F (C * (#S + J + T + 1) ^ K) 2 (neumann S B J) ∧
      ExOn S F (C * (#S + J + T + 1) ^ K) (a ^ J) ((1 + embed S B) * neumann S B J - 1) := by
  obtain ⟨C₀, K₀, hsum⟩ := exists_sum q hq
  refine ⟨C₀ * 3 ^ K₀ + 2, 3 * K₀ + 2, by omega, ?_⟩
  intro V _ _ S F T J a B hF ha ha2 hB
  set N := #S + J + T + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hbig : ∀ {M : ℕ}, M ≤ C₀ * (3 * N ^ 3) ^ K₀ + 2 * N ^ 2 → M ≤ (C₀ * 3 ^ K₀ + 2) * N ^ (3 * K₀ + 2) :=
    fun {M} hM => by
      refine hM.trans ?_
      have h1 : C₀ * (3 * N ^ 3) ^ K₀ ≤ C₀ * 3 ^ K₀ * N ^ (3 * K₀ + 2) := by
        rw [mul_pow, ← pow_mul, mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega)))
      have h2 : 2 * N ^ 2 ≤ 2 * N ^ (3 * K₀ + 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
      calc _ ≤ C₀ * 3 ^ K₀ * N ^ (3 * K₀ + 2) + 2 * N ^ (3 * K₀ + 2) := Nat.add_le_add h1 h2
        _ = _ := by ring
  have hN2 : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) N
  have hB' : ExOn S F T a (embed S B) := ⟨B, hB, rfl⟩
  -- `1 + B`
  have h1 := hsum (S := S) (ι := Fin 2) (Tf := ![0, T]) (β := ![1, a]) (B := ![1, embed S B]) (fun _ => 1)
    (α := 1 + a) hF (fun i => by fin_cases i; exacts [ExOn.one S F, hB']) (by linarith)
    (by simp [Fin.sum_univ_two])
  simp only [Fin.sum_univ_two, one_smul, Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_add] at h1
  -- powers of `-B`
  have hneg := hB'.neg hF
  have hpow : ∀ j : ℕ, ExOn S F (j * (T + 1)) (a ^ j) ((-embed S B) ^ j) := fun j => by
    have := ExOn.list_prod (S := S) (F := F) (l := List.replicate j ()) (B := fun _ => -embed S B)
      (Tf := fun _ => T + 1) (β := fun _ => a) fun _ _ => hneg
    simpa [List.map_replicate, List.prod_replicate, List.sum_replicate] using this
  -- the Neumann series
  have h2 := hsum (S := S) (ι := Fin J) (Tf := fun j => j * (T + 1)) (β := fun j => a ^ (j : ℕ))
    (B := fun j => (-embed S B) ^ (j : ℕ)) (fun _ => 1) (α := 2) hF (fun j => hpow j) (by norm_num) (by
      simp only [norm_one, one_mul]
      rw [Fin.sum_univ_eq_sum_range (fun j => a ^ j)]
      refine (sum_le_sum fun j _ => pow_le_pow_left₀ ha.le ha2 j).trans ?_
      exact sum_geometric_two_le J)
  simp only [one_smul, Fintype.card_fin] at h2
  rw [Fin.sum_univ_eq_sum_range (fun j => (-embed S B) ^ j)] at h2
  have hsumT : ∑ j : Fin J, (j : ℕ) * (T + 1) ≤ N ^ 3 := by
    calc ∑ j : Fin J, (j : ℕ) * (T + 1) ≤ ∑ _j : Fin J, J * (T + 1) :=
          sum_le_sum fun j _ => Nat.mul_le_mul_right _ j.2.le
      _ = J * (J * (T + 1)) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ N * (N * N) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = N ^ 3 := by ring
  -- the defect
  have h3 := (hpow J).neg hF
  rw [← one_add_mul_neumann] at h3
  refine ⟨h1.mono (hbig ?_), h2.mono (hbig ?_), h3.mono (hbig ?_)⟩
  · have : #S + 2 + T + 1 ≤ 3 * N ^ 3 := by omega
    have := Nat.pow_le_pow_left this K₀
    nlinarith
  · have : #S + J + ∑ j : Fin J, (j : ℕ) * (T + 1) + 1 ≤ 3 * N ^ 3 := by omega
    have := Nat.pow_le_pow_left this K₀
    nlinarith
  · have : J * (T + 1) + 1 ≤ 2 * N ^ 2 := by nlinarith
    omega

end Neumann

/-! ### The rounding of a gate -/

section Rnd
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- The condition for the rounding: `g - 1` is within `δ` of an operator `B` on the spins of `g` with an exact block at
a scale `a ≤ min a₀ (1/2)`, depth `F T` and work `T`. -/
def RndCond (F T : ℕ) (δ a₀ : ℝ) (g : Gate V q) (B : Op g.supp q) : Prop :=
  (∃ a, 0 < a ∧ a ≤ a₀ ∧ a ≤ 1 / 2 ∧ HasBlock (F * T) T a B) ∧ ‖B - restrict g.supp (g.op - 1)‖ ≤ δ

theorem RndCond.norm_lt {F T : ℕ} {δ a₀ : ℝ} {g : Gate V q} {B : Op g.supp q} (h : RndCond F T δ a₀ g B) :
    ‖B‖ < 1 := by
  obtain ⟨⟨a, -, -, ha, hB⟩, -⟩ := h
  exact hB.norm_le.trans_lt (by linarith)

theorem RndCond.mono {F T T' : ℕ} {δ a₀ a₀' : ℝ} {g : Gate V q} {B : Op g.supp q} (h : RndCond F T δ a₀ g B)
    (hT : T ≤ T') (ha : a₀ ≤ a₀') : RndCond F T' δ a₀' g B := by
  obtain ⟨⟨a, h0, h1, h2, hB⟩, h3⟩ := h
  exact ⟨⟨a, h0, h1.trans ha, h2, hB.mono (Nat.mul_le_mul_left F hT) hT⟩, h3⟩

open Classical in
/-- **The rounding of a gate.** If the condition holds for some `B`, the gate `1 + B`; otherwise `g`. -/
def rnd (F T : ℕ) (δ a₀ : ℝ) (g : Gate V q) : Gate V q :=
  if h : ∃ B, RndCond F T δ a₀ g B then oneAddGate g.supp h.choose h.choose_spec.norm_lt else g

theorem rnd_supp (F T : ℕ) (δ a₀ : ℝ) (g : Gate V q) : (rnd F T δ a₀ g).supp = g.supp := by
  unfold rnd; split_ifs <;> rfl

theorem rnd_cases (F T : ℕ) (δ a₀ : ℝ) (g : Gate V q) :
    (rnd F T δ a₀ g = g ∧ ¬ ∃ B, RndCond F T δ a₀ g B) ∨
      ∃ (B : Op g.supp q) (h : RndCond F T δ a₀ g B), rnd F T δ a₀ g = oneAddGate g.supp B h.norm_lt := by
  unfold rnd
  split_ifs with h
  · exact Or.inr ⟨h.choose, h.choose_spec, rfl⟩
  · exact Or.inl ⟨rfl, h⟩

theorem rnd_of {F T : ℕ} {δ a₀ : ℝ} {g : Gate V q} (h : ∃ B, RndCond F T δ a₀ g B) :
    ∃ (B : Op g.supp q) (hB : RndCond F T δ a₀ g B), rnd F T δ a₀ g = oneAddGate g.supp B hB.norm_lt := by
  rcases rnd_cases F T δ a₀ g with h' | h'
  · exact absurd h h'.2
  · exact h'

/-- The rounded gate is close to the gate, in both directions. -/
theorem norm_rnd_sub_le {F T : ℕ} {δ a₀ : ℝ} (hδ : 0 ≤ δ) (g : Gate V q) :
    ‖(rnd F T δ a₀ g).op - g.op‖ ≤ δ ∧ ‖(rnd F T δ a₀ g).inv - g.inv‖ ≤ 2 * δ * ‖g.inv‖ := by
  rcases rnd_cases F T δ a₀ g with ⟨h, -⟩ | ⟨B, hB, h⟩
  · rw [h, sub_self, sub_self, norm_zero]
    exact ⟨hδ, by positivity⟩
  · rw [h]
    have h1 : (oneAddGate g.supp B hB.norm_lt).op - g.op = embed g.supp (B - restrict g.supp (g.op - 1)) := by
      rw [oneAddGate_op, map_sub, embed_restrict (g.supp_op.sub (SupportedOn.one _))]
      abel
    have h2 : ‖(oneAddGate g.supp B hB.norm_lt).op - g.op‖ ≤ δ := by
      rw [h1, norm_embed]; exact hB.2
    refine ⟨h2, ?_⟩
    set g' := oneAddGate g.supp B hB.norm_lt
    have e : g'.inv - g.inv = g'.inv * (g.op - g'.op) * g.inv := by
      rw [Matrix.mul_sub, Matrix.sub_mul, g'.inv_op, Matrix.mul_assoc, g.op_inv, Matrix.mul_one, Matrix.one_mul]
    have h3 : ‖g'.inv‖ ≤ 2 := by
      obtain ⟨⟨a, -, -, ha, hB'⟩, -⟩ := hB
      exact norm_oneAddGate_inv_le g.supp B (hB'.norm_le.trans ha)
    rw [e]
    calc ‖g'.inv * (g.op - g'.op) * g.inv‖ ≤ ‖g'.inv‖ * ‖g.op - g'.op‖ * ‖g.inv‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * δ * ‖g.inv‖ := by
          rw [norm_sub_rev] at h2
          gcongr

end Rnd

/-- **The data of a synthesized gate.** A gate on few spins and its inverse are synthesized exactly; the defect is
zero. -/
theorem synth_data {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (hq : 2 ≤ q) {F : ℕ} {c ε : ℝ}
    {g : Gate V q} (hF : synthDepth q (#g.supp + 1) ≤ F) (hc : g.CostLE c) (hε : 0 < ε) :
    ExOn g.supp F 1 (Real.exp c) g.op ∧ ExOn g.supp F 1 (Real.exp c) g.inv ∧
      ExOn g.supp F 1 ε (g.op * g.inv - 1) :=
  ⟨.of_norm_le hq g.supp_op hF le_rfl (Real.exp_pos c) hc.1,
    .of_norm_le hq g.supp_inv hF le_rfl (Real.exp_pos c) hc.2,
    .of_norm_le hq (by rw [g.op_inv, sub_self]; exact supportedOn_zero _) hF le_rfl hε
      (by have h0 : g.op * g.inv - 1 = 0 := by rw [g.op_inv, sub_self]
          rw [h0, norm_zero]; exact hε.le)⟩

/-! ### Conjugation of exact data by frame gates -/

section Frame
variable {L q : ℕ} [NeZero L] [NeZero q]

theorem freeDepth_restrict_of {S : Finset (Site L)} {d : ℕ} {U : Op (Site L) q} (h : FreeDepthOn S d U) :
    FreeDepth d (restrict S U) := by
  have h1 : univ.map (Function.Embedding.subtype (· ∈ S)) = S := by ext x; simp
  refine FreeDepthOn.of_extend (e := Function.Embedding.subtype (· ∈ S)) ?_
  rwa [h1, extendOp_subtype, embed_restrict h.supportedOn]

/-- A list of gates with circuits inside their supports, all in a region, is a circuit on the region. -/
theorem freeDepthOn_gprod_of {S : Finset (Site L)} {d : ℕ} :
    ∀ {l : List (Gate (Site L) q)}, (∀ g ∈ l, g.supp ⊆ S ∧ DepthOn g.supp d g.op) →
      FreeDepthOn S (l.length * d) (gprod l)
  | [], _ => by simpa using FreeDepthOn.one S 0
  | g :: l, h => by
    rw [gprod_cons, List.length_cons, add_mul, one_mul, add_comm]
    exact ((h g List.mem_cons_self).2.free.mono_region (h g List.mem_cons_self).1).mul
      (freeDepthOn_gprod_of fun g' hg' => h g' (List.mem_cons_of_mem g hg'))

/-- `g - 1 = Y (1 + R)⁻¹` on all spins, from exact data. -/
theorem ExactData.eq_embed {V : Type} [Fintype V] [DecidableEq V] {F T : ℕ} {a : ℝ} {g : Gate V q}
    {y r : Op g.supp q} (hu : IsUnit (1 + r)) (he : restrict g.supp (g.op - 1) = y * (1 + r)⁻¹) :
    g.op - 1 = embed g.supp y * (1 + embed g.supp r)⁻¹ := by
  have h := congrArg (embed g.supp) he
  rwa [embed_restrict (g.supp_op.sub (SupportedOn.one _)), map_mul, embed_inv hu, map_add, map_one] at h

/-- **Conjugation of exact data by frame gates.** The frame gates in the cone are exact circuits inside their
supports. The scale and the work do not change; the depth grows by the depth of the circuits in the cone. -/
theorem ExactData.conj {F T D : ℕ} {a : ℝ} {g : Gate (Site L) q} {us : List (Gate (Site L) q)}
    (hg : ExactData F T a g) (hus : ∀ u ∈ us, u.IsUnitary ∧ DepthOn u.supp (F * D) u.op) (ha : a < 1) :
    ExactData F (T + 2 * ((hit us g.supp).length * D)) a (Gate.conj us g) := by
  obtain ⟨y, r, hy, hr, hu, he⟩ := hg
  set h := hit us g.supp with hh
  set S := cone us g.supp with hS
  have hsupp : ∀ u ∈ h, u.supp ⊆ S ∧ DepthOn u.supp (F * D) u.op := fun u hu' =>
    ⟨supp_subset_cone hu', (hus u (mem_of_mem_hit hu')).2⟩
  have hunit : ∀ u ∈ h, u.IsUnitary := fun u hu' => (hus u (mem_of_mem_hit hu')).1
  have hU := freeDepthOn_gprod_of hsupp
  have hU' : FreeDepthOn S (h.length * (F * D)) (ginv h) := by
    rw [ginv_eq_conjTranspose hunit]; exact hU.conjTranspose
  have e1 : h.length * (F * D) = (h.length * D) * F := by ring
  rw [e1] at hU hU'
  have hY := (ExOn.mono_region (q := q) ⟨y, hy, rfl⟩ (subset_cone us g.supp)).circuit_mul_mul
    (freeDepth_restrict_of hU') (freeDepth_restrict_of hU) hU'.supportedOn hU.supportedOn
  have hR := (ExOn.mono_region (q := q) ⟨r, hr, rfl⟩ (subset_cone us g.supp)).circuit_mul_mul
    (freeDepth_restrict_of hU') (freeDepth_restrict_of hU) hU'.supportedOn hU.supportedOn
  refine exactData_of (g := Gate.conj us g) hY hR ha ?_
  have hinv1 : (ginv h)⁻¹ = gprod h := Matrix.inv_eq_left_inv (gprod_mul_ginv h)
  have hinv2 : (gprod h)⁻¹ = ginv h := Matrix.inv_eq_left_inv (ginv_mul_gprod h)
  have e2 : 1 + ginv h * embed g.supp r * gprod h = ginv h * (1 + embed g.supp r) * gprod h := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ginv_mul_gprod]
  rw [Gate.conj_op_sub_one, conj_eq_hit us (g.supp_op.sub (SupportedOn.one _)), ← hh,
    ExactData.eq_embed (F := F) (T := T) (a := a) hu he, e2, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv1, hinv2]
  simp only [Matrix.mul_assoc, gprod_mul_ginv_mul]

/-- Larger cost and scale for exact data. -/
theorem ExactData.mono {V : Type} [Fintype V] [DecidableEq V] {F T T' : ℕ} {a a' : ℝ} {g : Gate V q}
    (hq : 2 ≤ q) (hF : 1 ≤ F) (h : ExactData F T a g) (hT : T + 1 ≤ T') (ha : a ≤ a') : ExactData F T' a' g := by
  obtain ⟨y, r, hy, hr, hu, he⟩ := h
  refine ⟨y, r, (hy.mono_scale hq ha).mono ?_ ?_, (hr.mono_scale hq ha).mono ?_ ?_, hu, he⟩ <;>
  first
  | exact (show T + 1 ≤ T' from hT)
  | exact le_trans (by rw [mul_add, mul_one]; omega) (Nat.mul_le_mul_left F hT)

end Frame

end ExactRoom

end GibbsDepth
