import LocalExpectations.Programs
import LocalExpectations.Implementation
import LocalExpectations.Estimator
import LocalExpectations.BiasBound

/-!
# The main loop

Section 3.3 of *Classical estimation of local observables in two-dimensional quantum Gibbs states* as a
program of the machine, for an input that is stored exactly.

The program `MainLoop.exactProgram 𝓘 N h` runs the preprocessing `𝓘.prepare`, sets the sum to zero, and then
makes `2^h + 1` rounds. A round is a query, the addition of its result to the sum with the weight of the
trapezoidal rule, and a step of the chain. The weights are `1 / (2 M)` and `1 / M` with `M = 2^h`, so the
sum only needs shifts by one digit, and the division by `2 M` is a shift of the binary point. The sum is
stored above the address `N`, where the programs of `𝓘` cannot touch it. The result of a query is stored
with an offset (`Mem.fixed`), so all summands are natural numbers. The offsets add up to the offset of the
sum.

* `MainLoop.det_addProgram` is the addition.
* `MainLoop.loop_prob_ge` is the main estimate for the loop. It is the estimate `process_parts_prob_ge` of
  Estimator.lean for this program.
* `MainLoop.exactProgram_prob_ge` includes the preprocessing: the result is within `ε` of `μ` with
  probability at least `58 / 64`.
* `MainLoop.cost_exactProgram` counts the bit operations.
-/

noncomputable section
open Matrix GibbsDepth
open scoped Matrix.Norms.L2Operator ENNReal

namespace LocalExpectations

/-- The data in the memory depend only on the addresses of the layout. -/
theorem Holds.congr {L R k w : ℕ} [NeZero L] {b : ℝ} {lay : Layout L R k w} {p : ℕ} {δ : ℝ}
    {H : Interaction L 2 R b}
    {x : Fin k → Site L} {A : Op (Fin k) 2} {m m' : Mem} (h : Holds lay p δ H x A m)
    (he : ∀ e i, m' (lay.entry e i) = m (lay.entry e i))
        (hc : ∀ c i, m' (lay.coord c i) = m (lay.coord c i)) :
    Holds lay p δ H x A m' := by
  have h1 (c : Fin k × Bool) : m'.nat (List.ofFn (lay.coord c)) = m.nat (List.ofFn (lay.coord c)) :=
    Mem.nat_congr fun a ha => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
      exact hc c i
  refine ⟨fun e => ?_, fun i => by rw [h1]; exact h.fst i, fun i => by rw [h1]; exact h.snd i⟩
  rw [Mem.fixed_congr (m' := m) p fun a ha => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
    exact he e i]
  exact h.entry e

/-! ### The registers of the loop -/

namespace MainLoop
open Program Register

/-- The register for the sum: `K` digits from the address `N` on. -/
def sumReg (N K : ℕ) : List ℕ := List.range' N K

/-- Add `2^e` times the number at the addresses `src` to the sum. The four addresses after the sum are used
for carries and for a digit zero. -/
def addProgram (N K e : ℕ) (src : List ℕ) : Program :=
  clear [N + K, N + K + 3] ++
    addTo (N + K) (N + K + 1) (N + K + 2) (N + K + 3) (sumReg N K) (List.replicate e (N + K + 3) ++ src)

section Add
variable {N K e : ℕ} {src : List ℕ} {m : Mem}

theorem length_sumReg (N K : ℕ) : (sumReg N K).length = K := List.length_range'

theorem mem_sumReg {a : ℕ} : a ∈ sumReg N K ↔ N ≤ a ∧ a < N + K := by
  rw [sumReg, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨a - N, by omega, by omega⟩

theorem cost_addProgram (N K e : ℕ) (src : List ℕ) : (addProgram N K e src).cost = 5 * K + 2 := by
  rw [addProgram, cost_append, cost_clear, cost_addTo, length_sumReg, add_comm]
  rfl

theorem noCoin_addProgram (N K e : ℕ) (src : List ℕ) : (addProgram N K e src).NoCoin :=
  (noCoin_clear _).append (noCoin_addTo _ _ _ _ _ _)

theorem nat_replicate_append {z : ℕ} (hz : m z = false) (e : ℕ) (l : List ℕ) :
    m.nat (List.replicate e z ++ l) = 2 ^ e * m.nat l := by
  induction e with
  | zero => simp
  | succ e ih => rw [List.replicate_succ, List.cons_append, Mem.nat, ih, hz, pow_succ]; simp; ring

theorem det_addProgram (hsrc : ∀ a ∈ src, a < N) (hlen : e + src.length ≤ K) (m : Mem) :
    (m.nat (sumReg N K) + 2 ^ e * m.nat src < 2 ^ K →
      ((addProgram N K e src).det m).nat (sumReg N K) = m.nat (sumReg N K) + 2 ^ e * m.nat src) ∧
      ∀ a < N, (addProgram N K e src).det m a = m a := by
  set m₁ := (clear [N + K, N + K + 3]).det m with hm₁
  have h1 (a : ℕ) (h : a ≠ N + K) (h' : a ≠ N + K + 3) : m₁ a = m a := by
    rw [hm₁, det_clear, if_neg (by simp [h, h'])]
  have hc : m₁ (N + K) = false := by rw [hm₁, det_clear, if_pos (by simp)]
  have hz : m₁ (N + K + 3) = false := by rw [hm₁, det_clear, if_pos (by simp)]
  have hnot {a : ℕ} (h : N + K ≤ a) : a ∉ sumReg N K := fun h' => by rw [mem_sumReg] at h'; omega
  obtain ⟨h2, h3⟩ := det_addTo (c := N + K) (t := N + K + 1) (u := N + K + 2) (z := N + K + 3) (l :=
      sumReg N K)
    (l' := List.replicate e (N + K + 3) ++ src) (m :=
        m₁) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) List.nodup_range' (hnot le_rfl) (hnot (by omega)) (hnot (by omega)) (hnot (by omega))
    (fun b hb => by
      rcases List.mem_append.mp hb with hb | hb
      · rw [List.eq_of_mem_replicate hb]
        exact ⟨hnot (by omega), by omega, by omega, by omega⟩
      · have := hsrc b hb
        exact ⟨fun h => by rw [mem_sumReg] at h; omega, by omega, by omega, by omega⟩)
    (by rw [List.length_append, List.length_replicate, length_sumReg]; exact hlen) hz
  have h4 : m₁.nat (sumReg N K) = m.nat (sumReg N K) := Mem.nat_congr fun a ha => by
    rw [mem_sumReg] at ha
    exact h1 a (by omega) (by omega)
  have h5 : m₁.nat src = m.nat src := Mem.nat_congr fun a ha => by
    have := hsrc a ha
    exact h1 a (by omega) (by omega)
  rw [nat_replicate_append hz, h4, h5, hc, length_sumReg] at h2
  have h6 : (addProgram N K e src).det m = (addTo (N + K) (N + K + 1) (N + K + 2) (N + K + 3) (sumReg N K)
      (List.replicate e (N + K + 3) ++ src)).det m₁ := by rw [addProgram, det_append]
  rw [h6]
  refine ⟨fun h => ?_, fun a ha => ?_⟩
  · rcases Nat.eq_zero_or_pos ((addTo (N + K) (N + K + 1) (N + K + 2) (N + K + 3) (sumReg N K)
      (List.replicate e (N + K + 3) ++ src)).det m₁ (N + K)).toNat with h7 | h7
    · rw [h7] at h2
      simpa using h2
    · have h8 := Nat.mul_le_mul_left (2 ^ K) h7
      simp only [Bool.toNat_false, add_zero] at h2
      omega
  · rw [h3 a (fun h => by rw [mem_sumReg] at h; omega) (by omega) (by omega) (by omega)]
    exact h1 a (by omega) (by omega)

end Add

/-! ### The loop -/

/-- The exponent of the weight of the time `j` in the trapezoidal rule: `2^0` at the two ends, `2^1` in
between. -/
def weightExp (M j : ℕ) : ℕ := if j = 0 ∨ j = M then 0 else 1

theorem two_pow_weightExp (M j : ℕ) (hM : 0 < M) : (2 : ℝ) ^ weightExp M j / (2 * M) = timeWeight M j := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [weightExp, timeWeight]
  split_ifs
  · rw [pow_zero]; field_simp
  · rw [pow_one]; field_simp

theorem sum_weightExp {M : ℕ} (hM : 0 < M) : ∑ j ∈ Finset.range (M + 1), 2 ^ weightExp M j = 2 * M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h := sum_timeWeight (M := M) hM
  rw [Finset.sum_congr rfl fun j _ => (two_pow_weightExp M j hM).symm, ← Finset.sum_div,
    div_eq_one_iff_eq (by positivity)] at h
  exact_mod_cast h

section Loop
variable {L R k w : ℕ} [NeZero L] {b Λ η : ℝ}

/-- All addresses that the three programs can touch, and all addresses of their data, are below `N`. -/
structure Fits (𝓘 : Implementation L R k w) (N : ℕ) : Prop where
  prepare : 𝓘.prepare.reach ≤ N
  step : 𝓘.step.reach ≤ N
  query : 𝓘.query.reach ≤ N
  label : ∀ i, 𝓘.label i < N
  result : ∀ a ∈ 𝓘.result, a < N
  entry : ∀ e i, 𝓘.input.entry e i < N
  coord : ∀ c i, 𝓘.input.coord c i < N

theorem exists_bound {ι : Type*} [Finite ι] (f : ι → ℕ) : ∃ B, ∀ i, f i < B := by
  obtain ⟨B, hB⟩ := (Set.finite_range f).bddAbove
  exact ⟨B + 1, fun i => Nat.lt_succ_of_le (hB ⟨i, rfl⟩)⟩

theorem exists_fits (𝓘 : Implementation L R k w) (N₀ : ℕ) : ∃ N, N₀ ≤ N ∧ Fits 𝓘 N := by
  obtain ⟨B₁, h₁⟩ := exists_bound 𝓘.label
  obtain ⟨B₂, h₂⟩ := exists_bound fun q : Entry L R k × Fin w => 𝓘.input.entry q.1 q.2
  obtain ⟨B₃, h₃⟩ := exists_bound fun q : (Fin k × Bool) × Fin L.size => 𝓘.input.coord q.1 q.2
  set B₄ := 𝓘.result.foldr max 0 + 1 with hB₄
  refine ⟨N₀ + 𝓘.prepare.reach + 𝓘.step.reach + 𝓘.query.reach + B₁ + B₂ + B₃ + B₄, by omega, by omega,
      by omega,
    by omega, fun i => ?_, fun a ha => ?_, fun e i => ?_, fun c i => ?_⟩
  · have := h₁ i; omega
  · have := Instr.le_foldr_max ha; omega
  · have := h₂ (e, i); dsimp only at this; omega
  · have := h₃ (c, i); dsimp only at this; omega

/-- The number of digits of the sum, for `2^h` steps. -/
def sumDigits (𝓘 : Implementation L R k w) (h : ℕ) : ℕ := 𝓘.result.length - 1 + h + 2

/-- **The body of the loop**: a query, the addition of the result to the sum with the weight of the
trapezoidal rule, and a step of the chain. -/
def body (𝓘 : Implementation L R k w) (N h j : ℕ) : Program :=
  (𝓘.query ++ addProgram N (sumDigits 𝓘 h) (weightExp (2 ^ h) j) 𝓘.result) ++ 𝓘.step

/-- **The loop**, with `2^h + 1` queries. -/
def loop (𝓘 : Implementation L R k w) (N h : ℕ) : Program := seq (body 𝓘 N h) (2 ^ h + 1)

omit [NeZero L] in
theorem cost_loop (𝓘 : Implementation L R k w) (N h : ℕ) :
    (loop 𝓘 N h).cost = (2 ^ h + 1) * (𝓘.query.cost + (5 * sumDigits 𝓘 h + 2) + 𝓘.step.cost) := by
  rw [loop, cost_seq, Finset.sum_congr rfl fun j _ => by rw [body, cost_append, cost_append, cost_addProgram],
    Finset.sum_const, Finset.card_range, smul_eq_mul]

variable {𝓘 : Implementation L R k w} {H : Interaction L 2 R b} {O : Op (Site L) 2}
  {ℳ : Measurement (Word (Site L) 2) (Fin 𝓘.d) (Fin 2)} {hℳ : GoodMeasurement H Λ ℳ} {valid : Set Mem}
      {N h : ℕ}

omit [NeZero L] in
theorem Fits.labelOf_congr (hfit : Fits 𝓘 N) {s t : Mem} (hst : ∀ a < N, s a = t a) : 𝓘.labelOf s =
    𝓘.labelOf t :=
  funext fun i => by rw [Implementation.labelOf, Implementation.labelOf, hst _ (hfit.label i)]

omit [NeZero L] in
theorem Fits.labelOf_low (hfit : Fits 𝓘 N) (s : Mem) : 𝓘.labelOf (low N s) = 𝓘.labelOf s :=
  hfit.labelOf_congr fun _ ha => low_of_lt ha

/-- **The loop with exact numbers.** The estimator of Section 3.3 as a program, from a valid memory with an
empty sum. The function `m` is close to the means `Tr (σ_z O)`, and it obeys the conclusion (18) of Lemma 1
for the number `μ`. -/
theorem loop_prob_ge (hfit : Fits 𝓘 N) (hrun : 𝓘.Runs H O hℳ η valid) {m : (Fin 𝓘.d → Fin 2) → ℝ}
    {μ a A B p₀ ε : ℝ} (hε : 0 < ε) (hA : 0 < A) (ha : a ≤ 5 * ε / 32)
    (hg : ∀ f, (mean (ℳ.law (gibbsEnergy H.energy (energy_isHermitian H))) fun z => f z ^ 2) = 1 →
      |mean (ℳ.law (gibbsEnergy H.energy (energy_isHermitian H))) fun z => f z ^ 2 * (m z - μ)| ≤
        a + √(32 * A * dirichlet (ℳ.law (gibbsEnergy H.energy (energy_isHermitian H))) f))
    (hm : ∀ z, |(trace (ℳ.branch (gibbsEnergy H.energy (energy_isHermitian H)) z * O)).re - m z| + η ≤ ε / 8)
    (h0 : 0 < p₀) (hp₀ : ∀ z, p₀ ≤ ℳ.law (gibbsEnergy H.energy (energy_isHermitian H)) z)
    (hB : (2 : ℝ) ^ 𝓘.result.length ≤ B * 2 ^ 𝓘.digits)
    (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ (2 ^ h : ℕ))
    (hη : η ≤ 1 / (64 * (2 ^ h : ℕ))) {s₀ : Mem} (hs : low N s₀ ∈ valid)
    (hzero : s₀.nat (sumReg N (sumDigits 𝓘 h)) = 0) :
    59 / 64 ≤ prob ((loop 𝓘 N h).law s₀)
      {s | |s.fixed (𝓘.digits + h + 1) (sumReg N (sumDigits 𝓘 h)) - μ| ≤ ε} := by
  set len := 𝓘.result.length with hlen
  set K := sumDigits 𝓘 h with hK
  set M := 2 ^ h with hMdef
  have hMpos : 0 < M := Nat.two_pow_pos h
  have hMr : (M : ℝ) = 2 ^ h := by rw [hMdef]; push_cast; rfl
  have hMr0 : (0 : ℝ) < M := by exact_mod_cast hMpos
  set dg : ℝ := 2 ^ 𝓘.digits with hdg
  have hdg0 : 0 < dg := by rw [hdg]; positivity
  set κ : ℝ := 2 ^ (len - 1) / dg with hκ
  -- the partial sum, and the bounds for the register
  let acc : Mem → ℝ := fun s => (s.nat (sumReg N K) : ℝ) / (2 * M * dg)
  let C : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, 2 ^ weightExp M i
  have hC : ∀ j ≤ M, C (j + 1) ≤ 2 * M := fun j hj => by
    rw [← sum_weightExp hMpos]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hCs : ∀ j, C (j + 1) = C j + 2 ^ weightExp M j := fun j => Finset.sum_range_succ _ _
  have hK2 : 2 * M * 2 ^ len ≤ 2 ^ K := by
    have e : 2 * M * 2 ^ len = 2 ^ (len + h + 1) := by rw [hMdef, pow_succ, pow_add]; ring
    rw [e]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [hK, sumDigits]; omega)
  let G : ℕ → Mem → Prop := fun j s => low N s ∈ valid ∧ s.nat (sumReg N K) ≤ C j * (2 ^ len - 1)
  let G' : ℕ → Mem → Prop := fun j s => low N s ∈ valid ∧ s.nat (sumReg N K) ≤ C (j + 1) * (2 ^ len - 1)
  let add : ℕ → Program := fun j => addProgram N K (weightExp M j) 𝓘.result
  have hadd (j : ℕ) (s : Mem) : (𝓘.query ++ add j).law s = (𝓘.query.law s).map (add j).det := by
    rw [law_append]
    exact congrArg _ (funext fun t => law_eq_pure (noCoin_addProgram _ _ _ _) t)
  have hsum_ge : ∀ y ∈ sumReg N K, N ≤ y := fun y hy => (mem_sumReg.mp hy).1
  have hres (s : Mem) : 𝓘.resultOf s = (s.nat 𝓘.result : ℝ) / dg - κ := by
    rw [Implementation.resultOf, Mem.fixed, sub_div]
  -- one query with the addition
  have key : ∀ j ≤ M, ∀ s, G j s → ∀ t ∈ (𝓘.query.law s).support,
      (G' j ((add j).det t) ∧ 𝓘.labelOf ((add j).det t) = 𝓘.labelOf s) ∧
        acc ((add j).det t) - acc s = timeWeight M j * ((t.nat 𝓘.result : ℝ) / dg) := fun j hj s hs t ht => by
    obtain ⟨h1, h2⟩ := hrun.query_mem _ hs.1 _ (low_mem_support hfit.query ht)
    have h3 : t.nat (sumReg N K) = s.nat (sumReg N K) := Mem.nat_congr fun y hy =>
      eq_of_mem_support hfit.query ht (hsum_ge y hy)
    have h4 : t.nat 𝓘.result ≤ 2 ^ len - 1 := Nat.le_sub_one_of_lt (t.nat_lt _)
    have h5 : s.nat (sumReg N K) + 2 ^ weightExp M j * t.nat 𝓘.result ≤ C (j + 1) * (2 ^ len - 1) := by
      rw [hCs, add_mul]
      exact Nat.add_le_add hs.2 (Nat.mul_le_mul_left _ h4)
    have h6 : C (j + 1) * (2 ^ len - 1) < 2 ^ K := by
      have h7 : C (j + 1) * (2 ^ len - 1) ≤ 2 * M * (2 ^ len - 1) := Nat.mul_le_mul_right _ (hC j hj)
      have h8 : 2 * M * (2 ^ len - 1) < 2 * M * 2 ^ len := by
        have : 0 < 2 ^ len := Nat.two_pow_pos len
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    obtain ⟨h9, h10⟩ := det_addProgram (N := N) (K := K) (e := weightExp M j) (src := 𝓘.result) hfit.result
      (by
        have : weightExp M j ≤ 1 := by rw [weightExp]; split_ifs <;> omega
        rw [hK, sumDigits]; omega) t
    have h11 := h9 (by rw [h3]; omega)
    rw [h3] at h11
    have h12 : low N ((add j).det t) = low N t := low_congr h10
    refine ⟨⟨⟨by rw [h12]; exact h1, by rw [h11]; exact h5⟩, ?_⟩, ?_⟩
    · rw [hfit.labelOf_congr h10, ← hfit.labelOf_low t, h2, hfit.labelOf_low]
    · change ((((add j).det t).nat (sumReg N K) : ℕ) : ℝ) / (2 * M * dg) - (s.nat (sumReg N K) : ℝ) /
        (2 * M * dg) = _
      rw [h11, ← two_pow_weightExp M j hMpos]
      push_cast
      field_simp
      ring
  have hval (t : Mem) : (0 : ℝ) ≤ (t.nat 𝓘.result : ℝ) / dg ∧ (t.nat 𝓘.result : ℝ) / dg ≤ B := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hdg0]
    refine le_trans ?_ hB
    exact_mod_cast (t.nat_lt 𝓘.result).le
  have habs : ∀ j ≤ M, ∀ s, G j s → ∀ t ∈ (𝓘.query.law s).support,
      |acc ((add j).det t) - acc s| ≤ timeWeight M j * B := fun j hj s hs t ht => by
    rw [(key j hj s hs t ht).2, abs_of_nonneg (mul_nonneg (timeWeight_nonneg M j) (hval t).1)]
    exact mul_le_mul_of_nonneg_left (hval t).2 (timeWeight_nonneg M j)
  have hmain := process_parts_prob_ge (π := ℳ.law (gibbsEnergy H.energy (energy_isHermitian H)))
    (m := fun z => m z + κ) (μ := μ + κ) (lab := 𝓘.labelOf) (acc := acc) (G := G) (H := G')
    (Q := fun j => (𝓘.query ++ add j).law) (S := fun _ => 𝓘.step.law) (s₀ := s₀) (M := M) (B := B) (p₀ := p₀)
    hℳ.law_pos (ℳ.sum_law _) hε hA ha (fun f hf => by
      have e : (fun z => f z ^ 2 * (m z + κ - (μ + κ))) = fun z => f z ^ 2 * (m z - μ) :=
          funext fun z => by ring
      rw [e]
      exact hg f hf) h0 (hp₀ _) hM (fun j hj s hs s' hs' => ?_) (fun j hj s hs => ?_)
          (fun j hj s hs s' hs' => ?_)
    (fun j hj s hs => ?_) ⟨hs, by rw [hzero]; exact Nat.zero_le _⟩ (by
      change ((s₀.nat (sumReg N K) : ℕ) : ℝ) / _ = 0
      rw [hzero, Nat.cast_zero, zero_div])
  · -- the output
    have h1 : (loop 𝓘 N h).law s₀ = processLaw (M + 1)
        (fun j s => ((𝓘.query ++ add j).law s).bind 𝓘.step.law) s₀ := by
      rw [loop, law_seq]
      exact congrArg (fun K => processLaw (M + 1) K s₀) (funext fun j => funext fun s => law_append _ _ s)
    rw [h1]
    refine hmain.trans (prob_mono fun s _ hs => ?_)
    have h2 : s.fixed (𝓘.digits + h + 1) (sumReg N K) = acc s - κ := by
      have h3 : (2 : ℝ) ^ (𝓘.digits + h + 1) = 2 * M * dg := by rw [hMr, hdg, pow_succ, pow_add]; ring
      have h4 : (2 : ℝ) ^ (K - 1) = 2 ^ (len - 1) * (2 * M) := by
        rw [hMr, hK, sumDigits, show 𝓘.result.length - 1 + h + 2 - 1 = (len - 1) + (h + 1) by omega,
            pow_add, pow_succ]
        ring
      rw [Mem.fixed, length_sumReg, h3, h4, sub_div]
      change acc s - _ = _
      rw [hκ]
      congr 1
      field_simp
    change |s.fixed (𝓘.digits + h + 1) (sumReg N K) - μ| ≤ ε
    rw [h2]
    have hs' : |acc s - (μ + κ)| ≤ ε := hs
    rwa [show acc s - κ - μ = acc s - (μ + κ) by ring]
  · -- a query
    replace hs' : s' ∈ ((𝓘.query ++ add j).law s).support := hs'
    rw [hadd, PMF.mem_support_map_iff] at hs'
    obtain ⟨t, ht, rfl⟩ := hs'
    exact ⟨(key j hj s hs t ht).1.1, (key j hj s hs t ht).1.2, habs j hj s hs t ht⟩
  · -- its mean
    have h1 : ∀ t ∈ (𝓘.query.law s).support, |(t.nat 𝓘.result : ℝ) / dg| ≤ B := fun t _ => by
      rw [abs_of_nonneg (hval t).1]; exact (hval t).2
    have h2 : expect ((𝓘.query ++ add j).law s) (fun s' => acc s' - acc s) =
        timeWeight M j * expect (𝓘.query.law s) fun t => (t.nat 𝓘.result : ℝ) / dg := by
      rw [hadd, expect_map (X := fun s' => acc s' - acc s) (habs j hj s hs), ← expect_const_mul]
      exact expect_congr fun t ht => (key j hj s hs t ht).2
    have h3 : expect (𝓘.query.law s) (fun t => (t.nat 𝓘.result : ℝ) / dg) =
        expect (𝓘.query.law (low N s)) 𝓘.resultOf + κ := by
      have h4 : (𝓘.query.law s) = (𝓘.query.law (low N s)).map fun t => glue N t s :=
          law_eq_map_low hfit.query s
      have h5 (t : Mem) : (glue N t s).nat 𝓘.result = t.nat 𝓘.result :=
        Mem.nat_congr fun y hy => glue_of_lt (hfit.result y hy)
      have h6 : ∀ t : Mem, |𝓘.resultOf t| ≤ B + |κ| := fun t => by
        rw [hres]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_of_nonneg (hval t).1]; exact (hval t).2
      rw [h4, expect_map (X := fun t : Mem => (t.nat 𝓘.result : ℝ) / dg) (B := B) fun t _ => by
        change |((glue N t s).nat 𝓘.result : ℝ) / dg| ≤ B
        rw [abs_of_nonneg (hval _).1]; exact (hval _).2]
      have e : expect (𝓘.query.law (low N s)) (fun t => ((glue N t s).nat 𝓘.result : ℝ) / dg) =
          expect (𝓘.query.law (low N s)) fun t => 𝓘.resultOf t + κ := expect_congr fun t _ => by
        rw [h5, hres, sub_add_cancel]
      rw [e, expect_add (B' := |κ|) (fun t _ => h6 t) (fun _ _ => le_rfl), expect_const]
    have h4 := hrun.query_mean _ hs.1
    rw [hfit.labelOf_low] at h4
    have h5 := hm (𝓘.labelOf s)
    rw [h2, h3, ← mul_sub, abs_mul, abs_of_nonneg (timeWeight_nonneg M j)]
    refine mul_le_mul_of_nonneg_left ?_ (timeWeight_nonneg M j)
    rw [add_sub_add_right_eq_sub]
    have h6 := abs_sub_le (expect (𝓘.query.law (low N s)) 𝓘.resultOf)
      (trace (ℳ.branch (gibbsEnergy H.energy (energy_isHermitian H)) (𝓘.labelOf s) * O)).re (m (𝓘.labelOf s))
    linarith
  · -- a step
    have h1 : s'.nat (sumReg N K) = s.nat (sumReg N K) := Mem.nat_congr fun y hy =>
      eq_of_mem_support hfit.step hs' (hsum_ge y hy)
    refine ⟨⟨hrun.step_mem _ hs.1 _ (low_mem_support hfit.step hs'), by rw [h1]; exact hs.2⟩, ?_⟩
    change ((s'.nat (sumReg N K) : ℕ) : ℝ) / _ = ((s.nat (sumReg N K) : ℕ) : ℝ) / _
    rw [h1]
  · -- the law of the new label
    have h1 : (𝓘.step.law s).map 𝓘.labelOf = (𝓘.step.law (low N s)).map 𝓘.labelOf := by
      conv_lhs => rw [law_eq_map_low hfit.step s, PMF.map_comp]
      exact congrArg (fun f => PMF.map f _) (funext fun t => hfit.labelOf_congr fun _ ha => glue_of_lt ha)
    have h2 := hrun.step_law _ hs.1
    rw [hfit.labelOf_low] at h2
    rw [h1]
    exact h2.trans hη

end Loop

section Main
variable {L R k w : ℕ} [NeZero L] {b Λ η : ℝ} {𝓘 : Implementation L R k w} {N h p : ℕ}

/-- **The program for an input that is stored exactly**: the preprocessing, an empty sum, and the loop. -/
def exactProgram (𝓘 : Implementation L R k w) (N h : ℕ) : Program :=
  𝓘.prepare ++ (clear (sumReg N (sumDigits 𝓘 h)) ++ loop 𝓘 N h)

omit [NeZero L] in
theorem cost_exactProgram (𝓘 : Implementation L R k w) (N h : ℕ) :
    (exactProgram 𝓘 N h).cost = 𝓘.prepare.cost + (sumDigits 𝓘 h +
      (2 ^ h + 1) * (𝓘.query.cost + (5 * sumDigits 𝓘 h + 2) + 𝓘.step.cost)) := by
  rw [exactProgram, cost_append, cost_append, cost_clear, length_sumReg, cost_loop]

/-- **Theorem 1 for an input that is stored exactly**, in terms of the numbers `A`, `B` and `p₀`. The
hypothesis `hbias` is the conclusion of Lemma 1 for functions `m` that are close to the means of the
observable. -/
theorem exactProgram_prob_ge (hfit : Fits 𝓘 N) (hcorr : 𝓘.Correct p b Λ η) {H : Interaction L 2 R b}
    {x : Fin k → Site L} {O : Op (Fin k) 2} (hH : H.term ∅ = 0) (hx : Function.Injective x)
        (hO : O.IsHermitian)
    (hO2 : ‖O‖ ≤ 2) {s : Mem} (hs : Holds 𝓘.input p 0 H x O s) {μ a A B p₀ ε : ℝ} (hε : 0 < ε) (hA : 0 < A)
    (ha : a ≤ 5 * ε / 32)
    (hbias : ∀ ℳ : Measurement (Word (Site L) 2) (Fin 𝓘.d) (Fin 2), GoodMeasurement H Λ ℳ →
      ∃ m : (Fin 𝓘.d → Fin 2) → ℝ,
        (∀ z, |(trace (ℳ.branch (gibbsEnergy H.energy (energy_isHermitian H)) z * observable x O)).re - m
        z| + η ≤
          ε / 8) ∧
        ∀ f, (mean (ℳ.law (gibbsEnergy H.energy (energy_isHermitian H))) fun z => f z ^ 2) = 1 →
          |mean (ℳ.law (gibbsEnergy H.energy (energy_isHermitian H))) fun z => f z ^ 2 * (m z - μ)| ≤
            a + √(32 * A * dirichlet (ℳ.law (gibbsEnergy H.energy (energy_isHermitian H))) f))
    (h0 : 0 < p₀) (hp₀ : p₀ ≤ Real.exp (-(Λ * (L : ℝ) ^ 2)))
    (hB : (2 : ℝ) ^ 𝓘.result.length ≤ B * 2 ^ 𝓘.digits)
    (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ (2 ^ h : ℕ))
    (hη : η ≤ 1 / (64 * (2 ^ h : ℕ))) :
    58 / 64 ≤ prob ((exactProgram 𝓘 N h).law s)
      {s | |s.fixed (𝓘.digits + h + 1) (sumReg N (sumDigits 𝓘 h)) - μ| ≤ ε} := by
  set K := sumDigits 𝓘 h with hK
  set good : Set Mem := {s | ∃ (ℳ : Measurement (Word (Site L) 2) (Fin 𝓘.d) (Fin 2))
      (hℳ : GoodMeasurement H Λ ℳ)
    (valid : Set Mem), 𝓘.Runs H (observable x O) hℳ η valid ∧ s ∈ valid} with hgood
  -- the preprocessing
  have h1 : 63 / 64 ≤ prob (𝓘.prepare.law s) {t | low N t ∈ good} := by
    have h2 := hcorr H x O hH hx hO hO2 (low N s) (hs.congr (fun e i => low_of_lt (hfit.entry e i))
      fun c i => low_of_lt (hfit.coord c i))
    rw [law_eq_map_low hfit.prepare s, prob_map]
    refine h2.trans (prob_mono fun t ht h3 => ?_)
    change low N (glue N t s) ∈ good
    rw [low_glue, low_eq_of_mem_support hfit.prepare ht]
    exact h3
  rw [exactProgram, law_append]
  have h2 : (59 : ℝ) / 64 - 1 / 64 ≤ _ := prob_bind_ge (p := 𝓘.prepare.law s)
    (f := (clear (sumReg N K) ++ loop 𝓘 N h).law)
    (S := {s | |s.fixed (𝓘.digits + h + 1) (sumReg N K) - μ| ≤ ε}) (A := {t | low N t ∈ good}) (c := 59 / 64)
    (δ := 1 / 64) (by norm_num) (fun t ht => ?_) (by rw [prob_compl]; linarith)
  · refine le_trans (by norm_num) h2
  · obtain ⟨ℳ, hℳ, valid, hrun, hval⟩ := ht
    obtain ⟨m, hm, hg⟩ := hbias ℳ hℳ
    rw [law_append, law_eq_pure (noCoin_clear _), PMF.pure_bind]
    have h3 : low N ((clear (sumReg N K)).det t) = low N t := low_congr fun y hy => by
      rw [det_clear, if_neg fun h => by rw [mem_sumReg] at h; omega]
    exact loop_prob_ge hfit hrun hε hA ha hg hm h0 (fun z => hp₀.trans (hℳ.law_ge z)) hB hM hη
      (by rw [h3]; exact hval) (nat_clear _ _)

end Main

end MainLoop
end LocalExpectations
