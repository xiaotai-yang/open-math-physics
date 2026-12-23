import LocalExpectations.Compilation
import LocalExpectations.InputFormat
import LocalExpectations.Rounding
import LocalExpectations.Statement
import GibbsDepth.FreeCircuits

/-!
# From the rounded input to an exact one

In Theorem 1 the input is rounded to `p` binary digits. The stored matrices are near the local terms and
near the observable, but they need not be Hermitian. The preprocessing starts by replacing them by their
Hermitian parts. This is exact with one more binary digit, so afterwards the memory holds the data of a
nearby problem without any error. Appendix A of *Classical estimation of local observables in
two-dimensional quantum Gibbs states* (Rounding.lean) compares the two problems.

* `ConstantTerm`: a constant term `H.term ∅` in the Hamiltonian changes neither the Gibbs state nor the
  dynamics. It is not a part of the input. `ConstantTerm.drop H` is the interaction without it.
* `observable_supportedOn`, `norm_observable`: the observable `observable x A`.
* `symTerm`, `symObs`: the Hermitian parts of the stored matrices. By `isRounding_sym` they are roundings of
  the exact ones.
* `exists_convert` is the program. It reads the input at the addresses of one layout and writes the
  Hermitian parts at the addresses of another one. `convertDigits_le` bounds its cost.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder NNReal ENNReal

namespace LocalExpectations

/-! ### A constant term changes nothing -/

namespace ConstantTerm

section Energy
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {D E : Gibbs.Energy ι}

omit [Nonempty ι] in
theorem rotate_eq {c : ℂ} (h : D.mat = E.mat + c • 1) (t : ℝ) (P : Gibbs.Op ι) : D.rotate t P =
    E.rotate t P := by
  have h1 : Gibbs.ham 1 D.mat = Gibbs.ham 1 E.mat := by
    apply ContinuousLinearMap.ext
    intro A
    rw [Gibbs.ham_apply, Gibbs.ham_apply, h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, add_sub_add_right_eq_sub]
  rw [Gibbs.Energy.rotate, Gibbs.Energy.rotate, h1]

theorem single_eq {c : ℂ} (h : D.mat = E.mat + c • 1) {P : Gibbs.Op ι} (hP : ‖P‖ ≤ 1) :
    Gibbs.CKG.single D P = Gibbs.CKG.single E P := by
  apply ContinuousLinearMap.ext
  intro A
  have h1 := Gibbs.CKG.Modes.action_difference (B := 0) le_rfl (Gibbs.CKG.modes_unit D hP)
      (Gibbs.CKG.modes_unit E hP)
    (fun t => by
      rw [Gibbs.Energy.modes_signal, Gibbs.Energy.modes_signal, rotate_eq h, sub_self, norm_zero, zero_mul]) A
  rw [← Gibbs.CKG.single_modes, ← Gibbs.CKG.single_modes, mul_zero, zero_mul] at h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

end Energy

section Spins
variable {V : Type} [Fintype V] [DecidableEq V] {K K' : Op V 2} {hK : K.IsHermitian} {hK' : K'.IsHermitian}
    {c : ℂ}

theorem heis_eq (h : K = K' + c • 1) (t : ℝ) : heis K hK t = heis K' hK' t := by
  have h1 : ckg K hK = ckg K' hK' := by
    rw [ckg, ckg, Gibbs.CKG.generator, Gibbs.CKG.generator]
    refine sum_congr rfl fun q _ => single_eq (c := c) ?_ (Rounding.norm_pauliAt_le q)
    rw [Gibbs.Energy.ofHermitian_mat, Gibbs.Energy.ofHermitian_mat, h]
  rw [heis, heis, h1]

theorem thermal_eq (h : K = K' + c • 1) : thermal K = thermal K' := by
  have h1 : NormedSpace.exp (-K) = Complex.exp (-c) • NormedSpace.exp (-K') := by
    have e : -K = -K' + (-c) • (1 : Op V 2) := by rw [h, neg_add, neg_smul]
    rw [e, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _)]
    have e2 : NormedSpace.exp ((-c) • (1 : Op V 2)) = Complex.exp (-c) • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.algebraMap_exp_comm (-c)).symm
    rw [e2, Matrix.mul_smul, Matrix.mul_one]
  rw [thermal, thermal, h1, trace_smul, smul_eq_mul, mul_inv, smul_smul, mul_right_comm,
    inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]

theorem thermalMean_eq (h : K = K' + c • 1) (O : Op V 2) : thermalMean K O = thermalMean K' O := by
  rw [thermalMean, thermalMean, thermal_eq h]

theorem relaxTime_eq (h : K = K' + c • 1) (O : Op V 2) (a : ℝ) : relaxTime K hK O a =
    relaxTime K' hK' O a := by
  rw [relaxTime, relaxTime]
  refine iInf_congr fun t => ?_
  rw [heis_eq (hK := hK) (hK' := hK') h, thermalMean_eq h]

end Spins

section Interaction
variable {L R : ℕ} [NeZero L] {b : ℝ}

/-- The interaction without its constant term `H.term ∅`. -/
def drop (H : Interaction L 2 R b) : Interaction L 2 R b where
  term Z := if Z = ∅ then 0 else H.term Z
  hermitian Z := by
    split_ifs
    · exact isHermitian_zero
    · exact H.hermitian Z
  support Z := by
    split_ifs
    · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
    · exact H.support Z
  range Z h := by
    split_ifs at h with hZ
    · exact absurd rfl h
    · exact H.range Z h
  strength i := (sum_le_sum fun Z _ => by
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl).trans (H.strength i)

theorem drop_term_empty (H : Interaction L 2 R b) : (drop H).term ∅ = 0 := by
  change (if (∅ : Finset (Site L)) = ∅ then 0 else H.term ∅) = 0
  exact if_pos rfl

theorem drop_term {H : Interaction L 2 R b} {Z : Finset (Site L)} (hZ : Z.Nonempty) : (drop H).term Z =
    H.term Z := by
  change (if Z = ∅ then 0 else H.term Z) = H.term Z
  exact if_neg hZ.ne_empty

theorem exists_energy_eq (H : Interaction L 2 R b) : ∃ c : ℂ, H.energy = (drop H).energy + c • 1 := by
  have h1 : ∃ c : ℂ, H.term ∅ = c • 1 := by
    refine ⟨H.term ∅ 0 0, ?_⟩
    ext i j
    rw [Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hij
    · subst hij
      exact (H.support ∅).same _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ h => absurd h (notMem_empty _))
        fun _ h => absurd h (notMem_empty _)
    · exact (H.support ∅).zero i j fun h' => hij (funext fun x => h' x (notMem_empty x))
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  rw [Interaction.energy, Interaction.energy, ← hc, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Site L))),
    ← add_sum_erase univ (drop H).term (mem_univ (∅ : Finset (Site L))), drop_term_empty, zero_add, add_comm]
  refine congrArg (· + H.term ∅) (sum_congr rfl fun Z hZ => (if_neg (ne_of_mem_erase hZ)).symm)

end Interaction

end ConstantTerm

/-! ### The observable -/

section Observable
variable {L k : ℕ} [NeZero L] {x : Fin k → Site L} {A B : Op (Fin k) 2}

theorem observable_eq_extendOp (hx : Function.Injective x) (A : Op (Fin k) 2) :
    observable x A = extendOp ⟨x, hx⟩ A := by
  ext u v
  rw [extendOp_apply, observable, Matrix.of_apply]
  have h1 : (∀ y, y ∉ Set.range x → u y = v y) ↔ AgreeOff (univ.map ⟨x, hx⟩) u v := by
    refine ⟨fun h y hy => h y fun ⟨i, hi⟩ => hy (mem_map.mpr ⟨i, mem_univ i, hi⟩), fun h y hy =>
        h y fun hy' => hy ?_⟩
    obtain ⟨i, -, hi⟩ := mem_map.mp hy'
    exact ⟨i, hi⟩
  by_cases h : ∀ y, y ∉ Set.range x → u y = v y
  · rw [if_pos h, if_pos (h1.mp h)]
    rfl
  · rw [if_neg h, if_neg fun h' => h (h1.mpr h')]

theorem norm_observable (hx : Function.Injective x) (A : Op (Fin k) 2) : ‖observable x A‖ = ‖A‖ := by
  rw [observable_eq_extendOp hx, norm_extendOp]

omit [NeZero L] in
theorem observable_supportedOn (x : Fin k → Site L) (A : Op (Fin k) 2) :
    SupportedOn (univ.image x) (observable x A) := by
  have hmem {y : Site L} : y ∉ Set.range x ↔ y ∉ univ.image x := by simp
  constructor
  · intro i j h
    rw [observable, Matrix.of_apply, if_neg fun h' => h fun y hy => h' y (hmem.mpr hy)]
  · intro i j i' j' h h' h1 h2
    rw [observable, Matrix.of_apply, Matrix.of_apply, if_pos fun y hy => h y (hmem.mp hy),
      if_pos fun y hy => h' y (hmem.mp hy)]
    congr 1 <;> funext l
    · exact h1 _ (mem_image_of_mem x (mem_univ l))
    · exact h2 _ (mem_image_of_mem x (mem_univ l))

omit [NeZero L] in
theorem isRounding_observable {p : ℕ} (h : IsRounding p A B) : IsRounding p (observable x A)
    (observable x B) :=
    fun i j => by
  rw [observable, observable, Matrix.of_apply, Matrix.of_apply]
  split_ifs
  · exact h _ _
  · simp

end Observable

/-! ### The Hermitian part of the stored matrices -/

section Symmetrize
variable {L R k : ℕ} [NeZero L] {b : ℝ}

/-- The entry with the row and the column exchanged. -/
def Entry.swap : Entry L R k → Entry L R k
  | (.inl ⟨Z, u, v⟩, im) => (.inl ⟨Z, v, u⟩, im)
  | (.inr (u, v), im) => (.inr (v, u), im)

/-- The number for the entry `e` in the Hermitian part of the matrices with the numbers `ρ`. -/
def symValue (ρ : Entry L R k → ℝ) (e : Entry L R k) : ℝ := (ρ e + (if e.2 then -1 else 1) * ρ e.swap) / 2

/-- The Hermitian part of a local term with the numbers `ρ`, as an operator on the lattice. -/
def symTerm (k : ℕ) (ρ : Entry L R k → ℝ) (Z : Finset (Site L)) : Op (Site L) 2 :=
  open Classical in
  if hZ : Z.Nonempty ∧ DiamLE Z R then
    embed Z (Matrix.of fun u v => ⟨symValue ρ (.inl ⟨⟨Z, hZ⟩, u, v⟩, false),
        symValue ρ (.inl ⟨⟨Z, hZ⟩, u, v⟩, true)⟩)
  else 0

/-- The Hermitian part of the matrix of the observable with the numbers `ρ`. -/
def symObs (ρ : Entry L R k → ℝ) : Op (Fin k) 2 :=
  Matrix.of fun u v => ⟨symValue ρ (.inr (u, v), false), symValue ρ (.inr (u, v), true)⟩

variable {ρ : Entry L R k → ℝ} {Z : Finset (Site L)}

omit [NeZero L] in
theorem symValue_swap (ρ : Entry L R k → ℝ) (e : Entry L R k) :
    symValue ρ e.swap = (if e.2 then -1 else 1) * symValue ρ e := by
  have h1 : e.swap.swap = e := by rcases e with ⟨⟨Z, u, v⟩ | ⟨u, v⟩, im⟩ <;> rfl
  have h2 : e.swap.2 = e.2 := by rcases e with ⟨⟨Z, u, v⟩ | ⟨u, v⟩, im⟩ <;> rfl
  rw [symValue, symValue, h1, h2]
  split_ifs <;> ring

theorem symTerm_isHermitian (ρ : Entry L R k → ℝ) (Z : Finset (Site L)) : (symTerm k ρ Z).IsHermitian := by
  rw [symTerm]
  split_ifs with hZ
  · rw [IsHermitian, ← embed_conjTranspose]
    congr 1
    ext u v
    rw [conjTranspose_apply, Matrix.of_apply, Matrix.of_apply]
    have h1 := symValue_swap ρ (.inl ⟨⟨Z, hZ⟩, u, v⟩, false)
    have h2 := symValue_swap ρ (.inl ⟨⟨Z, hZ⟩, u, v⟩, true)
    simp only [Entry.swap, Bool.false_eq_true, if_false, if_true, one_mul, neg_mul] at h1 h2
    apply Complex.ext
    · simpa using h1
    · simp [h2]
  · exact isHermitian_zero

omit [NeZero L] in
theorem symObs_isHermitian (ρ : Entry L R k → ℝ) : (symObs ρ).IsHermitian := by
  ext u v
  rw [conjTranspose_apply, symObs, Matrix.of_apply, Matrix.of_apply]
  have h1 := symValue_swap ρ (.inr (u, v), false)
  have h2 := symValue_swap ρ (.inr (u, v), true)
  simp only [Entry.swap, Bool.false_eq_true, if_false, if_true, one_mul, neg_mul] at h1 h2
  apply Complex.ext
  · simpa using h1
  · simp [h2]

theorem symTerm_supportedOn (ρ : Entry L R k → ℝ) (Z : Finset (Site L)) : SupportedOn Z (symTerm k ρ Z) := by
  rw [symTerm]
  split_ifs
  · exact supportedOn_embed _ _
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem symTerm_range {ρ : Entry L R k → ℝ} {Z : Finset (Site L)} (h : symTerm k ρ Z ≠ 0) : DiamLE Z R := by
  rw [symTerm] at h
  split_ifs at h with hZ
  · exact hZ.2
  · exact absurd rfl h

theorem symTerm_apply (ρ : Entry L R k → ℝ) (Z : Patch L R) (u v : Z.1 → Fin 2) :
    symTerm k ρ Z.1 (extendWord Z.1 u) (extendWord Z.1 v) =
      ⟨symValue ρ (.inl ⟨Z, u, v⟩, false), symValue ρ (.inl ⟨Z, u, v⟩, true)⟩ := by
  have h1 (u : Z.1 → Fin 2) : Z.1.restrict (extendWord Z.1 u) = u := funext fun y => dif_pos y.2
  have h2 : AgreeOff Z.1 (extendWord Z.1 u) (extendWord Z.1 v) := fun y hy => by
    rw [extendWord, extendWord, dif_neg hy, dif_neg hy]
  rw [symTerm, dif_pos Z.2, embed_apply, if_pos h2, h1, h1]
  rfl

/-- The numbers of the symmetrized data. -/
theorem value_symTerm {b' : ℝ} {H' : Interaction L 2 R b'} (h : H'.term = symTerm k ρ) (e : Entry L R k) :
    e.value H' (symObs ρ) = symValue ρ e := by
  rcases e with ⟨⟨Z, u, v⟩ | ⟨u, v⟩, im⟩
  · rw [Entry.value, h, symTerm_apply]
    cases im <;> rfl
  · rw [Entry.value, symObs, Matrix.of_apply]
    cases im <;> rfl

/-- The symmetrized matrices are roundings of the exact ones. -/
theorem isRounding_sym {p : ℕ} {H : Interaction L 2 R b} {A : Op (Fin k) 2} (hH : H.term ∅ = 0)
    (hA : A.IsHermitian)
    (h : ∀ e, |ρ e - e.value H A| ≤ 1 / 2 ^ p) :
    (∀ Z, IsRounding p (H.term Z) (symTerm k ρ Z)) ∧ IsRounding p A (symObs ρ) := by
  -- one number
  have key (e : Entry L R k) (he : e.swap.value H A = (if e.2 then -1 else 1) * e.value H A) :
      |symValue ρ e - e.value H A| ≤ 1 / 2 ^ p := by
    have h1 := abs_le.mp (h e)
    have h2 := abs_le.mp (h e.swap)
    rw [he] at h2
    rw [symValue, abs_le]
    split_ifs at h2 ⊢ <;> constructor <;> linarith
  constructor
  · intro Z
    by_cases hZ : Z.Nonempty ∧ DiamLE Z R
    · intro i j
      by_cases hij : AgreeOff Z i j
      · -- the entry in terms of the words on `Z`
        have h1 (i : Word (Site L) 2) : AgreeOn Z i (extendWord Z (Z.restrict i)) := fun y hy => by
          rw [extendWord, dif_pos hy]; rfl
        have h2 : AgreeOff Z (extendWord Z (Z.restrict i)) (extendWord Z (Z.restrict j)) := fun y hy => by
          rw [extendWord, extendWord, dif_neg hy, dif_neg hy]
        rw [(H.support Z).same i j _ _ hij h2 (h1 i) (h1 j),
          (symTerm_supportedOn ρ Z).same i j _ _ hij h2 (h1 i) (h1 j), symTerm_apply ρ ⟨Z, hZ⟩]
        have h3 (u v : Z → Fin 2) : H.term Z (extendWord Z v) (extendWord Z u) =
            star (H.term Z (extendWord Z u) (extendWord Z v)) := by
          rw [← conjTranspose_apply, H.hermitian Z]
        refine ⟨key (.inl ⟨⟨Z, hZ⟩, Z.restrict i, Z.restrict j⟩, false) ?_,
          key (.inl ⟨⟨Z, hZ⟩, Z.restrict i, Z.restrict j⟩, true) ?_⟩
        · change part false (H.term Z (extendWord Z (Z.restrict j)) (extendWord Z (Z.restrict i))) =
            _ * part false _
          rw [h3]
          simp [part]
        · change part true (H.term Z (extendWord Z (Z.restrict j)) (extendWord Z (Z.restrict i))) =
            _ * part true _
          rw [h3]
          simp [part]
      · rw [(H.support Z).zero i j hij, (symTerm_supportedOn ρ Z).zero i j hij]
        simp
    · have h1 : H.term Z = 0 := by
        by_contra h1
        refine hZ ⟨?_, H.range Z h1⟩
        rw [nonempty_iff_ne_empty]
        rintro rfl
        exact h1 hH
      intro i j
      rw [h1, symTerm, dif_neg hZ]
      simp
  · intro u v
    have h3 : A v u = star (A u v) := by rw [← conjTranspose_apply, hA]
    refine ⟨key (.inr (u, v), false) ?_, key (.inr (u, v), true) ?_⟩
    · change part false (A v u) = _ * part false _
      rw [h3]
      simp [part]
    · change part true (A v u) = _ * part true _
      rw [h3]
      simp [part]

end Symmetrize

/-! ### The program that prepares the input -/

section Convert
variable {L R k w : ℕ} [NeZero L]

/-- The number that is stored for an entry of the symmetrized matrices, with two digits more than in the
input. -/
def convertNat (lay : Layout L R k w) (e : Entry L R k) (m : Mem) : ℕ :=
  if e.2 then m.nat (List.ofFn (lay.entry e)) + 2 ^ (w + 1) - m.nat (List.ofFn (lay.entry e.swap))
  else m.nat (List.ofFn (lay.entry e)) + m.nat (List.ofFn (lay.entry e.swap)) + 2 ^ w

omit [NeZero L] in
theorem nat_ofFn_lt (m : Mem) (a : Fin w → ℕ) : m.nat (List.ofFn a) < 2 ^ w := by
  have := m.nat_lt (List.ofFn a)
  rwa [List.length_ofFn] at this

omit [NeZero L] in
theorem convertNat_lt (lay : Layout L R k w) (e : Entry L R k) (m : Mem) : convertNat lay e m <
    2 ^ (w + 2) := by
  have h1 := nat_ofFn_lt m (lay.entry e)
  have h2 := nat_ofFn_lt m (lay.entry e.swap)
  have h3 : 2 ^ (w + 1) = 2 * 2 ^ w := pow_succ' 2 w
  have h4 : 2 ^ (w + 2) = 4 * 2 ^ w := by rw [pow_add, mul_comm]; rfl
  rw [convertNat]
  split_ifs <;> omega

omit [NeZero L] in
/-- The converted number is the entry of the symmetrized matrix, exactly. -/
theorem convertNat_fixed (lay : Layout L R k w) (hw : 1 ≤ w) (p : ℕ) (e : Entry L R k) (m : Mem) :
    ((convertNat lay e m : ℝ) - 2 ^ (w + 1)) / 2 ^ (p + 1) =
      symValue (fun e => m.fixed p (List.ofFn (lay.entry e))) e := by
  have h2 := nat_ofFn_lt m (lay.entry e.swap)
  have h3 : (2 : ℕ) ^ (w + 1) = 2 * 2 ^ w := pow_succ' 2 w
  have h4 : (2 : ℝ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ', Nat.sub_add_cancel hw]
  have h5 : (0 : ℝ) < 2 ^ p := by positivity
  rw [symValue, Mem.fixed, Mem.fixed, List.length_ofFn, List.length_ofFn, convertNat]
  by_cases he : e.2
  · rw [if_pos he, if_pos he, Nat.cast_sub (by omega)]
    push_cast
    rw [pow_succ, pow_succ]
    field_simp
    ring
  · rw [if_neg he, if_neg he]
    push_cast
    rw [pow_succ, pow_succ, h4]
    field_simp
    ring

/-- The number of digits of the converted input. -/
def convertDigits (L R k w : ℕ) [NeZero L] : ℕ := Fintype.card (Entry L R k) * (w + 2) + 2 * k * L.size

/-- **The conversion of the input.** The stored matrices are replaced by their Hermitian parts, exactly,
with one more fractional digit and one more digit before the point. The data are written at the addresses of
the second layout. -/
theorem exists_convert {w' : ℕ} (lay : Layout L R k w) (lay' : Layout L R k w') (hw' : w' = w + 2)
    (hw : 1 ≤ w) (p : ℕ) :
    ∃ P : Program, P.cost ≤ 14 * convertDigits L R k w + 2 ∧ ∀ m, ∃ m', P.law m = PMF.pure m' ∧
      (∀ e, m'.fixed (p + 1) (List.ofFn (lay'.entry e)) =
        symValue (fun e => m.fixed p (List.ofFn (lay.entry e))) e) ∧
      ∀ c, m'.nat (List.ofFn (lay'.coord c)) = m.nat (List.ofFn (lay.coord c)) := by
  subst hw'
  -- bounds for the addresses
  obtain ⟨N, hN⟩ : ∃ N, ∀ q, Sum.elim (Function.uncurry lay.entry) (Function.uncurry lay.coord) q < N := by
    obtain ⟨B, hB⟩ := (Set.finite_range (Sum.elim (Function.uncurry lay.entry)
        (Function.uncurry lay.coord))).bddAbove
    exact ⟨B + 1, fun i => Nat.lt_succ_of_le (hB ⟨i, rfl⟩)⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N, ∀ q, Sum.elim (Function.uncurry lay'.entry) (Function.uncurry lay'.coord) q < N :=
      by
    obtain ⟨B, hB⟩ := (Set.finite_range (Sum.elim (Function.uncurry lay'.entry)
        (Function.uncurry lay'.coord))).bddAbove
    exact ⟨B + 1, fun i => Nat.lt_succ_of_le (hB ⟨i, rfl⟩)⟩
  -- one number
  have hnat (e : Entry L R k) : NatSize (Source.mem N) 0 fun m => m.nat (List.ofFn (lay.entry e)) :=
    NatSize.mem id fun a ha => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
      exact hN (.inl (e, i))
  have hlt (e : Entry L R k) (m : Mem) : m.nat (List.ofFn (lay.entry e)) < 2 ^ (w + 2) :=
    (nat_ofFn_lt m _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : 2 ^ (w + 1) = 2 * 2 ^ w := pow_succ' 2 w
  have h4 : 2 ^ (w + 2) = 4 * 2 ^ w := by rw [pow_add, mul_comm]; rfl
  have hone (e : Entry L R k) : NatSize (Source.mem N) (12 * (w + 2)) (convertNat lay e) := by
    by_cases he : e.2
    · have h1 := NatSize.sub (NatSize.add (hnat e) (NatSize.const (Source.mem N) (2 ^ (w + 1))) (hlt e)
          (fun _ => by have := Nat.two_pow_pos w; omega))
        (hnat e.swap) (w := w + 2) (fun m => by have := nat_ofFn_lt m (lay.entry e); omega) (hlt e.swap)
      exact (h1.congr fun m => by rw [convertNat, if_pos he]).mono (by omega)
    · have h1 := NatSize.add (NatSize.add (hnat e) (hnat e.swap) (hlt e) (hlt e.swap))
        (NatSize.const (Source.mem N) (2 ^ w)) (w := w + 2) (fun m => by
          have := nat_ofFn_lt m (lay.entry e)
          have := nat_ofFn_lt m (lay.entry e.swap)
          omega) (fun _ => by have := Nat.two_pow_pos w; omega)
      exact (h1.congr fun m => by rw [convertNat, if_neg he]).mono (by omega)
  -- all digits
  have h5 : HasSize (Source.mem N) (∑ _ : Entry L R k, 12 * (w + 2)) fun m (q : Entry L R k × Fin (w + 2)) =>
      (convertNat lay q.1 m).testBit q.2 :=
    HasSize.pi (F := fun e m (i : Fin (w + 2)) => (convertNat lay e m).testBit i) fun e =>
      HasSize.wire (hone e) fun i : Fin (w + 2) => (i : ℕ)
  have h6 : HasSize (Source.mem N) 0 fun m (q : (Fin k × Bool) × Fin L.size) => m (lay.coord q.1 q.2) :=
    HasSize.of_mem fun q => (BitSize.mem id (hN (.inr q))).mem_wire
  obtain ⟨P, hP, h7⟩ := (h5.prod h6).exists_program_mem (out := Sum.elim (Function.uncurry lay'.entry)
    (Function.uncurry lay'.coord)) lay'.injective (N' := max N N₁) (le_max_left _ _)
      fun q => (hN₁ q).trans_le (le_max_right _ _)
  have hc : Fintype.card ((Entry L R k × Fin (w + 2)) ⊕ ((Fin k × Bool) × Fin L.size)) =
      convertDigits L R k w := by
    rw [Fintype.card_sum, Fintype.card_prod (Entry L R k) (Fin (w + 2)),
        Fintype.card_prod (Fin k × Bool) (Fin L.size),
      Fintype.card_prod (Fin k) Bool, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool,
      convertDigits]
    ring
  refine ⟨P, hP.trans ?_, fun m => ?_⟩
  · rw [hc, sum_const, card_univ, smul_eq_mul]
    have h10 : Fintype.card (Entry L R k) * (12 * (w + 2)) ≤ 12 * convertDigits L R k w := by
      rw [convertDigits]
      nlinarith [Nat.zero_le (k * L.size)]
    omega
  · obtain ⟨m', h8, h9, -⟩ := h7 m
    refine ⟨m', h8, fun e => ?_, fun c => ?_⟩
    · have h10 : m'.nat (List.ofFn (lay'.entry e)) = convertNat lay e m :=
        Mem.nat_ofFn (fun i => h9 (.inl (e, i))) (convertNat_lt lay e m)
      rw [Mem.fixed, List.length_ofFn, h10, show w + 2 - 1 = w + 1 by omega, convertNat_fixed lay hw]
    · refine Mem.nat_ofFn (fun i => (h9 (.inr (c, i))).trans ?_) (nat_ofFn_lt m _)
      have := Mem.testBit_nat m (List.ofFn (lay.coord c)) i
      rw [this]
      simp

end Convert

/-! ### The size of the input -/

section Count
variable {L R k : ℕ} [NeZero L]

open Rounding in
/-- The number of real numbers in the input is at most a constant times `n = L²`. -/
theorem card_entry_le (L R k : ℕ) [NeZero L] :
    Fintype.card (Entry L R k) ≤ (2 * (8 ^ ballCard R + 4 ^ k)) * L ^ 2 := by
  have hL : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (NeZero.pos L)
  have h1 : Fintype.card (Patch L R) ≤ L ^ 2 * 2 ^ ballCard R := by
    rw [← Nat.card_eq_fintype_card]
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc #{Z : Finset (Site L) | Z.Nonempty ∧ DiamLE Z R}
        ≤ #(univ.biUnion fun x : Site L => {Z : Finset (Site L) | x ∈ Z ∧ DiamLE Z R}) :=
          card_le_card fun Z hZ => by
            obtain ⟨⟨x, hx⟩, hd⟩ := (mem_filter_univ _).mp hZ
            exact mem_biUnion.mpr ⟨x, mem_univ x, (mem_filter_univ _).mpr ⟨hx, hd⟩⟩
      _ ≤ #(univ : Finset (Site L)) * 2 ^ ballCard R := card_biUnion_le_card_mul _ _ _ fun x _ => by
          convert card_sets_le R x
      _ = L ^ 2 * 2 ^ ballCard R := by rw [card_univ, Fintype.card_prod, ZMod.card, sq]
  have h2 : Fintype.card (Σ Z : Patch L R, (Z.1 → Fin 2) × (Z.1 → Fin 2)) ≤ L ^ 2 * 8 ^ ballCard R := by
    rw [Fintype.card_sigma]
    calc ∑ Z : Patch L R, Fintype.card ((Z.1 → Fin 2) × (Z.1 → Fin 2)) ≤ ∑ _ : Patch L R, 4 ^ ballCard R :=
          sum_le_sum fun Z _ => by
            rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← mul_pow]
            exact Nat.pow_le_pow_right (by norm_num) (card_le_of_diamLE Z.2.2)
      _ = Fintype.card (Patch L R) * 4 ^ ballCard R := by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ L ^ 2 * 2 ^ ballCard R * 4 ^ ballCard R := Nat.mul_le_mul_right _ h1
      _ = L ^ 2 * 8 ^ ballCard R := by rw [mul_assoc, ← mul_pow]; norm_num
  have h3 : Fintype.card (Word (Fin k) 2 × Word (Fin k) 2) = 4 ^ k := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [Fintype.card_prod, Fintype.card_sum, h3, Fintype.card_bool]
  have h4 : 4 ^ k ≤ 4 ^ k * L ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  linarith

/-- The number of digits of the converted input. -/
theorem convertDigits_le (L R k w : ℕ) [NeZero L] :
    convertDigits L R k w ≤ (2 * (8 ^ ballCard R + 4 ^ k) + 2 * k) * L ^ 2 * (w + 2) := by
  have h1 := Nat.mul_le_mul_right (w + 2) (card_entry_le L R k)
  have h2 : L.size ≤ L ^ 2 * (w + 2) := by
    have h3 : L.size ≤ L := Nat.size_le.mpr Nat.lt_two_pow_self
    have h4 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
    calc L.size ≤ L ^ 2 * 1 := by omega
      _ ≤ L ^ 2 * (w + 2) := Nat.mul_le_mul_left _ (by omega)
  have h5 := Nat.mul_le_mul_left (2 * k) h2
  rw [convertDigits]
  calc _ ≤ (2 * (8 ^ ballCard R + 4 ^ k)) * L ^ 2 * (w + 2) + 2 * k * (L ^ 2 * (w + 2)) :=
      Nat.add_le_add h1 h5
    _ = _ := by ring

end Count

end LocalExpectations
