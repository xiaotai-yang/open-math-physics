import LocalExpectations.TheoremOne
import Mathlib.Data.Nat.Size

/-!
# The input format of Theorem 1

* `exists_layout`: there are layouts.
* `exists_holds`: for every layout and for all data as in Theorem 1 there is a memory that holds the data
  with errors of at most `2^{-p}`. So the condition on the memory in `LocalEstimationAt` can always be met.
* `Mem.nat_ofFn` reads a number from its binary digits.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ENNReal

namespace LocalExpectations

/-- The number with given binary digits. -/
theorem Mem.nat_ofFn {m : Mem} {w N : ℕ} {a : Fin w → ℕ} (h : ∀ i, m (a i) = N.testBit i) (hN : N < 2 ^ w) :
    m.nat (List.ofFn a) = N := by
  induction w generalizing N with
  | zero =>
    rw [List.ofFn_zero, Mem.nat]
    have : N < 1 := hN
    omega
  | succ w ih =>
    have h1 := ih (N := N / 2) (a := fun i => a i.succ)
      (fun i => by rw [h i.succ, Fin.val_succ, Nat.testBit_succ]) (by rw [pow_succ] at hN; omega)
    rw [List.ofFn_succ, Mem.nat, h1, h 0, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one N with h2 | h2 <;> simp [h2] <;> omega

variable {L R k w : ℕ} [NeZero L] {b : ℝ}

/-- There are layouts. -/
theorem exists_layout (L R k w : ℕ) [NeZero L] : Nonempty (Layout L R k w) := by
  classical
  let f : (Entry L R k × Fin w) ⊕ ((Fin k × Bool) × Fin L.size) ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  refine ⟨⟨fun e i => f (.inl (e, i)), fun c i => f (.inr (c, i)), ?_⟩⟩
  have e : Sum.elim (Function.uncurry fun e i => f (.inl (e, i)))
      (Function.uncurry fun c i => f (.inr (c, i))) = f := by
    funext x
    rcases x with ⟨e, i⟩ | ⟨c, i⟩ <;> rfl
  rw [e]
  exact f.injective

theorem abs_part_le (im : Bool) (z : ℂ) : |part im z| ≤ ‖z‖ := by
  cases im
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

theorem norm_term_le (H : Interaction L 2 R b) (Z : Patch L R) : ‖H.term Z.1‖ ≤ b := by
  obtain ⟨y, hy⟩ := Z.2.1
  exact (single_le_sum (f := fun Z => ‖H.term Z‖) (fun Z _ => norm_nonneg _)
    (mem_filter.mpr ⟨mem_univ Z.1, hy⟩)).trans (H.strength y)

/-- All real numbers in the input are bounded by the maximum of `b` and `1`. -/
theorem Entry.abs_value_le (H : Interaction L 2 R b) {A : Op (Fin k) 2} (hA : ‖A‖ ≤ 1) (e : Entry L R k) :
    |e.value H A| ≤ max b 1 := by
  rcases e with ⟨⟨Z, u, v⟩ | ⟨u, v⟩, im⟩
  · exact (abs_part_le im _).trans
      (((Gibbs.entry_le_norm _ _ _).trans (norm_term_le H Z)).trans (le_max_left _ _))
  · exact (abs_part_le im _).trans (((Gibbs.entry_le_norm _ _ _).trans hA).trans (le_max_right _ _))

/-- **The format can hold the data.** For every layout and for all data as in Theorem 1 there is a memory
that holds the data with errors of at most `2^{-p}`. -/
theorem exists_holds {p : ℕ} (lay : Layout L R k (width b p)) (H : Interaction L 2 R b) (x : Fin k → Site L)
    {A : Op (Fin k) 2} (hA : ‖A‖ ≤ 1) : ∃ m : Mem, Holds lay p (1 / 2 ^ p) H x A m := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hpow : (2 : ℝ) ^ (width b p - 1) = 2 ^ p * (2 * 2 ^ ⌈b⌉₊) := by
    rw [width, show p + ⌈b⌉₊ + 2 - 1 = p + (1 + ⌈b⌉₊) by omega, pow_add, pow_add, pow_one]
  have hb : max b 1 ≤ 2 ^ ⌈b⌉₊ := by
    refine max_le ((Nat.le_ceil b).trans ?_) (one_le_pow₀ one_le_two)
    exact_mod_cast (Nat.lt_two_pow_self (n := ⌈b⌉₊)).le
  -- the stored numbers
  have key : ∀ e : Entry L R k, ∃ N : ℕ, N < 2 ^ width b p ∧
      |((N : ℝ) - 2 ^ (width b p - 1)) / 2 ^ p - e.value H A| ≤ 1 / 2 ^ p := fun e => by
    have hv := abs_le.mp ((Entry.abs_value_le H hA e).trans hb)
    set v := e.value H A
    have h1 := Int.floor_le (v * 2 ^ p)
    have h3 := Int.lt_floor_add_one (v * 2 ^ p)
    have h4 : (0 : ℝ) < 2 ^ ⌈b⌉₊ := by positivity
    have h5 : -(2 ^ ⌈b⌉₊ * 2 ^ p) ≤ v * 2 ^ p := by nlinarith
    have h6 : v * 2 ^ p ≤ 2 ^ ⌈b⌉₊ * 2 ^ p := mul_le_mul_of_nonneg_right hv.2 h2p.le
    have h7 : (1 : ℝ) ≤ 2 ^ ⌈b⌉₊ * 2 ^ p :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
    have h0 : 0 ≤ ⌊v * 2 ^ p⌋ + 2 ^ (width b p - 1) := by
      have : (0 : ℝ) ≤ (⌊v * 2 ^ p⌋ : ℝ) + 2 ^ (width b p - 1) := by rw [hpow]; linarith
      exact_mod_cast this
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
    have hN' : (N : ℝ) = ⌊v * 2 ^ p⌋ + 2 ^ (width b p - 1) := by
      exact_mod_cast congrArg (Int.cast (R := ℝ)) hN.symm
    refine ⟨N, ?_, ?_⟩
    · have hw : (2 : ℝ) ^ width b p = 2 * 2 ^ (width b p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by rw [width]; omega)]
      have : (N : ℝ) < 2 ^ width b p := by rw [hN', hw, hpow]; linarith
      exact_mod_cast this
    · rw [hN', add_sub_cancel_right, abs_le]
      constructor
      · rw [le_sub_iff_add_le, ← sub_nonneg]
        have : (⌊v * 2 ^ p⌋ : ℝ) / 2 ^ p - (-(1 / 2 ^ p) + v) = (⌊v * 2 ^ p⌋ + 1 - v * 2 ^ p) / 2 ^ p := by
          field_simp
          ring
        rw [this]
        exact div_nonneg (by linarith) h2p.le
      · rw [sub_le_iff_le_add, div_le_iff₀ h2p]
        have : (1 / 2 ^ p + v) * 2 ^ p = 1 + v * 2 ^ p := by field_simp
        rw [this]
        linarith
  choose N hN hN' using key
  let g : (Entry L R k × Fin (width b p)) ⊕ ((Fin k × Bool) × Fin L.size) → Bool :=
    Sum.elim (fun q => (N q.1).testBit q.2)
      fun q => (if q.1.2 then (x q.1.1).2.val else (x q.1.1).1.val).testBit q.2
  let m : Mem :=
    Function.extend (Sum.elim (Function.uncurry lay.entry) (Function.uncurry lay.coord)) g fun _ => false
  have hm1 (e : Entry L R k) (i : Fin (width b p)) : m (lay.entry e i) = (N e).testBit i :=
    lay.injective.extend_apply g (fun _ => false) (.inl (e, i))
  have hm2 (c : Fin k × Bool) (i : Fin L.size) : m (lay.coord c i) =
      (if c.2 then (x c.1).2.val else (x c.1).1.val).testBit i :=
    lay.injective.extend_apply g (fun _ => false) (.inr (c, i))
  have hsz (a : ZMod L) : a.val < 2 ^ L.size := (ZMod.val_lt a).trans ((Nat.lt_size_self L))
  refine ⟨m, fun e => ?_, fun i => ?_, fun i => ?_⟩
  · rw [Mem.fixed, List.length_ofFn, Mem.nat_ofFn (hm1 e) (hN e)]
    exact hN' e
  · exact Mem.nat_ofFn (fun j => hm2 (i, false) j) (hsz _)
  · exact Mem.nat_ofFn (fun j => hm2 (i, true) j) (hsz _)

end LocalExpectations
