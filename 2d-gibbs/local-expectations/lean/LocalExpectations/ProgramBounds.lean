import LocalExpectations.TorusPrograms
import LocalExpectations.PowerBounds
import LocalExpectations.TheoremOneProof

/-!
# The running times of the programs, for a family of rules

`Rules.exists_implementations` is the step from rules for local computations to programs, for a family of
problems. The index `t` stands for everything that varies: the torus, the temperature, the precision of the
input, and the accuracy. The size of a problem is any number `Q t ≥ 2^p L²`. If the numbers of the rules are
at most `C Q^ξ` with one constant `C`, then the running times of the programs are at most `K Q^{(2k + 4) ξ}`
with one constant `K`. The largest running time is that of the preprocessing, because the tables for the
queries have a row for every set of offsets of up to `k` sites.

PropositionTwoProof.lean uses this at a fixed temperature, where `Q` is the size of Proposition 2. In
ProgramsExplicit.lean `Q` also contains a power of the constants that depend on the temperature.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

namespace PowBound
variable {T : Type*} {Q : T → ℝ} {ξ : ℝ} {j : ℕ}

/-- A sum of natural numbers, for casts. -/
theorem nat_le {f g : T → ℕ} (hg : PowBound Q ξ j fun t => (g t : ℝ)) (h : ∀ t, f t ≤ g t) :
    PowBound Q ξ j fun t => (f t : ℝ) := hg.of_le (fun t => Nat.cast_nonneg _) fun t => by exact_mod_cast h t

end PowBound

theorem two_pow_size_le (n : ℕ) : 2 ^ n.size ≤ 2 * (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · have h1 : 0 < n.size := Nat.size_pos.mpr h
    have h2 : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (Nat.sub_lt h1 one_pos)
    have h3 : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by rw [← pow_succ', Nat.sub_add_cancel h1]
    omega

/-- **Programs for a family of rules**, with one constant for all running times. The accuracy of the rules is
better than that of the programs by the factor `256 · 8^k`. -/
theorem Rules.exists_implementations {T : Type*} {R k : ℕ} {L p : T → ℕ} [∀ t, NeZero (L t)]
    {b Λ η Q : T → ℝ} {ξ ζ : ℝ} (hξ : 0 < ξ) (hξζ : ((2 * k + 4 : ℕ) : ℝ) * ξ ≤ ζ) (hη0 : ∀ t, 0 < η t)
    (hη4 : ∀ t, η t ≤ 1 / 4) (𝓡 : ∀ t, Rules (L t) R k (b t) (p t) (Λ t) (η t / (256 * 8 ^ k)))
    (hsize : ∀ t, (2 : ℝ) ^ p t * (L t : ℝ) ^ 2 ≤ Q t)
    (bb : PowBound Q ξ 1 fun t => (⌈b t⌉₊ : ℝ))
    (bd : PowBound Q ξ 1 fun t => ((𝓡 t).d / (L t : ℝ) ^ 2 : ℝ))
    (bcost : PowBound Q ξ 1 fun t => ((𝓡 t).cost : ℝ))
    (bD : PowBound Q ξ 1 fun t => ((𝓡 t).D + 1 : ℝ)) :
    ∃ K : ℝ, ∀ t, ∃ 𝓘 : Implementation (L t) R k (width (b t) (p t)), 𝓘.Correct (p t) (b t) (Λ t) (η t) ∧
      (𝓘.prepare.cost : ℝ) ≤ K * (L t : ℝ) ^ 2 * Q t ^ ζ ∧ (𝓘.step.cost : ℝ) ≤ K * Q t ^ ζ ∧
      (𝓘.query.cost : ℝ) ≤ K * Q t ^ ζ ∧ (𝓘.result.length : ℝ) ≤ K * Q t ^ ζ ∧
      (2 : ℝ) ^ 𝓘.result.length ≤ K * 2 ^ 𝓘.digits := by
  have one_le_side (t : T) : (1 : ℝ) ≤ (L t : ℝ) ^ 2 := one_le_sq_side (L t)
  have sq_side_le (t : T) : (L t : ℝ) ^ 2 ≤ Q t :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)).trans (hsize t)
  have two_pow_le (t : T) : (2 : ℝ) ^ p t ≤ Q t :=
    (le_mul_of_one_le_right (by positivity) (one_le_side t)).trans (hsize t)
  have hQ (t : T) : 1 ≤ Q t := (one_le_side t).trans (sq_side_le t)
  have hQ0 (t : T) : 0 < Q t := zero_lt_one.trans_le (hQ t)
  -- the area of the torus, with a large exponent
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge (1 / ξ)
  have hj₀' : 1 ≤ (j₀ : ℝ) * ξ := by rwa [div_le_iff₀ hξ] at hj₀
  have bL : PowBound Q ξ j₀ fun t => (L t : ℝ) ^ 2 := ⟨1, fun t => ⟨by positivity, by
    rw [one_mul]
    calc (L t : ℝ) ^ 2 ≤ Q t := sq_side_le t
      _ = Q t ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (hQ t) hj₀'⟩⟩
  have add {i j : ℕ} {f g : T → ℝ} (hf : PowBound Q ξ i f) (hg : PowBound Q ξ j g) := hf.add hQ hξ.le hg
  have mul {i j : ℕ} {f g : T → ℝ} (hf : PowBound Q ξ i f) (hg : PowBound Q ξ j g) := hf.mul hQ hg
  have con (c : ℕ) : PowBound Q ξ 0 fun _ => (c : ℝ) := PowBound.const (Nat.cast_nonneg c)
  have size {n : T → ℕ} {j : ℕ} (h : PowBound Q ξ j fun t => (n t : ℝ)) :
      PowBound Q ξ 1 fun t => ((n t).size : ℝ) := by
    obtain ⟨C, hC⟩ := h
    exact PowBound.size hQ hξ (by positivity) fun t => (hC t).2
  have bside : PowBound Q ξ j₀ fun t => (L t : ℝ) := bL.of_le (fun t => Nat.cast_nonneg _) fun t => by
    have h1 : (1 : ℝ) ≤ L t := by exact_mod_cast NeZero.one_le
    nlinarith
  -- numbers of digits
  have bp : PowBound Q ξ 1 fun t => (p t : ℝ) := by
    have h1 : PowBound Q ξ 1 fun t => ((2 ^ p t).size : ℝ) :=
        PowBound.size hQ hξ (C := 1) (c := 1) zero_le_one fun t => by
      rw [Real.rpow_one, one_mul]
      push_cast
      exact two_pow_le t
    exact h1.nat_le fun t => by rw [Nat.size_pow]; exact Nat.le_succ _
  have bwidth : PowBound Q ξ 1 fun t => (width (b t) (p t) : ℝ) := by
    have h1 := add bp (add bb (con 2))
    refine (h1.of_le (fun t => Nat.cast_nonneg _) fun t => le_of_eq ?_).mono_exp hQ hξ.le (by omega)
    rw [width]; push_cast; ring
  have bprec : PowBound Q ξ 1 fun t => ((𝓡 t).prec : ℝ) := bcost.nat_le fun t => by
    have := (𝓡 t).prec_le_cost
    omega
  have bout : PowBound Q ξ 1 fun t => ((𝓡 t).outDigits : ℝ) := by
    refine (add bprec bwidth).of_le (fun t => Nat.cast_nonneg _) fun t => le_of_eq ?_
    rw [Rules.outDigits]; push_cast; ring
  have bsideBits := size bside
  have boffset : PowBound Q ξ 1 fun t => ((𝓡 t).offsetBits : ℝ) := by
    refine size (n := fun t => 2 * (𝓡 t).D) (j := 0 + 1)
        ((mul (con 2) bD).of_le (fun t => Nat.cast_nonneg _) fun t => ?_)
    push_cast
    linarith
  have brow : PowBound Q ξ 1 fun t => ((𝓡 t).rowBitsNum : ℝ) := by
    have h1 := add (con k) (add (mul (con 2) bsideBits) (mul (con (2 * k)) boffset))
    refine (h1.of_le (fun t => Nat.cast_nonneg _) fun t => le_of_eq ?_).mono_exp hQ hξ.le (by omega)
    rw [Rules.rowBitsNum, Rules.rowBitsCard]; push_cast; ring
  have blabel : PowBound Q ξ 1 fun t => ((𝓡 t).labelBits : ℝ) := by
    refine size (n := fun t => (𝓡 t).d) (j := 1 + j₀)
        ((mul bd bL).of_le (fun t => Nat.cast_nonneg _) fun t => le_of_eq ?_)
    exact (div_mul_cancel₀ _ (zero_lt_one.trans_le (one_le_side t)).ne').symm
  have bpos : PowBound Q ξ 1 fun t => ((𝓡 t).posBits : ℝ) := by
    have h1 := add (mul (con (2 + k)) bside) (add bD (con k))
    refine size (n := fun t => 2 * L t + (𝓡 t).D + k * L t + k)
        (h1.of_le (fun t => Nat.cast_nonneg _) fun t => ?_)
    push_cast
    linarith
  -- sizes of programs
  have bstepSize : PowBound Q ξ 1 fun t => ((𝓡 t).stepSize : ℝ) := by
    have h1 := add bcost (add (mul (con 16) bprec) (con 20))
    refine (h1.of_le (fun t => Nat.cast_nonneg _) fun t => le_of_eq ?_).mono_exp hQ hξ.le (by omega)
    rw [Rules.stepSize]; push_cast; ring
  have browSize : PowBound Q ξ 1 fun t => ((𝓡 t).rowSize : ℝ) := by
    have h1 := add (mul (con (2 * 4 ^ k)) bcost) (add (mul (con (4 * 4 ^ k)) bprec) (con (16 * 4 ^ k + 2)))
    refine (h1.of_le (fun t => Nat.cast_nonneg _) fun t => le_of_eq ?_).mono_exp hQ hξ.le (by omega)
    rw [Rules.rowSize, Rules.rowCost]; push_cast; ring
  -- the addresses
  have baddr : PowBound Q ξ 1 fun t => ((𝓡 t).addrBits : ℝ) := by
    have h1 := add (mul (mul (con (2 * (8 ^ ballCard R + 4 ^ k))) bL) bwidth)
        (add (mul (con (2 * k)) bsideBits) (mul bd bL))
    have h2 := add (mul (con (2 ^ k * (2 * 4 ^ k))) (add bprec (con 4)))
        (add brow (add bout (con (2 * k + 3))))
    have h3 := add (add h1 h2) (add browSize (add bstepSize blabel))
    refine size (n := fun t => (𝓡 t).workEnd) (h3.of_le (fun t => Nat.cast_nonneg _) fun t => ?_)
    have h4 : (Fintype.card (Entry (L t) R k) : ℝ) ≤ (2 * (8 ^ ballCard R + 4 ^ k) : ℕ) * (L t : ℝ) ^ 2 := by
      exact_mod_cast card_entry_le (L t) R k
    have h5 : ((𝓡 t).d : ℝ) / (L t : ℝ) ^ 2 * (L t : ℝ) ^ 2 = (𝓡 t).d :=
      div_mul_cancel₀ _ (zero_lt_one.trans_le (one_le_side t)).ne'
    have h6 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) (width (b t) (p t)))
    have h7 : ((𝓡 t).workEnd : ℝ) = (Fintype.card (Entry (L t) R k) * width (b t) (p t) + 2 * k * (L t).size +
        (𝓡 t).d) +
        (2 ^ k * (2 * 4 ^ k * ((𝓡 t).prec + 4)) + ((𝓡 t).rowBitsNum + ((𝓡 t).outDigits + 2 * k + 3))) +
          (𝓡 t).rowSize + (𝓡 t).stepSize + (𝓡 t).labelBits := by
      rw [Rules.workEnd, Rules.highEnd, Rules.lowEnd, Rules.inputDigits, Rules.queryAddresses,
          Rules.rowBitsNum]
      push_cast
      ring
    beta_reduce
    rw [h7, h5]
    push_cast at h6 ⊢
    linarith
  have b1 := add baddr (con 3)
  have b2 := mul b1 b1
  -- the four costs
  have hstep : PowBound Q ξ 4 fun t => ((𝓡 t).stepCost : ℝ) := by
    have bq : PowBound Q ξ 1 fun t => ((𝓡 t).q : ℝ) := bprec.nat_le fun t => (𝓡 t).q_le_prec
    have h1 := add (mul bstepSize (mul (mul (con 8) b2) (add blabel (con 1))))
      (add (mul (add blabel bq) (add (mul (con 14) blabel) (con 29))) (add (mul (con 4) blabel) (con 4)))
    refine (h1.of_le (fun t => Nat.cast_nonneg _) fun t => le_of_eq ?_).mono_exp hQ hξ.le (by omega)
    rw [Rules.stepCost]; push_cast; ring
  have hquery : PowBound Q ξ 4 fun t => ((𝓡 t).queryCost : ℝ) := by
    have h1 := mul (con (2 * k * 45)) (mul bpos bpos)
    have h2 := add (mul browSize (mul (mul (con 8) b2) (add brow (con 1)))) (add (mul (con 4) brow) (con 4))
    have h3 := add bout (add bpos (con (2 * k + 4)))
    have h4 := mul (con (240 * k ^ 2 + 4 ^ k * (2 ^ k * (3 * 2 ^ k ^ 2 + 2752) + 2748) + 40)) (mul h3 h3)
    have h5 := add (mul (con (2 ^ k)) (add h1 h2)) (add h4 (add (mul (con 2) bout) (con (4 * k + 8))))
    refine (h5.of_le (fun t => Nat.cast_nonneg _) fun t => le_of_eq ?_).mono_exp hQ hξ.le (by omega)
    rw [Rules.queryCost, Rules.finalCost]; push_cast; ring
  have hprep : PowBound Q ξ (2 * k + 4) fun t => ((𝓡 t).prepareCost : ℝ) / (L t : ℝ) ^ 2 := by
    have h1 := mul (mul bstepSize b2) (mul (con 2) (add bd (con 1)))
    have h2 := mul (mul browSize b2) (mul (con (2 ^ k * 16 * 16 ^ k)) (bD.pow hQ (2 * k)))
    refine ((add h1 h2).of_le (fun t => by positivity) fun t => ?_).mono_exp hQ hξ.le (by omega)
    have hL0 : (0 : ℝ) < (L t : ℝ) ^ 2 := zero_lt_one.trans_le (one_le_side t)
    have h3 : (2 : ℝ) ^ (𝓡 t).labelBits ≤ 2 * ((𝓡 t).d / (L t : ℝ) ^ 2 + 1) * (L t : ℝ) ^ 2 := by
      have h4 : (2 : ℝ) ^ (𝓡 t).labelBits ≤ 2 * ((𝓡 t).d + 1) := by exact_mod_cast two_pow_size_le (𝓡 t).d
      have h5 : 2 * ((𝓡 t).d / (L t : ℝ) ^ 2 + 1) * (L t : ℝ) ^ 2 = 2 * ((𝓡 t).d + (L t : ℝ) ^ 2) := by
        rw [mul_assoc, add_mul, div_mul_cancel₀ _ hL0.ne', one_mul]
      rw [h5]
      linarith [one_le_side t]
    have h4 : (2 : ℝ) ^ (𝓡 t).rowBitsNum ≤ 2 ^ k * 16 * 16 ^ k * ((𝓡 t).D + 1) ^ (2 * k) * (L t : ℝ) ^ 2 := by
      have h5 : (2 : ℝ) ^ (L t).size ≤ 4 * L t := by
        have h6 : (2 : ℝ) ^ (L t).size ≤ 2 * (L t + 1) := by exact_mod_cast two_pow_size_le (L t)
        have h7 : (1 : ℝ) ≤ L t := by exact_mod_cast NeZero.one_le
        linarith
      have h6 : (2 : ℝ) ^ (𝓡 t).offsetBits ≤ 4 * ((𝓡 t).D + 1) := by
        have h7 : (2 : ℝ) ^ (𝓡 t).offsetBits ≤ 2 * ((2 * (𝓡 t).D : ℕ) + 1) :=
            by exact_mod_cast two_pow_size_le _
        push_cast at h7
        linarith
      have h7 : (𝓡 t).rowBitsNum = k + (L t).size * 2 + (𝓡 t).offsetBits * (2 * k) := by
        rw [Rules.rowBitsNum, Rules.rowBitsCard]; ring
      rw [h7, pow_add, pow_add, pow_mul, pow_mul]
      calc _ ≤ 2 ^ k * (4 * (L t : ℝ)) ^ 2 * (4 * ((𝓡 t).D + 1)) ^ (2 * k) := by gcongr
        _ = _ := by
            rw [mul_pow, mul_pow 4 _ (2 * k), pow_mul (4 : ℝ) 2 k]
            norm_num
            ring
    rw [div_le_iff₀ hL0, Rules.prepareCost]
    push_cast
    have h5 : (0 : ℝ) ≤ (𝓡 t).stepSize * (((𝓡 t).addrBits : ℝ) + 3) ^ 2 := by positivity
    have h6 : (0 : ℝ) ≤ (𝓡 t).rowSize * (((𝓡 t).addrBits : ℝ) + 3) ^ 2 := by positivity
    calc _ ≤ (𝓡 t).stepSize * (((𝓡 t).addrBits : ℝ) + 3) ^ 2 *
        (2 * ((𝓡 t).d / (L t : ℝ) ^ 2 + 1) * (L t : ℝ) ^ 2) +
          (𝓡 t).rowSize * (((𝓡 t).addrBits : ℝ) + 3) ^ 2 *
            (2 ^ k * 16 * 16 ^ k * ((𝓡 t).D + 1) ^ (2 * k) * (L t : ℝ) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 h5) (mul_le_mul_of_nonneg_left h4 h6)
      _ = _ := by ring
  have hlen : PowBound Q ξ 1 fun t => (((𝓡 t).outDigits + 2 * k + 3 : ℕ) : ℝ) := by
    refine (add bout (con (2 * k + 3))).of_le (fun t => Nat.cast_nonneg _) fun t => le_of_eq ?_
    push_cast; ring
  -- one constant for everything
  have hexp {j : ℕ} (hj : j ≤ 2 * k + 4) : (j : ℝ) * ξ ≤ ζ :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hξ.le).trans hξζ
  obtain ⟨C₁, hC₁⟩ := hprep.exists_le hQ (hexp le_rfl)
  obtain ⟨C₂, hC₂⟩ := hstep.exists_le hQ (hexp (by omega))
  obtain ⟨C₃, hC₃⟩ := hquery.exists_le hQ (hexp (by omega))
  obtain ⟨C₄, hC₄⟩ := hlen.exists_le hQ (hexp (by omega))
  set K := |C₁| + |C₂| + |C₃| + |C₄| + 2 ^ (2 * k + 3) with hK
  have h1 : (0 : ℝ) < 2 ^ (2 * k + 3) := by positivity
  have hK₁ : C₁ ≤ K := by linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hK₂ : C₂ ≤ K := by linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  have hK₃ : C₃ ≤ K := by linarith [le_abs_self C₃, abs_nonneg C₂, abs_nonneg C₁, abs_nonneg C₄]
  have hK₄ : C₄ ≤ K := by linarith [le_abs_self C₄, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₁]
  have hK₅ : 2 ^ (2 * k + 3) ≤ K := by linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  refine ⟨K, fun t => ?_⟩
  have hX : (0 : ℝ) ≤ Q t ^ ζ := Real.rpow_nonneg (hQ0 t).le _
  have hε : 64 * 8 ^ k * (𝓡 t).eps ≤ η t := by
    have h2 : (1 : ℝ) / 2 ^ (𝓡 t).q ≤ η t / (256 * 8 ^ k) := (𝓡 t).accuracy
    have h3 : (𝓡 t).eps ≤ 2 * (η t / (256 * 8 ^ k)) := by rw [Rules.eps]; linarith
    calc 64 * 8 ^ k * (𝓡 t).eps ≤ 64 * 8 ^ k * (2 * (η t / (256 * 8 ^ k))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = η t / 2 := by field_simp; ring
      _ ≤ η t := by linarith [hη0 t]
  obtain ⟨𝓘, h2, h3, h4, h5, h6, h7⟩ := Rules.exists_implementation (𝓡 := 𝓡 t) (hη4 t) hε
  have cast {a c : ℕ} {C : ℝ} (hac : a ≤ c) (hc : (c : ℝ) ≤ C * Q t ^ ζ) (hC : C ≤ K) :
      (a : ℝ) ≤ K * Q t ^ ζ :=
    (show (a : ℝ) ≤ c by exact_mod_cast hac).trans (hc.trans (mul_le_mul_of_nonneg_right hC hX))
  refine ⟨𝓘, h2, ?_, cast h4 (hC₂ t) hK₂, cast h5 (hC₃ t) hK₃, cast h6.le (hC₄ t) hK₄, ?_⟩
  · have h8 := hC₁ t
    rw [div_le_iff₀ (zero_lt_one.trans_le (one_le_side t))] at h8
    calc (𝓘.prepare.cost : ℝ) ≤ (𝓡 t).prepareCost := by exact_mod_cast h3
      _ ≤ C₁ * Q t ^ ζ * (L t : ℝ) ^ 2 := h8
      _ ≤ K * Q t ^ ζ * (L t : ℝ) ^ 2 := by gcongr
      _ = K * (L t : ℝ) ^ 2 * Q t ^ ζ := by ring
  · rw [h6, h7, show (𝓡 t).outDigits + 2 * k + 3 = (2 * k + 3) + (𝓡 t).outDigits by ring, pow_add]
    exact mul_le_mul_of_nonneg_right hK₅ (by positivity)

end LocalExpectations
