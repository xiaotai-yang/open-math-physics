import LocalExpectations.BranchVector
import LocalExpectations.LocalNumbers
import LocalExpectations.StepNumbers
import LocalExpectations.ThermalFamilies

/-!
# The long gates of the thermal list are one plus small word sums

This is the replacement of Eq. (26) of the paper by a deterministic statement that is uniform in the input.
The Hamiltonian is a function of the input bits. The gates of the stages `j ≥ j₁` of `G.lengthLayers` are
one plus a finite sum of products of letters. The places of the letters and the coefficients do not depend
on the input. With the side `σ` of the level `j₁` and a budget `E` that bounds the sides of all stages that
are used:
* the letters have patches of diameter at most `1201 σ` and digit norms at most `exp (C σ ^ 2)`;
* the coefficients have the total weight `exp (-σ)`, also if every letter costs a factor `Λ ≤ exp (κ σ)`;
* the weight that counts the words is at most `E ^ 130 μ`, so the number of words with `n` letters is at
  most `E ^ 130 μ ^ (1 - n)`;
* the error is at most `exp (-E)`.
The only condition is `C (1 + log E) ^ 2 ≤ σ`, apart from the smallness of the low digits and of `μ`.

**The choice of the numbers.** The kernels of the generators decay like `exp (-(4 / 5) cosh u)`. So real
times up to a multiple of `log E` are enough. The blocks of the frame have sides proportional to `σ`, and
the residuals are at most `(C log E) ^ k / k!` with `k` proportional to `σ`. This beats every `exp (C σ)`,
`resBound_mul_le`.

* `exists_frame`, `good_of_params`: the frame for a given length, and the bound for its residuals.
* `LongNumbers`, `exists_longNumbers`: all numbers for one length. `longConst` is the constant `C`.
* `longBlock_words`: the blocks of corrections. `longGate_words`: the gates and their inverses, for families
  of gates on all spins.
* `longGateWords`, `exists_longGateWords`: the result in the form `LongGateWords` of `LocalNumbers.lean`.
* `Letter.lift`, `NearWords.lift`: letters and word sums on a larger set of spins.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

section Lift

/-! ### Letters on a larger set of spins -/

section Lift
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q ρ : ℕ} [NeZero L]
  [NeZero q] {A Λ μ P M δ : ℝ} (e : Site L ↪ W) (he : ∀ v, pos (e v) = v)

/-- A letter on the sites as a letter on a larger set of spins. -/
def Letter.lift (a : Letter 𝒳 (id : Site L → Site L) q ρ A) : Letter 𝒳 pos q ρ A where
  op x := extendOp e (a.op x)
  patch := a.patch
  diam := a.diam
  supp x := (supportedOn_extendOp e (a.supp x)).mono fun w hw => by
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    rw [mem_spinsAt] at hv ⊢
    rw [he]; exact hv
  loc x x' h := by rw [a.loc x x' h]
  norm_le x := by rw [norm_extendOp]; exact a.norm_le x
  digits u :=
    (digitNorm_comp (R := 𝒳.R) (f := fun y => a.op (u, y)) (extendOp e).toAlgHom.toRingHom.toAddMonoidHom
    fun B => norm_extendOp e B).le.trans (a.digits u)

theorem Letter.prod_lift (l : List (Letter 𝒳 (id : Site L → Site L) q ρ A)) (x : 𝒳.Cfg) :
    Letter.prod (l.map (Letter.lift (pos := pos) e he)) x = extendOp e (Letter.prod l x) := by
  rw [Letter.prod, Letter.prod, map_list_prod, List.map_map, List.map_map]
  rfl

include he in
/-- **Word sums on a larger set of spins.** -/
theorem NearWords.lift {f : 𝒳.Cfg → Op (Site L) q}
    (h : NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ P M δ f) :
    NearWords 𝒳 pos ρ A Λ μ P M δ fun x => extendOp e (f x) := by
  obtain ⟨g, ⟨m, c, w, h1, h2, h3⟩, h4⟩ := h
  refine
    ⟨fun x => extendOp e (g x),
      ⟨m, c, fun i => (w i).map (Letter.lift (pos := pos) e he), ?_, ?_, fun x => ?_⟩,
    fun x => ?_⟩
  · simpa only [List.length_map] using h1
  · simpa only [List.length_map] using h2
  · beta_reduce
    rw [h3 x, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, Letter.prod_lift]
  · rw [← map_sub, norm_extendOp]; exact h4 x

end Lift

end Lift

section Frame

open BlockFrame WordNumerics

/-! ### The frame for a given length -/

/-- **The frame for the length `ℓ`.** The blocks have sides between `ℓ / 12000` and `ℓ / 6000`, up to
rounding, and the margin contains `k` ranges, where `k` is proportional to `ℓ`. -/
theorem exists_frame {L r₀ ℓ : ℕ} (h48 : 48000 * (r₀ + 1) ≤ ℓ) (hL : ℓ ≤ L) :
    ∃ n w k : ℕ, 1 ≤ n ∧ 2 * (r₀ + w) ≤ L / n ∧ r₀ + 48 * (L / n) ≤ ℓ / 100 ∧ 3 * r₀ + 384 * (L / n) ≤ ℓ ∧
      k * r₀ ≤ w ∧ k ≤ ℓ ∧ ℓ ≤ 24000 * (r₀ + 1) * (k + 3) := by
  set t := ℓ / 12000 with ht
  have ht1 : 12000 * t ≤ ℓ := Nat.mul_div_le ℓ 12000
  have ht2 : ℓ < 12000 * (t + 1) := by omega
  have ht0 : 4 * (r₀ + 1) ≤ t := by omega
  set n := L / t with hn
  have htpos : 0 < t := by omega
  have hn1 : 1 ≤ n := Nat.div_pos (by omega) htpos
  have h1 : t * n ≤ L := Nat.mul_div_le L t
  have h2 : L < t * n + t := by
    have := Nat.lt_mul_div_succ L htpos
    rwa [Nat.mul_succ] at this
  have h3 : t ≤ L / n := (Nat.le_div_iff_mul_le hn1).mpr h1
  have h4 : L / n ≤ 2 * t := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn1).mpr ?_)
    have h5 : t ≤ t * n := Nat.le_mul_of_pos_right t hn1
    calc L < t * n + t := h2
      _ ≤ 2 * t * n + n := by nlinarith
      _ = (2 * t).succ * n := (Nat.succ_mul (2 * t) n).symm
  set w := t / 2 - r₀ with hw
  set k := w / (r₀ + 1) with hk
  have hk1 : k * (r₀ + 1) ≤ w := Nat.div_mul_le_self w (r₀ + 1)
  have hk2 : w < (r₀ + 1) * (k + 1) := Nat.lt_mul_div_succ w (Nat.succ_pos r₀)
  refine ⟨n, w, k, hn1, by omega, ?_, by omega, ?_, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
  · exact (Nat.mul_le_mul_left k (Nat.le_succ r₀)).trans hk1
  · have h5 : k ≤ w := Nat.div_le_self _ _
    omega
  · have h6 : t ≤ 2 * ((r₀ + 1) * (k + 1)) + 2 * r₀ := by omega
    calc ℓ ≤ 12000 * (t + 1) := ht2.le
      _ ≤ 12000 * (2 * ((r₀ + 1) * (k + 1)) + 2 * r₀ + 1) := by omega
      _ ≤ 12000 * (2 * ((r₀ + 1) * (k + 1)) + 4 * (r₀ + 1)) := by omega
      _ = _ := by ring

/-! ### The residuals of all steps -/

/-- The bound for the residuals, for `X` terms of norm at most `B`, times up to `T` and a margin of `k`
ranges. -/
def resBound (r₀ X k : ℕ) (B T : ℝ) : ℝ :=
  (X * (2 * B * (2 * meetCount r₀ * B * T) ^ k / k.factorial)) * (1 + 2 * T * (X * B)) ^ 16

theorem one_le_meetCount (r₀ : ℕ) : 1 ≤ meetCount r₀ := by
  unfold meetCount
  exact Nat.mul_pos (by positivity) (GateBlocks.one_le_setsAt r₀)

theorem resBound_pos {r₀ X k : ℕ} {B T : ℝ} (hX : 1 ≤ X) (hB : 1 ≤ B) (hT : 1 ≤ T) :
    0 < resBound r₀ X k B T := by
  have h1 : (0 : ℝ) < X := by exact_mod_cast hX
  have h2 : (0 : ℝ) < meetCount r₀ := by exact_mod_cast one_le_meetCount r₀
  have h3 : 0 < B := by linarith
  have h4 : 0 < T := by linarith
  unfold resBound; positivity

section Good
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε : ℝ} (H : InputHam 𝒳 q r₀ b ε)
  {n w : ℕ} (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n)

/-- **The frame is good for all steps.** -/
theorem good_of_params {X k : ℕ} {B T : ℝ} (hX : 1 ≤ X) (hB : 1 ≤ B) (hbB : b + ε ≤ B) (hT : 1 ≤ T)
    (hk : k * r₀ ≤ w) (hlow : 64 * T * (X * ε) ≤ 1) (𝒯 : Finset (Finset (Site L))) (Z : Finset (Site L))
    (h𝒯 : #𝒯 + 1 ≤ X) {θ : ℝ} (hθ : |θ| ≤ 1) : (pathFam H 𝒯 Z hθ).Good hn hw T (resBound r₀ X k B T) := by
  classical
  have hε := H.ε_nonneg
  have hT0 : 0 ≤ T := by linarith
  have hcard : #(insert Z 𝒯) ≤ X := (card_insert_le Z 𝒯).trans h𝒯
  have hcard' : (#(insert Z 𝒯) : ℝ) ≤ X := by exact_mod_cast hcard
  refine ⟨hT0, le_trans ?_ hlow, resBound_pos hX hB hT, fun x t ht => ?_⟩
  · unfold TermFam.lowSize
    change 64 * T * ((#(insert Z 𝒯) : ℝ) * ε) ≤ _
    gcongr
  · have h1 :=
      torus_sum_res_le n r₀ w hn hw (pathTerm_isHermitian H 𝒯 Z θ x) (pathTerm_supp H 𝒯 Z θ x) (b := B)
      (fun Y => ((pathFam H 𝒯 Z hθ).norm_le x Y).trans hbB) (𝒯 := insert Z 𝒯)
        (fun Y hY => (pathFam H 𝒯 Z hθ).zero x Y hY)
      hk ht
    refine h1.trans ?_
    unfold resBound
    have h2 : 0 ≤ 2 * B * (2 * meetCount r₀ * B * T) ^ k / k.factorial := by positivity
    gcongr

end Good

/-! ### More numbers -/

/-- The bound for the residuals against the growth of the letters. -/
theorem resBound_mul_le {Y r₀ X k σ : ℕ} {B T Λ₁ C₁ ℓ : ℝ} (hY : 1000 ≤ Y) (hXY : X ≤ Y) (hB : 1 ≤ B)
    (hBY : B ≤ Y)
    (hT : 1 ≤ T) (hTY : T ≤ Y) (hk : 0 < k) (hΛ₁0 : 0 ≤ Λ₁) (hΛ₁ : Λ₁ ≤ Real.exp (C₁ * σ))
    (hlogY : 61 * Real.log Y ≤ σ) (hkℓ : (2 * C₁ + 200) * σ ≤ k * (ℓ / 2))
    (hz : 2 * meetCount r₀ * B * T / k ≤ Real.exp (-1 - ℓ / 2)) :
    (Y : ℝ) ^ 7 * (Λ₁ ^ 2 * resBound r₀ X k B T) ≤ Real.exp (-(σ : ℝ)) := by
  have hY1 : (1000 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have hYpos : (0 : ℝ) < Y := by linarith
  have hXY' : (X : ℝ) ≤ Y := by exact_mod_cast hXY
  have hz0 : 0 ≤ 2 * meetCount r₀ * B * T := by positivity
  set F := (2 * meetCount r₀ * B * T) ^ k / k.factorial with hF
  have hF0 : 0 ≤ F := by positivity
  have hF1 : F ≤ Real.exp (-(k * (ℓ / 2))) := ThermalBlocks.pow_div_factorial_le hk hz0 hz
  -- the polynomial factor
  have h16 : (1 + 2 * T * (X * B)) ^ 16 ≤ (Y : ℝ) ^ 51 := by
    have h1 : 1 + 2 * T * (X * B) ≤ 3 * (Y : ℝ) ^ 3 := by
      have h2 : 2 * T * (X * B) ≤ 2 * Y * (Y * Y) := by gcongr
      have h3 : (1 : ℝ) ≤ (Y : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    calc (1 + 2 * T * (X * B)) ^ 16 ≤ (3 * (Y : ℝ) ^ 3) ^ 16 := by gcongr
      _ = 3 ^ 16 * (Y : ℝ) ^ 48 := by ring
      _ ≤ (Y : ℝ) ^ 3 * (Y : ℝ) ^ 48 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (3 : ℝ) ^ 16 ≤ 1000 ^ 3 := by norm_num
            _ ≤ _ := by gcongr
      _ = _ := by ring
  have hres : resBound r₀ X k B T ≤ (Y : ℝ) ^ 54 * F := by
    have e : resBound r₀ X k B T = (X * (2 * B)) * F * (1 + 2 * T * (X * B)) ^ 16 := by
      rw [resBound, hF]; ring
    rw [e]
    calc _ ≤ (Y * (2 * Y)) * F * (Y : ℝ) ^ 51 := by gcongr
      _ = 2 * (Y : ℝ) ^ 53 * F := by ring
      _ ≤ (Y : ℝ) ^ 54 * F := by
          refine mul_le_mul_of_nonneg_right ?_ hF0
          have := pow_step hY 53 54 rfl
          have h2 : (0 : ℝ) ≤ (Y : ℝ) ^ 53 := by positivity
          linarith
  have hres0 : 0 ≤ resBound r₀ X k B T := by unfold resBound; positivity
  have hYpow : (Y : ℝ) ^ 61 ≤ Real.exp σ := by
    calc (Y : ℝ) ^ 61 = Real.exp (61 * Real.log Y) := by
          rw [show (61 : ℝ) = ((61 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hYpos]
      _ ≤ _ := Real.exp_le_exp.mpr hlogY
  calc _ ≤ (Y : ℝ) ^ 7 * (Real.exp (C₁ * σ) ^ 2 * ((Y : ℝ) ^ 54 * Real.exp (-(k * (ℓ / 2))))) := by
        gcongr
        exact hres.trans (by gcongr)
    _ = (Y : ℝ) ^ 61 * (Real.exp (C₁ * σ) ^ 2 * Real.exp (-(k * (ℓ / 2)))) := by ring
    _ ≤ Real.exp σ * (Real.exp (C₁ * σ) ^ 2 * Real.exp (-(k * (ℓ / 2)))) := by gcongr
    _ = Real.exp (σ + (2 * (C₁ * σ) + -(k * (ℓ / 2)))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 2
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg σ : (0 : ℝ) ≤ σ)])

/-- The inverse of the bound for the residuals enters the digit norms of the letters. -/
theorem inv_resBound_le {r₀ X k σ : ℕ} {B T : ℝ} (hX : 1 ≤ X) (hB : 1 ≤ B) (hT : 1 ≤ T) (hk : k ≤ σ) :
    1 / resBound r₀ X k B T ≤ Real.exp ((σ : ℝ) ^ 2) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hm : (1 : ℝ) ≤ meetCount r₀ := by exact_mod_cast one_le_meetCount r₀
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h1 : 1 / (k.factorial : ℝ) ≤ resBound r₀ X k B T := by
    have a1 : (1 : ℝ) ≤ (2 * meetCount r₀ * B * T) ^ k := by
      refine one_le_pow₀ ?_
      have : (1 : ℝ) ≤ 2 * meetCount r₀ := by linarith
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hB) hT
    have a2 : (1 : ℝ) ≤ (1 + 2 * T * (X * B)) ^ 16 := by
      refine one_le_pow₀ ?_
      have : 0 ≤ 2 * T * (X * B) := by positivity
      linarith
    have a3 : (1 : ℝ) ≤ X * (2 * B) := one_le_mul_of_one_le_of_one_le hX' (by linarith)
    have e : resBound r₀ X k B T = (X * (2 * B)) * (2 * meetCount r₀ * B * T) ^ k *
      (1 + 2 * T * (X * B)) ^ 16 *
        (1 / k.factorial) := by rw [resBound]; ring
    rw [e]
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a3 a1) a2)
  have h2 : (k.factorial : ℝ) ≤ Real.exp ((σ : ℝ) ^ 2) := by
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      _ ≤ Real.exp k ^ k := by gcongr; exact le_exp _
      _ = Real.exp (k * k) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
          have : (k : ℝ) ≤ σ := by exact_mod_cast hk
          rw [sq]; gcongr)
  calc 1 / resBound r₀ X k B T ≤ 1 / (1 / (k.factorial : ℝ)) := one_div_le_one_div_of_le (by positivity) h1
    _ = k.factorial := one_div_one_div _
    _ ≤ _ := h2

/-- The final error, the final weight and the final count. -/
theorem final_numbers {Y X σ : ℕ} {g b Q μ : ℝ} (hY : 1000 ≤ Y) (hXY : X ≤ Y) (hg : 0 ≤ g) (hgY : g ≤ Y)
    (hb : 0 ≤ b)
    (hbY : b ≤ Y) (hQ0 : 0 ≤ Q) (hQ : (Y : ℝ) ^ 7 * Q ≤ Real.exp (-(σ : ℝ))) (hσ : 1 ≤ σ) (hμ : 0 ≤ μ)
    (hμY : (Y : ℝ) ^ 43 * μ ≤ 1) :
    X * (12 * (48 * (Y : ℝ) ^ 4 * Q) + 100 * X *
      (Real.exp (X * (2 * g * b)) * Real.exp (-((Y : ℝ) ^ 4 / 4)))) ≤ 1 / 2 ∧
      X * (12 * ((Y : ℝ) ^ 39 * μ ^ 2)) ≤ 1 / 2 ∧ 2 * (X * (12 * (48 * (Y : ℝ) ^ 4 * Q))) ≤
        Real.exp (-(σ : ℝ)) ∧
      2 * (X * (12 * ((Y : ℝ) ^ 39 * μ ^ 2))) ≤ (Y : ℝ) ^ 43 * μ ∧
      4 * X * (100 * X * (Real.exp (X * (2 * g * b)) * Real.exp (-((Y : ℝ) ^ 4 / 4)))) ≤
        Real.exp (-(Y : ℝ)) := by
  have hY1 : (1000 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hXY' : (X : ℝ) ≤ Y := by exact_mod_cast hXY
  have a1 := pow_step hY 1 2 rfl
  have a2 := pow_step hY 2 3 rfl
  have a3 := pow_step hY 3 4 rfl
  rw [pow_one] at a1
  have p2 : (0 : ℝ) ≤ (Y : ℝ) ^ 2 := by positivity
  have hsmall : Real.exp (-(Y : ℝ)) ≤ 1 / 1000 := by
    have h1 := le_exp (Y : ℝ)
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hY1.trans h1)
  -- the error
  have herr : 4 * X * (100 * X * (Real.exp (X * (2 * g * b)) * Real.exp (-((Y : ℝ) ^ 4 / 4)))) ≤
    Real.exp (-(Y : ℝ)) := by
    have h1 : (X : ℝ) * (2 * g * b) ≤ 2 * (Y : ℝ) ^ 3 := by
      calc _ ≤ (Y : ℝ) * (2 * Y * Y) := by gcongr
        _ = _ := by ring
    calc _ ≤ 4 * (Y : ℝ) * (100 * Y * (Real.exp (2 * (Y : ℝ) ^ 3) * Real.exp (-((Y : ℝ) ^ 4 / 4)))) := by
            gcongr
      _ = (400 * (Y : ℝ) ^ 2) * Real.exp (2 * (Y : ℝ) ^ 3 + -((Y : ℝ) ^ 4 / 4)) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (400 * (Y : ℝ) ^ 2 + (2 * (Y : ℝ) ^ 3 + -((Y : ℝ) ^ 4 / 4))) := mul_exp_le
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  -- the weight
  have hw : 2 * (X * (12 * (48 * (Y : ℝ) ^ 4 * Q))) ≤ Real.exp (-(σ : ℝ)) := by
    refine le_trans ?_ hQ
    have h1 : 1152 * (Y : ℝ) ^ 5 ≤ (Y : ℝ) ^ 7 := by
      have h2 := pow_step hY 5 6 rfl
      have h3 := pow_step hY 6 7 rfl
      have h4 : (0 : ℝ) ≤ (Y : ℝ) ^ 5 := by positivity
      linarith
    calc _ ≤ 2 * ((Y : ℝ) * (12 * (48 * (Y : ℝ) ^ 4 * Q))) := by gcongr
      _ = 1152 * (Y : ℝ) ^ 5 * Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hQ0
  -- the count
  have hcount : 2 * (X * (12 * ((Y : ℝ) ^ 39 * μ ^ 2))) ≤ (Y : ℝ) ^ 42 * μ ^ 2 := by
    have h1 := pow_step hY 40 41 rfl
    have h2 := pow_step hY 41 42 rfl
    have h4 : (0 : ℝ) ≤ (Y : ℝ) ^ 40 := by positivity
    calc _ ≤ 2 * ((Y : ℝ) * (12 * ((Y : ℝ) ^ 39 * μ ^ 2))) := by gcongr
      _ = 24 * (Y : ℝ) ^ 40 * μ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hμ42 : 1000 * ((Y : ℝ) ^ 42 * μ) ≤ 1 := by
    refine le_trans ?_ hμY
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_step hY 42 43 rfl) hμ
  have hμ1 : μ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (Y : ℝ) ^ 43 := one_le_pow₀ (by linarith)
    nlinarith
  have hc2 : (Y : ℝ) ^ 42 * μ ^ 2 ≤ (Y : ℝ) ^ 42 * μ := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  have hc3 : (Y : ℝ) ^ 42 * μ ≤ (Y : ℝ) ^ 43 * μ := mul_le_mul_of_nonneg_right (pow_mono hY (by norm_num)) hμ
  have hσe : Real.exp (-(σ : ℝ)) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
    have h2 := two_le_exp_one
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (h2.trans (Real.exp_le_exp.mpr h1))
  refine ⟨?_, by linarith, hw, by linarith, herr⟩
  have e : X *
    (12 * (48 * (Y : ℝ) ^ 4 * Q) + 100 * X * (Real.exp (X * (2 * g * b)) * Real.exp (-((Y : ℝ) ^ 4 / 4)))) =
      (2 * (X * (12 * (48 * (Y : ℝ) ^ 4 * Q)))) / 2 + (4 * X * (100 * X * (Real.exp (X * (2 * g * b)) *
        Real.exp (-((Y : ℝ) ^ 4 / 4))))) / 4 := by ring
  rw [e]
  linarith

end Frame

section Blocks

open BlockFrame WordNumerics BranchVector

/-! ### Larger patches and weaker digit bounds -/

section Widen
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q ρ ρ' : ℕ}
  {A A' Λ μ P M δ : ℝ}

/-- A letter with weaker bounds. -/
def Letter.widen (hρ : ρ ≤ ρ') (hA : A ≤ A') (a : Letter 𝒳 pos q ρ A) : Letter 𝒳 pos q ρ' A' where
  op := a.op
  patch := a.patch
  diam := a.diam.mono hρ
  supp := a.supp
  loc := a.loc
  norm_le := a.norm_le
  digits u := (a.digits u).trans hA

theorem NearWords.widen (hρ : ρ ≤ ρ') (hA : A ≤ A') {f : 𝒳.Cfg → Op W q}
    (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) : NearWords 𝒳 pos ρ' A' Λ μ P M δ f := by
  obtain ⟨g, ⟨m, c, w, h1, h2, h3⟩, h4⟩ := h
  refine ⟨g, ⟨m, c, fun i => (w i).map (Letter.widen hρ hA), ?_, ?_, fun x => ?_⟩, h4⟩
  · simpa only [List.length_map] using h1
  · simpa only [List.length_map] using h2
  · rw [h3 x]
    refine sum_congr rfl fun i _ => congrArg _ ?_
    rw [Letter.prod, Letter.prod, List.map_map]
    rfl

end Widen

/-! ### The constants -/

/-- The rate of the growth of the letters. -/
def growthRate (r₀ : ℕ) (b κ : ℝ) : ℝ := 6 * ThermalBlocks.genConst * (b + 1) +
  2 * ThermalBlocks.genConst * (648 * r₀ * b * 1201 ^ 2) + κ + 1

/-- The inverse of the number of ranges in the margin per unit of length. -/
def marginConst (r₀ M : ℕ) : ℝ := 96000 * M * (r₀ + 1)

/-- The exponent that the Lieb–Robinson bound has to supply. -/
def lrExponent (r₀ M : ℕ) (b κ : ℝ) : ℝ := (2 * growthRate r₀ b κ + 200) * marginConst r₀ M

/-- The constant for the digit norms of the letters. -/
def digitRate (r₀ : ℕ) (b : ℝ) : ℝ := 300 * (b + 1) + 1 +
  3 * ThermalBlocks.genConst * (b + 1) * (2 + 2 * (2403 ^ 2 * GateBlocks.setsAt r₀))

/-- **The constant of the theorem on the long gates.** -/
def longConst (r₀ M : ℕ) (b κ : ℝ) : ℝ := 1000 + 60 * GateBlocks.setsAt r₀ + (b + 1) +
    ThermalBlocks.genConst +
  growthRate r₀ b κ + marginConst r₀ M + digitRate r₀ b +
    34 * meetCount r₀ * (b + 1) * marginConst r₀ M * Real.exp (1 + lrExponent r₀ M b κ)

theorem longConst_bounds (r₀ M : ℕ) {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) :
    1000 ≤ longConst r₀ M b κ ∧ 60 * (GateBlocks.setsAt r₀ : ℝ) ≤ longConst r₀ M b κ ∧ b + 1 ≤
      longConst r₀ M b κ ∧
      ThermalBlocks.genConst ≤ longConst r₀ M b κ ∧ growthRate r₀ b κ ≤ longConst r₀ M b κ ∧
      marginConst r₀ M ≤ longConst r₀ M b κ ∧ digitRate r₀ b ≤ longConst r₀ M b κ ∧
      34 * meetCount r₀ * (b + 1) * marginConst r₀ M * Real.exp (1 + lrExponent r₀ M b κ) ≤
        longConst r₀ M b κ := by
  have hg := ThermalBlocks.genConst_pos
  have h1 : 0 ≤ growthRate r₀ b κ := by unfold growthRate; positivity
  have h2 : 0 ≤ marginConst r₀ M := by unfold marginConst; positivity
  have h3 : 0 ≤ digitRate r₀ b := by unfold digitRate; positivity
  have h4 : 0 ≤ 34 * meetCount r₀ * (b + 1) * marginConst r₀ M * Real.exp (1 + lrExponent r₀ M b κ) := by
    positivity
  have h5 : (0 : ℝ) ≤ 60 * GateBlocks.setsAt r₀ := by positivity
  unfold longConst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The logarithm is small compared to the length. -/
theorem log_small {C E σ : ℝ} (hC : 1 ≤ C) (hE : 1 ≤ E) (h : C * (1 + Real.log E) ^ 2 ≤ σ) {D : ℝ}
    (hDC : D ≤ C) : D * (1 + Real.log E) ≤ σ := by
  have h1 := Real.log_nonneg hE
  have h2 : (1 + Real.log E) ≤ (1 + Real.log E) ^ 2 := by nlinarith
  calc D * (1 + Real.log E) ≤ C * (1 + Real.log E) ^ 2 := mul_le_mul hDC h2 (by linarith) (by linarith)
    _ ≤ σ := h

/-- The cut-off for the real times. -/
theorem exists_cutoff {E : ℕ} (hE : 1 ≤ E) : ∃ T : ℕ, (1 : ℝ) ≤ T ∧ (T : ℝ) ≤ 17 * (1 + Real.log E) ∧
    5 * (((E ^ 3 : ℕ) : ℝ)) ^ 5 ≤ Real.exp T := by
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have h1 := Real.log_nonneg hE'
  refine ⟨⌈16 * (1 + Real.log E)⌉₊, ?_, ?_, ?_⟩
  · exact le_trans (by linarith) (Nat.le_ceil _)
  · have := Nat.ceil_lt_add_one (a := 16 * (1 + Real.log E)) (by linarith)
    linarith
  · have e : (((E ^ 3 : ℕ) : ℝ)) ^ 5 = Real.exp (15 * Real.log E) := by
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
      push_cast; ring
    rw [e]
    refine mul_exp_le.trans (Real.exp_le_exp.mpr (le_trans ?_ (Nat.le_ceil _)))
    linarith

/-- The number of terms is at most the third power of the budget. -/
theorem countBound_le {r₀ s E : ℕ} (hs : s ≤ E) (hE : 1000 ≤ E) (h : 60 * GateBlocks.setsAt r₀ ≤ E) :
    countBound r₀ s ≤ E ^ 3 := by
  have h1 := GateBlocks.one_le_setsAt r₀
  have h2 : (6 * s + 1) ^ 2 ≤ (7 * E) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  unfold countBound
  calc (6 * s + 1) ^ 2 * GateBlocks.setsAt r₀ + 2 ≤ (7 * E) ^ 2 * GateBlocks.setsAt r₀ + E ^ 2 := by
        refine Nat.add_le_add (Nat.mul_le_mul_right _ h2) ?_
        nlinarith
    _ = E ^ 2 * (49 * GateBlocks.setsAt r₀ + 1) := by ring
    _ ≤ E ^ 2 * E := Nat.mul_le_mul_left _ (by omega)
    _ = E ^ 3 := by ring

/-- The number of ranges in the margin. -/
theorem margin_bounds {r₀ M ℓ σ k : ℕ} {b κ T lE : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hM : 0 < M) (hσ : 0 < σ)
    (hσℓ : σ ≤ M * ℓ) (hℓk : ℓ ≤ 24000 * (r₀ + 1) * (k + 3)) (hmσ : marginConst r₀ M ≤ σ)
    (hT : T ≤ 17 * (1 + lE)) (hlr : 34 * meetCount r₀ * (b + 1) * marginConst r₀ M *
      Real.exp (1 + lrExponent r₀ M b κ) * (1 + lE) ≤ σ) :
    0 < k ∧ (2 * growthRate r₀ b κ + 200) * σ ≤ k * (2 * lrExponent r₀ M b κ / 2) ∧
      2 * meetCount r₀ * (b + 1) * T / k ≤ Real.exp (-1 - 2 * lrExponent r₀ M b κ / 2) := by
  have hg := ThermalBlocks.genConst_pos
  have hgr : 0 ≤ growthRate r₀ b κ := by unfold growthRate; positivity
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hmc : 0 < marginConst r₀ M := by unfold marginConst; positivity
  -- the margin is proportional to the length
  have h1 : (σ : ℝ) ≤ marginConst r₀ M * k := by
    have h2 : (σ : ℝ) ≤ M * ℓ := by exact_mod_cast hσℓ
    have h3 : (ℓ : ℝ) ≤ 24000 * (r₀ + 1) * (k + 3) := by exact_mod_cast hℓk
    have h4 : (σ : ℝ) ≤ M * (24000 * (r₀ + 1) * (k + 3)) := h2.trans (mul_le_mul_of_nonneg_left h3 hM'.le)
    unfold marginConst at hmσ ⊢
    nlinarith
  have hk : (0 : ℝ) < k := by
    by_contra h
    have h5 : (k : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg k)
    rw [h5, mul_zero] at h1
    linarith
  refine ⟨by exact_mod_cast hk, ?_, ?_⟩
  · rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    unfold lrExponent
    calc _ ≤ (2 * growthRate r₀ b κ + 200) * (marginConst r₀ M * k) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = _ := by ring
  · rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), div_le_iff₀ hk]
    set Q := lrExponent r₀ M b κ with hQ
    have h2 : marginConst r₀ M * (34 * meetCount r₀ * (b + 1) * (1 + lE)) ≤
        marginConst r₀ M * (Real.exp (-1 - Q) * k) := by
      have e1 : Real.exp (-1 - Q) * Real.exp (1 + Q) = 1 := by rw [← Real.exp_add]; simp
      have h3 := mul_le_mul_of_nonneg_left (hlr.trans h1) (Real.exp_pos (-1 - Q)).le
      calc _ = Real.exp (-1 - Q) * Real.exp (1 + Q) *
              (marginConst r₀ M * (34 * meetCount r₀ * (b + 1) * (1 + lE))) := by
            rw [e1, one_mul]
        _ = Real.exp (-1 - Q) *
            (34 * meetCount r₀ * (b + 1) * marginConst r₀ M * Real.exp (1 + Q) * (1 + lE)) := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    have h4 := le_of_mul_le_mul_left h2 hmc
    calc 2 * meetCount r₀ * (b + 1) * T ≤ 2 * meetCount r₀ * (b + 1) * (17 * (1 + lE)) := by gcongr
      _ = 34 * meetCount r₀ * (b + 1) * (1 + lE) := by ring
      _ ≤ _ := h4

/-- The weight of a letter before all conjugations. -/
theorem letterGrowth_le {r₀ σ D : ℕ} {b ε κ Λ : ℝ} (hb : 0 ≤ b) (hε1 : ε ≤ 1) (hσ : 1 ≤ σ)
    (hD : D ≤ 1201 * σ) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Real.exp (κ * σ)) :
    baseSize b ε ThermalBlocks.genConst ^ 2 * (Real.exp (2 * ThermalBlocks.genConst *
      (648 * r₀ * b * (D : ℝ) ^ 2 / σ)) * Λ) ≤ Real.exp (growthRate r₀ b κ * σ) := by
  have hg := ThermalBlocks.genConst_pos
  set g := ThermalBlocks.genConst with hgdef
  have hσ' : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hD' : (D : ℝ) ≤ 1201 * σ := by exact_mod_cast hD
  have h1 : baseSize b ε g ^ 2 ≤ Real.exp (6 * g * (b + 1) * σ) := by
    unfold baseSize
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h2 : 6 * g * (b + 1) ≤ 6 * g * (b + 1) * σ := le_mul_of_one_le_right (by positivity) hσ'
    refine le_trans ?_ h2
    push_cast
    nlinarith
  have h2 : 2 * g * (648 * r₀ * b * (D : ℝ) ^ 2 / σ) ≤ 2 * g * (648 * r₀ * b * 1201 ^ 2) * σ := by
    have h3 : (D : ℝ) ^ 2 / σ ≤ 1201 ^ 2 * σ := by
      rw [div_le_iff₀ hσ0]
      calc (D : ℝ) ^ 2 ≤ (1201 * σ) ^ 2 := by gcongr
        _ = _ := by ring
    calc _ = 2 * g * (648 * r₀ * b * ((D : ℝ) ^ 2 / σ)) := by ring
      _ ≤ 2 * g * (648 * r₀ * b * (1201 ^ 2 * σ)) := by gcongr
      _ = _ := by ring
  calc _ ≤ Real.exp (6 * g * (b + 1) * σ) *
          (Real.exp (2 * g * (648 * r₀ * b * 1201 ^ 2) * σ) * Real.exp (κ * σ)) := by
        gcongr
    _ = Real.exp (6 * g * (b + 1) * σ + (2 * g * (648 * r₀ * b * 1201 ^ 2) * σ + κ * σ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        unfold growthRate
        nlinarith

/-- The digit norm of the letters. -/
theorem letterDigits_le {r₀ σ D X k : ℕ} {b ε T : ℝ} (hb : 0 ≤ b) (hε1 : ε ≤ 1) (hσ : 1 ≤ σ)
    (hD : D ≤ 1201 * σ) (hX : 1 ≤ X) (hT : 1 ≤ T) (hk : k ≤ σ) :
    300 * (b + 1) / resBound r₀ X k (b + 1) T * baseSize b ε ThermalBlocks.genConst ^ 2 *
      baseSize b ε ThermalBlocks.genConst ^ (2 * ((2 * D + 1) ^ 2 * GateBlocks.setsAt r₀)) ≤
        Real.exp (digitRate r₀ b * (σ : ℝ) ^ 2) := by
  have hg := ThermalBlocks.genConst_pos
  set g := ThermalBlocks.genConst with hgdef
  have hσ' : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hσ2 : (1 : ℝ) ≤ (σ : ℝ) ^ 2 := one_le_pow₀ hσ'
  have hη := resBound_pos (r₀ := r₀) (k := k) hX (by linarith : 1 ≤ b + 1) hT
  have h1 : 300 * (b + 1) / resBound r₀ X k (b + 1) T ≤
    Real.exp (300 * (b + 1) * (σ : ℝ) ^ 2 + (σ : ℝ) ^ 2) := by
    have h2 := inv_resBound_le (r₀ := r₀) hX (by linarith : 1 ≤ b + 1) hT hk
    calc _ = 300 * (b + 1) * (1 / resBound r₀ X k (b + 1) T) := by ring
      _ ≤ 300 * (b + 1) * Real.exp ((σ : ℝ) ^ 2) := by gcongr
      _ ≤ Real.exp (300 * (b + 1) + (σ : ℝ) ^ 2) := mul_exp_le
      _ ≤ _ := Real.exp_le_exp.mpr (by
          have : 300 * (b + 1) ≤ 300 * (b + 1) * (σ : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hσ2
          linarith)
  set m₃ := (2 * D + 1) ^ 2 * GateBlocks.setsAt r₀ with hm₃
  have hm : (m₃ : ℝ) ≤ 2403 ^ 2 * GateBlocks.setsAt r₀ * (σ : ℝ) ^ 2 := by
    have h2 : 2 * D + 1 ≤ 2403 * σ := by omega
    have h3 : m₃ ≤ (2403 * σ) ^ 2 * GateBlocks.setsAt r₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 2)
    calc (m₃ : ℝ) ≤ (2403 * (σ : ℝ)) ^ 2 * GateBlocks.setsAt r₀ := by exact_mod_cast h3
      _ = _ := by ring
  have hbase : baseSize b ε g ≤ Real.exp (3 * g * (b + 1)) := by
    unfold baseSize
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hbase0 : 0 ≤ baseSize b ε g := (Real.exp_pos _).le
  have h2 : baseSize b ε g ^ 2 * baseSize b ε g ^ (2 * m₃) ≤
      Real.exp (3 * g * (b + 1) * (2 + 2 * (2403 ^ 2 * GateBlocks.setsAt r₀)) * (σ : ℝ) ^ 2) := by
    rw [← pow_add]
    calc _ ≤ Real.exp (3 * g * (b + 1)) ^ (2 + 2 * m₃) := pow_le_pow_left₀ hbase0 hbase _
      _ = Real.exp (((2 + 2 * m₃ : ℕ) : ℝ) * (3 * g * (b + 1))) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have h3 : ((2 + 2 * m₃ : ℕ) : ℝ) ≤ (2 + 2 * (2403 ^ 2 * GateBlocks.setsAt r₀)) * (σ : ℝ) ^ 2 := by
            push_cast
            nlinarith
          calc _ ≤ (2 + 2 * (2403 ^ 2 * GateBlocks.setsAt r₀)) * (σ : ℝ) ^ 2 * (3 * g * (b + 1)) :=
                mul_le_mul_of_nonneg_right h3 (by positivity)
            _ = _ := by ring
  calc _ = 300 * (b + 1) / resBound r₀ X k (b + 1) T * (baseSize b ε g ^ 2 * baseSize b ε g ^ (2 * m₃)) := by
          ring
    _ ≤ Real.exp (300 * (b + 1) * (σ : ℝ) ^ 2 + (σ : ℝ) ^ 2) *
        Real.exp (3 * g * (b + 1) * (2 + 2 * (2403 ^ 2 * GateBlocks.setsAt r₀)) * (σ : ℝ) ^ 2) := by
        gcongr
    _ = _ := by rw [← Real.exp_add, digitRate]; congr 1; ring

/-! ### All numbers for one length -/

/-- The diameter of the patches of the letters in the word sums of the steps, for blocks of side `D`. -/
def longPatch (r₀ D : ℕ) : ℕ := r₀ + 192 * D + 2 * (r₀ + 96 * D)

/-- The weight of a letter before the conjugation with the later steps. -/
def longWeight (r₀ ρ σ : ℕ) (b Λ : ℝ) : ℝ :=
  Real.exp (2 * ThermalBlocks.genConst * (648 * r₀ * b * ((ρ + 2 * (600 * σ) : ℕ) : ℝ) ^ 2 / σ)) * Λ

/-- **The numbers for one length.** The length is `ℓ`, the side of its tiles is `σ`, and `X` bounds the
numbers of terms. The frame has `n` tiles per axis, the margin `w` and `km` ranges in the margin. The real
times are cut off at `T`, and all other numbers are at most `Y`. -/
structure LongNumbers (L r₀ ℓ σ X E n w km T Y : ℕ) (b ε Λ C : ℝ) : Prop where
  one_le_n : 1 ≤ n
  blocks : 2 * (r₀ + w) ≤ L / n
  near : r₀ + 48 * (L / n) ≤ ℓ / 100
  margin : km * r₀ ≤ w
  one_le_T : (1 : ℝ) ≤ T
  T_le : T ≤ Y
  T_large : 5 * (Y : ℝ) ^ 5 ≤ Real.exp T
  low : 64 * (T : ℝ) * (X * ε) ≤ 1
  Y_large : 1000 ≤ Y
  count : X ≤ Y
  b_le : b + 1 ≤ Y
  g_le : ThermalBlocks.genConst ≤ Y
  E_le : (E : ℝ) + 1 ≤ Y
  ε_le : ε ≤ 1
  patch : longPatch r₀ (L / n) + 2 * (600 * σ) ≤ 1201 * σ
  weight : baseSize b ε ThermalBlocks.genConst ^ 2 * longWeight r₀ (longPatch r₀ (L / n)) σ b Λ ≤ Real.exp Y
  small : (Y : ℝ) ^ 7 *
    ((baseSize b ε ThermalBlocks.genConst ^ 2 * longWeight r₀ (longPatch r₀ (L / n)) σ b Λ) ^ 2 *
    resBound r₀ X km (b + 1) T) ≤ Real.exp (-(σ : ℝ))
  digits : 300 * (b + 1) / resBound r₀ X km (b + 1) T * baseSize b ε ThermalBlocks.genConst ^ 2 *
    baseSize b ε ThermalBlocks.genConst ^ (2 * ((2 * (longPatch r₀ (L / n) + 2 * (600 * σ)) + 1) ^ 2 *
      GateBlocks.setsAt r₀)) ≤ Real.exp (C * (σ : ℝ) ^ 2)

/-- The frame for a length that is large compared to the constants. -/
theorem exists_long_frame {L r₀ M ℓ σ : ℕ} (hℓσ : ℓ ≤ σ) (hσℓ : σ < M * ℓ) (hℓL : ℓ ≤ L)
    (hm : marginConst r₀ M ≤ σ) : ∃ n w km : ℕ, 1 ≤ n ∧ 2 * (r₀ + w) ≤ L / n ∧ r₀ + 48 * (L / n) ≤ ℓ / 100 ∧
      longPatch r₀ (L / n) + 2 * (600 * σ) ≤ 1201 * σ ∧ km * r₀ ≤ w ∧ km ≤ σ ∧ ℓ ≤ 24000 * (r₀ + 1) *
        (km + 3) := by
  have hmarg : 96000 * M * (r₀ + 1) ≤ σ := by unfold marginConst at hm; exact_mod_cast hm
  have h48 : 48000 * (r₀ + 1) ≤ ℓ := by
    have h1 : M * (96000 * (r₀ + 1)) < M * ℓ := by
      calc M * (96000 * (r₀ + 1)) = 96000 * M * (r₀ + 1) := by ring
        _ ≤ σ := hmarg
        _ < _ := hσℓ
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    omega
  obtain ⟨n, w, km, h1, h2, h3, h4, h5, h6, h7⟩ := exists_frame h48 hℓL
  exact ⟨n, w, km, h1, h2, h3, by unfold longPatch; omega, h5, h6.trans hℓσ, h7⟩

/-- **The numbers exist** for every length above the logarithm of the budget `E`. -/
theorem exists_longNumbers {L r₀ M ℓ σ s E : ℕ} {b ε κ Λ : ℝ} (hb : 0 ≤ b) (hε0 : 0 ≤ ε) (hκ : 0 ≤ κ)
    (hM : 0 < M)
    (hσpos : 0 < σ) (hσs : σ ≤ s) (hs : s ≤ E) (hℓσ : ℓ ≤ σ) (hσℓ : σ < M * ℓ) (hℓL : ℓ ≤ L)
    (hr : longConst r₀ M b κ * (1 + Real.log E) ^ 2 ≤ σ) (hε : ε * (E : ℝ) ^ 10 ≤ 1) (hΛ1 : 1 ≤ Λ)
    (hΛ : Λ ≤ Real.exp (κ * σ)) : ∃ n w km T : ℕ,
      LongNumbers L r₀ ℓ σ (countBound r₀ s) E n w km T (E ^ 3) b ε Λ (longConst r₀ M b κ) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := longConst_bounds r₀ M hb hκ
  generalize longConst r₀ M b κ = C at *
  have hE1 : 1 ≤ E := hσpos.trans_le (hσs.trans hs)
  have hE1' : (1 : ℝ) ≤ E := by exact_mod_cast hE1
  have hlog := Real.log_nonneg hE1'
  have hσE' : (σ : ℝ) ≤ E := by exact_mod_cast hσs.trans hs
  have hCσ : C ≤ σ := le_trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))) hr
  have hCE : C ≤ E := hCσ.trans hσE'
  have hE1000 : 1000 ≤ E := by exact_mod_cast c1.trans hCE
  have hsmall : ∀ {D : ℝ}, D ≤ C → D * (1 + Real.log E) ≤ σ := fun hD => log_small (by linarith) hE1' hr hD
  have hEY : E + 1 ≤ E ^ 3 := by
    nlinarith [Nat.mul_le_mul hE1000 hE1000, Nat.mul_le_mul (Nat.mul_le_mul hE1000 hE1) hE1]
  obtain ⟨T, hT1, hT17, hT5⟩ := exists_cutoff hE1
  obtain ⟨n, w, km, f1, f2, f3, f4, f5, f6, f7⟩ := exists_long_frame (r₀ := r₀) hℓσ hσℓ hℓL (c6.trans hCσ)
  obtain ⟨hk0, hkexp, hz⟩ :=
    margin_bounds (b := b) (κ := κ) (T := T) (lE := Real.log E) hb hκ hM hσpos hσℓ.le f7
    (c6.trans hCσ) hT17 (hsmall c8)
  have hXY : countBound r₀ s ≤ E ^ 3 := countBound_le hs hE1000 (by exact_mod_cast c2.trans hCE)
  have hX1 : 1 ≤ countBound r₀ s := by unfold countBound; omega
  generalize countBound r₀ s = X at *
  have hYe : (((E ^ 3 : ℕ)) : ℝ) = (E : ℝ) ^ 3 := by push_cast; rfl
  have hlogY : 61 * Real.log ((E ^ 3 : ℕ) : ℝ) ≤ σ := by
    rw [hYe, Real.log_pow]
    have := hsmall (D := 183) (by linarith)
    push_cast
    linarith
  have hXE : (X : ℝ) ≤ (E : ℝ) ^ 3 := by rw [← hYe]; exact_mod_cast hXY
  have hCY : C ≤ ((E ^ 3 : ℕ) : ℝ) := hCE.trans (by exact_mod_cast (Nat.le_succ E).trans hEY)
  have hTE : (T : ℝ) ≤ E := hT17.trans ((hsmall (by linarith)).trans hσE')
  have hε1 : ε ≤ 1 := le_trans (le_mul_of_one_le_right hε0 (one_le_pow₀ hE1')) hε
  have hY : 1000 ≤ E ^ 3 := hE1000.trans ((Nat.le_succ E).trans hEY)
  have hTY : T ≤ E ^ 3 := by
    have h1 : T ≤ E := by exact_mod_cast hTE
    exact h1.trans ((Nat.le_succ E).trans hEY)
  have hgrow : baseSize b ε ThermalBlocks.genConst ^ 2 * longWeight r₀ (longPatch r₀ (L / n)) σ b Λ ≤
      Real.exp (growthRate r₀ b κ * σ) := letterGrowth_le hb hε1 hσpos f4 (by linarith) hΛ
  have hweight : 0 ≤ baseSize b ε ThermalBlocks.genConst ^ 2 * longWeight r₀ (longPatch r₀ (L / n)) σ b Λ :=
    by
    unfold longWeight
    have := (Real.exp_pos (ThermalBlocks.genConst * (3 * (b + ε)))).le
    unfold baseSize
    positivity
  refine ⟨n, w, km, T, ⟨f1, f2, f3, f5, hT1, hTY, hT5, ?_, hY, hXY, c3.trans hCY, c4.trans hCY,
    by exact_mod_cast hEY, hε1, f4, ?_, ?_, ?_⟩⟩
  · refine le_trans ?_ hε
    have h1 : (64 : ℝ) ≤ E := by linarith
    calc 64 * (T : ℝ) * (X * ε) ≤ (E : ℝ) * E * ((E : ℝ) ^ 3 * ε) := by gcongr
      _ = ε * (E : ℝ) ^ 5 := by ring
      _ ≤ ε * (E : ℝ) ^ 10 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE1' (by norm_num)) hε0
  · refine hgrow.trans (Real.exp_le_exp.mpr ?_)
    rw [hYe]
    calc growthRate r₀ b κ * σ ≤ (E : ℝ) * E :=
            mul_le_mul (c5.trans hCE) hσE' (Nat.cast_nonneg _) (by linarith)
      _ = (E : ℝ) ^ 2 := (sq _).symm
      _ ≤ (E : ℝ) ^ 3 := pow_le_pow_right₀ hE1' (by norm_num)
  · exact resBound_mul_le hY hXY (by linarith) (c3.trans hCY) hT1
      (by exact_mod_cast hTY) hk0 hweight hgrow hlogY
      hkexp hz
  · exact (letterDigits_le hb hε1 hσpos f4 hX1 hT1 f6).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right c7 (by positivity)))

section Final
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε κ : ℝ}

/-- The word sums of all steps for the numbers of `LongNumbers`. -/
theorem LongNumbers.exists_steps (H : InputHam 𝒳 q r₀ b ε) {ℓ σ X E n w km T Y : ℕ} {Λ C μ : ℝ}
    (hN : LongNumbers L r₀ ℓ σ X E n w km T Y b ε Λ C) (hX1 : 1 ≤ X) (hΛ1 : 1 ≤ Λ) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hμY : (Y : ℝ) ^ 40 * μ ≤ 1) :
    ∃ (m : ℕ) (τ : Fin m → ℝ) (c : Fin m → ℂ), StepWords H hN.one_le_n hN.blocks τ c Kernel.nuF X
      (longPatch r₀ (L / n))
        (300 * (b + 1) / resBound r₀ X km (b + 1) T * baseSize b ε ThermalBlocks.genConst ^ 2)
      (longWeight r₀ (longPatch r₀ (L / n)) σ b Λ) μ (48 * (Y : ℝ) ^ 4 *
        ((baseSize b ε ThermalBlocks.genConst ^ 2 * longWeight r₀ (longPatch r₀ (L / n)) σ b Λ) ^ 2 *
          resBound r₀ X km (b + 1) T)) ((Y : ℝ) ^ 39 * μ ^ 2) (Real.exp (-((Y : ℝ) ^ 4 / 4))) T
      (resBound r₀ X km (b + 1) T) ThermalBlocks.genConst := by
  have hb := H.b_nonneg
  have hgpos := ThermalBlocks.genConst_pos
  have hY1 : (1000 : ℝ) ≤ Y := by exact_mod_cast hN.Y_large
  have hηpos : 0 < resBound r₀ X km (b + 1) T := resBound_pos hX1 (by linarith) hN.one_le_T
  have hΛc1 : 1 ≤ longWeight r₀ (longPatch r₀ (L / n)) σ b Λ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hΛ1
  have hΛ₁1 : 1 ≤ baseSize b ε ThermalBlocks.genConst ^ 2 * longWeight r₀ (longPatch r₀ (L / n)) σ b Λ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_baseSize H hgpos.le)) hΛc1
  have hηΛ1 := hN.small.trans (Real.exp_le_one_iff.mpr (by linarith [(Nat.cast_nonneg σ : (0 : ℝ) ≤ σ)]))
  have hη1 : resBound r₀ X km (b + 1) T ≤ 1 := by
    refine le_trans ?_ hηΛ1
    have h1 : (1 : ℝ) ≤ (Y : ℝ) ^ 7 := one_le_pow₀ (by linarith)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h1)
    exact le_mul_of_one_le_left hηpos.le (one_le_pow₀ hΛ₁1)
  exact exists_stepWords H hN.one_le_n hN.blocks
    (ρ := r₀ + 192 * (L / n)) hN.Y_large hN.count hN.T_le hN.T_large
    (by linarith [hN.ε_le, hN.b_le]) hN.g_le (fun 𝒯 Z _ h𝒯 θ hθ => good_of_params H hN.one_le_n hN.blocks hX1
      (by linarith) (by linarith [hN.ε_le]) hN.one_le_T hN.margin hN.low 𝒯 Z h𝒯 hθ) hΛc1 rfl hN.weight hηΛ1 hμ
        hμ1 hμY
    hηpos le_rfl (by rw [div_mul_cancel₀ _ hηpos.ne']; linarith [hN.ε_le])
    (by rw [le_div_iff₀ hηpos]; linarith)

/-- **The blocks of corrections of long length as word sums.** Let `σ` be the side of the level `j₁`, and let
`E` be a bound for the side of the level `j + 1`. If `σ` is large compared to `(1 + log E)²`, every block of
corrections of the stage `j ≥ j₁` is one plus a word sum, up to the error `e^{-(E + 1)}`. The letters have
patches of diameter at most `1201 σ`, the coefficients have the total weight `e^{-σ}`, and the number of the
words is polynomial in `E`. -/
theorem longBlock_words (hκ : 0 ≤ κ) (H : InputHam 𝒳 q r₀ b ε) (G : Scales L r₀) {E j₁ j : ℕ} (hj₁ : j₁ ≤ j)
    (hj : j + 1 ≤ G.p) (hE : G.side (j + 1) ≤ E)
    (hr : longConst r₀ G.M b κ * (1 + Real.log E) ^ 2 ≤ G.side j₁) (hε : ε * (E : ℝ) ^ 10 ≤ 1) {Λ μ : ℝ}
    (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ Real.exp (κ * G.side j₁)) (hμ : 0 ≤ μ) (hμE : μ * (E : ℝ) ^ 130 ≤ 1)
    (k : ℕ × (ℕ × ℕ)) :
    NearWords 𝒳 (id : Site L → Site L) (1201 * G.side j₁)
      (Real.exp (longConst r₀ G.M b κ * (G.side j₁ : ℝ) ^ 2)) Λ μ
        (Real.exp (-(G.side j₁ : ℝ))) ((E : ℝ) ^ 130 * μ) (Real.exp (-((E : ℝ) + 1)))
        (fun x => (corrBlock H Kernel.nuF rapid_F hj x k).op - 1) ∧
      NearWords 𝒳 (id : Site L → Site L) (1201 * G.side j₁)
        (Real.exp (longConst r₀ G.M b κ * (G.side j₁ : ℝ) ^ 2)) Λ μ
        (Real.exp (-(G.side j₁ : ℝ))) ((E : ℝ) ^ 130 * μ) (Real.exp (-((E : ℝ) + 1)))
        (fun x => (corrBlock H Kernel.nuF rapid_F hj x k).inv - 1) := by
  have hb := H.b_nonneg
  have hj₁p : j₁ ≤ G.p := by omega
  have hσs : G.side j₁ ≤ G.side (j + 1) := G.side_mono (hj₁.trans (Nat.le_succ j))
  have hlen := G.len_le_side hj₁p
  have hE1 : 1 ≤ E := (G.side_pos j₁).trans_le (hσs.trans hE)
  have hE1' : (1 : ℝ) ≤ E := by exact_mod_cast hE1
  obtain ⟨n, w, km, T, hN⟩ := exists_longNumbers hb H.ε_nonneg hκ G.M_pos (G.side_pos j₁) hσs hE hlen
    (G.side_lt hj₁p) (hlen.trans (Nat.div_le_self L _)) hr hε hΛ1 hΛ
  have hX1 : 1 ≤ countBound r₀ (G.side (j + 1)) := by unfold countBound; omega
  -- the count of the words
  have hμY : ∀ i : ℕ, i ≤ 43 → (((E ^ 3 : ℕ)) : ℝ) ^ i * μ ≤ (E : ℝ) ^ 130 * μ := fun i hi => by
    push_cast
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1' (by omega)) hμ
  have hμE' : (E : ℝ) ^ 130 * μ ≤ 1 := by rwa [mul_comm]
  have hμ1 : μ ≤ 1 := le_trans (le_mul_of_one_le_left hμ (one_le_pow₀ hE1')) hμE'
  obtain ⟨m, τ, c, hs⟩ := hN.exists_steps H hX1 hΛ1 hμ hμ1 ((hμY 40 (by norm_num)).trans hμE')
  have hη0 : 0 ≤ resBound r₀ (countBound r₀ (G.side (j + 1))) km (b + 1) T :=
    (resBound_pos hX1 (by linarith) hN.one_le_T).le
  obtain ⟨f1, f2, f3, f4, f5⟩ :=
    final_numbers (σ := G.side j₁) hN.Y_large hN.count ThermalBlocks.genConst_pos.le
    hN.g_le hb (by linarith [hN.b_le]) (mul_nonneg (sq_nonneg _) hη0) hN.small (G.side_pos j₁) hμ
    ((hμY 43 le_rfl).trans hμE')
  have hbl := corrBlock_words H hN.one_le_n hN.blocks rapid_F hj₁ hj hN.near hs hΛ1 le_rfl hμ
    (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hη0)) (by positivity)
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) rfl f1 f2 k
  have hcount := f4.trans (hμY 43 le_rfl)
  have herr := f5.trans (Real.exp_le_exp.mpr (neg_le_neg hN.E_le))
  exact
    ⟨(hbl.1.widen hN.patch hN.digits).mono f3 hcount herr,
      (hbl.2.widen hN.patch hN.digits).mono f3 hcount herr⟩

end Final

end Blocks

section Gates

open BranchVector

/-! ### The gates on all spins -/

section Gates
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] (e : V ↪ W)

theorem extendGate_op_sub_one (g : Gate V q) : (extendGate e g).op - 1 = extendOp e (g.op - 1) := by
  rw [map_sub, map_one]; rfl

theorem extendGate_inv_sub_one (g : Gate V q) : (extendGate e g).inv - 1 = extendOp e (g.inv - 1) := by
  rw [map_sub, map_one]; rfl

end Gates

section Words
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q ρ : ℕ} [NeZero q] {A Λ μ P M δ : ℝ} {g : 𝒳.Cfg → Gate (Site L) q}

/-- **The gates on all spins as word sums.** -/
theorem NearWords.extendGate_op (h : NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ P M δ fun x => (g x).op - 1) :
    NearWords 𝒳 Spins.pos ρ A Λ μ P M δ fun x => (extendGate phys (g x)).op - 1 := by
  simp only [extendGate_op_sub_one]
  exact h.lift phys fun _ => rfl

theorem NearWords.extendGate_inv
    (h : NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ P M δ fun x => (g x).inv - 1) :
    NearWords 𝒳 Spins.pos ρ A Λ μ P M δ fun x => (extendGate phys (g x)).inv - 1 := by
  simp only [extendGate_inv_sub_one]
  exact h.lift phys fun _ => rfl

end Words

/-! ### The long gates -/

/-- **The long gates are one plus small word sums.** The families `F` have the values of the gates of the
stage `j`, lifted to all spins. The statement holds for the gates and for their inverses. -/
theorem longGate_words {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε₀ κ : ℝ} (hκ : 0 ≤ κ)
    (Hf : InputHam 𝒳 q r₀ b ε₀) (G : Scales L r₀) {E j₁ j : ℕ} (hj₁ : j₁ ≤ j) (hj : j + 1 ≤ G.p)
    (hE : G.side (j + 1) ≤ E) (hr : longConst r₀ G.M b κ * (1 + Real.log E) ^ 2 ≤ G.side j₁)
    (hε : ε₀ * (E : ℝ) ^ 10 ≤ 1) {Λ μ : ℝ} (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ Real.exp (κ * G.side j₁)) (hμ : 0 ≤ μ)
    (hμE : μ * (E : ℝ) ^ 130 ≤ 1) {d : ℕ} {A ε : ℝ} {F : List (List (GateFam 𝒳 Spins.pos q d A ε))}
    (hF : ∀ x, layersAt F x = liftLayers (G.lengthLayers (Hf.H x) j)) : ∀ l ∈ F, ∀ g ∈ l,
      NearWords 𝒳 Spins.pos (1201 * G.side j₁) (Real.exp (longConst r₀ G.M b κ * (G.side j₁ : ℝ) ^ 2)) Λ μ
          (Real.exp (-(G.side j₁ : ℝ))) ((E : ℝ) ^ 130 * μ) (Real.exp (-(E : ℝ)))
            (fun x => (g.gate x).op - 1) ∧
        NearWords 𝒳 Spins.pos (1201 * G.side j₁) (Real.exp (longConst r₀ G.M b κ * (G.side j₁ : ℝ) ^ 2)) Λ μ
          (Real.exp (-(G.side j₁ : ℝ))) ((E : ℝ) ^ 130 * μ) (Real.exp (-(E : ℝ)))
            (fun x => (g.gate x).inv - 1) := by
  intro l hl g hg
  haveI : Nonempty 𝒳.Cfg := ⟨(fun _ => false, fun _ => false)⟩
  -- the block of the gate does not depend on the input
  obtain ⟨k, hk⟩ :=
    exists_label₂ (fun (x : 𝒳.Cfg) k => extendGate phys (corrBlock Hf Kernel.nuF rapid_F hj x k).adj)
    (F.map fun l => l.map GateFam.gate) _ (fun x => by
      have h1 := hF x
      rw [liftLayers, lengthLayers_eq Hf hj x, List.map_map] at h1
      refine Eq.trans ?_ (h1.trans ?_)
      · rw [layersAt, List.map_map]
        refine List.map_congr_left fun l _ => ?_
        simp only [Function.comp_apply, gatesAt, List.map_map]
        rfl
      · refine List.map_congr_left fun l _ => ?_
        simp only [Function.comp_apply, List.map_map]
        rfl) _ (List.mem_map_of_mem hl) _ (List.mem_map_of_mem hg)
  obtain ⟨h1, h2⟩ := longBlock_words hκ Hf G hj₁ hj hE hr hε hΛ1 hΛ hμ hμE k
  have herr : Real.exp (-((E : ℝ) + 1)) ≤ Real.exp (-(E : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  constructor
  · have h3 : NearWords 𝒳 (id : Site L → Site L) (1201 * G.side j₁)
        (Real.exp (longConst r₀ G.M b κ * (G.side j₁ : ℝ) ^ 2)) Λ μ (Real.exp (-(G.side j₁ : ℝ)))
          ((E : ℝ) ^ 130 * μ)
        (Real.exp (-((E : ℝ) + 1))) fun x => (corrBlock Hf Kernel.nuF rapid_F hj x k).adj.op - 1 :=
      h1.adj.congr fun x => by rw [conjTranspose_sub, conjTranspose_one]; rfl
    exact (h3.extendGate_op.mono le_rfl le_rfl herr).congr fun x => by rw [hk x]
  · have h3 : NearWords 𝒳 (id : Site L → Site L) (1201 * G.side j₁)
        (Real.exp (longConst r₀ G.M b κ * (G.side j₁ : ℝ) ^ 2)) Λ μ (Real.exp (-(G.side j₁ : ℝ)))
          ((E : ℝ) ^ 130 * μ)
        (Real.exp (-((E : ℝ) + 1))) fun x => (corrBlock Hf Kernel.nuF rapid_F hj x k).adj.inv - 1 :=
      h2.adj.congr fun x => by rw [conjTranspose_sub, conjTranspose_one]; rfl
    exact (h3.extendGate_inv.mono le_rfl le_rfl herr).congr fun x => by rw [hk x]

/-- **The theorem on the long gates** in the form in which the assembly uses it. -/
theorem longGateWords (r₀ M : ℕ) {b κ : ℝ} (hκ : 0 ≤ κ) : LongGateWords r₀ M b κ (longConst r₀ M b κ) := by
  intro L _ 𝒳 ε₀ Hf G hM E j₁ j Λ μ hj₁ hj hE hr hε hΛ1 hΛ hμ hμE d A ε F hF l hl g hg
  subst hM
  exact (longGate_words hκ Hf G hj₁ hj hE hr hε hΛ1 hΛ hμ.le hμE hF l hl g hg).1

/-- For every weight rate `κ` there is a constant for the theorem on the long gates. -/
theorem exists_longGateWords (r₀ M : ℕ) {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 1 ≤ C ∧ LongGateWords r₀ M b κ C :=
  ⟨longConst r₀ M b κ, by linarith [(longConst_bounds r₀ M hb hκ).1], longGateWords r₀ M hκ⟩

end Gates

end LocalExpectations
