import GibbsDepth.SparseCircuits
import GibbsDepth.LocalProjection

/-!
# The kernel projection as a sum of words (Section 2 of the plan)

Let `F = gprod l` be close to the identity, let `P = letterProj J w` and `h = F† F - 1`. Then the projection onto the
common kernel of the rows of `l` at the sites `J` is

  `rowProj (gateRow l w) J = F (∑_j (-P h)^j) P F†`   (`rowProj_eq_neumann`).

Only `F` and `F†` occur, no inverses of gates. `norm_rowProj_sub_le` bounds the error if `F` is replaced by an approximation
and the series is truncated.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### The Neumann series -/

namespace Neumann
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {x y : Op V q}

/-- The Neumann series `∑ x ^ j = (1 - x)⁻¹`. -/
def neumann (x : Op V q) : Op V q := ∑' j : ℕ, x ^ j

theorem neumann_mul (hx : ‖x‖ < 1) : neumann x * (1 - x) = 1 := geom_series_mul_neg x hx

theorem mul_neumann (hx : ‖x‖ < 1) : (1 - x) * neumann x = 1 := mul_neg_geom_series x hx

theorem norm_neumann_le (hx : ‖x‖ < 1) : ‖neumann x‖ ≤ (1 - ‖x‖)⁻¹ := by
  refine (tsum_geometric_le_of_norm_lt_one x hx).trans ?_
  linarith [GateCalculus.norm_one_le (V := V) (q := q)]

theorem geom_sum_mul (J : ℕ) : (∑ j ∈ range J, x ^ j) * (1 - x) = 1 - x ^ J := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, Matrix.add_mul, ih, pow_succ, Matrix.mul_sub, Matrix.mul_one]; abel

theorem mul_geom_sum (J : ℕ) : (1 - x) * ∑ j ∈ range J, x ^ j = 1 - x ^ J := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, Matrix.mul_add, ih, pow_succ', Matrix.sub_mul, Matrix.one_mul]; abel

/-- The remainder of the series after `J` terms. -/
theorem neumann_sub_sum (hx : ‖x‖ < 1) (J : ℕ) : neumann x - ∑ j ∈ range J, x ^ j = neumann x * x ^ J := by
  calc neumann x - ∑ j ∈ range J, x ^ j = neumann x - neumann x * ((1 - x) * ∑ j ∈ range J, x ^ j) := by
        rw [← Matrix.mul_assoc, neumann_mul hx, Matrix.one_mul]
    _ = neumann x * x ^ J := by rw [mul_geom_sum, Matrix.mul_sub, Matrix.mul_one]; abel

/-- The resolvent identity. -/
theorem neumann_sub_neumann (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    neumann x - neumann y = neumann x * (x - y) * neumann y := by
  calc neumann x - neumann y = neumann x * ((1 - y) * neumann y) - (neumann x * (1 - x)) * neumann y := by
        rw [mul_neumann hy, neumann_mul hx, Matrix.mul_one, Matrix.one_mul]
    _ = neumann x * (x - y) * neumann y := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]; abel

end Neumann

open Neumann

/-! ### The formula -/

section Formula
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The test of the letters of `w` on `J` is the common kernel of the projections onto the wrong letters. -/
theorem letterProj_mulVec_eq_self_iff (w : Word V q) (J : Finset V) (u : Word V q → ℂ) :
    letterProj J w *ᵥ u = u ↔ ∀ i ∈ J, wrongLetter w i *ᵥ u = 0 := by
  constructor
  · intro h i hi
    funext v
    rw [← h, mulVec_mulVec, wrongLetter, letterProj, diagonal_mul_diagonal, mulVec_diagonal, Pi.zero_apply]
    by_cases hv : AgreeOn J v w
    · rw [if_pos (hv i hi), zero_mul, zero_mul]
    · rw [if_neg hv, mul_zero, zero_mul]
  · intro h
    funext v
    rw [letterProj, mulVec_diagonal]
    by_cases hv : AgreeOn J v w
    · rw [if_pos hv, one_mul]
    · rw [if_neg hv, zero_mul]
      obtain ⟨i, hi, hvi⟩ : ∃ i ∈ J, v i ≠ w i := by
        by_contra h'
        push Not at h'
        exact hv h'
      have := congrFun (h i hi) v
      rwa [wrongLetter, mulVec_diagonal, if_neg hvi, one_mul, Pi.zero_apply, eq_comm] at this

/-- The algebra behind the formula: `F G F†` is the projection onto the range of `F P`. -/
theorem isProj_conj_range {F Fi P h G : Op V q} (hFi : F * Fi = 1) (hiF : Fi * F = 1) (hP : IsProj P)
    (hFF : Fᴴ * F = 1 + h) (hGh : Gᴴ = G) (hPG : P * G = G) (hGK : G * (1 + h) * P = P) :
    IsProj (F * G * Fᴴ) ∧ ∀ v, (F * G * Fᴴ) *ᵥ v = v ↔ P *ᵥ (Fi *ᵥ v) = Fi *ᵥ v := by
  refine ⟨⟨?_, ?_⟩, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · calc F * G * Fᴴ * (F * G * Fᴴ) = F * (G * (Fᴴ * F) * (P * G)) * Fᴴ := by
          rw [hPG]; simp only [Matrix.mul_assoc]
      _ = F * (G * (1 + h) * P * G) * Fᴴ := by rw [hFF]; simp only [Matrix.mul_assoc]
      _ = F * G * Fᴴ := by rw [hGK, hPG]
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hGh, Matrix.mul_assoc]
  · have h1 : Fi *ᵥ v = (G * Fᴴ) *ᵥ v := by
      conv_lhs => rw [← hv]
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hiF, Matrix.one_mul]
    rw [h1, mulVec_mulVec, ← Matrix.mul_assoc, hPG]
  · have hvu : v = F *ᵥ (Fi *ᵥ v) := by rw [mulVec_mulVec, hFi, one_mulVec]
    have h2 : (G * (Fᴴ * F)) *ᵥ (Fi *ᵥ v) = Fi *ᵥ v := by
      calc (G * (Fᴴ * F)) *ᵥ (Fi *ᵥ v) = (G * (1 + h) * P) *ᵥ (Fi *ᵥ v) := by
            rw [hFF]
            conv_lhs => rw [← hv]
            rw [mulVec_mulVec]
        _ = Fi *ᵥ v := by rw [hGK, hv]
    calc (F * G * Fᴴ) *ᵥ v = F *ᵥ ((G * (Fᴴ * F)) *ᵥ (Fi *ᵥ v)) := by
          conv_lhs => rw [hvu]
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = v := by rw [h2, ← hvu]

/-- **The kernel projection as a Neumann series.** With `F = gprod l`, `P = letterProj J w` and `h = F† F - 1`, if
`‖h‖ < 1`, the projection onto the common kernel of the rows at `J` is `F (∑_j (-P h)^j) P F†`. -/
theorem rowProj_eq_neumann (l : List (Gate V q)) (w : Word V q) (J : Finset V)
    (hh : ‖(gprod l)ᴴ * gprod l - 1‖ < 1) :
    rowProj (gateRow l w) J = gprod l * (neumann (-(letterProj J w * ((gprod l)ᴴ * gprod l - 1))) *
      letterProj J w) * (gprod l)ᴴ := by
  have hP := letterProj_isProj J w
  generalize hPdef : letterProj J w = P at hP ⊢
  have hP1 : ‖P‖ ≤ 1 := hP.norm_le_one
  have hH : ((gprod l)ᴴ * gprod l - 1)ᴴ = (gprod l)ᴴ * gprod l - 1 := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one]
  have hFF : (gprod l)ᴴ * gprod l = 1 + ((gprod l)ᴴ * gprod l - 1) := by abel
  generalize (gprod l)ᴴ * gprod l - 1 = h at hh hH hFF ⊢
  have hx : ‖-(P * h)‖ < 1 := by
    rw [norm_neg]; exact lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP1)) hh
  have hy : ‖-(h * P)‖ < 1 := by
    rw [norm_neg]; exact lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP1)) hh
  have hPP : P * P = P := hP.sq
  have e1 : (1 - -(P * h)) * P = P * (1 - -(h * P)) := by
    simp only [sub_neg_eq_add, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hNP : neumann (-(P * h)) * P = P * neumann (-(h * P)) := by
    calc neumann (-(P * h)) * P = neumann (-(P * h)) * ((1 - -(P * h)) * P * neumann (-(h * P))) := by
          rw [e1, Matrix.mul_assoc, mul_neumann hy, Matrix.mul_one]
      _ = (neumann (-(P * h)) * (1 - -(P * h))) * P * neumann (-(h * P)) := by simp only [Matrix.mul_assoc]
      _ = P * neumann (-(h * P)) := by rw [neumann_mul hx, Matrix.one_mul]
  have hM : (neumann (-(h * P)))ᴴ = neumann (-(P * h)) := by
    have e2 : (1 - -(h * P))ᴴ = 1 - -(P * h) := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_neg, conjTranspose_mul, hH, hP.adj]
    have e3 : (1 - -(P * h)) * (neumann (-(h * P)))ᴴ = 1 := by
      rw [← e2, ← conjTranspose_mul, neumann_mul hy, conjTranspose_one]
    calc (neumann (-(h * P)))ᴴ = (neumann (-(P * h)) * (1 - -(P * h))) * (neumann (-(h * P)))ᴴ := by
          rw [neumann_mul hx, Matrix.one_mul]
      _ = neumann (-(P * h)) := by rw [Matrix.mul_assoc, e3, Matrix.mul_one]
  have hGh : (neumann (-(P * h)) * P)ᴴ = neumann (-(P * h)) * P := by
    rw [hNP, conjTranspose_mul, hM, hP.adj, hNP]
  have hPG : P * (neumann (-(P * h)) * P) = neumann (-(P * h)) * P := by
    rw [hNP, ← Matrix.mul_assoc, hPP]
  have hGK : neumann (-(P * h)) * P * (1 + h) * P = P := by
    calc neumann (-(P * h)) * P * (1 + h) * P = neumann (-(P * h)) * ((1 - -(P * h)) * P) := by
          simp only [sub_neg_eq_add, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc, hPP]
      _ = P := by rw [← Matrix.mul_assoc, neumann_mul hx, Matrix.one_mul]
  obtain ⟨hproj, hrange⟩ := isProj_conj_range (gprod_mul_ginv l) (ginv_mul_gprod l) hP hFF hGh hPG hGK
  refine (IsProj.eq_of_range (rowProj_isProj _ J) hproj fun v => ?_)
  rw [rowProj_gateRow_mulVec_eq_self_iff, hrange, ← hPdef, letterProj_mulVec_eq_self_iff]

end Formula

/-! ### Approximations -/

section Approx
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem norm_conjTranspose_le' (A : Op V q) : ‖Aᴴ‖ ≤ ‖A‖ := (Matrix.l2_opNorm_conjTranspose A).le

theorem norm_le_one_add {A : Op V q} {η : ℝ} (h : ‖A - 1‖ ≤ η) : ‖A‖ ≤ 1 + η := by
  have h1 : ‖A‖ ≤ ‖A - 1‖ + ‖(1 : Op V q)‖ := by
    have := norm_add_le (A - 1) (1 : Op V q)
    rwa [sub_add_cancel] at this
  linarith [GateCalculus.norm_one_le (V := V) (q := q)]

theorem norm_star_mul_sub_one_le {F : Op V q} {η : ℝ} (h : ‖F - 1‖ ≤ η) (hη : 0 ≤ η) :
    ‖Fᴴ * F - 1‖ ≤ η * (2 + η) := by
  have e : Fᴴ * F - 1 = Fᴴ * (F - 1) + (F - 1)ᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, conjTranspose_sub, conjTranspose_one, sub_add_sub_cancel]
  have h1 : ‖Fᴴ‖ ≤ 1 + η := (norm_conjTranspose_le' F).trans (norm_le_one_add h)
  have h2 : ‖(F - 1)ᴴ‖ ≤ η := (norm_conjTranspose_le' _).trans h
  have h3 : ‖Fᴴ * (F - 1)‖ ≤ (1 + η) * η := (norm_mul_le _ _).trans (mul_le_mul h1 h (norm_nonneg _) (by linarith))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  nlinarith

theorem norm_star_mul_sub_star_mul_le {F F' : Op V q} {a δ : ℝ} (hF : ‖F‖ ≤ a) (hF' : ‖F'‖ ≤ a)
    (h : ‖F' - F‖ ≤ δ) : ‖F'ᴴ * F' - Fᴴ * F‖ ≤ 2 * a * δ := by
  have e : F'ᴴ * F' - Fᴴ * F = F'ᴴ * (F' - F) + (F' - F)ᴴ * F := by
    rw [Matrix.mul_sub, conjTranspose_sub, Matrix.sub_mul, sub_add_sub_cancel]
  rw [e]
  have h1 : ‖F'ᴴ‖ ≤ a := (norm_conjTranspose_le' F').trans hF'
  have h2 : ‖(F' - F)ᴴ‖ ≤ δ := (norm_conjTranspose_le' _).trans h
  have ha : 0 ≤ a := (norm_nonneg _).trans hF
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h
  have h3 : ‖F'ᴴ * (F' - F)‖ ≤ a * δ := (norm_mul_le _ _).trans (mul_le_mul h1 h (norm_nonneg _) ha)
  have h4 : ‖(F' - F)ᴴ * F‖ ≤ δ * a := (norm_mul_le _ _).trans (mul_le_mul h2 hF (norm_nonneg _) hδ)
  refine (norm_add_le _ _).trans ?_
  nlinarith

theorem norm_mul3_le (A B C : Op V q) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- **The error of the approximate projection.** Let `F = gprod l` with `‖F - 1‖ ≤ 1/10`, and let `F'` be within
`δ ≤ 1/10` of `F`. With `h' = F'† F' - 1`, the operator `F' (∑_{j < n} (-P h')^j) P F'†` is within `20 δ + 4 (1/2)^n`
of the projection onto the common kernel of the rows at `J`. -/
theorem norm_rowProj_sub_le (l : List (Gate V q)) (w : Word V q) (J : Finset V) {F' : Op V q} {δ : ℝ}
    (hF : ‖gprod l - 1‖ ≤ 1 / 10) (hF' : ‖F' - gprod l‖ ≤ δ) (hδ : δ ≤ 1 / 10) (n : ℕ) :
    ‖rowProj (gateRow l w) J - F' * ((∑ j ∈ range n, (-(letterProj J w * (F'ᴴ * F' - 1))) ^ j) *
      letterProj J w) * F'ᴴ‖ ≤ 20 * δ + 4 * (1 / 2) ^ n := by
  have hP1 : ‖letterProj J w‖ ≤ 1 := (letterProj_isProj J w).norm_le_one
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hF'
  have hF1 : ‖gprod l‖ ≤ 11 / 10 := by linarith [norm_le_one_add hF]
  have hF'1 : ‖F' - 1‖ ≤ 1 / 5 := by
    have := norm_add_le (F' - gprod l) (gprod l - 1)
    rw [sub_add_sub_cancel] at this
    linarith
  have hF'2 : ‖F'‖ ≤ 6 / 5 := by linarith [norm_le_one_add hF'1]
  have hh : ‖(gprod l)ᴴ * gprod l - 1‖ ≤ 1 / 4 := (norm_star_mul_sub_one_le hF (by norm_num)).trans (by norm_num)
  have hh' : ‖F'ᴴ * F' - 1‖ ≤ 1 / 2 := (norm_star_mul_sub_one_le hF'1 (by norm_num)).trans (by norm_num)
  have hdh : ‖(F'ᴴ * F' - 1) - ((gprod l)ᴴ * gprod l - 1)‖ ≤ 3 * δ := by
    rw [sub_sub_sub_cancel_right]
    refine (norm_star_mul_sub_star_mul_le (a := 6 / 5) (by linarith) hF'2 hF').trans ?_
    linarith
  rw [rowProj_eq_neumann l w J (by linarith)]
  generalize letterProj J w = P at hP1 ⊢
  generalize gprod l = F at hF hF' hF1 hh hdh ⊢
  generalize hxdef : -(P * (Fᴴ * F - 1)) = x
  generalize hx'def : -(P * (F'ᴴ * F' - 1)) = x'
  have hx : ‖x‖ ≤ 1 / 4 := by
    rw [← hxdef, norm_neg]; exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP1).trans hh)
  have hx' : ‖x'‖ ≤ 1 / 2 := by
    rw [← hx'def, norm_neg]; exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP1).trans hh')
  have hxx : ‖x - x'‖ ≤ 3 * δ := by
    have e : x - x' = P * ((F'ᴴ * F' - 1) - (Fᴴ * F - 1)) := by
      rw [← hxdef, ← hx'def, neg_sub_neg, ← Matrix.mul_sub]
    rw [e]; exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP1).trans hdh)
  have hN : ‖neumann x‖ ≤ 4 / 3 := (norm_neumann_le (by linarith)).trans (by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  have hN' : ‖neumann x'‖ ≤ 2 := (norm_neumann_le (by linarith)).trans (by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  have hpow : ‖x' ^ n‖ ≤ (1 / 2) ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using GateCalculus.norm_one_le (V := V) (q := q)
    · exact (norm_pow_le' x' hn).trans (pow_le_pow_left₀ (norm_nonneg _) hx' n)
  -- the truncated series
  have hS : neumann x - ∑ j ∈ range n, x' ^ j = neumann x * (x - x') * neumann x' + neumann x' * x' ^ n := by
    rw [← neumann_sub_sum (by linarith) n, ← neumann_sub_neumann (by linarith) (by linarith)]; abel
  have hS1 : ‖neumann x - ∑ j ∈ range n, x' ^ j‖ ≤ 8 * δ + 2 * (1 / 2) ^ n := by
    rw [hS]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖neumann x * (x - x') * neumann x'‖ ≤ 4 / 3 * (3 * δ) * 2 :=
      (norm_mul3_le _ _ _).trans (mul_le_mul (mul_le_mul hN hxx (norm_nonneg _) (by norm_num)) hN' (norm_nonneg _)
        (by positivity))
    have h2 : ‖neumann x' * x' ^ n‖ ≤ 2 * (1 / 2) ^ n :=
      (norm_mul_le _ _).trans (mul_le_mul hN' hpow (norm_nonneg _) (by norm_num))
    linarith
  have hS2 : ‖∑ j ∈ range n, x' ^ j‖ ≤ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ j, ‖x' ^ j‖ ≤ (1 / 2) ^ j := fun j => by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using GateCalculus.norm_one_le (V := V) (q := q)
      · exact (norm_pow_le' x' hj).trans (pow_le_pow_left₀ (norm_nonneg _) hx' j)
    refine (sum_le_sum fun j _ => h3 j).trans ?_
    have := sum_geometric_two_le n
    linarith
  set S := ∑ j ∈ range n, x' ^ j
  have e : F * (neumann x * P) * Fᴴ - F' * (S * P) * F'ᴴ =
      (F - F') * (neumann x * P) * Fᴴ + F' * ((neumann x - S) * P) * Fᴴ + F' * (S * P) * (Fᴴ - F'ᴴ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  have hFF : ‖F - F'‖ ≤ δ := by rw [norm_sub_rev]; exact hF'
  have hFs : ‖Fᴴ‖ ≤ 11 / 10 := (norm_conjTranspose_le' F).trans hF1
  have hFs' : ‖Fᴴ - F'ᴴ‖ ≤ δ := by rw [← conjTranspose_sub]; exact (norm_conjTranspose_le' _).trans hFF
  have k1 : ‖(F - F') * (neumann x * P) * Fᴴ‖ ≤ δ * (4 / 3) * (11 / 10) :=
    (norm_mul3_le _ _ _).trans (mul_le_mul (mul_le_mul hFF ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hP1 |>.trans hN)) (norm_nonneg _) hδ0) hFs (norm_nonneg _) (by positivity))
  have k2 : ‖F' * ((neumann x - S) * P) * Fᴴ‖ ≤ 6 / 5 * (8 * δ + 2 * (1 / 2) ^ n) * (11 / 10) :=
    (norm_mul3_le _ _ _).trans (mul_le_mul (mul_le_mul hF'2 ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hP1 |>.trans hS1)) (norm_nonneg _) (by norm_num)) hFs (norm_nonneg _)
      (by positivity))
  have k3 : ‖F' * (S * P) * (Fᴴ - F'ᴴ)‖ ≤ 6 / 5 * 2 * δ :=
    (norm_mul3_le _ _ _).trans (mul_le_mul (mul_le_mul hF'2 ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hP1 |>.trans hS2)) (norm_nonneg _) (by norm_num)) hFs' (norm_nonneg _)
      (by positivity))
  have k4 := norm_add₃_le (a := (F - F') * (neumann x * P) * Fᴴ) (b := F' * ((neumann x - S) * P) * Fᴴ)
    (c := F' * (S * P) * (Fᴴ - F'ᴴ))
  have k5 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith
end Approx

end GibbsDepth
