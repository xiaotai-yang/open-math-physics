import GibbsDepth.LinkedAmplitude
import GibbsDepth.MeshAmplitude

/-!
# Tools for the second pass (Proposition 10 at the corridors)

These are the technical parts of `CorridorLinked.lean`. All names are in the namespace `CorridorLinked`. Let
`s` be the size of the cells, `m` the pitch of the mesh, `r` the radius of the rings, `D` the width of the
bands around the disks and `D₁` the width of the bands along the edges.

**Scalars.** The condition on the lengths is `log m ≤ s ^ (1 / 8)`, and the time in Proposition 10 is
`s ^ (1 / 4)`.
* `pow_mul_exp_le`: every power of `m` times `e^{-s ^ (1 / 4)}` is at most `e^{-s ^ (1 / 5)}`.
  `inv_pow_ge`: the latter is smaller than every power of `m`.
* `linkedErr_le_pow`, `tail_le`, `quiet_le`, `cost_le`, `band_le`: the numbers in Proposition 10, in terms of
  powers of `m`.
* `entropy_ge`, `insertion_small`: the entropy of the middle of a corridor is larger than all costs.

**Sites and operators.**
* `card_band_le`: the bands of an edge have at most `9 m D₁` sites.
* `strength_kop_le`, `sum_kop_le`: the operators at one site have total norm at most `b + cap`, because at
  most one field acts at a site. `strength_midCorr_le`: in the middle of a corridor there are no fields.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth
open Schedule Assembly

namespace CorridorLinked

/-! ### Scalars -/

section Roots
variable {s : ℝ}

/-- The roots of `s = e^x`: the root `e^{x / 4}` is much larger than `e^{x / 5}` and `e^{x / 8}`. -/
theorem exp_quarter {P x : ℝ} (hP : 0 ≤ P) (hx : 20 * P ≤ x) :
    P * Real.exp (x / 8) + Real.exp (x / 5) ≤ Real.exp (x / 4) := by
  have hx₀ : 0 ≤ x := by linarith
  have h₁ : Real.exp (x / 8) ≤ Real.exp (x / 5) := Real.exp_le_exp.mpr (by linarith)
  have h₂ : P + 1 ≤ Real.exp (x / 20) := by have := Real.add_one_le_exp (x / 20); linarith
  have e : Real.exp (x / 4) = Real.exp (x / 5) * Real.exp (x / 20) := by
    rw [← Real.exp_add]; congr 1; ring
  have h₃ := mul_le_mul_of_nonneg_left h₁ hP
  have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (x / 5)).le
  rw [e]
  linarith

/-- The roots of `s` as exponentials. -/
theorem rpow_eq_exp (hs : 0 < s) (a : ℝ) : s ^ a = Real.exp (a * Real.log s) := by
  rw [Real.rpow_def_of_pos hs, mul_comm]

/-- **Powers of the pitch** are small compared with `e^{s ^ (1 / 4)}`. The constant depends only on the
exponent. -/
theorem pow_mul_exp_le {P : ℕ} {m : ℝ} (hs : 0 < s) (hm : 0 < m) (hP : 20 * P ≤ Real.log s)
    (hlm : Real.log m ≤ s ^ (1 / 8 : ℝ)) :
    m ^ P * Real.exp (-(s ^ (1 / 4 : ℝ))) ≤ Real.exp (-(s ^ (1 / 5 : ℝ))) := by
  have e₁ : s ^ (1 / 4 : ℝ) = Real.exp (Real.log s / 4) := by rw [rpow_eq_exp hs]; congr 1; ring
  have e₂ : s ^ (1 / 5 : ℝ) = Real.exp (Real.log s / 5) := by rw [rpow_eq_exp hs]; congr 1; ring
  have e₃ : s ^ (1 / 8 : ℝ) = Real.exp (Real.log s / 8) := by rw [rpow_eq_exp hs]; congr 1; ring
  have e₄ : m ^ P = Real.exp (P * Real.log m) := by rw [Real.exp_nat_mul, Real.exp_log hm]
  have h₁ := exp_quarter (Nat.cast_nonneg P) hP
  rw [e₃] at hlm
  have h₂ : (P : ℝ) * Real.log m ≤ P * Real.exp (Real.log s / 8) :=
    mul_le_mul_of_nonneg_left hlm (Nat.cast_nonneg _)
  rw [e₁, e₂, e₄, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **The error `e^{-s ^ (1 / 5)}` is smaller than every power of the pitch.** -/
theorem inv_pow_ge {a : ℕ} {m : ℝ} (hs : 0 < s) (hm : 1 ≤ m) (ha : 20 * a ≤ Real.log s)
    (hlm : Real.log m ≤ s ^ (1 / 8 : ℝ)) : Real.exp (-(s ^ (1 / 5 : ℝ))) ≤ (m ^ a)⁻¹ := by
  have e₂ : s ^ (1 / 5 : ℝ) = Real.exp (3 * Real.log s / 40) * Real.exp (Real.log s / 8) := by
    rw [rpow_eq_exp hs, ← Real.exp_add]; congr 1; ring
  have e₃ : s ^ (1 / 8 : ℝ) = Real.exp (Real.log s / 8) := by rw [rpow_eq_exp hs]; congr 1; ring
  have e₄ : m ^ a = Real.exp (a * Real.log m) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  have ha₀ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h₁ : (a : ℝ) ≤ Real.exp (3 * Real.log s / 40) := by
    have := Real.add_one_le_exp (3 * Real.log s / 40)
    linarith
  rw [e₃] at hlm
  rw [Real.exp_neg, e₂, e₄]
  exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr
    (mul_le_mul h₁ hlm (Real.log_nonneg hm) (Real.exp_pos _).le))

/-- The quarter root of the cell size. -/
theorem one_le_rpow (hs : 1 ≤ s) : 1 ≤ s ^ (1 / 4 : ℝ) ∧ s ^ (1 / 4 : ℝ) ≤ s := by
  refine ⟨Real.one_le_rpow hs (by norm_num), ?_⟩
  calc s ^ (1 / 4 : ℝ) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
    _ = s := Real.rpow_one s

/-- The time `2 s ^ (1 / 4)` is allowed in the locality theorem on the mesh. -/
theorem two_mul_rpow_le (hs : 0 < s) (h : 12 ≤ Real.log s) : 2 * s ^ (1 / 4 : ℝ) ≤ s ^ (1 / 3 : ℝ) := by
  have e₁ : s ^ (1 / 4 : ℝ) = Real.exp (Real.log s / 4) := by rw [rpow_eq_exp hs]; congr 1; ring
  have e₂ : s ^ (1 / 3 : ℝ) = Real.exp (Real.log s / 12) * Real.exp (Real.log s / 4) := by
    rw [rpow_eq_exp hs, ← Real.exp_add]; congr 1; ring
  rw [e₁, e₂]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have := Real.add_one_le_exp (Real.log s / 12)
  linarith

/-- The error `e^{-s ^ (1 / 5)}` is larger than `e^{-s}`, and it is small. -/
theorem exp_root_le (hs₀ : 0 < s) (hs : 5 ≤ Real.log s) :
    Real.exp (-s) ≤ Real.exp (-(s ^ (1 / 5 : ℝ))) ∧ 2 * Real.exp (-(s ^ (1 / 5 : ℝ))) ≤ 1 / 2 := by
  have h₁ : 1 ≤ s := by have := Real.log_le_sub_one_of_pos hs₀; linarith
  have h₂ : s ^ (1 / 5 : ℝ) ≤ s := by
    calc s ^ (1 / 5 : ℝ) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
      _ = s := Real.rpow_one _
  have h₃ : 2 ≤ s ^ (1 / 5 : ℝ) := by
    rw [rpow_eq_exp hs₀]
    have := Real.add_one_le_exp (1 / 5 * Real.log s)
    linarith
  refine ⟨Real.exp_le_exp.mpr (neg_le_neg h₂), ?_⟩
  have h₄ : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
    linarith
  have h₅ : Real.exp (-(s ^ (1 / 5 : ℝ))) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.exp_le_exp.mpr h₃
    linarith
  linarith

/-- The error of the locality estimate for one term decreases with the radius. -/
theorem quietErr_le {ρ₀ s l : ℕ} (hs : 1 ≤ s) (h : s ≤ l) :
    Real.exp (-(quietRate ρ₀ * l * Real.log l)) ≤ Real.exp (-(quietRate ρ₀ * s * Real.log s)) := by
  have h₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : (s : ℝ) ≤ l := by exact_mod_cast h
  have h₃ := (quietRate_pos ρ₀).le
  have h₄ := Real.log_nonneg h₁
  have h₅ := Real.log_le_log (by linarith) h₂
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  gcongr

end Roots

section Err
variable {p : ℕ} {κ y s m T : ℝ}

/-- **The error of the linked operations** in terms of the pitch `m`. All constants are at most `m`. -/
theorem linkedErr_le_pow (hm : 100 ≤ m) (hK : linkedConst ≤ m) (hκ₀ : 0 ≤ κ) (hκ : κ ≤ m) (hy₀ : 0 ≤ y)
    (hy : y ≤ m) (hT₀ : 0 ≤ T) (hT : T ≤ s) (hs : s ≤ m) :
    linkedErr (3 * Real.exp (-s)) (κ * y * m) (m ^ (p + 3)) T ≤ m ^ (p + 17) * Real.exp (-T) := by
  have hm₀ : 0 < m := by linarith
  have hm₁ : 1 ≤ m := by linarith
  have hK₀ : 0 ≤ linkedConst := by have := LinkedCutAux.linkedConst_ge; linarith
  have h₁ : (1 + κ * y * m) ^ 2 ≤ m ^ 8 := by
    have a : κ * y * m ≤ m * m * m := by gcongr
    have b : 1 + κ * y * m ≤ m ^ 4 := by
      have c : 1 ≤ m * m * m := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm₁ hm₁) hm₁
      have d : m ^ 4 = m * (m * m * m) := by ring
      rw [d]; nlinarith
    calc _ ≤ (m ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) b 2
      _ = m ^ 8 := by ring
  have h₂ : (1 + T) ^ 2 ≤ m ^ 4 := by
    have b : 1 + T ≤ m ^ 2 := by nlinarith
    calc _ ≤ (m ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) b 2
      _ = m ^ 4 := by ring
  have hΛ : 1 ≤ m ^ (p + 3) := one_le_pow₀ hm₁
  have hE : Real.exp (-s) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith)
  have hE₀ := (Real.exp_pos (-T)).le
  have h₃ : (1 + Real.log (1 + m ^ (p + 3))) * (3 * Real.exp (-s)) + (1 + m ^ (p + 3)) * Real.exp (-T) ≤
      m ^ (p + 4) * Real.exp (-T) := by
    have a : 1 + Real.log (1 + m ^ (p + 3)) ≤ 1 + m ^ (p + 3) := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + m ^ (p + 3)); linarith
    have b : (1 + Real.log (1 + m ^ (p + 3))) * (3 * Real.exp (-s)) ≤
        (1 + m ^ (p + 3)) * (3 * Real.exp (-T)) := mul_le_mul a (by linarith) (by positivity) (by linarith)
    have c : 4 * (1 + m ^ (p + 3)) ≤ m ^ (p + 4) := by
      have d : m ^ (p + 4) = m * m ^ (p + 3) := by ring
      rw [d]; nlinarith
    have d := mul_le_mul_of_nonneg_right c hE₀
    linarith
  have hlog : 0 ≤ Real.log (1 + m ^ (p + 3)) := Real.log_nonneg (by linarith)
  calc linkedErr (3 * Real.exp (-s)) (κ * y * m) (m ^ (p + 3)) T
      ≤ m * (m ^ 8 * m ^ 4) * (m ^ (p + 4) * Real.exp (-T)) := by
        rw [linkedErr]
        exact mul_le_mul (mul_le_mul hK (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)) (by positivity)
          hm₀.le) h₃ (by positivity) (by positivity)
    _ = _ := by ring

/-- **The tail**: the double exponential `e^{-e^T / 8}` beats the costs of the ratios. -/
theorem tail_le (hm : 100 ≤ m) (hκ : κ ≤ m) (hy₀ : 0 ≤ y) (hy : y ≤ m) (hs : s ≤ m)
    (hT : m ^ 4 ≤ Real.exp T) :
    Real.exp (8 * (κ * y * m)) * Real.exp (-(1 / 8) * Real.exp T) ≤ 3 * Real.exp (-s) := by
  have a : κ * y * m ≤ m * m * m := by gcongr
  have b : m ^ 4 = m * (m * m * m) := by ring
  have c : m ≤ m * m * m := by nlinarith [mul_le_mul hm hm (by norm_num) (by linarith)]
  have d : 100 * (m * m * m) ≤ m * (m * m * m) := mul_le_mul_of_nonneg_right hm (by positivity)
  have h₁ : 8 * (κ * y * m) + -(1 / 8) * Real.exp T ≤ -s := by linarith
  rw [← Real.exp_add]
  have := Real.exp_pos (-s)
  linarith [Real.exp_le_exp.mpr h₁]

/-- The log costs of the physical operations. -/
theorem cost_le (hm : 100 ≤ m) (hκ : κ ≤ m) (hy₀ : 0 ≤ y) (hy : y ≤ m) :
    1 + 6 * (κ * y * m) + m ^ (p + 3) ≤ m ^ (p + 4) := by
  have hm₁ : 1 ≤ m := by linarith
  have a : κ * y * m ≤ m ^ 3 := by
    calc κ * y * m ≤ m * m * m := by gcongr
      _ = m ^ 3 := by ring
  have b : m ^ 3 ≤ m ^ (p + 3) := pow_le_pow_right₀ hm₁ (by omega)
  have c : 1 ≤ m ^ (p + 3) := one_le_pow₀ hm₁
  have d : m ^ (p + 4) = m * m ^ (p + 3) := by ring
  rw [d]; nlinarith

/-- The norm of the band is at most a power of `m`. -/
theorem band_le {b cap D₁ r : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D₁) (hD₁ : 9 * D₁ ≤ m) (hy : 1 + b ≤ m) (hm : 1 ≤ m)
    (hr₀ : 0 ≤ r) (hr : r ≤ m) (hcap : cap ≤ r ^ p) : 9 * (m * D₁) * (b + cap) ≤ m ^ (p + 3) := by
  have h₁ : cap ≤ m ^ p := hcap.trans (pow_le_pow_left₀ hr₀ hr p)
  have h₂ : 1 ≤ m ^ p := one_le_pow₀ hm
  have h₃ : b + cap ≤ m * m ^ p := by
    calc b + cap ≤ b * m ^ p + 1 * m ^ p := by nlinarith
      _ = (1 + b) * m ^ p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hy (by positivity)
  calc 9 * (m * D₁) * (b + cap) ≤ 9 * (m * D₁) * (m * m ^ p) :=
        mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = 9 * D₁ * (m * (m * m ^ p)) := by ring
    _ ≤ m * (m * (m * m ^ p)) := mul_le_mul_of_nonneg_right hD₁ (by positivity)
    _ = _ := by ring

/-- The sum of the errors of the terms across the edges of the narrow bands. -/
theorem quiet_le {q₀ : ℝ} (hs : 0 ≤ s) (hq : 2 ≤ q₀ * Real.log s) (hT : m ^ (p + 3) ≤ Real.exp s) :
    m ^ (p + 3) * Real.exp (-(q₀ * s * Real.log s)) ≤ 3 * Real.exp (-s) := by
  calc m ^ (p + 3) * Real.exp (-(q₀ * s * Real.log s)) ≤ Real.exp s * Real.exp (-(2 * s)) := by
        refine mul_le_mul hT (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        nlinarith
    _ = Real.exp (-s) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by have := Real.exp_pos (-s); linarith

end Err

section Entropy

/-- **The entropy of the middle of a corridor** in terms of the number `m D₁`. -/
theorem entropy_ge {K s D D₁ r m y : ℝ} (hK : 0 ≤ K) (hy : 1 ≤ y) (hs₀ : 0 < s)
    (hs : (8 + K) * y ≤ Real.log s) (hr : s * D ≤ r) (hD : 100 * D₁ ≤ D) (hD₁ : 0 ≤ D₁) (hm : 0 ≤ m) :
    K * (m * D₁) ≤ r * m / 100 * Real.exp (-8 * y) := by
  have h₂ : K * Real.exp (8 * y) ≤ s := by
    have h₃ : K ≤ Real.exp (K * y) := by
      have h₄ := Real.add_one_le_exp (K * y)
      have h₅ : K ≤ K * y := le_mul_of_one_le_right hK hy
      linarith
    calc _ ≤ Real.exp (K * y) * Real.exp (8 * y) := mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
      _ ≤ Real.exp (Real.log s) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          exact le_trans (le_of_eq (by ring)) hs
      _ = s := Real.exp_log hs₀
  have h₅ : Real.exp (8 * y) * Real.exp (-8 * y) = 1 := by rw [← Real.exp_add]; simp
  have h₆ : K * Real.exp (8 * y) * (100 * D₁) ≤ r := (mul_le_mul h₂ hD (by positivity) hs₀.le).trans hr
  calc _ = K * (m * D₁) * (Real.exp (8 * y) * Real.exp (-8 * y)) := by rw [h₅, mul_one]
    _ = K * Real.exp (8 * y) * (100 * D₁) * (m / 100 * Real.exp (-8 * y)) := by ring
    _ ≤ r * (m / 100 * Real.exp (-8 * y)) := mul_le_mul_of_nonneg_right h₆ (by positivity)
    _ = _ := by ring

/-- **The entropy beats the costs.** Here `u = m D₁`, `w` is the entropy of the middle of the corridor, and
`n` is the number of sites of the bands in the corridor. There are no temporary and no mixed sites. -/
theorem insertion_small (V : Type*) {q n : ℕ} (hq : 1 ≤ q) {s u w Λ κ : ℝ} (hs : 1 ≤ s) (hu : s ≤ u)
    (hn : (n : ℝ) ≤ 9 * u) (hΛ : Λ ≤ κ * u) (hw : (5 + 4 * κ + 9 * Real.log q) * u ≤ w) :
    32 * Real.exp (4 * Λ) * (((q : ℝ) ^ (#(∅ : Finset V) + #(∅ : Finset V))) ^ (3 / 2 : ℝ) *
      (q : ℝ) ^ n) * Real.exp (-(2 * w) / 2) ≤ Real.exp (-s) := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have e₂ : (q : ℝ) ^ n = Real.exp (n * Real.log q) := by
    rw [mul_comm, ← Real.rpow_natCast, Real.rpow_def_of_pos hq₀]
  have e₃ : (32 : ℝ) ≤ Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (x := 4) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have e₁ : ((q : ℝ) ^ (#(∅ : Finset V) + #(∅ : Finset V))) ^ (3 / 2 : ℝ) = 1 := by simp
  rw [e₁, one_mul, e₂]
  calc _ ≤ Real.exp 4 * Real.exp (4 * Λ) * Real.exp (n * Real.log q) * Real.exp (-(2 * w) / 2) := by gcongr
    _ = Real.exp (4 + 4 * Λ + n * Real.log q + -(2 * w) / 2) := by simp only [← Real.exp_add]
    _ ≤ Real.exp (-s) := by
        refine Real.exp_le_exp.mpr ?_
        have h₂ : n * Real.log q ≤ 9 * u * Real.log q := mul_le_mul_of_nonneg_right hn hlq
        nlinarith

end Entropy

/-- The error in the conclusion of Proposition 10 can be increased. -/
theorem linked_mono {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {C : LinkedCut V q}
    {T D κ : Gate V q} {η η' Λ : ℝ} (h : C.Linked T D κ η Λ) (hη : η ≤ η') : C.Linked T D κ η' Λ :=
  { h with
    order_ge := (LinkedCut.smul_weight_mono C.posDef_Q.posSemidef (by linarith)).trans h.order_ge
    order_le := h.order_le.trans (LinkedCut.smul_weight_mono C.posDef_Q.posSemidef (by linarith))
    gram := h.gram.trans hη
    gram_copy := h.gram_copy.trans hη }

/-! ### Numbers of sites -/

open MeshData RingData RingGeometry CorridorChambers

section Sites
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L]

/-- **The number of sites of the bands of an edge** is at most `9 m D₁`. -/
theorem card_band_le (A : MeshData G) (e : Edg A.n) : #(A.band e) ≤ 9 * (A.m * A.D₁) := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := A.sizes
  set I : Finset ℤ := Icc (A.linePos e 1 - 2 * A.D₁) (A.linePos e 1 + 2 * A.D₁) ∪
    Icc (A.linePos e 4 - 2 * A.D₁) (A.linePos e 4 + 2 * A.D₁) with hI
  set J : Finset (ZMod L) := {a | A.col a = lon e.2 e.1} with hJ
  have hmJ : ∀ {a}, a ∈ J → A.col a = lon e.2 e.1 := fun h => (mem_filter.mp h).2
  have hcJ : #J ≤ A.m + 1 := by
    have h : #J ≤ #(range (A.len (lon e.2 e.1))) := by
      refine card_le_card_of_injOn (fun a => (a - A.start (lon e.2 e.1)).valMinAbs.toNat) (fun a ha => ?_)
        fun a ha a' ha' h => ?_
      · have h₁ := disp_of_col (hmJ (mem_coe.mp ha))
        exact mem_coe.mpr (mem_range.mpr (by dsimp only; omega))
      · have h₁ := disp_of_col (hmJ (mem_coe.mp ha))
        have h₂ := disp_of_col (hmJ (mem_coe.mp ha'))
        dsimp only at h
        have h₃ : (a - A.start (lon e.2 e.1)).valMinAbs = (a' - A.start (lon e.2 e.1)).valMinAbs := by omega
        exact sub_left_injective (ZMod.injective_valMinAbs h₃)
    rw [card_range] at h
    exact h.trans (len_bounds _).2
  have hcI : #I ≤ 8 * A.D₁ + 2 := by
    refine (card_union_le _ _).trans ?_
    rw [Int.card_Icc, Int.card_Icc]
    omega
  have h₂ : #(A.band e) ≤ #(J ×ˢ I) :=
    card_le_card_of_injOn (fun x => (lon e.2 x, A.tr e x)) (fun x hx => by
      obtain ⟨h₃, h₄, -⟩ := mem_band.mp (mem_coe.mp hx)
      refine mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h₃⟩, ?_⟩)
      rcases h₄ with h₄ | h₄
      · exact mem_union_left _ (mem_Icc.mpr (by dsimp only; omega))
      · exact mem_union_right _ (mem_Icc.mpr (by dsimp only; omega)))
      fun x _ y _ h => ext_edge (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
  rw [card_product] at h₂
  refine h₂.trans ((Nat.mul_le_mul hcJ hcI).trans ?_)
  have h₃ : 1000 ≤ A.m := h₁.2.2.2.2
  have h₄ : 1000 ≤ A.D₁ := by omega
  nlinarith

/-- The bands and the corridor of an edge have at most `m ^ 2` sites. -/
theorem card_le_sq (A : MeshData G) (e : Edg A.n) : #(A.band e) ≤ A.m ^ 2 ∧ #(A.corr e) ≤ A.m ^ 2 := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := A.sizes
  constructor
  · refine (card_band_le A e).trans ?_
    calc 9 * (A.m * A.D₁) = A.m * (9 * A.D₁) := by ring
      _ ≤ A.m * A.m := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · refine (card_corr_le A e).trans ?_
    calc A.r * A.m ≤ A.m * A.m := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

/-- The logarithm of the number of sites is at most `s`. -/
theorem log_card_le {A : MeshData G} (hlm : Real.log A.m ≤ (G.s : ℝ) ^ (1 / 8 : ℝ)) (hs : 24 ≤ Real.log G.s)
    {n : ℕ} (hn : n ≤ A.m ^ 2) : Real.log (n + 2) ≤ G.s := by
  have h₁ := A.sizes
  have hs₀ : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  have hm : (2 : ℝ) ≤ A.m := by exact_mod_cast (by omega : 2 ≤ A.m)
  have h₂ : (n : ℝ) + 2 ≤ (A.m : ℝ) ^ 3 := by
    have h₃ : (n : ℝ) ≤ (A.m : ℝ) ^ 2 := by exact_mod_cast hn
    have h₄ : (A.m : ℝ) ^ 3 = A.m * (A.m : ℝ) ^ 2 := by ring
    rw [h₄]; nlinarith
  have e₁ : (G.s : ℝ) ^ (1 / 8 : ℝ) = Real.exp (Real.log G.s / 8) := by
    rw [rpow_eq_exp hs₀]; congr 1; ring
  have e₂ : (G.s : ℝ) = Real.exp (Real.log G.s / 8) * Real.exp (7 * Real.log G.s / 8) := by
    rw [← Real.exp_add]
    calc (G.s : ℝ) = Real.exp (Real.log G.s) := (Real.exp_log hs₀).symm
      _ = _ := by congr 1; ring
  calc Real.log (n + 2) ≤ Real.log ((A.m : ℝ) ^ 3) := Real.log_le_log (by positivity) h₂
    _ = 3 * Real.log A.m := by rw [Real.log_pow]; norm_num
    _ ≤ 3 * Real.exp (Real.log G.s / 8) := by rw [← e₁]; linarith
    _ ≤ Real.exp (7 * Real.log G.s / 8) * Real.exp (Real.log G.s / 8) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have := Real.add_one_le_exp (7 * Real.log G.s / 8)
        linarith
    _ = G.s := by rw [mul_comm]; exact e₂.symm

/-- The lengths and the constants in terms of the pitch `m`. -/
theorem sizes {L ρ₀ : ℕ} {G : Scales L ρ₀} (A : MeshData G) {C y : ℝ} (hy : 1 ≤ y) (hC : 1 ≤ C)
    (hs : C * y ≤ Real.log G.s) : C ≤ Real.log G.s ∧ y ≤ Real.log G.s ∧ Real.log G.s ≤ G.s ∧
      (G.s : ℝ) ≤ A.m ∧ (100 : ℝ) ≤ A.m ∧ 9 * (A.D₁ : ℝ) ≤ A.m ∧ (A.r : ℝ) ≤ A.m ∧ (0 : ℝ) < G.s := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := A.sizes
  have hs₀ : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  have hss := G.s_le_side 0
  refine ⟨(le_mul_of_one_le_right (by linarith) hy).trans hs,
    (le_mul_of_one_le_left (by linarith) hC).trans hs,
    (Real.log_le_sub_one_of_pos hs₀).trans (by linarith), ?_, ?_, ?_, ?_, hs₀⟩
  · exact_mod_cast (by omega : G.s ≤ A.m)
  · exact_mod_cast (by omega : 100 ≤ A.m)
  · exact_mod_cast (by omega : 9 * A.D₁ ≤ A.m)
  · exact_mod_cast (by omega : A.r ≤ A.m)

end Sites

/-! ### Norms of the operators -/

section Norms
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {cap : ℝ} {e : Edg A.n} {x : Site L}

/-- **The strength of the replaced amplitude.** The operators at one site have total norm at most `b + cap`,
if the fields have norm at most `cap`: at most one field acts at a site. -/
theorem strength_kop_le (H : Interaction L q ρ₀ b) (hcap : ∀ v ∉ exc, ∀ a, ‖(ξ v).P a‖ ≤ cap) (h0 : 0 ≤ cap)
    (s : Finset (Finset (Site L))) (x : Site L) : ∑ Z ∈ s with x ∈ Z, ‖A.kop H exc ξ Z‖ ≤ b + cap := by
  classical
  -- ordinary terms and fields
  have key : ∀ Z, ‖A.kop H exc ξ Z‖ ≤ ‖H.term Z‖ + ‖A.fieldAt exc ξ Z‖ := fun Z => by
    rw [kop]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  refine (sum_le_sum fun Z _ => key Z).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun Z _ _ => norm_nonneg _).trans (H.strength x)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2⟩
  · -- at most one field contains the site
    by_cases h : ∃ Z₀ ∈ s.filter fun Z => x ∈ Z, A.fieldAt exc ξ Z₀ ≠ 0
    · obtain ⟨Z₀, hZ₀, hne⟩ := h
      obtain ⟨v, hv, a, rfl⟩ := fieldAt_ne_zero hne
      have hx := (mem_filter.mp hZ₀).2
      rw [sum_eq_single_of_mem _ hZ₀, fieldAt_fld hv]
      · exact hcap v hv a
      · intro Z hZ hZne
        rw [norm_eq_zero]
        by_contra hne'
        obtain ⟨v', hv', a', rfl⟩ := fieldAt_ne_zero hne'
        have hx' := (mem_filter.mp hZ).2
        have e : v = v' := vtx_of_mem_disk (cbox_subset v ((A.dsk v).fld_subset_cbox _ a hx))
          (cbox_subset v' ((A.dsk v').fld_subset_cbox _ a' hx'))
        subst e
        have e' : a = a' := by
          by_contra hne
          exact disjoint_left.mp (disjoint_fld (R := (A.dsk v).toRingData) (ξ v).σ hne) hx hx'
        subst e'
        exact hZne rfl
    · push Not at h
      rw [sum_eq_zero fun Z hZ => by rw [h Z hZ, norm_zero]]
      exact h0

/-- The atoms that meet a set `X` have total norm at most `#X (b + cap)`. -/
theorem sum_kop_le (H : Interaction L q ρ₀ b) (hcap : ∀ v ∉ exc, ∀ a, ‖(ξ v).P a‖ ≤ cap) (h0 : 0 ≤ cap)
    {s : Finset (Finset (Site L))} {X : Finset (Site L)} (h : ∀ Z ∈ s, ¬ Disjoint Z X) :
    ∑ Z ∈ s, ‖A.kop H exc ξ Z‖ ≤ #X * (b + cap) := by
  classical
  refine (sum_le_sum_of_subset_of_nonneg (fun Z hZ => mem_filter.mpr ⟨hZ,
    not_disjoint_iff_nonempty_inter.mp (h Z hZ)⟩) fun _ _ _ => norm_nonneg _).trans
      (EvoAux.sum_touching_le (J := s) (w := fun Z => ‖A.kop H exc ξ Z‖) (S := id) (X := X) (b := b + cap)
        (fun _ _ => norm_nonneg _) fun x _ => strength_kop_le H hcap h0 s x)

/-- **There are no fields in the middle of a corridor.** So the operators at a site of `midCorr` have total
norm at most `b`. -/
theorem strength_midCorr_le (H : Interaction L q ρ₀ b) (hx : x ∈ A.midCorr e)
    (s : Finset (Finset (Site L))) : ∑ Z ∈ s with x ∈ Z, ‖A.kop H exc ξ Z‖ ≤ b := by
  have h₀ := A.toDiskLengths.scales
  have key : ∀ Z ∈ s.filter fun Z => x ∈ Z, ‖A.kop H exc ξ Z‖ ≤ ‖H.term Z‖ := fun Z hZ => by
    by_cases h : A.kop H exc ξ Z = 0
    · rw [h, norm_zero]; exact norm_nonneg _
    rcases kop_cases h with ⟨v, -, a, rfl, -⟩ | ⟨-, -, -, h₁⟩
    · have h₁ : (A.dsk v).rho x ≤ A.r + 30 * A.hmax := (rho_of_mem_fld (mem_filter.mp hZ).2).2
      have h₂ := (mem_midCorr.mp hx).2 v
      omega
    · rw [h₁]
  refine (sum_le_sum key).trans ((sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun Z _ _ =>
    norm_nonneg _).trans (H.strength x))
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2⟩

/-- The atoms of small diameter are terms of the interaction. -/
theorem ops_of_diamLE {t : SeamScales A} {H : Interaction L q ρ₀ b} {Z : Finset (Site L)} (hZ : DiamLE Z ρ₀)
    (h : t.ops exc ξ H Z ≠ 0) : t.ops exc ξ H Z = H.term Z := by
  rcases kop_cases h with ⟨v, -, a, rfl, -⟩ | ⟨-, -, -, h₁⟩
  · exact absurd hZ ((A.dsk v).not_diamLE_fld _ a)
  · exact h₁

/-- A term that is deleted at a corridor lies on both sides of its boundary. -/
theorem straddles_of_mem_ecut (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) {Z : Finset (Site L)}
    (h : Z ∈ A.ecut exc ξ e) : Straddles (A.corr e) Z := by
  have key : ∀ j, A.labAt j = A.labAt 1 ∨ A.labAt j = A.labAt 4 → Z ∈ A.lcut exc ξ e j →
      Straddles (A.corr e) Z := fun j hj h => straddles_slab h₁ h₂ (central_labAt A 1) (central_labAt A 4)
    (labAt_strictMono (by decide)) hj h
  rcases mem_union.mp h with h | h
  exacts [key 1 (.inl rfl) h, key 4 (.inr rfl) h]

end Norms

end CorridorLinked

end GibbsDepth
