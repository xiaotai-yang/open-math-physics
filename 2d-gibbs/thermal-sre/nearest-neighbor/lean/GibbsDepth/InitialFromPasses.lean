import GibbsDepth.Assembly
import GibbsDepth.LengthFamily
import GibbsDepth.OrientedBase
import GibbsDepth.GeometricReduction

/-!
# Theorem 2 from the two passes on the mesh

`MeshPasses q r₀ e` says that the oriented amplitude has the two passes of cuts of Section 11 on a mesh whose
disks have the lengths of a `LengthFamily r₀ e`: the disks with a constant accuracy, and the corridors with an
accuracy that is a power of the pitch `m`. All exponents are fixed. `initialEnsemble_of_passes` derives the
initial ensemble, with the bound `log m = O((1 + β J)^(2 + e))` for the mesh. One ring gives `e = 2`, and the
two rings of the paper give `e = 1`.

The proof chooses all numbers: the cell size `s = ⌈exp (B y)⌉`, the thresholds `ζ₁ = exp (-m^(h₁+1))`
and `ζ₂ = exp (-m^(h₂+1))` in Lemma 14, and the lengths `l₁ = 2` and `l₂ = 25 m^(h₁+1)`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-- **The two passes on the mesh**, for a family of lengths with the exponent `e`. For cells with
`log s ≥ C₀ (1 + b)` and a mesh of disks with these lengths, the oriented amplitude `G.tiltAmp H` has a first
pass at the disks, and all opened amplitudes have a second pass at the corridors. The accuracy of the first
pass is a small constant, and that of the second pass is the power `m^(-(2 h₁ + 3))` of the pitch. The costs
of moving a change to the output are at most `m^h₁` and `m^h₂`. -/
def MeshPasses (q r₀ e : ℕ) [NeZero q] : Prop :=
  ∃ (F : LengthFamily r₀ e) (h₁ h₂ c₁ c₂ : ℕ) (C₀ : ℝ), ∀ {L : ℕ} [NeZero L] {b : ℝ}
    (H : Interaction L q r₀ b) (G : Scales L r₀) (A : MeshData G) (hy : 1 ≤ 1 + b)
    (hs : F.C₀ * (1 + b) ≤ Real.log G.s) (hM : G.M = 10000) (hL : 100 * F.radius (1 + b) G.s ≤ L),
      C₀ * (1 + b) ≤ Real.log G.s → A.toDiskLengths = F.lengths (1 + b) G hy hs hM hL →
      A.m ≤ 10 ^ 8 * F.radius (1 + b) G.s → ∀ ρ : ℕ, 10 * A.m ≤ ρ →
        ∃ D : DiskPass q A.sq (1 / 10 ^ 8) ((A.m : ℝ) ^ h₁) c₁ (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ))) ρ,
          D.A = G.tiltAmp H ∧ ∀ exc ξ,
            Nonempty (CorridorPass D (1 / (A.m : ℝ) ^ (2 * h₁ + 3)) ((A.m : ℝ) ^ h₂) c₂ exc ξ)

namespace InitialFromPasses

/-- Powers of `x` are small compared with `exp (x / 8)`. -/
theorem pow_le_exp {A c x : ℝ} (n : ℕ) (hc : 0 < c) (hx : 0 ≤ x)
    (h : 8 ^ (n + 1) * (n + 1).factorial * A / c ≤ x) : A * x ^ n ≤ c * Real.exp (x / 8) := by
  have h1 := Real.pow_div_factorial_le_exp (x / 8) (by positivity) (n + 1)
  rw [div_le_iff₀ hc] at h
  have hf : (0 : ℝ) < 8 ^ (n + 1) * (n + 1).factorial := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hc.le)
  have e : c * ((x / 8) ^ (n + 1) / (n + 1).factorial) =
      x * c * x ^ n / (8 ^ (n + 1) * (n + 1).factorial) := by
    rw [div_pow, pow_succ x]; field_simp
  rw [e, le_div_iff₀ hf]
  calc A * x ^ n * (8 ^ (n + 1) * (n + 1).factorial) = 8 ^ (n + 1) * (n + 1).factorial * A * x ^ n := by ring
    _ ≤ x * c * x ^ n := mul_le_mul_of_nonneg_right h (by positivity)

/-- The numbers in the assembly theorem as functions of the pitch `M`. -/
theorem numbers {M h₁ h₂ : ℕ} (hM : 10 ^ 10 ≤ M) :
    (2 * (100 * M ^ (h₁ + 1)) + 1200 * M ^ (h₁ + h₂ + 2) + 7) * (2 * (M + 1)) ≤ M ^ (h₁ + h₂ + 4) ∧
      (2 * (100 * M ^ (h₁ + 1)) + 2) * (M + 1) ≤ M ^ (h₁ + 4) := by
  have h0 : 1 ≤ M := by omega
  have e1 : 1 ≤ M ^ h₁ := Nat.one_le_pow _ _ h0
  have e2 : 1 ≤ M ^ h₂ := Nat.one_le_pow _ _ h0
  have e3 : M ^ (h₁ + 1) = M ^ h₁ * M := pow_succ _ _
  have e4 : M ^ (h₁ + h₂ + 2) = M ^ h₁ * M ^ h₂ * M ^ 2 := by rw [pow_add, pow_add]
  have e5 : M ^ (h₁ + h₂ + 4) = M ^ h₁ * M ^ h₂ * M ^ 2 * M * M := by rw [pow_add, pow_add]; ring
  have e6 : M ^ (h₁ + 4) = M ^ h₁ * M * M * M * M := by rw [pow_add]; ring
  rw [e3, e4, e5, e6]
  set X := M ^ h₁
  set Y := M ^ h₂
  have h2 : X * M ≤ X * Y * M ^ 2 := by
    calc X * M = X * 1 * (M * 1) := by ring
      _ ≤ X * Y * (M * M) := Nat.mul_le_mul (Nat.mul_le_mul_left _ e2) (Nat.mul_le_mul_left _ h0)
      _ = X * Y * M ^ 2 := by ring
  have h3 : 1 ≤ X * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · set Z := X * Y * M ^ 2
    calc (2 * (100 * (X * M)) + 1200 * Z + 7) * (2 * (M + 1)) ≤ (1407 * Z) * (4 * M) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 5628 * (Z * M) := by ring
      _ ≤ M * (Z * M) := Nat.mul_le_mul_right _ (by omega)
      _ = Z * M * M := by ring
  · calc (2 * (100 * (X * M)) + 2) * (M + 1) ≤ (202 * (X * M)) * (2 * M) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 404 * (X * M * M) := by ring
      _ ≤ M * (X * M * M) := Nat.mul_le_mul_right _ (by omega)
      _ = X * M * M * M * 1 := by ring
      _ ≤ X * M * M * M * M := Nat.mul_le_mul_left _ h0

theorem log_ten_le : 8 * Real.log 10 ≤ 19 := by
  have h1 : Real.log 10 ≤ 2.375 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h3 : (1.44 : ℝ) ≤ Real.exp 0.375 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.375)
      norm_num at this ⊢
      linarith
    have e : Real.exp 2.375 = Real.exp 1 * Real.exp 1 * Real.exp 0.375 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [e]
    have h4 : (7.389 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    nlinarith
  linarith

/-- **The choice of the cell size** `s = ⌈exp (B y)⌉`, with a large constant `B`. The logarithm of the pitch
is at most a multiple of `y^(2 + e)`, and it is small compared with `s^(1/8)`. -/
theorem exists_sizes {r₀ e : ℕ} (F : LengthFamily r₀ e) (a : ℕ) (B₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (s : ℝ → ℕ), ∀ y, 1 ≤ y → F.C₀ * y ≤ Real.log (s y) ∧ B₀ * y ≤ Real.log (s y) ∧
      10 ^ 12 * s y ≤ F.radius y (s y) ∧
      Real.log ((10 ^ 8 * F.radius y (s y) : ℕ) : ℝ) ≤ C * y ^ (2 + e) ∧
      a * Real.log ((10 ^ 8 * F.radius y (s y) : ℕ) : ℝ) + 3 ≤
        min c 1 * Real.exp (Real.log (s y) / 8) := by
  have hC₂ := F.one_le_C₀
  obtain ⟨C₃, hC₃, logr⟩ := F.log_radius
  set c' := min c 1 with hc'
  have hc0 : 0 < c' := lt_min hc one_pos
  set A₀ : ℝ := a * (19 + C₃) + 3 with hA₀
  have hA₀' : 0 ≤ A₀ := by positivity
  set N : ℝ := 8 ^ (2 + e + 1) * (2 + e + 1).factorial with hN
  have hN0 : 0 ≤ N := by positivity
  set B : ℝ := |B₀| + F.C₀ + N * A₀ / c' with hB
  have hq : 0 ≤ N * A₀ / c' := by positivity
  have hB₀ : B₀ ≤ B := by have := le_abs_self B₀; linarith
  have hB₂ : F.C₀ ≤ B := by have := abs_nonneg B₀; linarith
  have hB₆ : N * A₀ / c' ≤ B := by have := abs_nonneg B₀; linarith
  have hB1 : 1 ≤ B := hC₂.trans hB₂
  clear_value A₀ B
  refine ⟨19 + C₃ * (B + 1) ^ e, fun y => ⌈Real.exp (B * y)⌉₊, fun y hy => ?_⟩
  have hs0 : Real.exp (B * y) ≤ (⌈Real.exp (B * y)⌉₊ : ℝ) := Nat.le_ceil _
  have hs1 : (⌈Real.exp (B * y)⌉₊ : ℝ) < Real.exp (B * y) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  beta_reduce
  set s := ⌈Real.exp (B * y)⌉₊
  have hspos : (0 : ℝ) < s := (Real.exp_pos _).trans_le hs0
  have hx : B * y ≤ Real.log s := (Real.le_log_iff_exp_le hspos).mpr hs0
  have hx' : Real.log s ≤ (B + 1) * y := by
    have h1 : (s : ℝ) ≤ Real.exp (B * y + 1) := by
      have h3 : 1 ≤ Real.exp (B * y) := Real.one_le_exp (by positivity)
      have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_add]
      nlinarith
    calc Real.log s ≤ B * y + 1 := (Real.log_le_iff_le_exp hspos).mpr h1
      _ ≤ (B + 1) * y := by linarith
  have g : F.C₀ * y ≤ Real.log s := (mul_le_mul_of_nonneg_right hB₂ (by linarith)).trans hx
  have r1 := logr y s hy g
  have hrs := F.le_radius y s hy g
  have hspos' : 0 < s := by exact_mod_cast hspos
  have r0 : 0 < F.radius y s := by omega
  have hyx : y ≤ Real.log s := le_trans (le_mul_of_one_le_left (by linarith) hB1) hx
  have hm : Real.log ((10 ^ 8 * F.radius y s : ℕ) : ℝ) =
      8 * Real.log 10 + Real.log (F.radius y s) := by
    have h1 : ((F.radius y s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r0.ne'
    rw [Nat.cast_mul, Real.log_mul (by positivity) h1, Nat.cast_pow, Real.log_pow]
    norm_num
  have h10 := log_ten_le
  rw [hm]
  set x := Real.log s with hxdef
  have hx1 : 1 ≤ x := hy.trans hyx
  have hBx : B ≤ x := le_trans (le_mul_of_one_le_right (by linarith) hy) hx
  have hx4 : 1 ≤ x ^ (2 + e) := one_le_pow₀ hx1
  refine ⟨g, (mul_le_mul_of_nonneg_right hB₀ (by linarith)).trans hx, hrs, ?_, ?_⟩
  · have h5 : y ^ 2 * x ^ e ≤ (B + 1) ^ e * y ^ (2 + e) := by
      have h6 : x ^ e ≤ ((B + 1) * y) ^ e := pow_le_pow_left₀ (by linarith) hx' e
      calc y ^ 2 * x ^ e ≤ y ^ 2 * ((B + 1) * y) ^ e := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by rw [mul_pow, pow_add]; ring
    have h7 : 1 ≤ y ^ (2 + e) := one_le_pow₀ hy
    have h8 : C₃ * (y ^ 2 * x ^ e) ≤ C₃ * ((B + 1) ^ e * y ^ (2 + e)) := mul_le_mul_of_nonneg_left h5 hC₃
    calc _ ≤ 19 * y ^ (2 + e) + C₃ * ((B + 1) ^ e * y ^ (2 + e)) := by linarith
      _ = _ := by ring
  · have h4 : 8 * Real.log 10 + Real.log (F.radius y s) ≤ (19 + C₃) * x ^ (2 + e) := by
      have h5 : y ^ 2 * x ^ e ≤ x ^ (2 + e) := by
        have h6 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hyx 2
        calc y ^ 2 * x ^ e ≤ x ^ 2 * x ^ e := mul_le_mul_of_nonneg_right h6 (by positivity)
          _ = x ^ (2 + e) := (pow_add _ _ _).symm
      have h8 : C₃ * (y ^ 2 * x ^ e) ≤ C₃ * x ^ (2 + e) := mul_le_mul_of_nonneg_left h5 hC₃
      calc _ ≤ 19 * x ^ (2 + e) + C₃ * x ^ (2 + e) := by linarith
        _ = _ := by ring
    have h5 := pow_le_exp (A := A₀) (2 + e) hc0 (by linarith : 0 ≤ x) (hB₆.trans hBx)
    have h7 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) a)
    have h8 : a * ((19 + C₃) * x ^ (2 + e)) + 3 ≤ A₀ * x ^ (2 + e) := by
      rw [hA₀, add_mul]
      linarith
    linarith

/-- The threshold `ζ = exp (-M^(h+1))` of Lemma 14 is small enough for the cost `M^h`. -/
theorem threshold {M : ℝ} (hM : 1 ≤ M) (h : ℕ) {E : ℝ} (hE : E + 2 ≤ M) :
    Real.exp (-M ^ (h + 1)) < 1 / 2 ∧ Real.log (1 / Real.exp (-M ^ (h + 1))) = M ^ (h + 1) ∧
      2 * Real.exp (-M ^ (h + 1)) * Real.exp (M ^ h) ≤ Real.exp (-E) := by
  have h1 : ∀ h : ℕ, 1 ≤ M ^ h := fun h => one_le_pow₀ hM
  refine ⟨?_, ?_, ?_⟩
  · have h2 : Real.exp (-M ^ (h + 1)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_le_neg (h1 _))
    have h3 := Real.exp_neg_one_lt_d9
    linarith
  · rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  · have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : M - 1 ≤ M ^ (h + 1) - M ^ h := by
      have h4 : M ^ (h + 1) - M ^ h = M ^ h * (M - 1) := by ring
      rw [h4]
      exact le_mul_of_one_le_left (by linarith) (h1 h)
    rw [mul_assoc, ← Real.exp_add]
    calc 2 * Real.exp (-M ^ (h + 1) + M ^ h) ≤ Real.exp 1 * Real.exp (-M ^ (h + 1) + M ^ h) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (1 + (-M ^ (h + 1) + M ^ h)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- **The assembly for one mesh.** The lengths and thresholds of Lemma 14 are functions of the pitch. -/
theorem branch_of_passes {L q r₀ h₁ h₂ c₁ c₂ ρ : ℕ} [NeZero L] [NeZero q] {G : Scales L r₀} (A : MeshData G)
    {η E : ℝ} (hM10 : 10 ^ 10 ≤ A.m) (D : DiskPass q A.sq (1 / 10 ^ 8) ((A.m : ℝ) ^ h₁) c₁ η ρ)
    (hC : ∀ exc ξ, Nonempty (CorridorPass D (1 / (A.m : ℝ) ^ (2 * h₁ + 3)) ((A.m : ℝ) ^ h₂) c₂ exc ξ))
    (hρ : A.m ^ (h₁ + h₂ + 4) ≤ ρ) (hL : A.m ^ (h₁ + 4) ≤ L) (hE : E + 2 ≤ A.m)
    (hη : 6 * η ≤ Real.exp (-E)) : BranchSum (c₁ + c₂ + 8) ρ (Real.exp (-E)) (D.A * D.Aᴴ) := by
  obtain ⟨n1, n2⟩ := numbers (h₁ := h₁) (h₂ := h₂) hM10
  have hMr : (10 : ℝ) ^ 10 ≤ A.m := by exact_mod_cast hM10
  have hM1 : (1 : ℝ) ≤ A.m := by linarith
  have hM0 : (0 : ℝ) < A.m := by linarith
  have hMh : ∀ h : ℕ, (1 : ℝ) ≤ (A.m : ℝ) ^ h := fun h => one_le_pow₀ hM1
  obtain ⟨z1, z2, z3⟩ := threshold hM1 h₁ hE
  obtain ⟨z1', z2', z3'⟩ := threshold hM1 h₂ hE
  refine assembly (l₁ := 2) (ζ₁ := Real.exp (-(A.m : ℝ) ^ (h₁ + 1))) (d₁ := 100 * A.m ^ (h₁ + 1))
    (l₂ := 25 * A.m ^ (h₁ + 1)) (ζ₂ := Real.exp (-(A.m : ℝ) ^ (h₂ + 1))) (d₂ := 1200 * A.m ^ (h₁ + h₂ + 2))
    D hC A.dist_le_of_sq (n1.trans hρ) ?_ le_rfl (Real.exp_pos _) z1 (by positivity) (by norm_num) ?_ ?_
    (Real.exp_pos _) z1' (by positivity) ?_ ?_ (by omega) hη z3 z3'
  · -- the number of squares
    have h2 : L < (A.m + 1) * A.n := by
      have h3 := Nat.lt_div_mul_add (a := L) (b := A.n) A.n_pos
      calc L < L / A.n * A.n + A.n := h3
        _ = (A.m + 1) * A.n := by rw [add_mul, one_mul]; rfl
    have h3 : (2 * (100 * A.m ^ (h₁ + 1)) + 2) * (A.m + 1) < A.n * (A.m + 1) :=
      n2.trans_lt (hL.trans_lt (h2.trans_eq (mul_comm _ _)))
    exact (Nat.lt_of_mul_lt_mul_right h3).le
  · rw [z2]
    push_cast
    linarith [hMh (h₁ + 1)]
  · have := Nat.one_le_pow (h₁ + 1) A.m (by omega); omega
  · -- the accuracy of the second pass
    push_cast
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (A.m : ℝ) ^ (2 * h₁ + 3) = A.m * ((A.m : ℝ) ^ (h₁ + 1)) ^ 2 := by ring
    rw [e]
    have h2 : (0 : ℝ) ≤ ((A.m : ℝ) ^ (h₁ + 1)) ^ 2 := by positivity
    calc 1 * (3 * 10 ^ 6 * (25 * (A.m : ℝ) ^ (h₁ + 1)) ^ 2)
        = 1875000000 * ((A.m : ℝ) ^ (h₁ + 1)) ^ 2 := by ring
      _ ≤ A.m * ((A.m : ℝ) ^ (h₁ + 1)) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h2
      _ = _ := (one_mul _).symm
  · rw [z2']
    push_cast
    have e : (A.m : ℝ) ^ (h₁ + h₂ + 2) = (A.m : ℝ) ^ (h₁ + 1) * (A.m : ℝ) ^ (h₂ + 1) := by ring
    rw [e]
    have h2 : (A.m : ℝ) ^ (h₁ + 1) * 1 ≤ (A.m : ℝ) ^ (h₁ + 1) * (A.m : ℝ) ^ (h₂ + 1) :=
      mul_le_mul_of_nonneg_left (hMh _) (by positivity)
    linarith

end InitialFromPasses

open InitialFromPasses in
/-- **Theorem 2 from the two passes**, with the exponent `2 + e` for the size of the mesh. -/
theorem initialEnsemble_of_passes {q r₀ e : ℕ} [NeZero q] (h : MeshPasses q r₀ e) :
    InitialEnsemble q r₀ (2 + e) := by
  obtain ⟨F, h₁, h₂, c₁, c₂, C₁, hP⟩ := h
  obtain ⟨C₄, C₅, c, hC₄, hc, base⟩ := oriented_base r₀ 10000
  refine ⟨256 + (c₁ + c₂ + 8), h₁ + h₂ + 4, fun a C₀ => ?_⟩
  obtain ⟨C, s, key⟩ := exists_sizes F a (|C₀| + |C₁| + C₄ + C₅ + a) hc
  have hB : ∀ y, 1 ≤ y → ∀ D ≤ |C₀| + |C₁| + C₄ + C₅ + a, D * y ≤ Real.log (s y) := fun y hy D hD =>
    (mul_le_mul_of_nonneg_right hD (by linarith)).trans (key y hy).2.1
  have a0 := le_abs_self C₀
  have a0' := abs_nonneg C₀
  have a1 := le_abs_self C₁
  have a1' := abs_nonneg C₁
  have a5 : (0 : ℝ) ≤ C₅ := Nat.cast_nonneg _
  have a6 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  refine ⟨h₁ + 4, C, fun y => 10 ^ 8 * F.radius y (s y), s, fun y hy => ?_, ?_⟩
  · obtain ⟨g, -, h2, h3, h4⟩ := key y hy
    have hC₀ := F.one_le_C₀
    have hlog : 1 ≤ Real.log (s y) := le_trans (by nlinarith) g
    have hs1 : 1 < s y := by
      by_contra h
      have h5 : (s y : ℝ) ≤ 1 := by exact_mod_cast not_lt.mp h
      have h6 := Real.log_nonpos (Nat.cast_nonneg _) h5
      linarith
    have hs0 : (0 : ℝ) < s y := by exact_mod_cast zero_lt_one.trans hs1
    have hs2 : s y ≤ 10 ^ 8 * F.radius y (s y) := by omega
    refine ⟨hB y hy _ (by linarith), hs2, ?_, ?_, ?_⟩
    · have h5 := hB y hy a (by linarith)
      have h6 := Real.log_le_sub_one_of_pos hs0
      have h7 : (a : ℝ) ≤ a * y := le_mul_of_one_le_right a6 hy
      have h8 : (a : ℝ) ≤ s y := by linarith
      exact (by exact_mod_cast h8 : a ≤ s y).trans hs2
    · refine (Real.log_le_iff_le_exp ?_).mp h3
      exact_mod_cast (zero_lt_one.trans hs1).trans_le hs2
    · have h5 := hlog
      have h6 : min c 1 * Real.exp (Real.log (s y) / 8) ≤ 1 * s y := by
        refine mul_le_mul (min_le_right _ _) ?_ (Real.exp_pos _).le zero_le_one
        calc Real.exp (Real.log (s y) / 8) ≤ Real.exp (Real.log (s y)) := Real.exp_le_exp.mpr (by linarith)
          _ = s y := Real.exp_log hs0
      have h7 : (s y : ℝ) * 1 ≤ s y * Real.log (s y) := mul_le_mul_of_nonneg_left h5 hs0.le
      refine le_trans ?_ ((h6.trans_eq (one_mul _)).trans ((mul_one _).symm.le.trans h7))
      exact (le_add_of_nonneg_right (by norm_num)).trans h4
  · intro L _ b H G hM hs hL
    have hb := H.strength_nonneg
    have hy1 : 1 ≤ 1 + b := by linarith
    obtain ⟨g, -, h2, -, h4⟩ := key (1 + b) hy1
    have hB' := hB (1 + b) hy1
    clear key hB
    beta_reduce at hL ⊢
    rw [← hs] at g h2 h4 hB' hL ⊢
    set y := 1 + b with hy
    have hs0 : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
    have hL1 : 10 ^ 8 * F.radius y G.s ≤ L := (Nat.le_self_pow (by omega) _).trans hL
    obtain ⟨A, hA, hA1, hA2⟩ := F.exists_meshData y G hy1 g hM hL1
    set m := 10 ^ 8 * F.radius y G.s with hm
    have hM10 : 10 ^ 10 ≤ A.m := by have := G.s_pos; omega
    have hMs : G.s ≤ A.m := by omega
    have hpow : A.m ^ 2 ≤ m ^ (h₁ + h₂ + 4) := calc
      A.m ^ 2 ≤ A.m ^ (h₁ + h₂ + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left hA2 _
    obtain ⟨D, hD, hC⟩ := hP H G A hy1 g hM (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hL1)
      (hB' _ (by linarith)) hA hA2 (m ^ (h₁ + h₂ + 4))
      (le_trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)) hpow)
    -- the final error
    have hm0 : (0 : ℝ) < (m : ℕ) := by exact_mod_cast (by omega : 0 < m)
    have hη : (((m : ℕ) : ℝ) ^ a)⁻¹ = Real.exp (-(a * Real.log (m : ℕ))) := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
    have e8 : Real.exp (Real.log G.s / 8) = (G.s : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hs0]; congr 1; ring
    have h8 : a * Real.log (m : ℕ) + 3 ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) := by
      refine h4.trans ?_
      rw [e8]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hs0.le _) (min_le_right _ _)
    have h9 : a * Real.log (m : ℕ) + 3 ≤ c * (G.s * Real.log G.s) := by
      have hx1 : 1 ≤ Real.log G.s := le_trans (by nlinarith [F.one_le_C₀]) g
      have h5 : Real.exp (Real.log G.s / 8) ≤ G.s := by
        calc _ ≤ Real.exp (Real.log G.s) := Real.exp_le_exp.mpr (by linarith)
          _ = G.s := Real.exp_log hs0
      calc _ ≤ c * G.s := h4.trans (mul_le_mul (min_le_left _ _) h5 (Real.exp_pos _).le hc.le)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hs0.le hx1) hc.le
    have h10 : (G.s : ℝ) ^ (1 / 8 : ℝ) ≤ A.m := by
      have h5 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
      calc (G.s : ℝ) ^ (1 / 8 : ℝ) ≤ (G.s : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h5 (by norm_num)
        _ = G.s := Real.rpow_one _
        _ ≤ A.m := by exact_mod_cast hMs
    rw [hη]
    have hbranch := branch_of_passes A (E := a * Real.log (m : ℕ)) hM10 D hC (Nat.pow_le_pow_left hA2 _)
      ((Nat.pow_le_pow_left hA2 _).trans hL) (by linarith) (by
        have h5 : (6 : ℝ) ≤ Real.exp 3 := by
          have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
          linarith
        calc 6 * Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)) ≤ Real.exp 3 * Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
          _ = Real.exp (3 + -(G.s : ℝ) ^ (1 / 8 : ℝ)) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith))
    obtain ⟨-, ⟨b1, b2⟩, -, b3⟩ := base H G hM (hB' _ (by linarith))
    rw [b3, ← hD]
    refine BranchSum.conj (b1.mono le_rfl ?_) (fun g hg => Or.inr ((b2 g hg).trans ?_)) hbranch
    · have h5 := hB' C₅ (by linarith)
      have h6 := Real.log_le_sub_one_of_pos hs0
      have h7 : (C₅ : ℝ) ≤ C₅ * y := le_mul_of_one_le_right a5 hy1
      have h11 : (C₅ : ℝ) ≤ G.s := by linarith
      have h12 : C₅ ≤ G.s := by exact_mod_cast h11
      exact (Nat.mul_le_mul (h12.trans hMs) hMs).trans ((sq A.m).symm.le.trans hpow)
    · exact Real.exp_le_exp.mpr (by linarith)

/-- **Corollary 1 from the two passes**, with the exponent `2 + e`. -/
theorem blockDiameter_of_passes {q r₀ e : ℕ} [NeZero q] (h : 2 ≤ q → MeshPasses q r₀ e) :
    BlockDiameterTheorem q r₀ (2 + e) :=
  blockDiameter_of_initial fun hq => initialEnsemble_of_passes (h hq)

end GibbsDepth
