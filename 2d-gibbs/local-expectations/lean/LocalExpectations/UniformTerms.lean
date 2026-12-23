import GibbsDepth.AssemblyAux
import GibbsDepth.RingMarkov
import GibbsDepth.GibbsEntropy
import GibbsDepth.OrderOnSpins
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Positive combinations with few terms that are bounded below

The references of the two passes are positive combinations of positive operators on a bounded number of spins.
The labels of the measurement need a bounded number of terms, and every term has to be bounded below. This
file changes a combination by a small multiple of the identity such that both properties hold. The number of
terms and all bounds depend only on the number of spins, on the norm of the combination and on the allowed
change.

* `exists_combination`: Carathéodory's theorem for positive combinations. `exists_terms`: the same for
  operators on at most `n₀` spins, with `termNumber q n₀` terms.
* `exists_disk_terms`: a combination of operators that are comparable to multiples of the identity. This is
  the form of the references of the disks.
* `exists_corridor_terms`: a combination of products of positive operators on two disjoint sets. This is the
  form of the references of the corridors. The normalized trace `ntr` bounds the weights of the products.
* `le_smul_one`, `smul_one_le_mul_adj`: bounds of an operator by multiples of the identity.
* `termNumber_le_exp`, `inv_corridorLow_le`: the sizes of the number of terms and of the lower bounds.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations.UniformTerms
open Assembly CkgGap

/-! ### Operator bounds -/

section Order
variable {n : Type*} [Fintype n] [DecidableEq n] {X Y K : Matrix n n ℂ} {c c' : ℝ}

theorem le_smul_one (hX : X.IsHermitian) (h : ‖X‖ ≤ c) : X ≤ (c : ℂ) • 1 := by
  letI : CStarAlgebra (Matrix n n ℂ) := {}
  have h₁ := IsSelfAdjoint.le_algebraMap_norm_self (a := X) (ha := hX)
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] at h₁
  exact h₁.trans (OrderOnSpins.smul_mono_left PosSemidef.one h)

theorem norm_le_of_le (hX : X.PosSemidef) (h : X ≤ Y) : ‖X‖ ≤ ‖Y‖ := by
  letI : CStarAlgebra (Matrix n n ℂ) := {}
  exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (nonneg_iff_posSemidef.mpr hX) h

theorem norm_smul_one_le (hc : 0 ≤ c) : ‖(c : ℂ) • (1 : Matrix n n ℂ)‖ ≤ c := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  exact mul_le_of_le_one_right hc (norm_one_submatrix_le Function.injective_id)

theorem norm_le_of_le_smul_one (hX : X.PosSemidef) (hc : 0 ≤ c) (h : X ≤ (c : ℂ) • 1) : ‖X‖ ≤ c :=
  (norm_le_of_le hX h).trans (norm_smul_one_le hc)

/-- A lower bound for `K K†` from a bound for the inverse. -/
theorem smul_one_le_mul_adj (hK : IsUnit K) (hc : 0 < c) (h : ‖K⁻¹‖ ≤ c) :
    (((c ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ K * Kᴴ := by
  have hdet := (isUnit_iff_isUnit_det _).mp hK
  have h₁ : K⁻¹ * (K⁻¹)ᴴ ≤ ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    refine le_smul_one (isHermitian_mul_conjTranspose_self _) ((norm_mul_le _ _).trans ?_)
    rw [← star_eq_conjTranspose, norm_star, sq]
    exact mul_le_mul h h (norm_nonneg _) hc.le
  have h₂ := (Matrix.le_iff.mp h₁).mul_mul_conjTranspose_same K
  have h₃ : K * (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - K⁻¹ * (K⁻¹)ᴴ) * Kᴴ =
      ((c ^ 2 : ℝ) : ℂ) • (K * Kᴴ) - 1 := by
    have h₄ : K * (K⁻¹ * (K⁻¹)ᴴ) * Kᴴ = 1 := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul, ← conjTranspose_mul,
        mul_nonsing_inv _ hdet, conjTranspose_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, h₄, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [h₃] at h₂
  have h₅ := OrderOnSpins.smul_mono_right (Matrix.le_iff.mpr h₂) (inv_nonneg.mpr (sq_nonneg c))
  rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_pos hc 2).ne', Complex.ofReal_one,
    one_smul] at h₅

end Order

/-! ### Carathéodory's theorem for cones -/

/-- **Carathéodory's theorem for positive combinations.** In a space of dimension less than `N`, a positive
combination of a nonempty family is a positive combination of `N` of its members. -/
theorem exists_combination {E ι : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    [Nonempty ι] (v : ι → E) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {N : ℕ} (hN : Module.finrank ℝ E + 1 ≤ N) :
    ∃ (i : Fin N → ι) (w : Fin N → ℝ), (∀ j, 0 ≤ w j) ∧ ∑ j, w j • v (i j) = ∑ x, a x • v x := by
  classical
  have x₀ : ι := Classical.arbitrary ι
  rcases (sum_nonneg fun x _ => ha x : 0 ≤ ∑ x, a x).eq_or_lt with h₀ | h₀
  · have h₁ : ∀ x, a x = 0 := fun x => (sum_eq_zero_iff_of_nonneg fun x _ => ha x).mp h₀.symm x (mem_univ x)
    exact ⟨fun _ => x₀, 0, fun _ => le_rfl, by simp [h₁]⟩
  set s := ∑ x, a x with hs
  have h₁ : ∑ x, (a x / s) • v x ∈ convexHull ℝ (Set.range v) := by
    refine (convex_convexHull ℝ _).sum_mem (fun x _ => div_nonneg (ha x) h₀.le) ?_ fun x _ =>
      subset_convexHull ℝ _ ⟨x, rfl⟩
    rw [← sum_div, ← hs, div_self h₀.ne']
  obtain ⟨κ, _, z, w, h₂, h₃, h₄, -, h₅⟩ := eq_pos_convex_span_of_mem_convexHull h₁
  have hcard : Fintype.card κ ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact (h₃.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)).trans hN
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  choose g hg using fun k => h₂ ⟨k, rfl⟩
  refine ⟨Function.extend f g fun _ => x₀, Function.extend f (fun k => s * w k) 0, fun j => ?_, ?_⟩
  · by_cases hj : ∃ k, f k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [f.injective.extend_apply]
      exact mul_nonneg h₀.le (h₄ k).le
    · rw [Function.extend_apply' _ _ _ hj]; exact le_rfl
  · rw [← Fintype.sum_of_injective f f.injective (fun k => (s * w k) • z k) _ (fun j hj => ?_) fun k => ?_]
    · calc ∑ k, (s * w k) • z k = s • ∑ k, w k • z k := by
            rw [smul_sum]; exact sum_congr rfl fun k _ => mul_smul _ _ _
        _ = ∑ x, a x • v x := by
            rw [h₅, smul_sum]
            exact sum_congr rfl fun x _ => by rw [smul_smul, mul_div_cancel₀ _ h₀.ne']
    · have hj' : ¬ ∃ k, f k = j := fun ⟨k, hk⟩ => hj ⟨k, hk⟩
      rw [Function.extend_apply' _ _ _ hj', Pi.zero_apply, zero_smul]
    · rw [f.injective.extend_apply, f.injective.extend_apply, hg]

/-- The number of terms that is sufficient for operators on at most `n₀` spins. -/
def termNumber (q n₀ : ℕ) : ℕ := 2 * (q ^ n₀) ^ 2 + 1

/-! ### Exponential bounds

All logarithms are measured in one number `X ≥ 1`. In the two passes `X = (1 + b) (m + 1)²`. -/

section Sizes
variable {x y c d X : ℝ}

theorem le_exp_mul (hc : 0 ≤ c) (hX : 1 ≤ X) : c ≤ Real.exp (c * X) := by
  have h₁ : c ≤ c * X := le_mul_of_one_le_right hc hX
  linarith [Real.add_one_le_exp (c * X)]

theorem mul_le_exp_mul (hy : 0 ≤ y) (h₁ : x ≤ Real.exp (c * X)) (h₂ : y ≤ Real.exp (d * X)) :
    x * y ≤ Real.exp ((c + d) * X) := by
  rw [add_mul, Real.exp_add]
  exact mul_le_mul h₁ h₂ hy (Real.exp_pos _).le

theorem exp_mul_mono (hX : 0 ≤ X) (h : c ≤ d) : Real.exp (c * X) ≤ Real.exp (d * X) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hX)

/-- The dimension of the space of `m²` spins. -/
theorem pow_sq_le_exp (q m : ℕ) (hX : ((m : ℝ) + 1) ^ 2 ≤ X) : (q : ℝ) ^ (m ^ 2) ≤ Real.exp (q * X) := by
  have h₁ : (q : ℝ) ≤ Real.exp q := by linarith [Real.add_one_le_exp (q : ℝ)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (q : ℝ) ^ (m ^ 2) ≤ Real.exp q ^ (m ^ 2) := pow_le_pow_left₀ (Nat.cast_nonneg q) h₁ _
    _ = Real.exp (q * (m : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    _ ≤ Real.exp (q * X) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg q))

/-- **The number of terms** for operators on `m²` spins. -/
theorem termNumber_le_exp (q m : ℕ) (hX : ((m : ℝ) + 1) ^ 2 ≤ X) :
    (termNumber q (m ^ 2) : ℝ) ≤ Real.exp ((2 * q + 2) * X) := by
  have hX1 : 1 ≤ X := le_trans (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hX
  have h₁ := pow_sq_le_exp q m hX
  have h₂ : ((q : ℝ) ^ (m ^ 2)) ^ 2 ≤ Real.exp (2 * q * X) := by
    calc ((q : ℝ) ^ (m ^ 2)) ^ 2 ≤ Real.exp (q * X) ^ 2 := pow_le_pow_left₀ (by positivity) h₁ 2
      _ = Real.exp (2 * q * X) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h₃ : 1 ≤ Real.exp (2 * q * X) := Real.one_le_exp (by positivity)
  have h₄ : 3 ≤ Real.exp (2 * X) := by linarith [Real.add_one_le_exp (2 * X)]
  rw [termNumber]
  push_cast
  calc 2 * ((q : ℝ) ^ (m ^ 2)) ^ 2 + 1 ≤ Real.exp (2 * q * X) * 3 := by linarith
    _ ≤ Real.exp (2 * q * X) * Real.exp (2 * X) := mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- A sum of two bounds and one. -/
theorem add_one_add_le_exp (hX : 1 ≤ X) (hc : 0 ≤ c) (hd : 0 ≤ d) (h₁ : x ≤ Real.exp (c * X))
    (h₂ : y ≤ Real.exp (d * X)) : x + 1 + y ≤ Real.exp ((c + d + 2) * X) := by
  have h₃ := h₁.trans (exp_mul_mono (by linarith) (by linarith : c ≤ c + d))
  have h₄ := h₂.trans (exp_mul_mono (by linarith) (by linarith : d ≤ c + d))
  have h₅ : 1 ≤ Real.exp ((c + d) * X) := Real.one_le_exp (by positivity)
  have h₆ : 3 ≤ Real.exp (2 * X) := by linarith [Real.add_one_le_exp (2 * X)]
  calc x + 1 + y ≤ Real.exp ((c + d) * X) * 3 := by linarith
    _ ≤ Real.exp ((c + d) * X) * Real.exp (2 * X) := mul_le_mul_of_nonneg_left h₆ (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The unit of the two passes. -/
theorem sq_le_unit {b : ℝ} {m : ℕ} (hb : 0 ≤ b) : ((m : ℝ) + 1) ^ 2 ≤ (1 + b) * ((m : ℝ) + 1) ^ 2 ∧
    1 ≤ (1 + b) * ((m : ℝ) + 1) ^ 2 ∧ (1 + b) * m ≤ (1 + b) * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h₁ : ((m : ℝ) + 1) ^ 2 ≤ (1 + b) * ((m : ℝ) + 1) ^ 2 :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  exact ⟨h₁, le_trans (by nlinarith) h₁, mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)⟩

theorem exp_cost_le {κ b : ℝ} {m : ℕ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) :
    Real.exp (κ * (1 + b) * m) ≤ Real.exp (κ * ((1 + b) * ((m : ℝ) + 1) ^ 2)) := by
  rw [mul_assoc]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sq_le_unit hb).2.2 hκ)

/-- The bound for the squares of the matrices `K`. -/
theorem two_mul_sq_exp_le {κ b : ℝ} {m : ℕ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) :
    2 * (2 * Real.exp (κ * (1 + b) * m)) ^ 2 ≤ Real.exp ((8 + 2 * κ) * ((1 + b) * ((m : ℝ) + 1) ^ 2)) := by
  have h₁ := exp_cost_le (m := m) hκ hb
  have h₂ := mul_le_exp_mul (Real.exp_pos _).le h₁ h₁
  have h₃ := mul_le_exp_mul (by positivity)
    (le_exp_mul (by norm_num : (0 : ℝ) ≤ 8) (sq_le_unit (m := m) hb).2.1) h₂
  calc 2 * (2 * Real.exp (κ * (1 + b) * m)) ^ 2 =
        8 * (Real.exp (κ * (1 + b) * m) * Real.exp (κ * (1 + b) * m)) := by ring
    _ ≤ _ := h₃.trans_eq (by ring_nf)

end Sizes

section Spins
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {Z Z₁ Z₂ : Finset V} {n₀ : ℕ}

/-- A positive combination of operators on at most `n₀` spins is one of `termNumber q n₀` of them. -/
theorem exists_terms {ι : Type*} [Fintype ι] [Nonempty ι] {W : ι → Op V q} (hW : ∀ i, SupportedOn Z (W i))
    (hZ : #Z ≤ n₀) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∃ (i : Fin (termNumber q n₀) → ι) (w : Fin (termNumber q n₀) → ℝ), (∀ j, 0 ≤ w j) ∧
      ∑ j, (w j : ℂ) • W (i j) = ∑ x, (a x : ℂ) • W x := by
  have hd : Module.finrank ℝ (Matrix (Z → Fin q) (Z → Fin q) ℂ) + 1 ≤ termNumber q n₀ := by
    rw [Module.finrank_matrix, Complex.finrank_real_complex, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, termNumber]
    have h₁ : q ^ #Z ≤ q ^ n₀ := Nat.pow_le_pow_right (NeZero.pos q) hZ
    have h₂ := Nat.pow_le_pow_left h₁ 2
    nlinarith
  obtain ⟨i, w, hw, h⟩ := exists_combination (fun x => restrict Z (W x)) a ha hd
  refine ⟨i, w, hw, ?_⟩
  have h₁ := congrArg (embed Z) h
  simp only [← Complex.coe_smul, map_sum, map_smul, embed_restrict (hW _)] at h₁
  exact h₁

/-- **The reference of a disk.** A positive combination of operators `W x` that are comparable to `τ x` agrees
with a combination of `termNumber q n₀` of them, up to a small multiple of the identity, such that every term
is bounded below. -/
theorem exists_disk_terms {ι : Type*} [Fintype ι] [Nonempty ι] {W : ι → Op V q}
    (hW : ∀ i, SupportedOn Z (W i)) (hZ : #Z ≤ n₀) {a τ : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hτ : ∀ i, 0 < τ i)
    {lo up ε : ℝ} (hlo : 0 ≤ lo) (hε : 0 ≤ ε) (h₁ : ∀ i, ((lo * τ i : ℝ) : ℂ) • (1 : Op V q) ≤ W i)
    (h₂ : ∀ i, W i ≤ ((up * τ i : ℝ) : ℂ) • (1 : Op V q)) :
    ∃ (i : Fin (termNumber q n₀) → ι) (w : Fin (termNumber q n₀) → ℝ), (∀ j, 0 ≤ w j) ∧
      (∀ j, ((ε * lo : ℝ) : ℂ) • (1 : Op V q) ≤ (w j : ℂ) • W (i j)) ∧
      ∑ x, (a x : ℂ) • W x ≤ ∑ j, (w j : ℂ) • W (i j) ∧
      ∑ j, (w j : ℂ) • W (i j) ≤
        ∑ x, (a x : ℂ) • W x + ((termNumber q n₀ * (ε * up) : ℝ) : ℂ) • (1 : Op V q) := by
  obtain ⟨i, w, hw, h⟩ := exists_terms hW hZ ha
  have hε' : ∀ j, 0 ≤ ε / τ (i j) := fun j => div_nonneg hε (hτ _).le
  have hpos : ∀ x, (0 : Op V q) ≤ W x := fun x => by
    refine le_trans ?_ (h₁ x)
    have := OrderOnSpins.smul_mono_left (S := (1 : Op V q)) PosSemidef.one (mul_nonneg hlo (hτ x).le)
    rwa [Complex.ofReal_zero, zero_smul] at this
  have hsmul : ∀ {r : ℝ} (_ : 0 ≤ r) x, (0 : Op V q) ≤ (r : ℂ) • W x := fun {r} hr x => by
    have := OrderOnSpins.smul_mono_right (hpos x) hr
    rwa [smul_zero] at this
  have hsplit : ∀ j, ((w j + ε / τ (i j) : ℝ) : ℂ) • W (i j) =
      (w j : ℂ) • W (i j) + ((ε / τ (i j) : ℝ) : ℂ) • W (i j) := fun j => by
    rw [Complex.ofReal_add, add_smul]
  have hlow : ∀ j, ((ε * lo : ℝ) : ℂ) • (1 : Op V q) ≤ ((ε / τ (i j) : ℝ) : ℂ) • W (i j) := fun j => by
    have := OrderOnSpins.smul_mono_right (h₁ (i j)) (hε' j)
    rwa [smul_smul, ← Complex.ofReal_mul,
      show ε / τ (i j) * (lo * τ (i j)) = ε * lo by have := (hτ (i j)).ne'; field_simp] at this
  have hupp : ∀ j, ((ε / τ (i j) : ℝ) : ℂ) • W (i j) ≤ ((ε * up : ℝ) : ℂ) • (1 : Op V q) := fun j => by
    have := OrderOnSpins.smul_mono_right (h₂ (i j)) (hε' j)
    rwa [smul_smul, ← Complex.ofReal_mul,
      show ε / τ (i j) * (up * τ (i j)) = ε * up by have := (hτ (i j)).ne'; field_simp] at this
  refine ⟨i, fun j => w j + ε / τ (i j), fun j => add_nonneg (hw j) (hε' j), fun j => ?_, ?_, ?_⟩
  · rw [hsplit]
    exact (hlow j).trans (le_add_of_nonneg_left (hsmul (hw j) _))
  · rw [← h]
    refine sum_le_sum fun j _ => ?_
    rw [hsplit]
    exact le_add_of_nonneg_right (hsmul (hε' j) _)
  · rw [← h, sum_congr rfl fun j _ => hsplit j, sum_add_distrib]
    refine add_le_add_right ((sum_le_sum fun j _ => hupp j).trans (le_of_eq ?_)) _
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    push_cast
    rfl

/-! ### The normalized trace -/

/-- The normalized trace. -/
def ntr (A : Op V q) : ℝ := ((q : ℝ) ^ Fintype.card V)⁻¹ * (trace A).re

omit [NeZero q] in
theorem ntr_mono {A B : Op V q} (h : A ≤ B) : ntr A ≤ ntr B := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₁ := (Matrix.le_iff.mp h).trace_nonneg
  rw [trace_sub] at h₁
  have h₂ := (Complex.le_def.mp h₁).1
  simpa using h₂

omit [NeZero q] in
theorem ntr_smul (A : Op V q) (r : ℝ) : ntr ((r : ℂ) • A) = r * ntr A := by
  rw [ntr, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ntr]; ring

theorem ntr_one : ntr (1 : Op V q) = 1 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h₁ : (trace (1 : Op V q)).re = (q : ℝ) ^ Fintype.card V := by
    rw [trace_one, Fintype.card_fun, Fintype.card_fin]
    norm_cast
  rw [ntr, h₁, inv_mul_cancel₀ (pow_pos hq _).ne']

theorem ntr_le_norm {A : Op V q} (hA : A.IsHermitian) : ntr A ≤ ‖A‖ := by
  have := ntr_mono (le_smul_one hA le_rfl)
  rwa [ntr_smul, ntr_one, mul_one] at this

theorem norm_le_ntr {A : Op V q} (hA : A.PosSemidef) (hs : SupportedOn Z A) : ‖A‖ ≤ (q : ℝ) ^ #Z * ntr A := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h₁ : ‖A‖ ≤ (trace (restrict Z A)).re := by
    conv_lhs => rw [← embed_restrict hs]
    exact (norm_embed_le _).trans (GibbsEntropy.norm_le_trace (restrict_posSemidef Z hA))
  refine h₁.trans (le_of_eq ?_)
  have h₂ : (((q : ℂ) ^ #Zᶜ)⁻¹ * trace A).re = ((q : ℝ) ^ #Zᶜ)⁻¹ * (trace A).re := by
    rw [show ((q : ℂ) ^ #Zᶜ)⁻¹ = (((((q : ℝ) ^ #Zᶜ)⁻¹ : ℝ)) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  have h₃ : (q : ℝ) ^ Fintype.card V = (q : ℝ) ^ #Z * (q : ℝ) ^ #Zᶜ := by
    rw [← pow_add, card_add_card_compl]
  have h₄ : (q : ℝ) ^ #Z ≠ 0 := (pow_pos hq _).ne'
  rw [trace_restrict, h₂, ntr, h₃, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h₄, one_mul]

omit [NeZero q] in
theorem ntr_mul {A B : Op V q} (hA : A.PosSemidef) (hB : B.PosSemidef) (sA : SupportedOn Z₁ A)
    (sB : SupportedOn Z₂ B) (hd : Disjoint Z₁ Z₂) : ntr (A * B) = ntr A * ntr B := by
  have h₁ := GibbsDepth.RingMarkov.trace_mul_of_disjoint sA (sB.mono (subset_compl_iff_disjoint_left.mpr hd))
  have h₂ : ∀ {A : Op V q}, A.PosSemidef → trace A = (((trace A).re : ℝ) : ℂ) := fun hA =>
    Complex.eq_re_of_ofReal_le (r := 0) (by rw [Complex.ofReal_zero]; exact hA.trace_nonneg)
  have h₃ : (trace (A * B)).re = ((q : ℝ) ^ Fintype.card V)⁻¹ * (trace A).re * (trace B).re := by
    rw [h₁, h₂ hA, h₂ hB, show ((q : ℂ) ^ Fintype.card V)⁻¹ =
      (((((q : ℝ) ^ Fintype.card V)⁻¹ : ℝ)) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
  rw [ntr, ntr, ntr, h₃]; ring

/-! ### The references of the corridors -/

omit [NeZero q] in
theorem shift_mul_shift (X Y : Op V q) (s d : ℂ) : (s • (X + d • 1)) * (s • (Y + d • 1)) =
    (s * s) • (X * Y) + ((s * s * d) • (X + Y) + (s * s * d ^ 2) • 1) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul]
  module

/-- The lower bound for the factors in the reference of a corridor. -/
def corridorLow (q n₀ : ℕ) (B ε : ℝ) : ℝ :=
  √(ε / (2 * termNumber q n₀)) * (ε / (6 * termNumber q n₀ * ((q : ℝ) ^ n₀ * B + 1)))

omit [Fintype V] [DecidableEq V] [NeZero q] in
theorem corridorLow_pos {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) : 0 < corridorLow q n₀ B ε := by
  have hN : (0 : ℝ) < termNumber q n₀ := by rw [termNumber]; positivity
  unfold corridorLow
  positivity

omit [Fintype V] [DecidableEq V] in
/-- The size of the lower bound for the factors in the reference of a corridor. -/
theorem inv_corridorLow_le {m : ℕ} {B ε X β γ : ℝ} (hX : ((m : ℝ) + 1) ^ 2 ≤ X) (hB : 1 ≤ B) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hB' : B ≤ Real.exp (β * X)) (hε' : ε⁻¹ ≤ Real.exp (γ * X)) :
    (corridorLow q (m ^ 2) B ε)⁻¹ ≤ Real.exp ((5 * q + 18 + β + 2 * γ) * X) := by
  have hX1 : 1 ≤ X := le_trans (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hX
  have hN : (1 : ℝ) ≤ termNumber q (m ^ 2) := by rw [termNumber]; exact_mod_cast Nat.le_add_left 1 _
  have hNe := termNumber_le_exp q m hX
  set N : ℝ := ((termNumber q (m ^ 2) : ℕ) : ℝ) with hNdef
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (m ^ 2) := one_le_pow₀ (by exact_mod_cast NeZero.pos q)
  have hD : (q : ℝ) ^ (m ^ 2) * B + 1 ≤ Real.exp ((q + β + 2) * X) := by
    have h₁ : 1 ≤ (q : ℝ) ^ (m ^ 2) * B := one_le_mul_of_one_le_of_one_le hq1 hB
    have h₂ := mul_le_exp_mul (by linarith) (pow_sq_le_exp q m hX) hB'
    have h₃ := mul_le_exp_mul zero_le_two h₂ (le_exp_mul (zero_le_two (α := ℝ)) hX1)
    linarith
  -- the root is larger than its argument
  have h₁ : ε / (2 * N) ≤ √(ε / (2 * N)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h₂ : ε / (2 * N) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h₃ : 0 ≤ ε / (2 * N) := by positivity
    nlinarith
  have hlow : ε / (2 * N) * (ε / (6 * N * ((q : ℝ) ^ (m ^ 2) * B + 1))) ≤ corridorLow q (m ^ 2) B ε :=
    mul_le_mul_of_nonneg_right h₁ (by positivity)
  refine (inv_anti₀ (by positivity) hlow).trans ?_
  have e : (ε / (2 * N) * (ε / (6 * N * ((q : ℝ) ^ (m ^ 2) * B + 1))))⁻¹ =
      12 * (N * N) * (ε⁻¹ * ε⁻¹) * ((q : ℝ) ^ (m ^ 2) * B + 1) := by field_simp; ring
  rw [e]
  have h₄ := mul_le_exp_mul (by positivity) (le_exp_mul (by norm_num : (0 : ℝ) ≤ 12) hX1)
    (mul_le_exp_mul (by positivity) hNe hNe)
  have h₅ := mul_le_exp_mul (by positivity) h₄ (mul_le_exp_mul (by positivity) hε' hε')
  refine (mul_le_exp_mul (by positivity) h₅ hD).trans (exp_mul_mono (by linarith) (by linarith))

/-- **The reference of a corridor.** A positive combination of products of positive operators on the two sides
agrees with a sum of `termNumber q n₀` products of operators that are bounded below, up to a small multiple of
the identity. -/
theorem exists_corridor_terms {ι : Type*} [Fintype ι] [Nonempty ι] {P₁ P₂ : ι → Op V q}
    (h₁ : ∀ i, (P₁ i).PosSemidef ∧ SupportedOn Z₁ (P₁ i))
    (h₂ : ∀ i, (P₂ i).PosSemidef ∧ SupportedOn Z₂ (P₂ i))
    (hd : Disjoint Z₁ Z₂) (hZ : #(Z₁ ∪ Z₂) ≤ n₀) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {B ε : ℝ}
    (hS : ‖∑ i, (c i : ℂ) • (P₁ i * P₂ i)‖ ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Q₁ Q₂ : Fin (termNumber q n₀) → Op V q,
      (∀ j, ((corridorLow q n₀ B ε : ℝ) : ℂ) • (1 : Op V q) ≤ Q₁ j ∧ SupportedOn Z₁ (Q₁ j)) ∧
      (∀ j, ((corridorLow q n₀ B ε : ℝ) : ℂ) • (1 : Op V q) ≤ Q₂ j ∧ SupportedOn Z₂ (Q₂ j)) ∧
      ∑ i, (c i : ℂ) • (P₁ i * P₂ i) ≤ ∑ j, Q₁ j * Q₂ j ∧
      ∑ j, Q₁ j * Q₂ j ≤ ∑ i, (c i : ℂ) • (P₁ i * P₂ i) + (ε : ℂ) • (1 : Op V q) := by
  set S := ∑ i, (c i : ℂ) • (P₁ i * P₂ i) with hSdef
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hprod : ∀ i, (P₁ i * P₂ i).PosSemidef := fun i =>
    posSemidef_mul_of_disjoint (h₁ i).1 (h₂ i).1 (h₁ i).2 (h₂ i).2 hd
  obtain ⟨i, w, hw, hs⟩ := exists_terms (Z := Z₁ ∪ Z₂) (W := fun i => P₁ i * P₂ i)
    (fun i => ((h₁ i).2.mono subset_union_left).mul ((h₂ i).2.mono subset_union_right)) hZ hc
  rw [← hSdef] at hs
  have hterm : ∀ j, ((w j : ℂ) • (P₁ (i j) * P₂ (i j))).PosSemidef := fun j =>
    posSemidef_smul_nonneg (hprod _) (hw j)
  have hB : 0 ≤ B := (norm_nonneg _).trans hS
  -- the normalized operators and their weights
  set a : Fin (termNumber q n₀) → ℝ := fun j => w j * (‖P₁ (i j)‖ * ‖P₂ (i j)‖) with ha
  set A : ℝ := (q : ℝ) ^ n₀ * B with hA
  have hA0 : 0 ≤ A := by positivity
  have ha0 : ∀ j, 0 ≤ a j := fun j => mul_nonneg (hw j) (by positivity)
  have haA : ∀ j, a j ≤ A := fun j => by
    have e₁ := norm_le_ntr (h₁ (i j)).1 (h₁ (i j)).2
    have e₂ := norm_le_ntr (h₂ (i j)).1 (h₂ (i j)).2
    have e₃ : (w j : ℂ) • (P₁ (i j) * P₂ (i j)) ≤ S := by
      rw [← hs]
      exact single_le_sum (f := fun j => (w j : ℂ) • (P₁ (i j) * P₂ (i j)))
        (fun j _ => nonneg_iff_posSemidef.mpr (hterm j)) (mem_univ j)
    have hSh : S.IsHermitian := by
      rw [← hs]
      exact (posSemidef_sum _ fun j _ => hterm j).1
    have e₄ := ((ntr_mono e₃).trans (ntr_le_norm hSh)).trans hS
    rw [ntr_smul, ntr_mul (h₁ (i j)).1 (h₂ (i j)).1 (h₁ (i j)).2 (h₂ (i j)).2 hd] at e₄
    have e₅ : (q : ℝ) ^ #Z₁ * (q : ℝ) ^ #Z₂ ≤ (q : ℝ) ^ n₀ := by
      rw [← pow_add, ← card_union_of_disjoint hd]
      exact pow_le_pow_right₀ hq1 hZ
    calc a j ≤ w j * (((q : ℝ) ^ #Z₁ * ntr (P₁ (i j))) * ((q : ℝ) ^ #Z₂ * ntr (P₂ (i j)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul e₁ e₂ (norm_nonneg _) ((norm_nonneg _).trans e₁)) (hw j)
      _ = ((q : ℝ) ^ #Z₁ * (q : ℝ) ^ #Z₂) * (w j * (ntr (P₁ (i j)) * ntr (P₂ (i j)))) := by ring
      _ ≤ ((q : ℝ) ^ #Z₁ * (q : ℝ) ^ #Z₂) * B := mul_le_mul_of_nonneg_left e₄ (by positivity)
      _ ≤ A := mul_le_mul_of_nonneg_right e₅ hB
  set R : (ι → Op V q) → Fin (termNumber q n₀) → Op V q :=
    fun P j => ((‖P (i j)‖⁻¹ : ℝ) : ℂ) • P (i j) with hR
  have hRn : ∀ P j, ‖R P j‖ ≤ 1 := fun P j => by
    rw [hR]
    dsimp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_le_one
  have hRe : ∀ P j, ((‖P (i j)‖ : ℝ) : ℂ) • R P j = P (i j) := fun P j => by
    rw [hR]
    dsimp only
    rw [smul_smul, ← Complex.ofReal_mul]
    by_cases h : ‖P (i j)‖ = 0
    · rw [norm_eq_zero.mp h, smul_zero]
    · rw [mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]
  have hR₁ : ∀ j, (R P₁ j).PosSemidef ∧ SupportedOn Z₁ (R P₁ j) := fun j =>
    ⟨posSemidef_smul_nonneg (h₁ _).1 (inv_nonneg.mpr (norm_nonneg _)), (h₁ _).2.smul _⟩
  have hR₂ : ∀ j, (R P₂ j).PosSemidef ∧ SupportedOn Z₂ (R P₂ j) := fun j =>
    ⟨posSemidef_smul_nonneg (h₂ _).1 (inv_nonneg.mpr (norm_nonneg _)), (h₂ _).2.smul _⟩
  have hSa : S = ∑ j, (a j : ℂ) • (R P₁ j * R P₂ j) := by
    rw [← hs]
    refine sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← hRe P₁ j, ← hRe P₂ j]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    rw [ha]; ring
  -- the two small numbers
  have hN : (1 : ℝ) ≤ termNumber q n₀ := by
    rw [termNumber]
    exact_mod_cast Nat.le_add_left 1 _
  set δ₁ : ℝ := ε / (2 * termNumber q n₀) with hδ₁
  set δ₂ : ℝ := ε / (6 * termNumber q n₀ * (A + 1)) with hδ₂
  have d₁ : 0 < δ₁ := by positivity
  have d₂ : 0 < δ₂ := by positivity
  have d₁' : δ₁ ≤ 1 := by
    rw [hδ₁, div_le_one (by positivity)]; linarith
  have d₂' : δ₂ ≤ 1 := by
    rw [hδ₂, div_le_one (by positivity)]; nlinarith
  have hsum : termNumber q n₀ * (δ₁ + 3 * ((A + 1) * δ₂)) = ε := by
    rw [hδ₁, hδ₂]; field_simp; ring
  have hlow : corridorLow q n₀ B ε = √δ₁ * δ₂ := rfl
  set Q : (ι → Op V q) → Fin (termNumber q n₀) → Op V q := fun P j =>
    ((√(a j + δ₁) : ℝ) : ℂ) • (R P j + (δ₂ : ℂ) • 1) with hQ
  have hQge : ∀ P j, (R P j).PosSemidef → ((√δ₁ * δ₂ : ℝ) : ℂ) • (1 : Op V q) ≤ Q P j := fun P j h => by
    have e₁ : (δ₂ : ℂ) • (1 : Op V q) ≤ R P j + (δ₂ : ℂ) • 1 :=
      le_add_of_nonneg_left (nonneg_iff_posSemidef.mpr h)
    have e₂ : √δ₁ ≤ √(a j + δ₁) := Real.sqrt_le_sqrt (by linarith [ha0 j])
    have e₃ : ((√δ₁ * δ₂ : ℝ) : ℂ) • (1 : Op V q) ≤ ((√(a j + δ₁) * δ₂ : ℝ) : ℂ) • (1 : Op V q) :=
      OrderOnSpins.smul_mono_left PosSemidef.one (mul_le_mul_of_nonneg_right e₂ d₂.le)
    refine e₃.trans ?_
    rw [Complex.ofReal_mul, ← smul_smul]
    exact OrderOnSpins.smul_mono_right e₁ (Real.sqrt_nonneg _)
  -- the errors
  set E : Fin (termNumber q n₀) → Op V q := fun j => (δ₁ : ℂ) • (R P₁ j * R P₂ j) +
    ((((a j + δ₁) * δ₂ : ℝ) : ℂ) • (R P₁ j + R P₂ j) + (((a j + δ₁) * δ₂ ^ 2 : ℝ) : ℂ) • 1) with hE
  have hQE : ∀ j, Q P₁ j * Q P₂ j = (a j : ℂ) • (R P₁ j * R P₂ j) + E j := fun j => by
    have e₁ : ((√(a j + δ₁) : ℝ) : ℂ) * ((√(a j + δ₁) : ℝ) : ℂ) = (a j : ℂ) + δ₁ := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [ha0 j]), Complex.ofReal_add]
    rw [hQ, hE]
    dsimp only
    rw [shift_mul_shift, e₁]
    generalize R P₁ j * R P₂ j = X
    generalize R P₁ j + R P₂ j = Y
    push_cast
    module
  have hEpos : ∀ j, (E j).PosSemidef := fun j => by
    have e₀ : 0 ≤ a j + δ₁ := by linarith [ha0 j]
    refine (posSemidef_smul_nonneg (posSemidef_mul_of_disjoint (hR₁ j).1 (hR₂ j).1 (hR₁ j).2 (hR₂ j).2 hd)
      d₁.le).add ((posSemidef_smul_nonneg ((hR₁ j).1.add (hR₂ j).1) (by positivity)).add
        (posSemidef_smul_nonneg PosSemidef.one (by positivity)))
  have hEn : ∀ j, ‖E j‖ ≤ δ₁ + 3 * ((A + 1) * δ₂) := fun j => by
    have e₀ : 0 ≤ a j + δ₁ := by linarith [ha0 j]
    have e₁ : a j + δ₁ ≤ A + 1 := by linarith [haA j]
    have n₁ : ‖(δ₁ : ℂ) • (R P₁ j * R P₂ j)‖ ≤ δ₁ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg d₁.le]
      refine mul_le_of_le_one_right d₁.le ((norm_mul_le _ _).trans ?_)
      exact mul_le_one₀ (hRn _ _) (norm_nonneg _) (hRn _ _)
    have n₂ : ‖(((a j + δ₁) * δ₂ : ℝ) : ℂ) • (R P₁ j + R P₂ j)‖ ≤ ((A + 1) * δ₂) * 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul (mul_le_mul_of_nonneg_right e₁ d₂.le) ((norm_add_le _ _).trans ?_) (norm_nonneg _)
        (by positivity)
      linarith [hRn P₁ j, hRn P₂ j]
    have n₃ : ‖(((a j + δ₁) * δ₂ ^ 2 : ℝ) : ℂ) • (1 : Op V q)‖ ≤ (A + 1) * δ₂ := by
      refine (norm_smul_one_le (by positivity)).trans ?_
      refine mul_le_mul e₁ ?_ (by positivity) (by positivity)
      rw [sq]; exact mul_le_of_le_one_left d₂.le d₂'
    calc ‖E j‖ ≤ δ₁ + (((A + 1) * δ₂) * 2 + (A + 1) * δ₂) :=
          (norm_add_le _ _).trans (add_le_add n₁ ((norm_add_le _ _).trans (add_le_add n₂ n₃)))
      _ = _ := by ring
  have htot : ∑ j, Q P₁ j * Q P₂ j = S + ∑ j, E j := by
    rw [hSa, ← sum_add_distrib]; exact sum_congr rfl fun j _ => hQE j
  have hEs := posSemidef_sum univ fun j _ => hEpos j
  have supp : ∀ {Z : Finset V} P j, SupportedOn Z (R P j) → SupportedOn Z (Q P j) := fun P j h =>
    (h.add ((SupportedOn.one _).smul _)).smul _
  refine ⟨Q P₁, Q P₂, fun j => ⟨hlow ▸ hQge P₁ j (hR₁ j).1, supp _ _ (hR₁ j).2⟩,
    fun j => ⟨hlow ▸ hQge P₂ j (hR₂ j).1, supp _ _ (hR₂ j).2⟩, ?_, ?_⟩
  · rw [htot]; exact le_add_of_nonneg_right (nonneg_iff_posSemidef.mpr hEs)
  · rw [htot]
    refine add_le_add_right (le_smul_one hEs.1 ?_) _
    refine (norm_sum_le_of_le _ fun j _ => hEn j).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]

end Spins

end LocalExpectations.UniformTerms
