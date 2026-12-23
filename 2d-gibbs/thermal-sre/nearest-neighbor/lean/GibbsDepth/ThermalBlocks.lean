import GibbsDepth.GateBlocks
import GibbsDepth.LiebRobinsonWords
import GibbsDepth.Quadrature

/-!
# Blocks with polynomial cost for the steps of the thermal list

`GateBlocks.lean` reduces the blocks for the gates of the thermal list to two inputs. (S): the right step `V`
that restores a term `Z` at the comparison level `j` or `j + 1`, and its inverse, have blocks at the scale
`e^{C (1 + b)}`. (D): the relative change `V_old⁻¹ V_new - 1` of a step between the two levels has a block at
the scale `e^{-c r log r}`, `r = G.len j`. This file proves both with polynomial cost.

* `exists_thermal_blocks`: the result, in the form of the hypotheses of `exists_blockGate_branch`. The cost is
  polynomial in `r`, `1 + b` and `log (1 / δ)`.

**The steps.** The step `V` is the ordered exponential at the time one of the generators (87),
`w ↦ -i ∫ ν(u) ∫₀^u e^{itK(w)} P e^{-itK(w)} dt du` with `K(w) = K + w P`, where `P = H.term Z` and `K` is the
sum of the present terms in the region of the step.
* The time `w = e^{-s}` is a scalar family over the registers that store the clock `s`
  (`HasFamily.exp_clock`), so `K(w)` is a family of Hermitian operators, and so are its evolutions.
* The double integral over `t` and `u` is a finite sum with bounded weights, `exists_flow_rule_moments`. This
  gives the generators as a family at the scale `O(b)`, `ThermalBlocks.exists_gen_family`.
* `HasFamily.prop_clock_poly` gives the propagators, `ThermalBlocks.exists_step_family`, and at the time one
  the input (S), `ThermalBlocks.exists_step_blocks`.

**The relative change.** Let `A` and `B` be the generators of the new and of the old step. Then
`V_old⁻¹ V_new - 1 = V_old⁻¹ (∫₀¹ prop A w (A w - B w) (prop B w)⁻¹ dw) V_old`, by `prop_compare`.
* This is an integral over one register. The scale is `e^{O(b)}` times the scale of `A w - B w`,
  `ThermalBlocks.nearBlock_ratio`.
* The two Hamiltonians agree up to `k = r / (200 (r₀ + 1))` steps of the range from the slope,
  `ThermalBlocks.agree_labels`. So the difference of the two evolutions of `P` at the time `t` has a block at
  the scale `(C b |t|)^k / k!`, `exists_diff_block`. This is the version of Eqs. (94)–(97) for circuits.
* The rule for the time integral has the moments `∑ |c_i| |t_i|^k ≤ C (4 log (k + 2) + 4)^k`. So no cutoff in
  the time is needed, and `A w - B w` has the scale `(C b log k)^k / k!`, `ThermalBlocks.exists_diff_family`.
* `ThermalBlocks.ratio_scale_le`: for `log r ≥ C (1 + b)` this is at most `e^{-c r log r}` with
  `c = tailRate r₀ = 1 / (1600 (r₀ + 1))`, including the factor `e^{O(b)}`.

**Costs.** In the statements for general operators one natural number `n` bounds the number of spins, the
number of registers, the cost of the given blocks, their scales and the logarithm of the accuracy. The
resulting cost is `p n` with a polynomially bounded function `p` that depends only on `q`,
`ThermalBlocks.Poly`. For the steps of the thermal list `p` depends also on `r₀`.
-/

noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

universe u v x

namespace GibbsDepth
open Blocks BlockRegisters Restoration
open WordPhase (synthDepth synthDepth_mono)

namespace ThermalBlocks

/-! ### Lipschitz bounds for the generators -/

section Lipschitz
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem abs_mul_exp_cosh_le (u : ℝ) : |u| * Real.exp (-(2 / 5) * Real.cosh u) ≤ 1 := by
  have h1 : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|u|)]
  have h2 : 5 * (|u| - 1) ≤ Real.exp |u| := by
    rcases le_total |u| 1 with h | h
    · linarith [Real.exp_pos |u|]
    · have h3 : (5 : ℝ) ≤ Real.exp 2 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
        simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
        norm_num at this
        linarith
      have h4 : |u| - 1 ≤ Real.exp (|u| - 2) := by linarith [Real.add_one_le_exp (|u| - 2)]
      calc 5 * (|u| - 1) ≤ Real.exp 2 * Real.exp (|u| - 2) :=
            mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
        _ = Real.exp |u| := by rw [← Real.exp_add]; ring_nf
  have h5 : |u| ≤ Real.exp ((2 / 5) * Real.cosh u) := by
    linarith [Real.add_one_le_exp ((2 / 5) * Real.cosh u)]
  calc |u| * Real.exp (-(2 / 5) * Real.cosh u)
      ≤ Real.exp ((2 / 5) * Real.cosh u) * Real.exp (-(2 / 5) * Real.cosh u) := by gcongr
    _ = 1 := by rw [← Real.exp_add, show (2 / 5) * Real.cosh u + -(2 / 5) * Real.cosh u = 0 by ring,
        Real.exp_zero]

/-- The generators depend on their real-time Hamiltonian with a Lipschitz constant `O(‖P‖)`. -/
theorem norm_flowGen_sub_le {ν : ℝ → ℂ} (h : RapidKernel ν) {K K' : Matrix n n ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (P : Matrix n n ℂ) :
    ‖flowGen ν K P - flowGen ν K' P‖ ≤ flowConst * (2 * ‖K - K'‖ * ‖P‖) := by
  have hm : 0 ≤ Kernel.mass⁻¹ := inv_nonneg.mpr Kernel.mass_pos.le
  have b1 (u : ℝ) : ‖timeInt K P u - timeInt K' P u‖ ≤ 2 * |u| * ‖K - K'‖ * ‖P‖ * |u| := by
    rw [timeInt, timeInt, ← intervalIntegral.integral_sub ((continuous_evo K P).intervalIntegrable 0 u)
      ((continuous_evo K' P).intervalIntegrable 0 u)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
      (C := 2 * |u| * ‖K - K'‖ * ‖P‖) (f := fun t => evo K t P - evo K' t P) (fun t ht => ?_)
    · rwa [sub_zero] at this
    · refine (norm_evo_sub_evo_le_mul _ P hK hK' t).trans ?_
      have h1 : |t| ≤ |u| := by
        rcases le_total 0 u with h0 | h0
        · rw [Set.uIoc_of_le h0] at ht
          rw [abs_of_pos ht.1, abs_of_nonneg h0]; exact ht.2
        · rw [Set.uIoc_of_ge h0] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]
      gcongr
  rw [flowGen, flowGen, ← smul_sub, ← integral_sub (integrable_flow h.flow hK P)
    (integrable_flow h.flow hK' P), norm_smul, norm_neg, Complex.norm_I, one_mul, flowConst, mul_comm,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_moment.const_mul _) (Filter.Eventually.of_forall fun u => ?_)
  rw [← smul_sub, norm_smul]
  have e : Real.exp (-(4 / 5) * Real.cosh u) =
      Real.exp (-(2 / 5) * Real.cosh u) * Real.exp (-(2 / 5) * Real.cosh u) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖ν u‖ * ‖timeInt K P u - timeInt K' P u‖
      ≤ Kernel.mass⁻¹ * Real.exp (-(4 / 5) * Real.cosh u) * (2 * |u| * ‖K - K'‖ * ‖P‖ * |u|) :=
        mul_le_mul (h.bound u) (b1 u) (norm_nonneg _) (by positivity)
    _ = 2 * ‖K - K'‖ * ‖P‖ * (Kernel.mass⁻¹ * (|u| * Real.exp (-(2 / 5) * Real.cosh u))) *
          (|u| * Real.exp (-(2 / 5) * Real.cosh u)) := by rw [e]; ring
    _ ≤ 2 * ‖K - K'‖ * ‖P‖ * (Kernel.mass⁻¹ * (|u| * Real.exp (-(2 / 5) * Real.cosh u))) * 1 := by
        gcongr
        exact abs_mul_exp_cosh_le u
    _ = _ := mul_one _

/-- The generators of a step are Lipschitz in the restoration parameter. -/
theorem norm_stepGen_sub_le {ν : ℝ → ℂ} (h : RapidKernel ν) {K P : Matrix n n ℂ} (hK : K.IsHermitian)
    (hP : P.IsHermitian) (w w' : ℝ) :
    ‖stepGen ν K P w - stepGen ν K P w'‖ ≤ 2 * flowConst * ‖P‖ ^ 2 * |w - w'| := by
  refine (norm_flowGen_sub_le h (isHermitian_path hK hP w) (isHermitian_path hK hP w') P).trans
    (le_of_eq ?_)
  have e : K + (w : ℂ) • P - (K + (w' : ℂ) • P) = ((w - w' : ℝ) : ℂ) • P := by
    push_cast; rw [sub_smul]; abel
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  ring

theorem norm_stepGen_le {ν : ℝ → ℂ} (h : RapidKernel ν) {K P : Matrix n n ℂ} (hK : K.IsHermitian)
    (hP : P.IsHermitian) (w : ℝ) : ‖stepGen ν K P w‖ ≤ flowConst * ‖P‖ :=
  norm_flowGen_le_const h (isHermitian_path hK hP w) P

end Lipschitz

/-! ### Elementary estimates -/

theorem half_pow_le (N : ℕ) : (1 / 2 : ℝ) ^ N ≤ Real.exp (-(N / 2)) := by
  have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2) : ℝ)]
  calc (1 / 2 : ℝ) ^ N ≤ Real.exp (-(1 / 2)) ^ N := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem exp_neg_le {ε y : ℝ} (hε : 0 < ε) (h : Real.log (1 / ε) ≤ y) : Real.exp (-y) ≤ ε := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hε, ← one_div]
  exact (Real.log_le_iff_le_exp (by positivity)).mp h

theorem log_inv_nonneg {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 0 ≤ Real.log (1 / δ) :=
  Real.log_nonneg (by rw [le_div_iff₀ hδ, one_mul]; exact hδ1)

theorem log_inv_le {η : ℝ} (hη : 0 < η) {c : ℝ} (hc : 0 < c) {n : ℕ} (h : Real.log (1 / η) ≤ n) :
    Real.log (1 / (η / c)) ≤ n + c := by
  rw [show 1 / (η / c) = c * (1 / η) by field_simp, Real.log_mul hc.ne' (by positivity)]
  linarith [Real.log_le_sub_one_of_pos hc]

/-! ### Costs with one size parameter -/

/-- The cost `p` is bounded by a polynomial in the size `n`. -/
def Poly (p : ℕ → ℕ) : Prop := PolyBound id p

namespace Poly
variable {p r : ℕ → ℕ}

theorem const (c : ℕ) : Poly fun _ => c := PolyBound.const c
theorem id : Poly fun n => n := PolyBound.of_le fun _ => le_rfl
theorem add (hp : Poly p) (hr : Poly r) : Poly fun n => p n + r n := PolyBound.add hp hr
theorem mul (hp : Poly p) (hr : Poly r) : Poly fun n => p n * r n := PolyBound.mul hp hr
theorem pow (hp : Poly p) (k : ℕ) : Poly fun n => p n ^ k := PolyBound.pow hp k
theorem mono (hp : Poly p) (h : ∀ n, r n ≤ p n) : Poly r := PolyBound.mono hp h

/-- A polynomial cost can be inserted into another one. -/
theorem comp (hp : Poly p) (hr : Poly r) : Poly fun n => p (r n) := by
  obtain ⟨C, K, h⟩ := hp
  obtain ⟨C', K', h'⟩ := hr
  refine ⟨C * (C' + 1) ^ K, K' * K, fun n => (h _).trans ?_⟩
  have h1 : r n + 1 ≤ (C' + 1) * (n + 1) ^ K' := by
    have h2 := h' n
    have h3 : 1 ≤ (n + 1) ^ K' := Nat.one_le_pow _ _ (Nat.succ_pos n)
    simp only [_root_.id] at h2
    calc r n + 1 ≤ C' * (n + 1) ^ K' + (n + 1) ^ K' := Nat.add_le_add h2 h3
      _ = _ := by ring
  calc C * (r n + 1) ^ K ≤ C * ((C' + 1) * (n + 1) ^ K') ^ K :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 K)
    _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]; rfl

end Poly

/-! ### Rules for families with one size parameter -/

/-- Linear combinations of families. -/
theorem exists_sum (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ p : ℕ → ℕ, Poly p ∧
    ∀ (V : Type u) (B : Type v) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] (ι : Type x)
      [Fintype ι] (β : ι → ℝ) (A : ι → Word B q → Op V q) (c : ι → ℂ) (α ε : ℝ) (n : ℕ),
      Fintype.card V ≤ n → Fintype.card B ≤ n → Fintype.card ι ≤ n → (∀ i, HasFamily n n (β i) ε (A i)) →
      0 ≤ ε → 0 < α → ∑ i, ‖c i‖ * β i ≤ α → HasFamily (p n) (p n) α ε fun b => ∑ i, c i • A i b := by
  obtain ⟨C, K, h⟩ := HasFamily.sum_poly.{u, v, x} q hq
  refine ⟨fun n => C * (n + n + n + n * n + 1) ^ K, (Poly.const C).mul (((((Poly.id.add .id).add .id).add
    (Poly.id.mul .id)).add (.const 1)).pow K), ?_⟩
  intro V B _ _ _ _ ι _ β A c α ε n hV hB hι hA hε hα hc
  have h1 := h V B ι (fun _ => n) β A c α ε hA hε hα hc
  have h2 : C * (Fintype.card V + Fintype.card B + Fintype.card ι + ∑ _i : ι, n + 1) ^ K ≤
      C * (n + n + n + n * n + 1) ^ K := by
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    rw [sum_const, card_univ, smul_eq_mul]
    have := Nat.mul_le_mul_right n hι
    omega
  exact h1.mono h2 h2 le_rfl

/-- The Heisenberg evolution of a family. -/
theorem exists_evo (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ p : ℕ → ℕ, Poly p ∧
    ∀ (V : Type u) (B : Type v) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] (κ β t δ : ℝ)
      (K P : Word B q → Op V q) (n : ℕ), Fintype.card V ≤ n → Fintype.card B ≤ n → (∀ b, (K b).IsHermitian) →
      HasFamily n n κ 0 K → HasFamily n n β 0 P → κ ≤ n → |t| ≤ n → 0 < δ → δ ≤ 1 → Real.log (1 / δ) ≤ n →
      HasFamily (p n) (p n) β (2 * δ) fun b => evo (K b) t (P b) := by
  obtain ⟨C, N, h⟩ := HasFamily.evolution_poly.{u, v} q hq
  refine ⟨fun n => C * ((1 + n * n) * (n + n + n + 1) * (1 + n)) ^ N + n +
    C * ((1 + n * n) * (n + n + n + 1) * (1 + n)) ^ N, ?_, ?_⟩
  · have h1 : Poly fun n => C * ((1 + n * n) * (n + n + n + 1) * (1 + n)) ^ N :=
      (Poly.const C).mul (((((Poly.const 1).add (Poly.id.mul .id)).mul (((Poly.id.add .id).add .id).add
        (.const 1))).mul ((Poly.const 1).add .id)).pow N)
    exact (h1.add .id).add h1
  · intro V B _ _ _ _ κ β t δ K P n hV hB hK hKf hPf hκ ht hδ hδ1 hlog
    have hκ0 := hKf.pos
    have h1 := h V B n κ 0 K hK hKf t δ hδ hδ1
    have hl := log_inv_nonneg hδ hδ1
    have h2 : ⌈C * ((1 + κ * |t|) * (n + Fintype.card V + Fintype.card B + 1) *
        (1 + Real.log (1 / δ))) ^ N⌉₊ ≤ C * ((1 + n * n) * (n + n + n + 1) * (1 + n)) ^ N := by
      refine Nat.ceil_le.mpr ?_
      push_cast
      have hV' : (Fintype.card V : ℝ) ≤ n := by exact_mod_cast hV
      have hB' : (Fintype.card B : ℝ) ≤ n := by exact_mod_cast hB
      gcongr
    have h3 := (h1.mono h2 h2 (le_refl _)).heisenberg hK hPf
    refine h3.mono le_rfl le_rfl (le_of_eq ?_)
    ring

/-! ### The generators as families -/

theorem mass_inv_nonneg : 0 ≤ Kernel.mass⁻¹ := inv_nonneg.mpr Kernel.mass_pos.le

/-- A constant that bounds the generators and the weights of the quadrature rule. -/
def genConst : ℝ := 1440 * Kernel.mass⁻¹ + flowConst + 1

theorem one_le_genConst : 1 ≤ genConst := by
  have h1 := mass_inv_nonneg
  have h2 := flowConst_nonneg
  unfold genConst; linarith

theorem genConst_pos : 0 < genConst := one_pos.trans_le one_le_genConst

theorem flowConst_le_genConst : flowConst ≤ genConst := by
  have h1 := mass_inv_nonneg
  unfold genConst; linarith

theorem mass_le_genConst : 1440 * Kernel.mass⁻¹ ≤ genConst := by
  have h2 := flowConst_nonneg
  unfold genConst; linarith

/-- The error of the quadrature rule. -/
def quadErr (T N : ℕ) (κ : ℝ) : ℝ :=
  16 * Kernel.mass⁻¹ * (T + 2) ^ 2 * Real.exp (4 * (T + 2) * κ) * (1 / 2) ^ N +
    flowConst * Real.exp (-(1 / 5) * Real.exp T)

theorem quadErr_nonneg (T N : ℕ) (κ : ℝ) : 0 ≤ quadErr T N κ := by
  have h1 := mass_inv_nonneg
  have h2 := flowConst_nonneg
  unfold quadErr; positivity

/-- The error of the rule is at most `e^{-y}` when the interval and the degree are large enough. -/
theorem quadErr_le {κ y : ℝ} {T N : ℕ} (hT : 5 * (y + 1) ≤ T)
    (hN : 2 * (y + 2 * (T + 2) + 4 * (T + 2) * κ) ≤ N) : quadErr T N κ ≤ genConst * Real.exp (-y) := by
  have hm := mass_inv_nonneg
  have hf := flowConst_nonneg
  have h1 : ((T : ℝ) + 2) ^ 2 ≤ Real.exp (2 * (T + 2)) := by
    have h := Real.add_one_le_exp ((T : ℝ) + 2)
    calc ((T : ℝ) + 2) ^ 2 ≤ Real.exp ((T : ℝ) + 2) ^ 2 := by gcongr; linarith
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := half_pow_le N
  have h3 : Real.exp (-(1 / 5) * Real.exp T) ≤ Real.exp (-y) := by
    refine Real.exp_le_exp.mpr ?_
    have := Real.add_one_le_exp (T : ℝ)
    linarith
  have h4 : 16 * Kernel.mass⁻¹ * (T + 2) ^ 2 * Real.exp (4 * (T + 2) * κ) * (1 / 2) ^ N ≤
      16 * Kernel.mass⁻¹ * Real.exp (-y) := by
    calc _ ≤ 16 * Kernel.mass⁻¹ * Real.exp (2 * (T + 2)) * Real.exp (4 * (T + 2) * κ) *
          Real.exp (-(N / 2)) := by gcongr
      _ = 16 * Kernel.mass⁻¹ * Real.exp (2 * (T + 2) + 4 * (T + 2) * κ + -(N / 2)) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          linarith
  calc quadErr T N κ ≤ 16 * Kernel.mass⁻¹ * Real.exp (-y) + flowConst * Real.exp (-y) := by
        unfold quadErr; gcongr
    _ = (16 * Kernel.mass⁻¹ + flowConst) * Real.exp (-y) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        unfold genConst; linarith

/-- The quadrature rule for the kernel of the right steps. -/
theorem exists_rule (T N : ℕ) : ∃ (m : ℕ) (t : Fin m → ℝ) (c : Fin m → ℂ), m ≤ 2 * T * (N + 1) ^ 2 ∧
    (∀ i, |t i| ≤ T) ∧ (∀ k : ℕ, ∑ i, ‖c i‖ * |t i| ^ k ≤ genConst * Quadrature.momentLength k ^ k) ∧
      ∀ {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} (P : Matrix n n ℂ) {κ : ℝ}, K.IsHermitian →
        ‖K‖ ≤ κ → ‖flowGen Kernel.nuF K P - ∑ i, c i • evo K (t i) P‖ ≤ ‖P‖ * quadErr T N κ := by
  obtain ⟨m, t, c, hm, ht, hk, h⟩ := exists_flow_rule_moments true T N
  refine ⟨m, t, c, hm, ht, fun k => (hk k).trans ?_, h⟩
  have : 0 ≤ Quadrature.momentLength k := by linarith [Quadrature.four_le_momentLength k]
  exact mul_le_mul_of_nonneg_right mass_le_genConst (by positivity)

/-- The path `K + w P` as a family over registers that determine `w`. -/
theorem exists_path_family (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ p : ℕ → ℕ, Poly p ∧
    ∀ (V : Type u) (B : Type v) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] (K P : Op V q)
      (w : Word B q → ℝ) (κ β : ℝ) (n : ℕ), Fintype.card V ≤ n → Fintype.card B ≤ n → HasBlock n n κ K →
      HasBlock n n β P → HasFamily n n 1 0 (fun x => (w x : ℂ) • (1 : Op V q)) →
      HasFamily (p n) (p n) (κ + β) 0 fun x => K + (w x : ℂ) • P := by
  obtain ⟨p, hp, h⟩ := exists_sum.{u, v, 0} q hq
  refine ⟨fun n => p (n + n + 2), hp.comp ((Poly.id.add .id).add (.const 2)), ?_⟩
  intro V B _ _ _ _ K P w κ β n hV hB hK hP hw
  have h1 : HasFamily (n + n + 2) (n + n + 2) κ 0 fun _ : Word B q => K :=
    (HasFamily.const hK).mono (by omega) (by omega) le_rfl
  have h2 : HasFamily (n + n + 2) (n + n + 2) β 0 fun x : Word B q => (w x : ℂ) • P :=
    (hw.smul_family (HasFamily.const hP)).of_eq (by omega) (by omega) (one_mul _) (by simp) fun _ => rfl
  have h3 := h V B Bool (fun i => cond i κ β) (fun i x => cond i K ((w x : ℂ) • P)) (fun _ => 1) (κ + β) 0
    (n + n + 2) (by omega) (by omega) (by rw [Fintype.card_bool]; omega)
    (fun i => by cases i; exacts [h2, h1]) le_rfl (add_pos hK.pos hP.pos) (by simp)
  exact h3.congr fun x => by simp

/-- **The generators as families.** Let the real-time Hamiltonian `K` and the slope `P` have blocks at the
scales `κ` and `β`. Then the generators at the times `w x`, which are determined by registers, form a family
at the scale `O(β)`. The cost is polynomial in all the sizes and in the logarithm of the accuracy. -/
theorem exists_gen_family (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ p : ℕ → ℕ, Poly p ∧
    ∀ (V : Type u) (B : Type v) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] (K P : Op V q)
      (w : Word B q → ℝ) (κ β ε : ℝ) (n : ℕ), Fintype.card V ≤ n → Fintype.card B ≤ n → K.IsHermitian →
      P.IsHermitian → HasBlock n n κ K → HasBlock n n β P → κ ≤ n → β ≤ n → (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) →
      HasFamily n n 1 0 (fun x => (w x : ℂ) • (1 : Op V q)) → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ≤ n →
      HasFamily (p n) (p n) (genConst * β) ε fun x => stepGen Kernel.nuF K P (w x) := by
  obtain ⟨p₁, hp₁, h₁⟩ := exists_path_family.{u, v} q hq
  obtain ⟨p₂, hp₂, h₂⟩ := exists_evo.{u, v} q hq
  obtain ⟨p₃, hp₃, h₃⟩ := exists_sum.{u, v, 0} q hq
  -- the length of the time interval, the degree of the rule, the number of nodes
  let T : ℕ → ℕ := fun n => 5 * (n + 3)
  let N : ℕ → ℕ := fun n => 2 * (n + 2 + 2 * (T n + 2) + 4 * (T n + 2) * (n + n))
  let m₀ : ℕ → ℕ := fun n => 2 * T n * (N n + 1) ^ 2
  have hT : Poly T := (Poly.const 5).mul (Poly.id.add (.const 3))
  have hN : Poly N := (Poly.const 2).mul (((Poly.id.add (.const 2)).add ((Poly.const 2).mul (hT.add
    (.const 2)))).add (((Poly.const 4).mul (hT.add (.const 2))).mul (Poly.id.add .id)))
  have hm₀ : Poly m₀ := ((Poly.const 2).mul hT).mul ((hN.add (.const 1)).pow 2)
  let r₁ : ℕ → ℕ := fun n => p₁ n + n + n + T n + 4
  have hr₁ : Poly r₁ := (((hp₁.add .id).add .id).add hT).add (.const 4)
  let r₂ : ℕ → ℕ := fun n => p₂ (r₁ n) + n + m₀ n
  have hr₂ : Poly r₂ := ((hp₂.comp hr₁).add .id).add hm₀
  refine ⟨fun n => p₃ (r₂ n), hp₃.comp hr₂, ?_⟩
  intro V B _ _ _ _ K P w κ β ε n hV hB hK hP hKb hPb hκ hβ hw hwf hε hε1 hlog
  have hκ0 := hKb.pos
  have hβ0 := hPb.pos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hg := genConst_pos
  obtain ⟨m, t, c, hm, ht, hc, happ⟩ := exists_rule.{u} (T n) (N n)
  -- the accuracy of the unitaries
  have hpath := h₁ V B K P w κ β n hV hB hKb hPb hwf
  have hherm (x : Word B q) : (K + (w x : ℂ) • P).IsHermitian := isHermitian_path hK hP (w x)
  have hδ : Real.log (1 / (ε / 4)) ≤ (r₁ n : ℕ) := by
    have h4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    rw [show 1 / (ε / 4) = 4 * (1 / ε) by field_simp, Real.log_mul (by norm_num) (by positivity)]
    simp only [r₁]
    push_cast
    have : (0 : ℝ) ≤ p₁ n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ T n := Nat.cast_nonneg _
    linarith
  have hev (i : Fin m) : HasFamily (r₂ n) (r₂ n) β (2 * (ε / 4))
      fun x => evo (K + (w x : ℂ) • P) (t i) P := by
    refine (h₂ V B (κ + β) β (t i) (ε / 4) (fun x => K + (w x : ℂ) • P) (fun _ => P) (r₁ n)
      (by simp only [r₁]; omega) (by simp only [r₁]; omega) hherm
      (hpath.mono (by simp only [r₁]; omega) (by simp only [r₁]; omega) le_rfl)
      ((HasFamily.const hPb).mono (by simp only [r₁]; omega) (by simp only [r₁]; omega) le_rfl) ?_ ?_
      (by positivity) (by linarith) hδ).mono (by simp only [r₂]; omega) (by simp only [r₂]; omega) le_rfl
    · simp only [r₁]; push_cast
      have : (0 : ℝ) ≤ p₁ n := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ T n := Nat.cast_nonneg _
      linarith
    · refine (ht i).trans ?_
      simp only [r₁]; push_cast
      have : (0 : ℝ) ≤ p₁ n := Nat.cast_nonneg _
      linarith
  have hsum := h₃ V B (Fin m) (fun _ => β) (fun i x => evo (K + (w x : ℂ) • P) (t i) P) c (genConst * β)
    (2 * (ε / 4)) (r₂ n) (by simp only [r₂]; omega) (by simp only [r₂]; omega)
    (by rw [Fintype.card_fin]; simp only [r₂]; exact hm.trans (Nat.le_add_left _ _)) hev (by positivity)
    (by positivity) (by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hβ0.le
      simpa using hc 0)
  refine (hsum.perturb (ε' := ε / 2) (fun x => ?_) fun x => ?_).mono le_rfl le_rfl (by linarith)
  · refine (norm_stepGen_le rapid_F hK hP (w x)).trans ?_
    exact mul_le_mul flowConst_le_genConst hPb.norm_le (norm_nonneg _) hg.le
  · rw [norm_sub_rev]
    have hnorm : ‖K + (w x : ℂ) • P‖ ≤ (n : ℝ) + n := by
      refine (norm_add_le _ _).trans (add_le_add (hKb.norm_le.trans hκ) ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw x).2).trans (hPb.norm_le.trans hβ)
    refine (happ P (hherm x) hnorm).trans ?_
    have hq1 : quadErr (T n) (N n) ((n : ℝ) + n) ≤ genConst * Real.exp (-((n : ℝ) + 2)) := by
      refine quadErr_le ?_ (le_of_eq ?_)
      · simp only [T]; push_cast; linarith
      · simp only [N]; push_cast; ring
    have hq2 : Real.exp (-((n : ℝ) + 2)) ≤ ε / 2 := by
      have h5 := exp_neg_le hε hlog
      have h6 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        have := Real.add_one_le_exp (2 : ℝ)
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [neg_add, Real.exp_add]
      calc _ ≤ ε * (1 / 2) := mul_le_mul h5 h6 (Real.exp_pos _).le hε.le
        _ = _ := by ring
    calc ‖P‖ * quadErr (T n) (N n) ((n : ℝ) + n) ≤ β * (genConst * (ε / 2)) := by
          have h7 : 0 ≤ genConst * (ε / 2) := by positivity
          exact mul_le_mul hPb.norm_le (hq1.trans (mul_le_mul_of_nonneg_left hq2 hg.le))
            (quadErr_nonneg _ _ _) hβ0.le
      _ = _ := by ring

/-! ### The steps as families -/

/-- **The right steps as families over the clock.** The propagators of a step at the times `e^{-s}`, and their
inverses, where the clock `s` is zero or is stored on one register of `2 T` spins with the step `2^{-T}`. The
scale is `e^{O(β)}` when the slope has a block at the scale `β`. -/
theorem exists_step_family (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ p₀ p : ℕ → ℕ, Poly p₀ ∧ Poly p ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (K P : Op V q) (κ β η : ℝ) (n T : ℕ), Fintype.card V ≤ n →
      K.IsHermitian → P.IsHermitian → HasBlock n n κ K → HasBlock n n β P → κ ≤ n → β ≤ n → 0 < η → η ≤ 1 →
      Real.log (1 / η) ≤ n → p₀ n ≤ T → ∀ i ≤ 1,
      HasFamily (p (n + T)) (p (n + T)) (Real.exp (genConst * β)) η
        (fun x : Word (Fin i × Fin (2 * T)) q => prop (stepGen Kernel.nuF K P)
          (Real.exp (-clock ((1 / 2) ^ T) x))) ∧
      HasFamily (p (n + T)) (p (n + T)) (Real.exp (genConst * β)) η
        (fun x : Word (Fin i × Fin (2 * T)) q => propInv (stepGen Kernel.nuF K P)
          (Real.exp (-clock ((1 / 2) ^ T) x))) := by
  obtain ⟨p₁, hp₁, h₁⟩ := exists_gen_family.{u, 0} q hq
  obtain ⟨C, N, h₂⟩ := HasFamily.prop_clock_poly.{u, 0} q hq
  set g₀ : ℕ := ⌈genConst⌉₊ with hg₀
  set c := synthDepth q 2 with hc
  -- the size of the generators
  let r : ℕ → ℕ := fun m => m + 4 * (m * m) * (c + 1) + 2 * (1 + g₀ * m) + 1
  have hr : Poly r := ((Poly.id.add (((Poly.const 4).mul (Poly.id.mul .id)).mul (.const (c + 1)))).add
    ((Poly.const 2).mul ((Poly.const 1).add ((Poly.const g₀).mul .id)))).add (.const 1)
  refine ⟨fun n => 10 * (1 + g₀ * n + (n + 2) + (1 + 2 * g₀ * (n * n))) + 1,
    fun m => C * (m + m + p₁ (r m) + 1) ^ N, ?_, ?_, ?_⟩
  · exact ((Poly.const 10).mul ((((Poly.const 1).add ((Poly.const g₀).mul .id)).add (Poly.id.add
      (.const 2))).add ((Poly.const 1).add ((Poly.const (2 * g₀)).mul (Poly.id.mul .id))))).add (.const 1)
  · exact (Poly.const C).mul ((((Poly.id.add .id).add (hp₁.comp hr)).add (.const 1)).pow N)
  intro V _ _ K P κ β η n T hV hK hP hKb hPb hκ hβ hη hη1 hlog hT i hi
  have hβ0 := hPb.pos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hg := genConst_pos
  have hgg : genConst ≤ g₀ := Nat.le_ceil _
  have hf := flowConst_nonneg
  have hfg : flowConst ≤ g₀ := flowConst_le_genConst.trans hgg
  set α := genConst * β with hα
  have hα0 : 0 < α := mul_pos hg hβ0
  have hαn : α ≤ g₀ * n := mul_le_mul hgg hβ hβ0.le (Nat.cast_nonneg _)
  set A : Word (Fin 0) q → ℝ → Op V q := fun _ => stepGen Kernel.nuF K P with hA
  set ε := η / (2 * (1 + α)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hT' : 10 * (1 + g₀ * n + (n + 2) + (1 + 2 * g₀ * (n * n))) + 1 ≤ T := hT
  have hT1 : 1 ≤ T := by omega
  have hPn : ‖P‖ ≤ β := hPb.norm_le
  have hbound (w : ℝ) : ‖stepGen Kernel.nuF K P w‖ ≤ α := (norm_stepGen_le rapid_F hK hP w).trans
    (mul_le_mul flowConst_le_genConst hPn (norm_nonneg _) hg.le)
  have hlip (w w' : ℝ) : ‖stepGen Kernel.nuF K P w - stepGen Kernel.nuF K P w'‖ ≤
      2 * flowConst * β ^ 2 * |w - w'| := (norm_stepGen_sub_le rapid_F hK hP w w').trans (by gcongr)
  -- the generators at the times of the clock
  have hgen : ∀ j ≤ 2 * T, HasFamily (p₁ (r (n + T))) (p₁ (r (n + T))) α ε
      fun x : Word (Fin 0 ⊕ (Fin j × Fin (2 * T))) q =>
        A (fun b => x (Sum.inl b)) (Real.exp (-clock ((1 / 2) ^ T) fun p => x (Sum.inr p))) := by
    intro j hj
    have hsq : j * (2 * T) ≤ 4 * ((n + T) * (n + T)) := by
      calc j * (2 * T) ≤ 2 * T * (2 * T) := Nat.mul_le_mul_right _ hj
        _ = 4 * (T * T) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    have hsq2 : j * (2 * T) * c ≤ 4 * ((n + T) * (n + T)) * (c + 1) :=
      Nat.mul_le_mul hsq (Nat.le_succ c)
    have hsq3 : j * (2 * T) ≤ 4 * ((n + T) * (n + T)) * (c + 1) :=
      hsq.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos c))
    have hle : n + 4 * ((n + T) * (n + T)) * (c + 1) ≤ r (n + T) := by simp only [r]; omega
    have hcast : ((n : ℕ) : ℝ) ≤ (r (n + T) : ℕ) := by exact_mod_cast (Nat.le_add_right _ _).trans hle
    refine h₁ V (Fin 0 ⊕ (Fin j × Fin (2 * T))) K P
      (fun x => Real.exp (-clock ((1 / 2) ^ T) fun p => x (Sum.inr p))) κ β ε (r (n + T))
      (hV.trans ((Nat.le_add_right _ _).trans hle)) ?_ hK hP
      (hKb.mono ((Nat.le_add_right _ _).trans hle) ((Nat.le_add_right _ _).trans hle))
      (hPb.mono ((Nat.le_add_right _ _).trans hle) ((Nat.le_add_right _ _).trans hle))
      (hκ.trans hcast) (hβ.trans hcast) (fun x => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (clock_nonneg (by positivity) _))⟩) ?_ hε0 hε1 ?_
    · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, zero_add]
      omega
    · exact ((HasFamily.exp_clock (V := V) hq (by positivity : (0 : ℝ) ≤ (1 / 2) ^ T) j (2 * T)).reindex
        Function.Embedding.inr).mono (hsq2.trans ((Nat.le_add_left _ _).trans hle)) (by omega) le_rfl
    · refine (log_inv_le hη (by positivity) hlog).trans ?_
      simp only [r]; push_cast
      have h1 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      have h2 : (g₀ : ℝ) * n ≤ g₀ * (n + T) := by gcongr; linarith
      have h3 : (0 : ℝ) ≤ 4 * ((n + T) * (n + T)) * (c + 1) := by positivity
      linarith
  have hTT : 10 * (1 + α + Real.log (1 / (η / 2)) + Real.log (2 + 2 * flowConst * β ^ 2)) ≤ T := by
    have h1 := log_inv_le hη two_pos hlog
    have h2 : Real.log (2 + 2 * flowConst * β ^ 2) ≤ 1 + 2 * flowConst * β ^ 2 := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + 2 * flowConst * β ^ 2)
      linarith
    have h3 : 2 * flowConst * β ^ 2 ≤ 2 * g₀ * (n * n) := by
      rw [pow_two]; gcongr
    have h4 : ((10 * (1 + g₀ * n + (n + 2) + (1 + 2 * g₀ * (n * n))) + 1 : ℕ) : ℝ) ≤ T := by
      exact_mod_cast hT'
    push_cast at h4
    linarith
  have hfin := h₂ V (Fin 0) T (p₁ (r (n + T))) α (2 * flowConst * β ^ 2) ε (η / 2) A hα0 (by positivity)
    (by linarith) (fun _ w _ => hbound w) (fun _ w _ w' _ => hlip w w') hTT hgen i (hi.trans hT1)
  have hcost : C * (Fintype.card V + Fintype.card (Fin 0) + T + p₁ (r (n + T)) + 1) ^ N ≤
      C * (n + T + (n + T) + p₁ (r (n + T)) + 1) ^ N := by
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have herr : Real.exp (-α) * (η / 2) + α * ε ≤ η := by
    have h1 : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : α * ε ≤ η / 2 := by
      rw [hε, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    nlinarith
  exact ⟨(hfin.1.reindex (Equiv.emptySum (Fin 0) (Fin i × Fin (2 * T))).toEmbedding).mono hcost hcost herr,
    (hfin.2.reindex (Equiv.emptySum (Fin 0) (Fin i × Fin (2 * T))).toEmbedding).mono hcost hcost herr⟩

/-- **Input (S) for one step**, for operators with blocks. -/
theorem exists_step_blocks (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ p : ℕ → ℕ, Poly p ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (K P : Op V q) (κ β δ : ℝ) (n : ℕ), Fintype.card V ≤ n →
      K.IsHermitian → P.IsHermitian → HasBlock n n κ K → HasBlock n n β P → κ ≤ n → β ≤ n → 0 < δ → δ ≤ 1 →
      Real.log (1 / δ) ≤ n →
      NearBlock (p n) δ (Real.exp (genConst * β)) (prop (stepGen Kernel.nuF K P) 1) ∧
        NearBlock (p n) δ (Real.exp (genConst * β)) (propInv (stepGen Kernel.nuF K P) 1) := by
  obtain ⟨p₀, p, hp₀, hp, h⟩ := exists_step_family.{u} q hq
  set g₀ : ℕ := ⌈genConst⌉₊ with hg₀
  let r : ℕ → ℕ := fun n => n + g₀ * n
  have hr : Poly r := .add .id (.mul (.const g₀) .id)
  refine ⟨fun n => p (r n + p₀ (r n)), hp.comp (hr.add (hp₀.comp hr)), ?_⟩
  intro V _ _ K P κ β δ n hV hK hP hKb hPb hκ hβ hδ hδ1 hlog
  have hβ0 := hPb.pos
  have hg := genConst_pos
  have hgg : genConst ≤ g₀ := Nat.le_ceil _
  have hrn : n ≤ r n := Nat.le_add_right _ _
  have hrn' : (n : ℝ) ≤ (r n : ℕ) := by exact_mod_cast hrn
  set α := genConst * β with hα
  have hα0 : 0 < α := mul_pos hg hβ0
  have hαn : α ≤ g₀ * n := mul_le_mul hgg hβ hβ0.le (Nat.cast_nonneg _)
  have hlog' : Real.log (1 / (δ * Real.exp (-α))) ≤ (r n : ℕ) := by
    rw [show 1 / (δ * Real.exp (-α)) = 1 / δ * Real.exp α by rw [Real.exp_neg]; field_simp,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    simp only [r]; push_cast; linarith
  obtain ⟨h1, h2⟩ := h V K P κ β (δ * Real.exp (-α)) (r n) (p₀ (r n)) (hV.trans hrn) hK hP (hKb.mono hrn hrn)
    (hPb.mono hrn hrn) (hκ.trans hrn') (hβ.trans hrn') (by positivity)
    (mul_le_one₀ hδ1 (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))) hlog' le_rfl 0 zero_le_one
  have e (x : Word (Fin 0 × Fin (2 * p₀ (r n))) q) : Real.exp (-clock ((1 / 2) ^ p₀ (r n)) x) = 1 := by
    rw [clock, digitSum, Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Real.exp_zero]
  have hs : Real.exp α * (δ * Real.exp (-α)) = δ := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  obtain ⟨S₁, h₁, e₁⟩ := h1.of_isEmpty 0
  obtain ⟨S₂, h₂, e₂⟩ := h2.of_isEmpty 0
  rw [e, hs] at e₁ e₂
  exact ⟨⟨S₁, h₁, e₁⟩, S₂, h₂, e₂⟩

/-! ### Differences of generators -/

section PathSum
variable {V ι : Type*} {q : ℕ}

/-- The coefficient of the term `i` when the marked terms are restored up to the fraction `w`. -/
def coeff (s : ι → Bool) (w : ℝ) (i : ι) : ℂ := if s i then (w : ℂ) else 1

/-- The Hamiltonian of the terms in `F` when the marked terms are restored up to the fraction `w`. -/
def pathSum (h : ι → Op V q) (s : ι → Bool) (F : Finset ι) (w : ℝ) : Op V q := ∑ i ∈ F, coeff s w i • h i

variable {h : ι → Op V q} {s : ι → Bool} {F : Finset ι} {w : ℝ}

theorem coeff_smul_isHermitian (hh : ∀ i, (h i).IsHermitian) (w : ℝ) (i : ι) :
    (coeff s w i • h i).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, (hh i).eq, coeff]
  split_ifs
  · rw [Complex.star_def, Complex.conj_ofReal]
  · rw [star_one]

theorem pathSum_isHermitian (hh : ∀ i, (h i).IsHermitian) (F : Finset ι) (w : ℝ) :
    (pathSum h s F w).IsHermitian := by
  rw [IsHermitian, pathSum, conjTranspose_sum]
  exact sum_congr rfl fun i _ => coeff_smul_isHermitian hh w i

theorem norm_coeff_le (hw : w ∈ Set.Icc (0 : ℝ) 1) (i : ι) : ‖coeff s w i‖ ≤ 1 := by
  rw [coeff]
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg hw.1]; exact hw.2
  · rw [norm_one]

theorem norm_pathSum_le [Fintype V] [DecidableEq V] [Fintype ι] {b : ℝ} (hb : ∀ i, ‖h i‖ ≤ b) (hb0 : 0 ≤ b)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : ‖pathSum h s F w‖ ≤ Fintype.card ι * b := by
  calc ‖pathSum h s F w‖ ≤ ∑ i ∈ F, b := norm_sum_le_of_le _ fun i _ => by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_coeff_le hw i)).trans (hb i)
    _ = #F * b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact card_le_univ F

end PathSum

/-- **The data of a comparison.** The operators `h i` are Hermitian and have blocks at the scale `b` with the
cost `n`. Two of them commute if their labels are not neighbors, and every label has at most `κ` neighbors.
The sets `F₁` and `F₂` of terms agree up to `k` steps from the label `o` of the slope, which is not marked. -/
structure TermData {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (n : ℕ) (b : ℝ) (κ k : ℕ)
    (h : ι → Op V q) (s : ι → Bool) (nb : ι → Finset ι) (F₁ F₂ : Finset ι) (o : ι) : Prop where
  herm : ∀ i, (h i).IsHermitian
  block : ∀ i, HasBlock n n b (h i)
  comm : ∀ i i', i' ∉ nb i → Commute (h i') (h i)
  card_nb : ∀ i, #(nb i) ≤ κ
  agree : Words.Agree nb F₁ F₂ k o
  unmarked : s o = false

theorem TermData.mono {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {n n' : ℕ} {b : ℝ}
    {κ k : ℕ} {h : ι → Op V q} {s : ι → Bool} {nb : ι → Finset ι} {F₁ F₂ : Finset ι} {o : ι}
    (hd : TermData n b κ k h s nb F₁ F₂ o) (hn : n ≤ n') : TermData n' b κ k h s nb F₁ F₂ o :=
  { hd with block := fun i => (hd.block i).mono hn hn }

/-- The families of the evolutions, as evolutions on the spins and the registers. -/
theorem diff_choice {V B ι : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [DecidableEq ι]
    {q : ℕ} (h : ι → Op V q) (s : ι → Bool) (F₁ F₂ : Finset ι) {o : ι} (ho : s o = false) (w : Word B q → ℝ)
    (t : ℝ) : Words.diff (fun i => choice fun x => coeff s (w x) i • h i) F₁ F₂ o t =
      choice fun x => evo (pathSum h s F₂ (w x)) t (h o) - evo (pathSum h s F₁ (w x)) t (h o) := by
  have e (F : Finset ι) : Words.ham (fun i => choice fun x => coeff s (w x) i • h i) F =
      choice fun x => pathSum h s F (w x) := by
    rw [Words.ham, choice_sum]
    rfl
  have e₀ : (fun x : Word B q => coeff s (w x) o • h o) = fun _ => h o := funext fun x => by
    rw [coeff, ho, if_neg Bool.false_ne_true, one_smul]
  rw [Words.diff, e, e, e₀, evo_choice, evo_choice, choice_sub]

/-- The scale of the difference of two generators whose Hamiltonians agree up to `k` steps. -/
def diffScale (κ : ℕ) (b : ℝ) (k : ℕ) : ℝ :=
  8 * genConst * b * (2 * κ * b * Quadrature.momentLength k) ^ k / k.factorial

theorem momentLength_pos (k : ℕ) : 0 < Quadrature.momentLength k := by
  linarith [Quadrature.four_le_momentLength k]

theorem diffScale_pos {κ : ℕ} (hκ : 1 ≤ κ) {b : ℝ} (hb : 1 ≤ b) (k : ℕ) : 0 < diffScale κ b k := by
  have h1 := genConst_pos
  have h2 := momentLength_pos k
  have h3 : (0 : ℝ) < κ := by exact_mod_cast hκ
  unfold diffScale
  positivity

/-- A lower bound for the scale, for the choice of the accuracies. -/
theorem le_diffScale {κ : ℕ} (hκ : 1 ≤ κ) {b : ℝ} (hb : 1 ≤ b) (k : ℕ) :
    8 * genConst * b * Real.exp (-((k : ℝ) ^ 2)) ≤ diffScale κ b k := by
  have h1 := genConst_pos
  have h3 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h4 : 1 ≤ 2 * κ * b * Quadrature.momentLength k := by
    have h2 := Quadrature.four_le_momentLength k
    have h5 : 1 ≤ κ * b := one_le_mul_of_one_le_of_one_le h3 hb
    nlinarith
  have h5 : Real.exp (-((k : ℝ) ^ 2)) ≤ 1 / k.factorial := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast k.factorial_le_pow
      _ ≤ Real.exp k ^ k := by gcongr; linarith [Real.add_one_le_exp (k : ℝ)]
      _ = _ := by rw [← Real.exp_nat_mul, pow_two]
  calc 8 * genConst * b * Real.exp (-((k : ℝ) ^ 2)) ≤ 8 * genConst * b * (1 / k.factorial) := by gcongr
    _ ≤ 8 * genConst * b * ((2 * κ * b * Quadrature.momentLength k) ^ k / k.factorial) := by
        gcongr
        exact one_le_pow₀ h4
    _ = _ := by rw [diffScale, mul_div_assoc]

/-- One node of the quadrature rule: the difference of the two evolutions, as a family. -/
theorem exists_node_family (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ p : ℕ → ℕ, Poly p ∧
    ∀ (V : Type u) (B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] (ι : Type v)
      [Fintype ι] [DecidableEq ι] (h : ι → Op V q) (s : ι → Bool) (nb : ι → Finset ι) (F₁ F₂ : Finset ι)
      (o : ι) (w : Word B q → ℝ) (b t δ : ℝ) (κ k n : ℕ), Fintype.card V ≤ n → Fintype.card B ≤ n →
      Fintype.card ι ≤ n → k ≤ n → 1 ≤ κ → b ≤ n → |t| ≤ n → TermData n b κ k h s nb F₁ F₂ o →
      HasFamily n n 1 0 (fun x => (w x : ℂ) • (1 : Op V q)) → t ≠ 0 → 0 < δ → δ ≤ 1 →
      Real.log (1 / δ) ≤ n →
      HasFamily (p n) (p n) (2 * (2 * b * (2 * κ * b * |t|) ^ k / k.factorial)) δ
        fun x => evo (pathSum h s F₂ (w x)) t (h o) - evo (pathSum h s F₁ (w x)) t (h o) := by
  obtain ⟨C, K, hLR⟩ := exists_diff_block.{u, v} q hq
  have h1n : Poly fun n => 1 + n := (Poly.const 1).add .id
  refine ⟨fun n => C * ((1 + n) * (1 + n) * (6 * n + 1) * (1 + n)) ^ K + 2, ((Poly.const C).mul
    ((((h1n.mul h1n).mul (((Poly.const 6).mul .id).add (.const 1))).mul h1n).pow K)).add (.const 2), ?_⟩
  intro V B _ _ _ _ ι _ _ h s nb F₁ F₂ o w b t δ κ k n hV hB hι hk hκ hb ht hd hw ht0 hδ hδ1 hlog
  obtain ⟨hh, hhb, hnb, hcard, hag, ho⟩ := hd
  have hb0 : 0 < b := (hhb o).pos
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  set a : ℝ := 2 * b * (2 * κ * b * |t|) ^ k / k.factorial with ha
  have ha0 : 0 < a := by have := abs_pos.mpr ht0; positivity
  let h' : ι → Op (V ⊕ B) q := fun i => choice fun x => coeff s (w x) i • h i
  have h1 (i : ι) : HasBlock (n + n) (n + n) b (h' i) := by
    refine hasFamily_zero_iff.mp ?_
    by_cases hi : s i = true
    · refine (hw.smul_family (HasFamily.const (hhb i))).of_eq le_rfl le_rfl (one_mul b) (by simp) fun x => ?_
      rw [coeff, if_pos hi]
    · refine ((HasFamily.const (hhb i)).mono (Nat.le_add_right _ _) (Nat.le_add_right _ _) le_rfl).congr
        fun x => ?_
      rw [coeff, if_neg hi, one_smul]
  obtain ⟨S, hS, hSd⟩ := hLR (V ⊕ B) ι h' nb F₁ F₂ b κ (n + n) k o t δ hκ
    (fun i => choice_isHermitian_iff.mpr fun x => coeff_smul_isHermitian hh (w x) i) h1
    (fun i i' hi => by
      rw [Commute, SemiconjBy, choice_mul, choice_mul]
      congr 1
      funext x
      exact (((hnb i i' hi).smul_left _).smul_right _)) hcard hag ht0 hδ hδ1
  rw [diff_choice h s F₁ F₂ ho w t] at hSd
  have hcost : lrCost C K b t δ (Fintype.card (V ⊕ B) + Fintype.card ι + (n + n) + k) + 2 ≤
      C * ((1 + n) * (1 + n) * (6 * n + 1) * (1 + n)) ^ K + 2 := by
    refine Nat.add_le_add_right (Nat.ceil_le.mpr ?_) 2
    have hl := log_inv_nonneg hδ hδ1
    have h6 : Fintype.card (V ⊕ B) + Fintype.card ι + (n + n) + k ≤ 6 * n := by
      rw [Fintype.card_sum]; omega
    have h6' : ((Fintype.card (V ⊕ B) + Fintype.card ι + (n + n) + k : ℕ) : ℝ) ≤ 6 * n := by exact_mod_cast h6
    push_cast at h6' ⊢
    gcongr
  have h2 := HasFamily.of_approx hq hS hSd
  have h3 := h2.mono_scale hq (α' := 2 * a) (by nlinarith)
  refine h3.mono hcost hcost ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos ha0 hδ, mul_pos (mul_pos ha0 hδ) hδ]

/-- **The difference of two generators as a family.** Let the Hamiltonians consist of the terms in `F₁` and in
`F₂`, where the marked terms are restored up to the fraction `w x`, and let them agree up to `k` steps from
the slope `h o`. Then the difference of the generators has blocks at the scale `(C b log k) ^ k / k!`. -/
theorem exists_diff_family (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ p : ℕ → ℕ, Poly p ∧
    ∀ (V : Type u) (B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] (ι : Type v)
      [Fintype ι] [DecidableEq ι] (h : ι → Op V q) (s : ι → Bool) (nb : ι → Finset ι) (F₁ F₂ : Finset ι)
      (o : ι) (w : Word B q → ℝ) (b ε : ℝ) (κ k n : ℕ), Fintype.card V ≤ n → Fintype.card B ≤ n →
      Fintype.card ι ≤ n → k ≤ n → 1 ≤ κ → 1 ≤ b → b ≤ n → TermData n b κ k h s nb F₁ F₂ o →
      (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) → HasFamily n n 1 0 (fun x => (w x : ℂ) • (1 : Op V q)) →
      0 < ε → ε ≤ 1 → Real.log (1 / ε) ≤ n → HasFamily (p n) (p n) (diffScale κ b k) ε fun x =>
        flowGen Kernel.nuF (pathSum h s F₂ (w x)) (h o) -
          flowGen Kernel.nuF (pathSum h s F₁ (w x)) (h o) := by
  obtain ⟨p₁, hp₁, h₁⟩ := exists_node_family.{u, v} q hq
  obtain ⟨p₂, hp₂, h₂⟩ := exists_sum.{u, 0, 0} q hq
  -- the length of the time interval, the degree of the rule, the number of nodes
  let T : ℕ → ℕ := fun n => 5 * (n + n ^ 2 + 1)
  let N : ℕ → ℕ := fun n => 2 * (n + n ^ 2 + 2 * (T n + 2) + 4 * (T n + 2) * (n * n))
  let m₀ : ℕ → ℕ := fun n => 2 * T n * (N n + 1) ^ 2
  have hT : Poly T := (Poly.const 5).mul ((Poly.id.add (Poly.id.pow 2)).add (.const 1))
  have hN : Poly N := (Poly.const 2).mul (((Poly.id.add (Poly.id.pow 2)).add ((Poly.const 2).mul (hT.add
    (.const 2)))).add (((Poly.const 4).mul (hT.add (.const 2))).mul (Poly.id.mul .id)))
  have hm₀ : Poly m₀ := ((Poly.const 2).mul hT).mul ((hN.add (.const 1)).pow 2)
  let r₁ : ℕ → ℕ := fun n => n + T n + 2
  have hr₁ : Poly r₁ := (Poly.id.add hT).add (.const 2)
  let r₂ : ℕ → ℕ := fun n => p₁ (r₁ n) + n + m₀ n
  have hr₂ : Poly r₂ := ((hp₁.comp hr₁).add .id).add hm₀
  refine ⟨fun n => p₂ (r₂ n), hp₂.comp hr₂, ?_⟩
  intro V B _ _ _ _ ι _ _ h s nb F₁ F₂ o w b ε κ k n hV hB hι hk hκ hb hbn hd hw hwf hε hε1 hlog
  have hb0 : 0 < b := one_pos.trans_le hb
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hg := genConst_pos
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hΛ := momentLength_pos k
  have hscale := diffScale_pos hκ hb k
  obtain ⟨m, t, c, hm, ht, hc, happ⟩ := exists_rule.{u} (T n) (N n)
  have hT1 : (1 : ℝ) ≤ T n := by exact_mod_cast (show 1 ≤ T n by simp only [T]; omega)
  -- the nodes at the time zero do not contribute
  let t' : Fin m → ℝ := fun i => if t i = 0 then 1 else t i
  let c' : Fin m → ℂ := fun i => if t i = 0 then 0 else c i
  have ht0 (i : Fin m) : t' i ≠ 0 := by
    simp only [t']; split_ifs with h0; exacts [one_ne_zero, h0]
  have ht' (i : Fin m) : |t' i| ≤ T n := by
    simp only [t']; split_ifs with h0
    · rw [abs_one]; exact hT1
    · exact ht i
  let D : Fin m → Word B q → Op V q := fun i x =>
    evo (pathSum h s F₂ (w x)) (t' i) (h o) - evo (pathSum h s F₁ (w x)) (t' i) (h o)
  have hr₁n : n ≤ r₁ n := by simp only [r₁]; omega
  have hr₁n' : (n : ℝ) ≤ (r₁ n : ℕ) := by exact_mod_cast hr₁n
  have hnode (i : Fin m) : HasFamily (r₂ n) (r₂ n)
      (2 * (2 * b * (2 * κ * b * |t' i|) ^ k / k.factorial)) (ε / 2) (D i) :=
    (h₁ V B ι h s nb F₁ F₂ o w b (t' i) (ε / 2) κ k (r₁ n) (hV.trans hr₁n) (hB.trans hr₁n) (hι.trans hr₁n)
      (hk.trans hr₁n) hκ (hbn.trans hr₁n') ((ht' i).trans (by simp only [r₁]; push_cast; linarith))
      (hd.mono hr₁n) (hwf.mono hr₁n hr₁n le_rfl) (ht0 i) (by positivity) (by linarith)
      ((log_inv_le hε two_pos hlog).trans (by simp only [r₁]; push_cast; linarith))).mono
      (by simp only [r₂]; omega) (by simp only [r₂]; omega) le_rfl
  -- the total scale
  have hweight : ∑ i, ‖c' i‖ * (2 * (2 * b * (2 * κ * b * |t' i|) ^ k / k.factorial)) ≤
      diffScale κ b k / 2 := by
    have h3 (i : Fin m) : ‖c' i‖ * (2 * (2 * b * (2 * κ * b * |t' i|) ^ k / k.factorial)) ≤
        4 * b * (2 * κ * b) ^ k / k.factorial * (‖c i‖ * |t i| ^ k) := by
      simp only [c', t']
      split_ifs with h0
      · rw [norm_zero, zero_mul]; positivity
      · rw [mul_pow]; exact le_of_eq (by ring)
    calc _ ≤ ∑ i, 4 * b * (2 * κ * b) ^ k / k.factorial * (‖c i‖ * |t i| ^ k) := sum_le_sum fun i _ => h3 i
      _ = 4 * b * (2 * κ * b) ^ k / k.factorial * ∑ i, ‖c i‖ * |t i| ^ k := by rw [mul_sum]
      _ ≤ 4 * b * (2 * κ * b) ^ k / k.factorial * (genConst * Quadrature.momentLength k ^ k) :=
          mul_le_mul_of_nonneg_left (hc k) (by positivity)
      _ = _ := by rw [diffScale, mul_pow _ (Quadrature.momentLength k)]; ring
  have hsum := h₂ V B (Fin m) (fun i => 2 * (2 * b * (2 * κ * b * |t' i|) ^ k / k.factorial)) D c'
    (diffScale κ b k) (ε / 2) (r₂ n) (by simp only [r₂]; omega) (by simp only [r₂]; omega)
    (by rw [Fintype.card_fin]; simp only [r₂]; exact hm.trans (Nat.le_add_left _ _)) hnode (by positivity)
    hscale (hweight.trans (by linarith))
  -- the error of the rule
  have hsumeq (x : Word B q) : ∑ i, c' i • D i x = ∑ i, c i • evo (pathSum h s F₂ (w x)) (t i) (h o) -
      ∑ i, c i • evo (pathSum h s F₁ (w x)) (t i) (h o) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_sub]
    simp only [c', D, t']
    split_ifs with h0
    · rw [h0, evo_zero, evo_zero, sub_self, smul_zero, zero_smul]
    · rfl
  have hquad (F : Finset ι) (x : Word B q) : ‖flowGen Kernel.nuF (pathSum h s F (w x)) (h o) -
      ∑ i, c i • evo (pathSum h s F (w x)) (t i) (h o)‖ ≤ diffScale κ b k * (ε / 8) := by
    have h4 : ‖pathSum h s F (w x)‖ ≤ (n : ℝ) * n :=
      (norm_pathSum_le (fun i => (hd.block i).norm_le) hb0.le (hw x)).trans
        (mul_le_mul (by exact_mod_cast hι) hbn hb0.le hn0)
    have h5 : quadErr (T n) (N n) ((n : ℝ) * n) ≤ genConst * Real.exp (-((n : ℝ) + n ^ 2)) := by
      refine quadErr_le (le_of_eq ?_) (le_of_eq ?_)
      · simp only [T]; push_cast; ring
      · simp only [N]; push_cast; ring
    have h6 := exp_neg_le hε hlog
    have h7 : Real.exp (-((n : ℝ) ^ 2)) ≤ Real.exp (-((k : ℝ) ^ 2)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      gcongr
    refine (happ (h o) (pathSum_isHermitian hd.herm F (w x)) h4).trans ?_
    calc ‖h o‖ * quadErr (T n) (N n) ((n : ℝ) * n)
        ≤ b * (genConst * Real.exp (-((n : ℝ) + n ^ 2))) :=
          mul_le_mul (hd.block o).norm_le h5 (quadErr_nonneg _ _ _) hb0.le
      _ = b * genConst * (Real.exp (-(n : ℝ)) * Real.exp (-((n : ℝ) ^ 2))) := by
          rw [neg_add, Real.exp_add]; ring
      _ ≤ b * genConst * (ε * Real.exp (-((k : ℝ) ^ 2))) := by gcongr
      _ = 8 * genConst * b * Real.exp (-((k : ℝ) ^ 2)) * (ε / 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_diffScale hκ hb k) (by positivity)
  have herr (x : Word B q) : ‖∑ i, c' i • D i x - (flowGen Kernel.nuF (pathSum h s F₂ (w x)) (h o) -
      flowGen Kernel.nuF (pathSum h s F₁ (w x)) (h o))‖ ≤ diffScale κ b k * (ε / 4) := by
    rw [hsumeq, sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_sub_rev, norm_sub_rev (∑ i, c i • evo (pathSum h s F₁ (w x)) (t i) (h o))]
    linarith [hquad F₂ x, hquad F₁ x]
  refine (hsum.perturb (ε' := ε / 4) (fun x => ?_) herr).mono le_rfl le_rfl (by linarith)
  have h10 : ‖∑ i, c' i • D i x‖ ≤ diffScale κ b k / 2 := by
    refine (norm_sum_le_of_le _ fun i _ => ?_).trans hweight
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hnode i).norm_le x) (norm_nonneg _)
  calc _ = ‖∑ i, c' i • D i x - (∑ i, c' i • D i x - (flowGen Kernel.nuF (pathSum h s F₂ (w x)) (h o) -
        flowGen Kernel.nuF (pathSum h s F₁ (w x)) (h o)))‖ := by rw [sub_sub_cancel]
    _ ≤ diffScale κ b k / 2 + diffScale κ b k * (ε / 4) := (norm_sub_le _ _).trans (add_le_add h10 (herr x))
    _ ≤ _ := by nlinarith

/-! ### The relative change of a step -/

section Lipschitz
variable {n : Type*} [Fintype n] [DecidableEq n] {A B : ℝ → Matrix n n ℂ} {α L : ℝ}

/-- Bounds for the propagators at the times in `[0, 1]`. -/
theorem norm_prop_unit_le (hA : Continuous A) (h : ∀ s, ‖A s‖ ≤ α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖prop A s‖ ≤ Real.exp α ∧ ‖propInv A s‖ ≤ Real.exp α := by
  have h0 : 0 ≤ α := (norm_nonneg _).trans (h 0)
  have h1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have h2 : Real.exp (α * |s|) ≤ Real.exp α := Real.exp_le_exp.mpr (mul_le_of_le_one_right h0 h1)
  exact ⟨(norm_prop_le hA h0 (fun s _ => h s) h1).trans h2,
    (norm_propInv_le hA h0 (fun s _ => h s) h1).trans h2⟩

/-- The propagators are Lipschitz on `[0, 1]`. -/
theorem norm_prop_sub_le (hA : Continuous A) (h : ∀ s, ‖A s‖ ≤ α) {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hs' : s' ∈ Set.Icc (0 : ℝ) 1) : ‖prop A s - prop A s'‖ ≤ Real.exp α * α * |s - s'| ∧
      ‖propInv A s - propInv A s'‖ ≤ Real.exp α * α * |s - s'| := by
  constructor
  · exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hasDerivAt_prop hA t).hasDerivWithinAt) (fun t ht => (norm_mul_le _ _).trans
        (mul_le_mul (norm_prop_unit_le hA h ht).1 (h t) (norm_nonneg _) (Real.exp_pos _).le)) hs' hs
  · exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hasDerivAt_propInv hA t).hasDerivWithinAt) (fun t ht => by
        rw [norm_neg, mul_comm (Real.exp α)]
        exact (norm_mul_le _ _).trans (mul_le_mul (h t) (norm_prop_unit_le hA h ht).2 (norm_nonneg _)
          ((norm_nonneg _).trans (h t)))) hs' hs

/-- The integrand of `prop_compare` is Lipschitz. -/
theorem norm_compare_sub_le (hA : Continuous A) (hB : Continuous B) (h₁ : ∀ s, ‖A s‖ ≤ α)
    (h₂ : ∀ s, ‖B s‖ ≤ α) (hL₁ : ∀ s s', ‖A s - A s'‖ ≤ L * |s - s'|)
    (hL₂ : ∀ s s', ‖B s - B s'‖ ≤ L * |s - s'|) {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hs' : s' ∈ Set.Icc (0 : ℝ) 1) :
    ‖prop A s * (A s - B s) * propInv B s - prop A s' * (A s' - B s') * propInv B s'‖ ≤
      Real.exp α * Real.exp α * (4 * α ^ 2 + 2 * L) * |s - s'| := by
  have h0 : 0 ≤ α := (norm_nonneg _).trans (h₁ 0)
  have hE := (Real.exp_pos α).le
  have hd (r : ℝ) : ‖A r - B r‖ ≤ 2 * α := by
    refine (norm_sub_le _ _).trans ?_
    linarith [h₁ r, h₂ r]
  have hdd : ‖(A s - B s) - (A s' - B s')‖ ≤ 2 * L * |s - s'| := by
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith [hL₁ s s', hL₂ s s']
  have hL0 : 0 ≤ L * |s - s'| := (norm_nonneg _).trans (hL₁ s s')
  have e : prop A s * (A s - B s) * propInv B s - prop A s' * (A s' - B s') * propInv B s' =
      (prop A s - prop A s') * (A s - B s) * propInv B s +
      prop A s' * ((A s - B s) - (A s' - B s')) * propInv B s +
      prop A s' * (A s' - B s') * (propInv B s - propInv B s') := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have t1 := (norm_prop_sub_le hA h₁ hs hs').1
  have t2 := (norm_prop_sub_le hB h₂ hs hs').2
  have t3 := (norm_prop_unit_le hA h₁ hs').1
  have t4 := (norm_prop_unit_le hB h₂ hs).2
  have m3 {X Y Z : Matrix n n ℂ} {a b c : ℝ} (hX : ‖X‖ ≤ a) (hY : ‖Y‖ ≤ b) (hZ : ‖Z‖ ≤ c) :
      ‖X * Y * Z‖ ≤ a * b * c := by
    have ha := (norm_nonneg _).trans hX
    have hb := (norm_nonneg _).trans hY
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hX hY (norm_nonneg _) ha))
      hZ (norm_nonneg _) (by positivity))
  rw [e]
  refine (norm_add₃_le).trans ?_
  have b1 := m3 t1 (hd s) t4
  have b2 := m3 t3 hdd t4
  have b3 := m3 t3 (hd s') t2
  calc _ ≤ Real.exp α * α * |s - s'| * (2 * α) * Real.exp α + Real.exp α * (2 * L * |s - s'|) * Real.exp α +
        Real.exp α * (2 * α) * (Real.exp α * α * |s - s'|) := add_le_add (add_le_add b1 b2) b3
    _ = _ := by ring

end Lipschitz

/-- A clock with one gap is the number on one register. -/
theorem clock_one {q : ℕ} [NeZero q] (κ : ℝ) {K : ℕ} (y : Word (Fin K) q) :
    clock κ (fun p : Fin 1 × Fin K => y p.2) = regVal κ y := by
  rw [clock, regVal, digitSum, digitSum, Fintype.sum_prod_type, Fin.sum_univ_one]

/-- The register of one gap. -/
def oneGap (K : ℕ) : Fin 1 × Fin K ↪ Fin 0 ⊕ Fin K where
  toFun p := Sum.inr p.2
  inj' := fun _ _ h => Prod.ext (Subsingleton.elim _ _) (Sum.inr_injective h)

/-- **Integrals over the time of a clock.** A family over one register of `2 T` spins, taken at the times
`e^{-s}`, gives a block for the integral over `[0, 1]`. -/
theorem nearBlock_integral {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (hq : 2 ≤ q) {T d : ℕ}
    {α ε l : ℝ} {f : ℝ → Op V q} (h : HasFamily d d α ε fun x : Word (Fin 1 × Fin (2 * T)) q =>
      f (Real.exp (-clock ((1 / 2) ^ T) x))) (hf : Continuous f) (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f s‖ ≤ α)
    (hl : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ‖f s - f s'‖ ≤ α * l * |s - s'|) :
    NearBlock (d + 2 * T + 2) (α * (ε + (l + 2) * (1 / 2) ^ T)) α (∫ s in (0 : ℝ)..1, f s) := by
  have h0 : HasFamily d d α ε fun x : Word (Fin 0 ⊕ Fin (2 * T)) q =>
      f (1 * Real.exp (-regVal ((1 / 2) ^ T) fun i => x (Sum.inr i))) :=
    (h.reindex (oneGap (2 * T))).congr fun x => by
      rw [one_mul, ← clock_one ((1 / 2) ^ T) fun i => x (Sum.inr i)]
      rfl
  have h1 := h0.time_integral hq (f := fun _ : Word (Fin 0) q => f) (l := l) one_pos (by positivity)
    (fun _ => hf) (fun _ => hM) (fun _ => hl)
  obtain ⟨S, hS, hSd⟩ := h1.of_isEmpty 0
  rw [one_mul] at hS hSd
  refine ⟨S, hS.mono (by omega) (by omega), hSd.trans (mul_le_mul_of_nonneg_left ?_ hS.pos.le)⟩
  have h2 := gap_error_le l T
  linarith

/-- The unmarked terms as an operator with a block. -/
theorem exists_pathSum_block (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ p : ℕ → ℕ, Poly p ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (ι : Type v) [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (h : ι → Op V q) (s : ι → Bool) (F : Finset ι) (b : ℝ) (n : ℕ), Fintype.card V ≤ n →
      Fintype.card ι ≤ n → (∀ i, HasBlock n n b (h i)) →
      HasBlock (p n) (p n) (Fintype.card ι * b) (pathSum h s F 0) := by
  obtain ⟨C, K, hC⟩ := HasBlock.sum_poly.{u, v} q hq
  refine ⟨fun n => C * (n + n + n * n + 1) ^ K, (Poly.const C).mul ((((Poly.id.add .id).add
    (Poly.id.mul .id)).add (.const 1)).pow K), ?_⟩
  intro V _ _ ι _ _ _ h s F b n hV hι hh
  have hb : 0 < b := (hh (Classical.arbitrary ι)).pos
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 := hC V ι (fun _ => n) (fun _ => b) h (fun i => if i ∈ F then coeff s 0 i else 0)
    (Fintype.card ι * b) hh (by positivity) (by
      calc _ ≤ ∑ _i : ι, 1 * b := sum_le_sum fun i _ => by
            refine mul_le_mul_of_nonneg_right ?_ hb.le
            dsimp only
            split_ifs
            · exact norm_coeff_le ⟨le_rfl, zero_le_one⟩ i
            · rw [norm_zero]; exact zero_le_one
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, one_mul])
  have e : ∑ i, (if i ∈ F then coeff s 0 i else 0) • h i = pathSum h s F 0 := by
    rw [pathSum, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ F)]
    rw [Finset.sum_eq_zero (s := {i ∈ univ | i ∉ F}) fun i hi => by
      rw [if_neg (mem_filter.mp hi).2, zero_smul], add_zero]
    refine Finset.sum_congr (by ext i; simp) fun i hi => by rw [if_pos hi]
  rw [e] at h1
  have h2 : C * (Fintype.card V + Fintype.card ι + ∑ _i : ι, n + 1) ^ K ≤ C * (n + n + n * n + 1) ^ K := by
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    rw [sum_const, card_univ, smul_eq_mul]
    have := Nat.mul_le_mul_right n hι
    omega
  exact h1.mono h2 h2

/-- The total error of the relative change. -/
theorem ratio_error {E a η : ℝ} (hE : 1 ≤ E) (ha : 0 < a) (h : E ^ 4 * a ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 8) :
    (E * (E * a * E) + ((E + η) * (E * a * E + E * a * E * (4 * η)) - E * (E * a * E))) * (E + η) -
      E * (E * a * E) * E ≤ 8 * η := by
  have hE0 : 0 < E := one_pos.trans_le hE
  have h3 : E + η ≤ E * (1 + η) := by nlinarith
  have h1 : (1 + η) ^ 2 * (1 + 4 * η) - 1 ≤ 8 * η := by
    nlinarith [mul_nonneg hη hη, mul_nonneg (mul_nonneg hη hη) hη]
  have h2 : 0 ≤ (1 + η) ^ 2 * (1 + 4 * η) - 1 := by
    nlinarith [mul_nonneg hη hη, mul_nonneg (mul_nonneg hη hη) hη]
  calc _ = (E + η) ^ 2 * (E ^ 2 * a * (1 + 4 * η)) - E ^ 4 * a := by ring
    _ ≤ (E * (1 + η)) ^ 2 * (E ^ 2 * a * (1 + 4 * η)) - E ^ 4 * a := by gcongr
    _ = E ^ 4 * a * ((1 + η) ^ 2 * (1 + 4 * η) - 1) := by ring
    _ ≤ 1 * (8 * η) := mul_le_mul h h1 h2 zero_le_one
    _ = _ := one_mul _

/-- The error of the integral over the time of the clock. -/
theorem lip_error {a M y : ℝ} {m T : ℕ} (hM : 0 ≤ M) (ha : Real.exp (-(m : ℝ) ^ 2) ≤ a)
    (hT : 2 * (M + m ^ 2 + 2 + y) ≤ T) : (M / a + 2) * (1 / 2 : ℝ) ^ T ≤ Real.exp (-y) := by
  have ha0 : 0 < a := (Real.exp_pos _).trans_le ha
  have h2 := half_pow_le T
  have h3 : M / a ≤ M * Real.exp ((m : ℝ) ^ 2) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [inv_le_comm₀ ha0 (Real.exp_pos _), ← Real.exp_neg]
    exact ha
  have h4 : M / a + 2 ≤ Real.exp (M + 2 + m ^ 2) := by
    have h5 : 1 ≤ Real.exp ((m : ℝ) ^ 2) := Real.one_le_exp (by positivity)
    rw [Real.exp_add]
    calc M / a + 2 ≤ M * Real.exp ((m : ℝ) ^ 2) + 2 * Real.exp ((m : ℝ) ^ 2) := by linarith
      _ = (M + 2) * Real.exp ((m : ℝ) ^ 2) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (M + 2)]
  calc _ ≤ Real.exp (M + 2 + m ^ 2) * Real.exp (-(T / 2)) :=
        mul_le_mul h4 h2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (M + 2 + m ^ 2 + -(T / 2)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The norm bound that belongs to `exists_diff_family`, at every time. -/
theorem norm_diff_gen_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {V : Type u} [Fintype V] [DecidableEq V] {ι : Type v}
    [Fintype ι] [DecidableEq ι] {h : ι → Op V q} {s : ι → Bool} {nb : ι → Finset ι} {F₁ F₂ : Finset ι} {o : ι}
    {b : ℝ} {κ k n : ℕ} (hκ : 1 ≤ κ) (hb : 1 ≤ b) (hd : TermData n b κ k h s nb F₁ F₂ o) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ‖flowGen Kernel.nuF (pathSum h s F₂ w) (h o) - flowGen Kernel.nuF (pathSum h s F₁ w) (h o)‖ ≤
      diffScale κ b k := by
  obtain ⟨p, -, hp⟩ := exists_diff_family.{u, v} q hq
  set d := synthDepth q (#(univ : Finset V) + 1)
  have h1 : HasBlock d 1 1 ((w : ℂ) • (1 : Op V q)) :=
    HasBlock.of_norm_le hq (SupportedOn.univ _) one_pos (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw.1]
      exact mul_le_one₀ hw.2 (norm_nonneg _) norm_one_matrix_le)
  have hN : n ≤ n + d + 1 + Fintype.card V + Fintype.card ι + k + ⌈b⌉₊ := by omega
  refine (hp V (Fin 0) ι h s nb F₁ F₂ o (fun _ => w) b 1 κ k
    (n + d + 1 + Fintype.card V + Fintype.card ι + k + ⌈b⌉₊) (by omega) (by rw [Fintype.card_fin]; omega)
    (by omega) (by omega) hκ hb ((Nat.le_ceil b).trans (by exact_mod_cast Nat.le_add_left _ _))
    (hd.mono hN) (fun _ => hw) ((HasFamily.const h1).mono (by omega) (by omega) le_rfl) one_pos le_rfl
    (by simp; positivity)).norm_le 0

/-- The relative change of a propagator, from families for the propagators and for the difference of the
generators over one register. -/
theorem nearBlock_ratio {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {A B : ℝ → Op V q} {α L a η : ℝ} {T d₁ d₂ d₃ : ℕ} (hA : Continuous A) (hB : Continuous B)
    (h₁ : ∀ s, ‖A s‖ ≤ α) (h₂ : ∀ s, ‖B s‖ ≤ α) (hL₁ : ∀ s s', ‖A s - A s'‖ ≤ L * |s - s'|)
    (hL₂ : ∀ s s', ‖B s - B s'‖ ≤ L * |s - s'|) (ha : 0 < a) (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A s - B s‖ ≤ a)
    (hfA : HasFamily d₁ d₁ (Real.exp α) η fun x : Word (Fin 1 × Fin (2 * T)) q =>
      prop A (Real.exp (-clock ((1 / 2) ^ T) x)))
    (hfD : HasFamily d₂ d₂ a η fun x : Word (Fin 1 × Fin (2 * T)) q =>
      A (Real.exp (-clock ((1 / 2) ^ T) x)) - B (Real.exp (-clock ((1 / 2) ^ T) x)))
    (hfB : HasFamily d₁ d₁ (Real.exp α) η fun x : Word (Fin 1 × Fin (2 * T)) q =>
      propInv B (Real.exp (-clock ((1 / 2) ^ T) x)))
    (hB₁ : NearBlock d₃ η (Real.exp α) (propInv B 1)) (hB₂ : NearBlock d₃ η (Real.exp α) (prop B 1))
    (hsmall : Real.exp (4 * α) * a ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 8)
    (hle : ((4 * α ^ 2 + 2 * L) / a + 2) * (1 / 2) ^ T ≤ η) :
    NearBlock (d₃ + (d₁ + d₂ + d₁ + 2 * T + 2) + d₃) (8 * η) (Real.exp (4 * α) * a)
      (propInv B 1 * prop A 1 - 1) := by
  have hα0 : 0 ≤ α := (norm_nonneg _).trans (h₁ 0)
  have hE4 : Real.exp (4 * α) = Real.exp α ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hE4] at hsmall ⊢
  have hE1 : 1 ≤ Real.exp α := Real.one_le_exp hα0
  have hE0 := Real.exp_pos α
  have hint := nearBlock_integral hq (l := (4 * α ^ 2 + 2 * L) / a)
    (f := fun r => prop A r * (A r - B r) * propInv B r) ((hfA.mul hfD).mul hfB)
    (((continuous_prop hA).mul (hA.sub hB)).mul
      (continuous_iff_continuousAt.mpr fun r => (hasDerivAt_propInv hB r).continuousAt))
    (fun r hr => (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (norm_prop_unit_le hA h₁ hr).1 (hd r hr) (norm_nonneg _) hE0.le))
      (norm_prop_unit_le hB h₂ hr).2 (norm_nonneg _) (by positivity)))
    (fun r hr r' hr' => (norm_compare_sub_le hA hB h₁ h₂ hL₁ hL₂ hr hr').trans (le_of_eq (by
      rw [show Real.exp α * a * Real.exp α * ((4 * α ^ 2 + 2 * L) / a) =
        Real.exp α * Real.exp α * (a * ((4 * α ^ 2 + 2 * L) / a)) by ring, mul_div_cancel₀ _ ha.ne'])))
  have hprod := (hB₁.mul (hint.mono le_rfl (mul_le_mul_of_nonneg_left (by linarith :
    η + η + η + ((4 * α ^ 2 + 2 * L) / a + 2) * (1 / 2) ^ T ≤ 4 * η) (by positivity)))).mul hB₂
  have e : propInv B 1 * (∫ r in (0 : ℝ)..1, prop A r * (A r - B r) * propInv B r) * prop B 1 =
      propInv B 1 * prop A 1 - 1 := by
    rw [← prop_compare hA hB 1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, propInv_mul_prop hB,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (propInv B 1), propInv_mul_prop hB, Matrix.mul_one]
  rw [e] at hprod
  have h7 := ratio_error hE1 ha hsmall hη0 hη1
  obtain ⟨S, hS, hSd⟩ := hprod
  have e2 : Real.exp α * (Real.exp α * a * Real.exp α) * Real.exp α = Real.exp α ^ 4 * a := by ring
  exact ⟨S, e2 ▸ hS, hSd.trans h7⟩

/-- The numbers of gaps that suffice for the relative change. -/
theorem ratio_gap {b η : ℝ} {κ k n g₀ T : ℕ} (hκ : 1 ≤ κ) (hb : 1 ≤ b) (hbn : b ≤ n) (hk : k ≤ n)
    (hg₀ : genConst ≤ g₀) (hη0 : 0 < η) (hη : Real.log (1 / η) ≤ n + 8)
    (hT : 2 * (4 * (g₀ * n) ^ 2 + 4 * g₀ * n ^ 2 + n ^ 2 + 2 + (n + 8)) ≤ T) :
    ((4 * (genConst * b) ^ 2 + 2 * (2 * flowConst * b ^ 2)) / diffScale κ b k + 2) * (1 / 2) ^ T ≤ η := by
  have hg := genConst_pos
  have hf := flowConst_nonneg
  have hfg : flowConst ≤ g₀ := flowConst_le_genConst.trans hg₀
  have hb0 : 0 < b := one_pos.trans_le hb
  refine (lip_error (m := n) (y := n + 8) (by positivity) ?_ ?_).trans ?_
  · refine le_trans ?_ (le_diffScale hκ hb k)
    have h4 : (k : ℝ) ≤ n := by exact_mod_cast hk
    have h5 : 1 ≤ 8 * genConst * b := by nlinarith [one_le_genConst]
    calc Real.exp (-(n : ℝ) ^ 2) ≤ Real.exp (-((k : ℝ) ^ 2)) := Real.exp_le_exp.mpr (by
          have : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
          linarith)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le h5
  · have h1 : 2 * (2 * flowConst * b ^ 2) ≤ 4 * g₀ * n ^ 2 := by
      calc 2 * (2 * flowConst * b ^ 2) = 4 * flowConst * b ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h2 : 4 * (genConst * b) ^ 2 ≤ 4 * (g₀ * n) ^ 2 := by gcongr
    have h3 : (2 * (4 * (g₀ * n) ^ 2 + 4 * g₀ * n ^ 2 + n ^ 2 + 2 + (n + 8)) : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  · exact exp_neg_le hη0 hη

/-- **Input (D) for one step**, for operators with blocks. The old and the new Hamiltonian consist of the
terms in `F₁` and in `F₂`. They contain the marked term, which is a multiple of the slope `h o`, and they
agree up to `k` steps from the slope. Then the relative change of the step has a block at the scale of the
difference of the generators, times `e^{O(b)}`. -/
theorem exists_ratio_block (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ p : ℕ → ℕ, Poly p ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (ι : Type v) [Fintype ι] [DecidableEq ι] (h : ι → Op V q)
      (s : ι → Bool) (nb : ι → Finset ι) (F₁ F₂ : Finset ι) (o : ι) (b δ : ℝ) (κ k n : ℕ),
      Fintype.card V ≤ n → Fintype.card ι ≤ n → k ≤ n → 1 ≤ κ → 1 ≤ b → b ≤ n →
      TermData n b κ k h s nb F₁ F₂ o → (∀ w : ℝ, pathSum h s F₁ w = pathSum h s F₁ 0 + (w : ℂ) • h o) →
      (∀ w : ℝ, pathSum h s F₂ w = pathSum h s F₂ 0 + (w : ℂ) • h o) →
      Real.exp (4 * (genConst * b)) * diffScale κ b k ≤ 1 → 0 < δ → δ ≤ 1 → Real.log (1 / δ) ≤ n →
      NearBlock (p n) δ (Real.exp (4 * (genConst * b)) * diffScale κ b k)
        (propInv (stepGen Kernel.nuF (pathSum h s F₁ 0) (h o)) 1 *
          prop (stepGen Kernel.nuF (pathSum h s F₂ 0) (h o)) 1 - 1) := by
  obtain ⟨pK, hpK, hK⟩ := exists_pathSum_block.{u, v} q hq
  obtain ⟨p₀, p₁, hp₀, hp₁, h₁⟩ := exists_step_family.{u} q hq
  obtain ⟨p₂, hp₂, h₂⟩ := exists_diff_family.{u, v} q hq
  obtain ⟨p₃, hp₃, h₃⟩ := exists_step_blocks.{u} q hq
  set g₀ : ℕ := ⌈genConst⌉₊ with hg₀
  set c := synthDepth q 2 with hc
  let n₁ : ℕ → ℕ := fun n => pK n + n + n * n + 8
  have hn₁ : Poly n₁ := ((hpK.add .id).add (Poly.id.mul .id)).add (.const 8)
  let T : ℕ → ℕ := fun n => p₀ (n₁ n) + 2 * (4 * (g₀ * n) ^ 2 + 4 * g₀ * n ^ 2 + n ^ 2 + 2 + (n + 8))
  have hT : Poly T := (hp₀.comp hn₁).add ((Poly.const 2).mul (((((Poly.const 4).mul (((Poly.const g₀).mul
    .id).pow 2)).add ((Poly.const (4 * g₀)).mul (Poly.id.pow 2))).add (Poly.id.pow 2)).add (.const 2) |>.add
      (Poly.id.add (.const 8))))
  let n₂ : ℕ → ℕ := fun n => n + 2 * T n * (c + 1) + 8
  have hn₂ : Poly n₂ := (Poly.id.add (((Poly.const 2).mul hT).mul (.const (c + 1)))).add (.const 8)
  refine ⟨fun n => p₃ (n₁ n) + (p₁ (n₁ n + T n) + p₂ (n₂ n) + p₁ (n₁ n + T n) + 2 * T n + 2) + p₃ (n₁ n),
    ((hp₃.comp hn₁).add ((((((hp₁.comp (hn₁.add hT)).add (hp₂.comp hn₂)).add (hp₁.comp (hn₁.add hT))).add
      ((Poly.const 2).mul hT)).add (.const 2)))).add (hp₃.comp hn₁), ?_⟩
  intro V _ _ ι _ _ h s nb F₁ F₂ o b δ κ k n hV hι hk hκ hb hbn hd hF₁ hF₂ hsmall hδ hδ1 hlog
  have hb0 : 0 < b := one_pos.trans_le hb
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hη0 : 0 < δ / 8 := by positivity
  have hlogη : Real.log (1 / (δ / 8)) ≤ n + 8 := log_inv_le hδ (by norm_num) hlog
  have hPh : (h o).IsHermitian := hd.herm o
  have hK₁h : (pathSum h s F₁ 0).IsHermitian := pathSum_isHermitian hd.herm F₁ 0
  have hK₂h : (pathSum h s F₂ 0).IsHermitian := pathSum_isHermitian hd.herm F₂ 0
  have hn₁n : n ≤ n₁ n := by simp only [n₁]; omega
  have hn₁n' : (n : ℝ) ≤ (n₁ n : ℕ) := by exact_mod_cast hn₁n
  haveI : Nonempty ι := ⟨o⟩
  have hpK0 : (0 : ℝ) ≤ pK n := Nat.cast_nonneg _
  have hn₁r : ((n₁ n : ℕ) : ℝ) = pK n + n + n * n + 8 := by simp only [n₁]; push_cast; ring
  have hκb : (Fintype.card ι : ℝ) * b ≤ (n₁ n : ℕ) := by
    have h4 : (Fintype.card ι : ℝ) * b ≤ (n : ℝ) * n := mul_le_mul (by exact_mod_cast hι) hbn hb0.le hn0
    rw [hn₁r]; linarith
  have hlogη' : Real.log (1 / (δ / 8)) ≤ (n₁ n : ℕ) := by
    have : (0 : ℝ) ≤ (n : ℝ) * n := by positivity
    rw [hn₁r]; linarith
  have hKb (F : Finset ι) : HasBlock (n₁ n) (n₁ n) (Fintype.card ι * b) (pathSum h s F 0) :=
    (hK V ι h s F b n hV hι hd.block).mono (by simp only [n₁]; omega) (by simp only [n₁]; omega)
  have hPb : HasBlock (n₁ n) (n₁ n) b (h o) := (hd.block o).mono hn₁n hn₁n
  -- the generators
  have hbd {K : Op V q} (hK : K.IsHermitian) (w : ℝ) : ‖stepGen Kernel.nuF K (h o) w‖ ≤ genConst * b :=
    (norm_stepGen_le rapid_F hK hPh w).trans (mul_le_mul flowConst_le_genConst hPb.norm_le (norm_nonneg _)
      genConst_pos.le)
  have hlip {K : Op V q} (hK : K.IsHermitian) (w w' : ℝ) :
      ‖stepGen Kernel.nuF K (h o) w - stepGen Kernel.nuF K (h o) w'‖ ≤ 2 * flowConst * b ^ 2 * |w - w'| := by
    have hf := flowConst_nonneg
    have := hPb.norm_le
    exact (norm_stepGen_sub_le rapid_F hK hPh w w').trans (by gcongr)
  have hgA (r : ℝ) : flowGen Kernel.nuF (pathSum h s F₂ r) (h o) =
      stepGen Kernel.nuF (pathSum h s F₂ 0) (h o) r := by rw [hF₂ r]; rfl
  have hgB (r : ℝ) : flowGen Kernel.nuF (pathSum h s F₁ r) (h o) =
      stepGen Kernel.nuF (pathSum h s F₁ 0) (h o) r := by rw [hF₁ r]; rfl
  -- the families
  have hfA := (h₁ V _ _ _ b (δ / 8) (n₁ n) (T n) (hV.trans hn₁n) hK₂h hPh (hKb F₂) hPb hκb
    (hbn.trans hn₁n') hη0 (by linarith) hlogη' (Nat.le_add_right _ _) 1 le_rfl).1
  have hfB := (h₁ V _ _ _ b (δ / 8) (n₁ n) (T n) (hV.trans hn₁n) hK₁h hPh (hKb F₁) hPb hκb
    (hbn.trans hn₁n') hη0 (by linarith) hlogη' (Nat.le_add_right _ _) 1 le_rfl).2
  have hn₂n : n ≤ n₂ n := by simp only [n₂]; omega
  have hn₂n' : (n : ℝ) ≤ (n₂ n : ℕ) := by exact_mod_cast hn₂n
  have hTc : 2 * T n ≤ 2 * T n * (c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos c)
  have hTc' : 1 * (2 * T n) * c ≤ 2 * T n * (c + 1) := by
    rw [one_mul]; exact Nat.mul_le_mul_left _ (Nat.le_succ c)
  have hlogη₂ : Real.log (1 / (δ / 8)) ≤ (n₂ n : ℕ) :=
    hlogη.trans (by exact_mod_cast (by simp only [n₂]; omega : n + 8 ≤ n₂ n))
  have hfD := (h₂ V (Fin 1 × Fin (2 * T n)) ι h s nb F₁ F₂ o (fun x => Real.exp (-clock ((1 / 2) ^ T n) x)) b
    (δ / 8) κ k (n₂ n) (hV.trans hn₂n)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, one_mul]; simp only [n₂]; omega)
    (hι.trans hn₂n) (hk.trans hn₂n) hκ hb (hbn.trans hn₂n') (hd.mono hn₂n) (fun x => ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (clock_nonneg (by positivity) _))⟩)
    ((HasFamily.exp_clock (V := V) hq (by positivity : (0 : ℝ) ≤ (1 / 2) ^ T n) 1 (2 * T n)).mono
      (hTc'.trans (by simp only [n₂]; omega)) (by rw [one_mul]; simp only [n₂]; omega) le_rfl) hη0
    (by linarith) hlogη₂).congr fun x => by rw [hgA, hgB]
  have hsB := h₃ V _ _ _ b (δ / 8) (n₁ n) (hV.trans hn₁n) hK₁h hPh (hKb F₁) hPb hκb (hbn.trans hn₁n') hη0
    (by linarith) hlogη'
  have hfin := nearBlock_ratio hq (continuous_stepGen rapid_F hK₂h hPh) (continuous_stepGen rapid_F hK₁h hPh)
    (hbd hK₂h) (hbd hK₁h) (hlip hK₂h) (hlip hK₁h) (diffScale_pos hκ hb k) (fun r hr => by
      rw [← hgA, ← hgB]; exact norm_diff_gen_le hq hκ hb hd hr) hfA hfD hfB hsB.2 hsB.1 hsmall hη0.le
    (by linarith)
    (ratio_gap (g₀ := g₀) hκ hb hbn hk (Nat.le_ceil _) hη0 hlogη (Nat.le_add_left _ _))
  exact hfin.mono le_rfl (by linarith)

/-! ### Steps on a region -/

section Transport
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {S : Finset V}

theorem embed_evo (K P : Op S q) (t : ℝ) : embed S (evo K t P) = evo (embed S K) t (embed S P) := by
  rw [evo, evo, map_mul, map_mul, embed_exp, embed_exp, map_smul, map_smul]

/-- `embed S` as a continuous linear map. -/
def embedL (S : Finset V) (q : ℕ) : Op S q →L[ℂ] Op V q :=
  LinearMap.toContinuousLinearMap (embed S).toAlgHom.toLinearMap

theorem embedL_apply (A : Op S q) : embedL S q A = embed S A := rfl

/-- The same map over the real numbers, used to differentiate in a real parameter. -/
def embedR (S : Finset V) (q : ℕ) : Op S q →L[ℝ] Op V q :=
  LinearMap.toContinuousLinearMap
    ((embed S : Op S q →⋆ₐ[ℂ] Op V q).toAlgHom.toLinearMap.toAddMonoidHom.toRealLinearMap
      (embedL S q).continuous).toLinearMap

/-- The generators on a region are the generators for the operators on the whole system. -/
theorem embed_flowGen {ν : ℝ → ℂ} (hν : RapidKernel ν) {K : Op S q} (hK : K.IsHermitian) (P : Op S q) :
    embed S (flowGen ν K P) = flowGen ν (embed S K) (embed S P) := by
  have e (u : ℝ) : embedL S q (timeInt K P u) = timeInt (embed S K) (embed S P) u := by
    rw [timeInt, timeInt, ← (embedL S q).intervalIntegral_comp_comm
      ((continuous_evo K P).intervalIntegrable 0 u)]
    exact intervalIntegral.integral_congr fun t _ => embed_evo K P t
  rw [← embedL_apply, flowGen, flowGen, map_smul,
    ← (embedL S q).integral_comp_comm (integrable_flow hν.flow hK P)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [map_smul, e]

/-- The same for the propagators. -/
theorem embed_prop {A : ℝ → Op S q} (hA : Continuous A) (t : ℝ) :
    embed S (prop A t) = prop (fun r => embed S (A r)) t ∧
      embed S (propInv A t) = propInv (fun r => embed S (A r)) t := by
  have hA' : Continuous fun r => embed S (A r) := (embedL S q).continuous.comp hA
  constructor
  · have h (r : ℝ) : HasDerivAt (fun r => embed S (prop A r)) (embed S (prop A r) * embed S (A r)) r := by
      rw [← map_mul]
      exact (embedR S q).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_prop hA r)
    have h1 := prop_unique hA' h t
    rwa [prop_zero, map_one, Matrix.one_mul] at h1
  · have h (r : ℝ) : HasDerivAt (fun r => embed S (propInv A r))
        (-(embed S (A r) * embed S (propInv A r))) r := by
      rw [← map_mul, ← map_neg]
      exact (embedR S q).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_propInv hA r)
    have h1 := propInv_unique hA' h t
    rwa [propInv_zero, map_one, Matrix.mul_one] at h1

theorem restrict_isHermitian (S : Finset V) {K : Op V q} (hK : K.IsHermitian) :
    (restrict S K).IsHermitian := by
  rw [IsHermitian, ← restrict_conjTranspose, hK.eq]

/-- A step whose Hamiltonian and slope act on `S`, as operators on `S`. -/
theorem restrict_step [NeZero q] {ν : ℝ → ℂ} (hν : RapidKernel ν) {K P : Op V q} (hK : K.IsHermitian)
    (hP : P.IsHermitian) (hKS : SupportedOn S K) (hPS : SupportedOn S P) :
    restrict S (prop (stepGen ν K P) 1) = prop (stepGen ν (restrict S K) (restrict S P)) 1 ∧
      restrict S (propInv (stepGen ν K P) 1) = propInv (stepGen ν (restrict S K) (restrict S P)) 1 := by
  have hK' := restrict_isHermitian S hK
  have hP' := restrict_isHermitian S hP
  have e : (fun r => embed S (stepGen ν (restrict S K) (restrict S P) r)) = stepGen ν K P := by
    funext r
    rw [stepGen, embed_flowGen hν (isHermitian_path hK' hP' r), map_add, map_smul, embed_restrict hKS,
      embed_restrict hPS]
    rfl
  obtain ⟨h1, h2⟩ := embed_prop (continuous_stepGen hν hK' hP') 1
  rw [e] at h1 h2
  rw [← h1, ← h2, restrict_embed, restrict_embed]
  exact ⟨rfl, rfl⟩

theorem flowGen_congr {n : Type*} [Fintype n] [DecidableEq n] {ν : ℝ → ℂ} {K K' P : Matrix n n ℂ}
    (h : ∀ t, evo K t P = evo K' t P) : flowGen ν K P = flowGen ν K' P := by
  simp only [flowGen, timeInt, h]

/-- An operator that acts on no site commutes with all operators. -/
theorem commute_of_supportedOn_empty {R : Op V q} (hR : SupportedOn ∅ R) (A : Op V q) : Commute R A := by
  rw [hR.eq_smul_one]
  exact (Commute.one_left A).smul_left _

end Transport

/-! ### The terms on a region as a labeled family -/

section Labels
variable {L q r₀ : ℕ} {b : ℝ} {F : Finset (Finset (Site L))} {S Z : Finset (Site L)}

/-- The labels of the operators that occur in a step: `none` is the slope as an observable, `some none` is the
slope as a term of the Hamiltonian, and the other labels are the terms in `F`. -/
abbrev Label (F : Finset (Finset (Site L))) : Type := Option (Option F)

/-- The support of the operator with a given label. -/
def lab (Z : Finset (Site L)) : Label F → Finset (Site L)
  | none => Z
  | some none => Z
  | some (some Y) => Y

/-- Only the slope as a term of the Hamiltonian has the coefficient `w`. -/
def mark : Label F → Bool
  | some none => true
  | _ => false

/-- The labels of the slope and of the terms with the property `p`. -/
def chosen (F : Finset (Finset (Site L))) (p : Finset (Site L) → Prop) [DecidablePred p] : Finset (Label F) :=
  insert (some none) ({Y ∈ F.attach | p Y.1}.image fun Y => some (some Y))

variable {p : Finset (Site L) → Prop} [DecidablePred p]

theorem none_notMem_chosen : (none : Label F) ∉ chosen F p := by simp [chosen]

theorem some_none_mem_chosen : (some none : Label F) ∈ chosen F p := mem_insert_self _ _

theorem some_mem_chosen {Y : F} : (some (some Y) : Label F) ∈ chosen F p ↔ p Y := by simp [chosen]

theorem sum_chosen {E : Type*} [AddCommMonoid E] (f : Label F → E) (g : Finset (Site L) → E)
    (h : ∀ Y : F, f (some (some Y)) = g Y) :
    ∑ i ∈ chosen F p, f i = f (some none) + ∑ Y ∈ F with p Y, g Y := by
  rw [chosen, sum_insert (by simp), sum_image (by intro Y _ Y' _ h; simpa using h), sum_filter, sum_filter,
    ← sum_attach F]
  simp only [h]

variable [NeZero L] (H : Interaction L q r₀ b)

/-- The path of the Hamiltonians on the region `S`. -/
theorem pathSum_chosen (w : ℝ) :
    pathSum (fun i : Label F => restrict S (H.term (lab Z i))) mark (chosen F p) w =
      restrict S (∑ Y ∈ F with p Y, H.term Y) + (w : ℂ) • restrict S (H.term Z) := by
  rw [pathSum, sum_chosen _ (fun Y => restrict S (H.term Y)) fun Y => by
    rw [coeff, if_neg (by simp [mark]), one_smul]; rfl, add_comm, map_sum]
  rfl

theorem pathSum_chosen_zero :
    pathSum (fun i : Label F => restrict S (H.term (lab Z i))) mark (chosen F p) 0 =
      restrict S (∑ Y ∈ F with p Y, H.term Y) := by
  rw [pathSum_chosen, Complex.ofReal_zero, zero_smul, add_zero]

/-- The neighbors of a label: the operators that may not commute with the given one. -/
def nbs (F : Finset (Finset (Site L))) (Z : Finset (Site L)) (i : Label F) : Finset (Label F) :=
  {i' | ¬ Disjoint (lab Z i') (lab Z i)}

theorem commute_of_notMem_nbs [NeZero q] (hS : ∀ i : Label F, lab Z i ⊆ S) {i i' : Label F}
    (h : i' ∉ nbs F Z i) : Commute (restrict S (H.term (lab Z i'))) (restrict S (H.term (lab Z i))) := by
  have h1 : Disjoint (lab Z i') (lab Z i) := by
    by_contra h2
    exact h (mem_filter.mpr ⟨mem_univ _, h2⟩)
  have h2 := (H.support (lab Z i')).commute (H.support (lab Z i)) h1
  rw [Commute, SemiconjBy, ← GateBlocks.restrict_mul_left ((H.support _).mono (hS i')),
    ← GateBlocks.restrict_mul_left ((H.support _).mono (hS i)), h2.eq]

/-- A bound for the number of neighbors. -/
def nbCount (r₀ : ℕ) : ℕ := (2 * (r₀ + 2 * r₀) + 1) ^ 2 * GateBlocks.setsAt r₀ + 2

theorem card_nbs_le (hF : ∀ Y ∈ F, Y.Nonempty ∧ DiamLE Y r₀) (hZ : DiamLE Z r₀) (i : Label F) :
    #(nbs F Z i) ≤ nbCount r₀ := by
  have hi : DiamLE (lab Z i) r₀ := by
    match i with
    | none => exact hZ
    | some none => exact hZ
    | some (some Y) => exact (hF Y Y.2).2
  set A : Finset (Finset (Site L)) := {Y ∈ F | ¬ Disjoint Y (lab Z i)} with hA
  have h1 : #A ≤ (2 * (r₀ + 2 * r₀) + 1) ^ 2 * GateBlocks.setsAt r₀ := by
    refine (GateBlocks.card_terms_le (W := thicken (lab Z i) r₀) fun Y hY => ?_).trans
      (Nat.mul_le_mul_right _ (GateBlocks.card_le_of_diamLE (hi.thicken r₀)))
    obtain ⟨hYF, hYd⟩ := mem_filter.mp hY
    obtain ⟨h2, h3⟩ := hF Y hYF
    obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp hYd
    exact ⟨h2, h3, mem_thicken.mpr ⟨y, hy', h3 _ (Scales.anchor_mem h2) y hy⟩⟩
  have h2 : nbs F Z i ⊆ {none, some none} ∪ ({Y ∈ F.attach | Y.1 ∈ A}.image fun Y => some (some Y)) := by
    intro i' hi'
    match i' with
    | none => simp
    | some none => simp
    | some (some Y) =>
      have h3 := (mem_filter.mp hi').2
      refine mem_union_right _ (mem_image.mpr ⟨Y, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩)
      exact mem_filter.mpr ⟨Y.2, h3⟩
  have h3 : #({Y ∈ F.attach | Y.1 ∈ A}.image fun Y => (some (some Y) : Label F)) ≤ #A := by
    refine card_image_le.trans ?_
    rw [← card_map (Function.Embedding.subtype _)]
    refine card_le_card fun Y hY => ?_
    obtain ⟨Y', hY', rfl⟩ := mem_map.mp hY
    exact (mem_filter.mp hY').2
  calc #(nbs F Z i) ≤ _ := card_le_card h2
    _ ≤ 2 + #A := (card_union_le _ _).trans (Nat.add_le_add card_le_two h3)
    _ ≤ _ := by rw [nbCount]; omega

/-- The number of labels is at most proportional to the size of the region. -/
theorem card_label_le (hF : ∀ Y ∈ F, Y.Nonempty ∧ DiamLE Y r₀ ∧ Y ⊆ S) :
    Fintype.card (Label F) ≤ #S * GateBlocks.setsAt r₀ + 2 := by
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_coe]
  have := GateBlocks.card_terms_le (W := S) (r₀ := r₀) (A := F) fun Y hY =>
    ⟨(hF Y hY).1, (hF Y hY).2.1, (hF Y hY).2.2 (Scales.anchor_mem (hF Y hY).1)⟩
  omega

/-- A term as an operator on a region, with exact synthesis. -/
theorem hasBlock_term [NeZero q] (hq : 2 ≤ q) {Y : Finset (Site L)} (hY : Y.Nonempty) (hd : DiamLE Y r₀)
    (hS : Y ⊆ S) : HasBlock (synthDepth q ((2 * r₀ + 1) ^ 2 + 1)) (synthDepth q ((2 * r₀ + 1) ^ 2 + 1))
      (1 + b) (restrict S (H.term Y)) := by
  have hb := strength_nonneg H
  obtain ⟨B, hB, h⟩ := (NearBlock.of_norm_le hq Y (a := 1 + b) (by linarith) ((norm_term_le H hY).trans
    (by linarith))).mono_region hS (H.support Y)
  rw [← sub_eq_zero.mp (norm_le_zero_iff.mp h)]
  have h1 : synthDepth q (#Y + 1) ≤ synthDepth q ((2 * r₀ + 1) ^ 2 + 1) :=
    synthDepth_mono (Nat.succ_le_succ (GateBlocks.card_le_of_diamLE hd))
  exact hB.mono h1 h1

end Labels

/-! ### The steps of the thermal list -/

section Steps
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (G : Scales L r₀) (H : Interaction L q r₀ b)

open scoped Classical in
/-- The terms of the Hamiltonian of a step, without the terms that vanish and without the scalar. -/
def stepTerms (i : ℕ) (Z : Finset (Site L)) : Finset (Finset (Site L)) :=
  {Y ∈ {Y ∈ G.present Z | Y ⊆ G.region i Z} | Y.Nonempty ∧ H.term Y ≠ 0}

variable {G H}

theorem mem_stepTerms {i : ℕ} {Y Z : Finset (Site L)} :
    Y ∈ stepTerms G H i Z ↔ (Y ∈ G.present Z ∧ Y ⊆ G.region i Z) ∧ Y.Nonempty ∧ H.term Y ≠ 0 := by
  classical
  rw [stepTerms, mem_filter, mem_filter]

/-- The steps depend only on the terms that do not vanish and are not scalars. -/
theorem evo_filter (𝓕 : Finset (Finset (Site L))) [DecidablePred fun Y => Y.Nonempty ∧ H.term Y ≠ 0]
    (P : Op (Site L) q) (w t : ℝ) :
    evo (∑ Y ∈ 𝓕, H.term Y + (w : ℂ) • P) t P =
      evo (∑ Y ∈ 𝓕 with Y.Nonempty ∧ H.term Y ≠ 0, H.term Y + (w : ℂ) • P) t P := by
  have h1 : SupportedOn ∅ (∑ Y ∈ 𝓕 with ¬ (Y.Nonempty ∧ H.term Y ≠ 0), H.term Y) :=
    SupportedOn.sum fun Y hY => by
      by_cases h : H.term Y = 0
      · rw [h]; exact supportedOn_zero _
      · have h2 : Y = ∅ := not_nonempty_iff_eq_empty.mp fun h2 => (mem_filter.mp hY).2 ⟨h2, h⟩
        rw [h2]; exact H.support ∅
  rw [← sum_filter_add_sum_filter_not 𝓕 (fun Y => Y.Nonempty ∧ H.term Y ≠ 0), add_right_comm]
  exact evo_add_eq_left t (commute_of_supportedOn_empty h1 _) (commute_of_supportedOn_empty h1 _)

/-- The generator of a step in terms of its terms. -/
theorem gen_eq (ν : ℝ → ℂ) (i : ℕ) (Z : Finset (Site L)) :
    G.gen H ν i Z = stepGen ν (∑ Y ∈ stepTerms G H i Z, H.term Y) (H.term Z) := by
  classical
  funext w
  refine flowGen_congr fun t => ?_
  rw [Scales.ham, evo_filter]
  rfl

/-- The generator of the old step in terms of the terms of the new one. -/
theorem gen_eq_common (ν : ℝ → ℂ) {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) :
    G.gen H ν j Z = stepGen ν (∑ Y ∈ stepTerms G H (j + 1) Z with Y ⊆ G.region j Z, H.term Y) (H.term Z) := by
  classical
  funext w
  refine flowGen_congr fun t => ?_
  have h := G.evo_pathHam_eq H hZ w t
  rw [Scales.pathHam] at h
  rw [h, evo_filter]
  congr 3
  ext Y
  rw [mem_filter, mem_filter, mem_stepTerms, Scales.commonTerms, mem_filter]
  tauto

/-- The data of the terms that are used below. -/
theorem stepTerms_spec {i : ℕ} {Y Z : Finset (Site L)} (hY : Y ∈ stepTerms G H i Z) :
    Y.Nonempty ∧ DiamLE Y r₀ ∧ Y ⊆ G.region i Z := by
  obtain ⟨⟨-, h1⟩, h2, h3⟩ := mem_stepTerms.mp hY
  exact ⟨h2, H.range Y h3, h1⟩

/-- **The old and the new Hamiltonian agree** up to `r_j / (200 (r₀ + 1))` steps of the range from the slope.
The old Hamiltonian contains here only the terms that are also in the new one, see `gen_eq_common`. -/
theorem agree_labels {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) :
    Words.Agree (nbs (stepTerms G H (j + 1) Z) Z) (chosen _ fun Y => Y ⊆ G.region j Z)
      (chosen _ fun _ => True) (G.len j / (200 * (r₀ + 1))) none := by
  set F := stepTerms G H (j + 1) Z with hF
  set m := G.len j / (200 * (r₀ + 1)) with hm
  have key : ∀ (k n : ℕ) (i : Label F), n + k ≤ m → (∀ y ∈ lab Z i, ∃ x ∈ Z, Site.dist x y ≤ n * r₀) →
      Words.Agree (nbs F Z) (chosen F fun Y => Y ⊆ G.region j Z) (chosen F fun _ => True) k i := by
    intro k
    induction k with
    | zero => intro n i _ _; trivial
    | succ k ih =>
      intro n i hn hi i' hi'
      obtain ⟨y₀, hy₀, hy₀'⟩ := not_disjoint_iff.mp (mem_filter.mp hi').2
      obtain ⟨x, hx, hxy⟩ := hi y₀ hy₀'
      have hd : DiamLE (lab Z i') r₀ := by
        match i' with
        | none => exact (G.mem_order.mp (G.mem_late.mp hZ).1).2
        | some none => exact (G.mem_order.mp (G.mem_late.mp hZ).1).2
        | some (some Y) => exact (stepTerms_spec Y.2).2.1
      have hnear : ∀ y ∈ lab Z i', Site.dist x y ≤ (n + 1) * r₀ := fun y hy => by
        have h1 := Site.dist_triangle x y₀ y
        have h2 := hd y₀ hy₀ y hy
        rw [add_mul, one_mul]
        omega
      refine ⟨?_, fun _ => ih (n + 1) i' (by omega) fun y hy => ⟨x, hx, hnear y hy⟩⟩
      match i' with
      | none => simp only [none_notMem_chosen]
      | some none => simp only [some_none_mem_chosen]
      | some (some Y) =>
        rw [some_mem_chosen, some_mem_chosen, iff_true]
        by_contra h
        obtain ⟨⟨h1, h2⟩, -, h3⟩ := mem_stepTerms.mp Y.2
        have h4 := G.lt_dist_of_notMem H hZ h1 h2 (fun h5 => h (mem_filter.mp h5).2.2) h3 hx (y := y₀) hy₀
        rw [← hm] at h4
        have h5 := hnear y₀ hy₀
        have h6 : (n + 1) * r₀ ≤ m * r₀ := Nat.mul_le_mul_right _ (by omega)
        omega
  exact key m 0 none (by omega) fun y hy => ⟨y, hy, by rw [Site.dist_self]; exact Nat.zero_le _⟩

end Steps

/-- The size of the family of the terms on a region of size `n`. -/
def termSize (q r₀ n : ℕ) : ℕ := n * GateBlocks.setsAt r₀ + 2 + n + synthDepth q ((2 * r₀ + 1) ^ 2 + 1)

theorem poly_termSize (q r₀ : ℕ) : Poly (termSize q r₀) :=
  (((Poly.id.mul (.const _)).add (.const 2)).add .id).add (.const _)

/-- The slope and the terms on a region that contains them. -/
theorem lab_spec {L q r₀ : ℕ} [NeZero L] {b : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b} {i : ℕ}
    {S Z : Finset (Site L)} (hZ : Z.Nonempty) (hZd : DiamLE Z r₀) (hS : G.region i Z ⊆ S)
    (a : Label (stepTerms G H i Z)) : (lab Z a).Nonempty ∧ DiamLE (lab Z a) r₀ ∧ lab Z a ⊆ S := by
  match a with
  | none => exact ⟨hZ, hZd, (G.subset_region i hZd).trans hS⟩
  | some none => exact ⟨hZ, hZd, (G.subset_region i hZd).trans hS⟩
  | some (some Y) =>
    obtain ⟨h1, h2, h3⟩ := stepTerms_spec Y.2
    exact ⟨h1, h2, h3.trans hS⟩

theorem supportedOn_sum_stepTerms {L q r₀ : ℕ} [NeZero L] {b : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b}
    {i : ℕ} {S Z : Finset (Site L)} (hS : G.region i Z ⊆ S) (p : Finset (Site L) → Prop) [DecidablePred p] :
    SupportedOn S (∑ Y ∈ stepTerms G H i Z with p Y, H.term Y) :=
  SupportedOn.sum fun Y hY => (H.support Y).mono ((stepTerms_spec (mem_filter.mp hY).1).2.2.trans hS)

theorem isHermitian_sum_terms {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b)
    (F : Finset (Finset (Site L))) : (∑ Y ∈ F, H.term Y).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun Y _ => H.hermitian Y

/-- **Input (S) with polynomial cost.** The step that restores the term `Z` at the comparison level `i` has a
block at the scale `e^{O(1 + b)}`. The cost is polynomial in the size of the region, in `1 + b` and in the
logarithm of the accuracy. -/
theorem exists_stepBlocks_size (q : ℕ) [NeZero q] (hq : 2 ≤ q) (r₀ : ℕ) : ∃ p : ℕ → ℕ, Poly p ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀) {i : ℕ} {Z : Finset (Site L)}
      {δ : ℝ} {n : ℕ}, Z.Nonempty → DiamLE Z r₀ → #(G.region i Z) ≤ n → 1 + b ≤ n → 0 < δ → δ ≤ 1 →
      Real.log (1 / δ) ≤ n → StepBlocks G H i Z (p n) δ (Real.exp (genConst * (1 + b))) := by
  obtain ⟨pK, hpK, hK⟩ := exists_pathSum_block.{0, 0} q hq
  obtain ⟨p₃, hp₃, h₃⟩ := exists_step_blocks.{0} q hq
  have hts := poly_termSize q r₀
  let n₂ : ℕ → ℕ := fun n => pK (termSize q r₀ n) + termSize q r₀ n * termSize q r₀ n + termSize q r₀ n
  have hn₂ : Poly n₂ := ((hpK.comp hts).add (hts.mul hts)).add hts
  refine ⟨fun n => p₃ (n₂ n), hp₃.comp hn₂, ?_⟩
  intro L _ b H G i Z δ n hZ hZd hn hb hδ hδ1 hlog
  have hb0 := strength_nonneg H
  set S := G.region i Z with hS
  set F := stepTerms G H i Z with hF
  have hlab := lab_spec (G := G) (H := H) (S := S) hZ hZd (Finset.Subset.refl _)
  have hnt : n ≤ termSize q r₀ n := by rw [termSize]; omega
  have htn : termSize q r₀ n ≤ n₂ n := Nat.le_add_left _ _
  have hD : synthDepth q ((2 * r₀ + 1) ^ 2 + 1) ≤ termSize q r₀ n := Nat.le_add_left _ _
  have hcard : Fintype.card (Label F) ≤ termSize q r₀ n := by
    refine (card_label_le (S := S) fun Y hY => stepTerms_spec hY).trans ?_
    have := Nat.mul_le_mul_right (GateBlocks.setsAt r₀) hn
    rw [termSize]; omega
  have hcast {a a' : ℕ} (h : a ≤ a') : (a : ℝ) ≤ a' := by exact_mod_cast h
  have hblocks (a : Label F) : HasBlock (termSize q r₀ n) (termSize q r₀ n) (1 + b)
      (restrict S (H.term (lab Z a))) := (hasBlock_term H hq (hlab a).1 (hlab a).2.1 (hlab a).2.2).mono hD hD
  have hKb := hK S (Label F) _ mark (chosen F fun _ => True) (1 + b) (termSize q r₀ n)
    (by rw [Fintype.card_coe]; exact hn.trans hnt) hcard hblocks
  rw [pathSum_chosen_zero, filter_true] at hKb
  have hKS : SupportedOn S (∑ Y ∈ F, H.term Y) := by
    have := supportedOn_sum_stepTerms (G := G) (H := H) (i := i) (Z := Z) (Finset.Subset.refl _) fun _ => True
    rwa [filter_true] at this
  have hPS : SupportedOn S (H.term Z) := G.supportedOn_term H i hZd
  have hfin := h₃ S (restrict S (∑ Y ∈ F, H.term Y)) (restrict S (H.term Z)) _ (1 + b) δ (n₂ n)
    (by rw [Fintype.card_coe]; exact hn.trans (hnt.trans htn))
    (restrict_isHermitian S (isHermitian_sum_terms H F)) (restrict_isHermitian S (H.hermitian Z))
    (hKb.mono (by simp only [n₂]; omega) (by simp only [n₂]; omega)) ((hblocks none).mono htn htn) (by
      have h4 : (Fintype.card (Label F) : ℝ) * (1 + b) ≤ termSize q r₀ n * termSize q r₀ n :=
        mul_le_mul (hcast hcard) (hb.trans (hcast hnt)) (by linarith) (Nat.cast_nonneg _)
      refine h4.trans ?_
      have h5 := hcast (show termSize q r₀ n * termSize q r₀ n ≤ n₂ n by simp only [n₂]; omega)
      rwa [Nat.cast_mul] at h5) (hb.trans (hcast (hnt.trans htn))) hδ hδ1 (hlog.trans (hcast (hnt.trans htn)))
  obtain ⟨e1, e2⟩ := restrict_step rapid_F (isHermitian_sum_terms H F) (H.hermitian Z) hKS hPS
  rw [← e1, ← e2, ← gen_eq] at hfin
  exact hfin

/-- **Input (D) with polynomial cost**, at the scale of the difference of the generators. -/
theorem exists_diffBlocks_size (q : ℕ) [NeZero q] (hq : 2 ≤ q) (r₀ : ℕ) : ∃ p : ℕ → ℕ, Poly p ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀) {j : ℕ} {Z : Finset (Site L)}
      {δ : ℝ} {n : ℕ}, Z ∈ G.late j → #(G.region j Z ∪ G.region (j + 1) Z) ≤ n → 1 + b ≤ n → G.len j ≤ n →
      Real.exp (4 * (genConst * (1 + b))) * diffScale (nbCount r₀) (1 + b) (G.len j / (200 * (r₀ + 1))) ≤ 1 →
      0 < δ → δ ≤ 1 → Real.log (1 / δ) ≤ n → DiffBlocks G H j Z (p n) δ (Real.exp (4 * (genConst * (1 + b))) *
        diffScale (nbCount r₀) (1 + b) (G.len j / (200 * (r₀ + 1)))) := by
  obtain ⟨p, hp, h⟩ := exists_ratio_block.{0, 0} q hq
  refine ⟨fun n => p (termSize q r₀ n), hp.comp (poly_termSize q r₀), ?_⟩
  intro L _ b H G j Z δ n hZl hn hb hj hsmall hδ hδ1 hlog
  obtain ⟨hlev, hZd⟩ := G.mem_order.mp (G.mem_late.mp hZl).1
  have hZ := G.nonempty_of_lev_pos hlev
  have hb0 := strength_nonneg H
  set S := G.region j Z ∪ G.region (j + 1) Z with hS
  set F := stepTerms G H (j + 1) Z with hF
  have hlab := lab_spec (G := G) (H := H) (S := S) hZ hZd subset_union_right
  have hnt : n ≤ termSize q r₀ n := by rw [termSize]; omega
  have hD : synthDepth q ((2 * r₀ + 1) ^ 2 + 1) ≤ termSize q r₀ n := Nat.le_add_left _ _
  have hcard : Fintype.card (Label F) ≤ termSize q r₀ n := by
    refine (card_label_le (S := S) (r₀ := r₀) fun Y hY => ?_).trans ?_
    · obtain ⟨h1, h2, h3⟩ := stepTerms_spec hY
      exact ⟨h1, h2, h3.trans subset_union_right⟩
    · have := Nat.mul_le_mul_right (GateBlocks.setsAt r₀) hn
      rw [termSize]; omega
  have hcast {a a' : ℕ} (h : a ≤ a') : (a : ℝ) ≤ a' := by exact_mod_cast h
  have hblocks (a : Label F) : HasBlock (termSize q r₀ n) (termSize q r₀ n) (1 + b)
      (restrict S (H.term (lab Z a))) := (hasBlock_term H hq (hlab a).1 (hlab a).2.1 (hlab a).2.2).mono hD hD
  have hfin := h S (Label F) (fun a => restrict S (H.term (lab Z a))) mark (nbs F Z)
    (chosen F fun Y => Y ⊆ G.region j Z) (chosen F fun _ => True) none (1 + b) δ (nbCount r₀)
    (G.len j / (200 * (r₀ + 1))) (termSize q r₀ n) (by rw [Fintype.card_coe]; exact hn.trans hnt) hcard
    ((Nat.div_le_self _ _).trans (hj.trans hnt)) (Nat.le_add_left 1 _ |>.trans (Nat.le_add_left 2 _))
    (by linarith) (hb.trans (hcast hnt))
    { herm := fun a => restrict_isHermitian S (H.hermitian _)
      block := hblocks
      comm := fun a a' ha => commute_of_notMem_nbs H (fun a => (hlab a).2.2) ha
      card_nb := card_nbs_le (fun Y hY => ⟨(stepTerms_spec hY).1, (stepTerms_spec hY).2.1⟩) hZd
      agree := agree_labels hZl
      unmarked := rfl }
    (fun w => by rw [pathSum_chosen, pathSum_chosen_zero]; rfl)
    (fun w => by rw [pathSum_chosen, pathSum_chosen_zero]; rfl) hsmall hδ hδ1 (hlog.trans (hcast hnt))
  rw [pathSum_chosen_zero, pathSum_chosen_zero] at hfin
  have hPS : SupportedOn S (H.term Z) := (G.supportedOn_term H j hZd).mono subset_union_left
  obtain ⟨-, e1⟩ := restrict_step rapid_F (isHermitian_sum_terms H {Y ∈ F | Y ⊆ G.region j Z}) (H.hermitian Z)
    (supportedOn_sum_stepTerms (G := G) (H := H) subset_union_right fun Y => Y ⊆ G.region j Z) hPS
  obtain ⟨e2, -⟩ := restrict_step rapid_F (isHermitian_sum_terms H {Y ∈ F | True}) (H.hermitian Z)
    (supportedOn_sum_stepTerms (G := G) (H := H) subset_union_right fun _ => True) hPS
  change NearBlock _ _ _ (propInv (stepGen Kernel.nuF (restrict S (∑ Y ∈ F with Y ⊆ G.region j Z, H.term Y))
    (restrict S (H.term Z))) 1 * prop (stepGen Kernel.nuF (restrict S (∑ Y ∈ F with True, H.term Y))
      (restrict S (H.term Z))) 1 - 1) at hfin
  rw [← e1, ← e2, ← gen_eq_common Kernel.nuF hZl, filter_true, ← gen_eq] at hfin
  have hsupp : SupportedOn S (G.stepGate H rapid_F j Z).inv :=
    (G.stepGate H rapid_F j Z).supp_inv.mono subset_union_left
  have hone : restrict S (1 : Op (Site L) q) = 1 := by rw [← map_one (embed S), restrict_embed]
  rw [DiffBlocks, map_sub, hone, GateBlocks.restrict_mul_left hsupp]
  exact hfin

/-! ### The scale of the relative changes -/

/-- The constant in the threshold for `log s`. -/
def blockThreshold (r₀ : ℕ) : ℝ := 20 * genConst + 24576 * (nbCount r₀ * (200 * (r₀ + 1)))

theorem one_le_blockThreshold (r₀ : ℕ) : 1 ≤ blockThreshold r₀ := by
  have h1 := one_le_genConst
  have h2 : (0 : ℝ) ≤ 24576 * (nbCount r₀ * (200 * (r₀ + 1))) := by positivity
  unfold blockThreshold; linarith

/-- The factorial tail with `k = r / ρ` steps, when `y` is much smaller than `k`. -/
theorem pow_div_factorial_le {k : ℕ} (hk : 0 < k) {y ℓ : ℝ} (hy : 0 ≤ y)
    (h : y / k ≤ Real.exp (-1 - ℓ / 2)) : y ^ k / k.factorial ≤ Real.exp (-(k * (ℓ / 2))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  calc y ^ k / k.factorial = (y / k) ^ k * ((k : ℝ) ^ k / k.factorial) := by
        rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_pos hk' k).ne']
    _ ≤ Real.exp (-1 - ℓ / 2) ^ k * Real.exp k := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- **The scale of the relative change** is at most `e^{-c r log r}`. -/
theorem ratio_scale_le {r₀ r : ℕ} {b : ℝ} (hb : 0 ≤ b) (hr : 1000 * (r₀ + 1) ≤ r)
    (hlog : blockThreshold r₀ * (1 + b) ≤ Real.log r) :
    Real.exp (4 * (genConst * (1 + b))) * diffScale (nbCount r₀) (1 + b) (r / (200 * (r₀ + 1))) ≤
      Real.exp (-(tailRate r₀ * (r * Real.log r))) := by
  set ρ : ℕ := 200 * (r₀ + 1) with hρ
  set k := r / ρ with hk
  set κ := nbCount r₀ with hκ
  set ℓ := Real.log r with hℓ
  set β := 1 + b with hβ
  have hg := genConst_pos
  have hβ1 : 1 ≤ β := by linarith
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast (Nat.le_add_left 1 _).trans (Nat.le_add_left 2 _)
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (show 1 ≤ ρ by omega)
  have hρ0 : 0 < ρ := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h5ρ : (5 : ℝ) * ρ ≤ r := by exact_mod_cast (show 5 * ρ ≤ r by omega)
  have hρr : ((ρ : ℕ) : ℝ) = 200 * (r₀ + 1) := by rw [hρ]; push_cast; ring
  -- the size of the logarithm
  have hκρ : (1 : ℝ) ≤ κ * ρ := one_le_mul_of_one_le_of_one_le hκ1 hρ1
  have hl1 : 20 * (genConst * β) ≤ ℓ := by
    refine le_trans ?_ hlog
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have : (0 : ℝ) ≤ 24576 * (nbCount r₀ * (200 * (r₀ + 1))) := by positivity
    unfold blockThreshold; linarith
  have hl2 : 24576 * (κ * ρ) * β ≤ ℓ := by
    refine le_trans ?_ hlog
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [hρr]
    unfold blockThreshold; linarith
  have hl3 : 24576 * ((κ : ℝ) * ρ) ≤ ℓ := le_trans (le_mul_of_one_le_right (by positivity) hβ1) hl2
  have hl4 : β ≤ ℓ := le_trans (le_mul_of_one_le_left (by linarith) (by linarith)) hl2
  have hℓ1 : 1 ≤ ℓ := by linarith
  -- the number of steps
  have hk1 : (r : ℝ) ≤ 2 * ρ * k := by
    have h1 : r < k * ρ + ρ := Nat.lt_div_mul_add hρ0
    have h2 : (r : ℝ) < k * ρ + ρ := by exact_mod_cast h1
    have h3 : 2 * (ρ : ℝ) * k = 2 * (k * ρ) := by ring
    linarith
  have hk0 : 0 < k := Nat.div_pos (by omega) hρ0
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkr : (k : ℝ) + 2 ≤ r := by
    have h1 : k ≤ r / 200 := Nat.div_le_div_left (by omega) (by norm_num)
    exact_mod_cast (show k + 2 ≤ r by omega)
  have hΛ : Quadrature.momentLength k ≤ 8 * ℓ := by
    have h1 : Real.log ((k : ℝ) + 2) ≤ ℓ := Real.log_le_log (by positivity) hkr
    unfold Quadrature.momentLength; linarith
  -- one step of the expansion
  have hstep : 2 * κ * β * Quadrature.momentLength k / k ≤ Real.exp (-1 - ℓ / 2) := by
    have h1 : ℓ ^ 2 ≤ 64 * Real.exp (ℓ / 4) := by
      have h2 : ℓ / 8 ≤ Real.exp (ℓ / 8) := by linarith [Real.add_one_le_exp (ℓ / 8)]
      calc ℓ ^ 2 = 64 * (ℓ / 8) ^ 2 := by ring
        _ ≤ 64 * Real.exp (ℓ / 8) ^ 2 := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
    have h3 : 6144 * ((κ : ℝ) * ρ) ≤ Real.exp (ℓ / 4) := by linarith [Real.add_one_le_exp (ℓ / 4)]
    have h4 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h5 : Real.exp ℓ = r := Real.exp_log hr0
    rw [div_le_iff₀ hk0']
    calc 2 * κ * β * Quadrature.momentLength k ≤ 2 * κ * ℓ * (8 * ℓ) := by
          have := momentLength_pos k
          gcongr
      _ = 16 * κ * ℓ ^ 2 := by ring
      _ ≤ 16 * κ * (64 * Real.exp (ℓ / 4)) := by gcongr
      _ = 1024 * κ * Real.exp (ℓ / 4) := by ring
      _ = 1024 * κ * Real.exp (ℓ / 4) * (Real.exp 1 * Real.exp (-1)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 1024 * κ * Real.exp (ℓ / 4) * (3 * Real.exp (-1)) := by gcongr
      _ = Real.exp (-1) * Real.exp (ℓ / 4) * (6144 * (κ * ρ)) / (2 * ρ) := by field_simp; ring
      _ ≤ Real.exp (-1) * Real.exp (ℓ / 4) * Real.exp (ℓ / 4) / (2 * ρ) := by gcongr
      _ = Real.exp (-1 - ℓ / 2) * (Real.exp ℓ / (2 * ρ)) := by
          rw [← mul_div_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
      _ ≤ Real.exp (-1 - ℓ / 2) * k := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [h5, div_le_iff₀ (by positivity)]
          linarith
  have hpow := pow_div_factorial_le hk0 (by have := momentLength_pos k; positivity) hstep
  -- the prefactor
  have hpre : Real.exp (4 * (genConst * β)) * (8 * genConst * β) ≤ Real.exp (r / (8 * ρ) * ℓ) := by
    have h1 : 8 * genConst * β ≤ Real.exp (8 * (genConst * β)) := by
      linarith [Real.add_one_le_exp (8 * (genConst * β))]
    calc _ ≤ Real.exp (4 * (genConst * β)) * Real.exp (8 * (genConst * β)) := by gcongr
      _ = Real.exp (12 * (genConst * β)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have h2 : (5 : ℝ) / 8 ≤ r / (8 * ρ) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
          calc 12 * (genConst * β) ≤ 5 / 8 * ℓ := by linarith
            _ ≤ _ := by gcongr
  have hexp : r / (4 * ρ) * ℓ ≤ k * (ℓ / 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc (r : ℝ) * ℓ ≤ 2 * ρ * k * ℓ := mul_le_mul_of_nonneg_right hk1 (by linarith)
      _ = _ := by ring
  calc Real.exp (4 * (genConst * β)) * diffScale κ β k
      = Real.exp (4 * (genConst * β)) * (8 * genConst * β) *
          ((2 * κ * β * Quadrature.momentLength k) ^ k / k.factorial) := by rw [diffScale]; ring
    _ ≤ Real.exp (r / (8 * ρ) * ℓ) * Real.exp (-(r / (4 * ρ) * ℓ)) := by
        refine mul_le_mul hpre (hpow.trans (Real.exp_le_exp.mpr (neg_le_neg hexp))) ?_ (Real.exp_pos _).le
        have := momentLength_pos k
        positivity
    _ = _ := by
        rw [← Real.exp_add]
        congr 1
        rw [tailRate, hρr]
        field_simp
        ring

end ThermalBlocks

/-! ### The inputs for the thermal list -/

open ThermalBlocks in
/-- **The inputs (S) and (D) with polynomial cost.** Let `log s ≥ C₀ (1 + b)`. For the terms `Z` that are
restored after the stage `j`, the steps at the comparison levels `j` and `j + 1` and their inverses have
blocks at the scale `e^{C₁ (1 + b)}`, and the relative change of the step has a block at the scale
`e^{-c r log r}`, `r = G.len j`, up to any error `0 < δ ≤ 1`. The cost is polynomial in `r`, `1 + b` and
`log (1 / δ)`. The constants `C` and `K` depend on `q`, `r₀` and the ratio `M`, and `C₀ = blockThreshold r₀`,
`C₁ = genConst` and `c = tailRate r₀` are explicit. -/
theorem exists_thermal_blocks (q : ℕ) [NeZero q] (hq : 2 ≤ q) (r₀ M : ℕ) : ∃ C K : ℕ,
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      blockThreshold r₀ * (1 + b) ≤ Real.log G.s → ∀ {j T : ℕ} {δ : ℝ}, j < G.p → 0 < δ → δ ≤ 1 →
      C * (G.len j + (1 + b) + Real.log (1 / δ) + 1) ^ K ≤ T → ∀ Z ∈ G.late j,
        StepBlocks G H j Z T δ (Real.exp (genConst * (1 + b))) ∧
        StepBlocks G H (j + 1) Z T δ (Real.exp (genConst * (1 + b))) ∧
        DiffBlocks G H j Z T δ (Real.exp (-(tailRate r₀ * (G.len j * Real.log (G.len j))))) := by
  obtain ⟨pS, hpS, hS⟩ := exists_stepBlocks_size q hq r₀
  obtain ⟨pD, hpD, hD⟩ := exists_diffBlocks_size q hq r₀
  let N : ℕ → ℕ := fun m => (6 * (M ^ 2 * m)) ^ 2 + m
  have hN : Poly N := (((Poly.const 6).mul ((Poly.const (M ^ 2)).mul .id)).pow 2).add .id
  obtain ⟨C, K, hCK⟩ : Poly fun m => pS (N m) + (pD (N m) + 1) :=
    (hpS.comp hN).add ((hpD.comp hN).add (.const 1))
  refine ⟨C * 3 ^ K, K, ?_⟩
  intro L _ b H G hM hs j T δ hj hδ hδ1 hT Z hZ
  subst hM
  have hb := strength_nonneg H
  have hj' : j + 1 ≤ G.p := Nat.succ_le_of_lt hj
  obtain ⟨hlev, hZd⟩ := G.mem_order.mp (G.mem_late.mp hZ).1
  have hZ0 := G.nonempty_of_lev_pos hlev
  have hr1 : (1 : ℝ) ≤ G.len j := by exact_mod_cast G.len_pos j
  have hlog := hs.trans (Real.log_le_log (by exact_mod_cast G.s_pos)
    (by exact_mod_cast G.s_le_len j : (G.s : ℝ) ≤ G.len j))
  have hl0 := log_inv_nonneg hδ hδ1
  -- the size
  set m : ℕ := G.len j + ⌈1 + b⌉₊ + ⌈Real.log (1 / δ)⌉₊ with hm
  have hmr : ((m : ℕ) : ℝ) + 1 ≤ 3 * (G.len j + (1 + b) + Real.log (1 / δ) + 1) := by
    have h1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 1 + b)).le
    have h2 := (Nat.ceil_lt_add_one hl0).le
    rw [hm]; push_cast; linarith
  have hcost : pS (N m) + (pD (N m) + 1) ≤ T := by
    have h1 : ((pS (N m) + (pD (N m) + 1) : ℕ) : ℝ) ≤ C * ((m : ℝ) + 1) ^ K := by exact_mod_cast hCK m
    have h2 : (C : ℝ) * ((m : ℝ) + 1) ^ K ≤ T := by
      refine le_trans ?_ hT
      push_cast
      rw [mul_assoc, ← mul_pow]
      gcongr
    exact_mod_cast h1.trans h2
  have hNm : m ≤ N m := Nat.le_add_left _ _
  have hNr : ((m : ℕ) : ℝ) ≤ (N m : ℕ) := by exact_mod_cast hNm
  have hbN : 1 + b ≤ (N m : ℕ) := (Nat.le_ceil _).trans (le_trans (by exact_mod_cast (by omega : _ ≤ m)) hNr)
  have hlN : Real.log (1 / δ) ≤ (N m : ℕ) :=
    (Nat.le_ceil _).trans (le_trans (by exact_mod_cast (by omega : _ ≤ m)) hNr)
  -- the regions
  have hsub : G.region j Z ∪ G.region (j + 1) Z ⊆ G.zone (j + 1) (G.idx (j + 1) (Scales.anchor Z)) :=
    (subset_thicken _ _).trans (G.thicken_region_subset hj' (G.mem_late.mp hZ).2)
  have hcard : #(G.region j Z ∪ G.region (j + 1) Z) ≤ N m := by
    refine (card_le_card hsub).trans ((GateBlocks.card_zone_le G hj' _).trans
      (le_trans ?_ (Nat.le_add_right _ m)))
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) 2
  have hstep : ∀ i, G.region i Z ⊆ G.region j Z ∪ G.region (j + 1) Z →
      StepBlocks G H i Z T δ (Real.exp (genConst * (1 + b))) := fun i hi => by
    obtain ⟨h1, h2⟩ := hS H G hZ0 hZd ((card_le_card hi).trans hcard) hbN hδ hδ1 hlN
    exact ⟨h1.mono (by omega) le_rfl, h2.mono (by omega) le_rfl⟩
  refine ⟨hstep j subset_union_left, hstep (j + 1) subset_union_right, ?_⟩
  have hscale := ratio_scale_le hb (G.r₀_le_len j) hlog
  have hle1 : Real.exp (-(tailRate r₀ * (G.len j * Real.log (G.len j)))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := tailRate_pos r₀
    have := Real.log_nonneg hr1
    have : 0 ≤ tailRate r₀ * (G.len j * Real.log (G.len j)) := by positivity
    linarith)
  exact ((hD H G hZ hcard hbN ((by omega : G.len j ≤ m).trans hNm) (hscale.trans hle1) hδ hδ1
    hlN).mono_scale hq hscale).mono (by omega) le_rfl

end GibbsDepth
