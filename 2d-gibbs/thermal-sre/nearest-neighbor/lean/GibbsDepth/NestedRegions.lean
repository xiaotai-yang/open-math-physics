import GibbsDepth.LiebRobinson
import GibbsDepth.GateCalculus

/-!
# Locality near an arbitrary terminal and after a similarity (Lemma 17)

Three tools replace the alternating sums of Eq. (248).

* `norm_evo_sub_le_of_boundary`: a restriction of the evolution changes an evolved operator only through the
  terms at the boundary of the region. Each of them can be evolved backwards, so only its own neighborhood has
  to be ordinary. The region itself may contain terms of any norm and range.
* `norm_evo_sub_le_of_walls`: if the evolution has to cross `k` walls, each with total strength at most `g`, the
  error is at most `(2 g |t|)^k / k!`. Between two walls the Hamiltonian is arbitrary. This is the estimate at the
  end of a cut, where a field can act on a whole arc.
* `norm_conj_sub_le_of_nested`: for a nested sequence of regions every difference of consecutive evolutions is
  local. A similarity by a product of gates costs only the gates in the cone of the region. At radius `l` this is
  `e^{C b l}` for gates along a line, which the factorial decay `e^{-c l log l}` absorbs.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

section Duhamel
variable {n : Type*} [Fintype n] [DecidableEq n] {K K' P : Matrix n n ℂ}

/-- A bound for the commutator with the omitted terms gives a bound for the evolution. -/
theorem norm_evo_sub_le_of_commutator (hK : K.IsHermitian) {T c : ℝ}
    (h : ∀ s : ℝ, |s| ≤ T → ‖(K - K') * evo K' s P - evo K' s P * (K - K')‖ ≤ c) {t : ℝ} (ht : |t| ≤ T) :
    ‖evo K t P - evo K' t P‖ ≤ |t| * c := by
  rw [evo_sub_evo, norm_smul, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c) fun s hs => ?_).trans_eq
    (by rw [sub_zero, mul_comm])
  rw [norm_evo hK]
  refine h s ?_
  rw [Set.mem_uIoc] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1]; exact h2.trans ((le_abs_self t).trans ht)
  · rw [abs_of_nonpos h2]; exact (neg_le_neg h1.le).trans ((neg_le_abs t).trans ht)

/-- **Boundary terms evolved backwards.** The omitted terms `h a` are moved by the restricted evolution, and
only their commutators with the operator `P` enter. -/
theorem norm_evo_sub_le_of_boundary {I : Type*} (𝒥 : Finset I) (h : I → Matrix n n ℂ) (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (hdiff : K - K' = ∑ a ∈ 𝒥, h a) {T : ℝ} {ε : I → ℝ}
    (hε : ∀ a ∈ 𝒥, ∀ s : ℝ, |s| ≤ T → ‖evo K' s (h a) * P - P * evo K' s (h a)‖ ≤ ε a) {t : ℝ}
    (ht : |t| ≤ T) : ‖evo K t P - evo K' t P‖ ≤ |t| * ∑ a ∈ 𝒥, ε a := by
  refine norm_evo_sub_le_of_commutator hK (fun s hs => ?_) ht
  rw [hdiff, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  have e : h a * evo K' s P - evo K' s P * h a =
      evo K' s (evo K' (-s) (h a) * P - P * evo K' (-s) (h a)) := by
    rw [evo_sub, evo_mul, evo_mul, evo_evo, add_neg_cancel, evo_zero]
  rw [e, norm_evo hK']
  exact hε a ha (-s) (by rwa [abs_neg])

/-- The Hamiltonian without the walls `j + 1, …, k`. -/
def openWalls (K : Matrix n n ℂ) (J : ℕ → Matrix n n ℂ) (k j : ℕ) : Matrix n n ℂ := K - ∑ i ∈ Ioc j k, J i

theorem openWalls_self (K : Matrix n n ℂ) (J : ℕ → Matrix n n ℂ) (k : ℕ) : openWalls K J k k = K := by
  simp [openWalls]

theorem openWalls_succ (K : Matrix n n ℂ) (J : ℕ → Matrix n n ℂ) {k j : ℕ} (hj : j < k) :
    openWalls K J k (j + 1) - openWalls K J k j = J (j + 1) := by
  have h : ∑ i ∈ Ioc j k, J i = J (j + 1) + ∑ i ∈ Ioc (j + 1) k, J i := by
    rw [← sum_insert (by simp)]
    refine sum_congr ?_ fun _ _ => rfl
    ext i; simp only [mem_insert, mem_Ioc]; omega
  rw [openWalls, openWalls, h]; abel

/-- **A chain of walls.** Every wall has norm at most `g`, and wall `j + 2` commutes with the evolution of `P` in
the Hamiltonian without the walls `j + 1, …, k`. Then the last wall changes the evolution by at most
`‖P‖ (2 g |t|)^k / k!`. The norm of the Hamiltonian does not enter. -/
theorem norm_evo_sub_le_of_walls {J : ℕ → Matrix n n ℂ} {k : ℕ} (hk : 1 ≤ k) (hK : K.IsHermitian)
    (hJ : ∀ i, (J i).IsHermitian) {g : ℝ} (hg : ∀ i, ‖J i‖ ≤ g)
    (hc : ∀ j, j + 2 ≤ k → ∀ s : ℝ, Commute (J (j + 2)) (evo (openWalls K J k j) s P)) (t : ℝ) :
    ‖evo K t P - evo (K - J k) t P‖ ≤ ‖P‖ * ((2 * g * |t|) ^ k / k.factorial) := by
  have hg0 : 0 ≤ g := (norm_nonneg _).trans (hg 0)
  have hH : ∀ j, (openWalls K J k j).IsHermitian := fun j => by
    refine hK.sub ?_
    rw [IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun i _ => hJ i
  have key : ∀ j, j + 1 ≤ k → ∀ t : ℝ, ‖evo (openWalls K J k (j + 1)) t P - evo (openWalls K J k j) t P‖ ≤
      ‖P‖ * ((2 * g * |t|) ^ (j + 1) / (j + 1).factorial) := by
    intro j
    induction j with
    | zero =>
      intro hj t
      refine (norm_evo_sub_evo_le_mul _ P (hH 1) (hH 0) t).trans ?_
      rw [openWalls_succ K J hj]
      have h1 := hg 1
      have h2 := norm_nonneg P
      have h3 := abs_nonneg t
      rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      calc 2 * |t| * ‖J 1‖ * ‖P‖ ≤ 2 * |t| * g * ‖P‖ := by gcongr
        _ = _ := by ring
    | succ j ih =>
      intro hj t
      have ih := ih (by omega)
      refine (norm_evo_sub_evo_le _ P (hH (j + 2)) t).trans ?_
      have hbound : ∀ s : ℝ, ‖(openWalls K J k (j + 2) - openWalls K J k (j + 1)) *
          evo (openWalls K J k (j + 1)) s P - evo (openWalls K J k (j + 1)) s P *
          (openWalls K J k (j + 2) - openWalls K J k (j + 1))‖ ≤
          2 * g * (‖P‖ * ((2 * g * |s|) ^ (j + 1) / (j + 1).factorial)) := by
        intro s
        rw [openWalls_succ K J (show j + 1 < k by omega)]
        have hcs := hc j (by omega) s
        have e : J (j + 2) * evo (openWalls K J k (j + 1)) s P - evo (openWalls K J k (j + 1)) s P * J (j + 2) =
            J (j + 2) * (evo (openWalls K J k (j + 1)) s P - evo (openWalls K J k j) s P) -
              (evo (openWalls K J k (j + 1)) s P - evo (openWalls K J k j) s P) * J (j + 2) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hcs.eq]; abel
        rw [show j + 1 + 1 = j + 2 from rfl, e]
        calc _ ≤ 2 * ‖J (j + 2)‖ * ‖evo (openWalls K J k (j + 1)) s P - evo (openWalls K J k j) s P‖ :=
              EvoAux.norm_commutator_le _ _
          _ ≤ 2 * g * _ := mul_le_mul (mul_le_mul_of_nonneg_left (hg _) zero_le_two) (ih s)
              (norm_nonneg _) (by positivity)
      have hint : |∫ s in (0 : ℝ)..t, 2 * g * (‖P‖ * ((2 * g * |s|) ^ (j + 1) / (j + 1).factorial))| =
          ‖P‖ * ((2 * g * |t|) ^ (j + 2) / (j + 2).factorial) := by
        have h1 : ∀ s : ℝ, 2 * g * (‖P‖ * ((2 * g * |s|) ^ (j + 1) / (j + 1).factorial)) =
            (2 * g) ^ (j + 2) * ‖P‖ / (j + 1).factorial * |s| ^ (j + 1) := fun s => by
          rw [mul_pow]; ring
        simp_rw [h1]
        rw [intervalIntegral.integral_const_mul, abs_mul]
        have hp : ∀ u : ℝ, 0 ≤ u → |∫ s in (0 : ℝ)..u, s ^ (j + 1)| = u ^ (j + 2) / (j + 2) := by
          intro u hu
          rw [integral_pow, zero_pow (by omega), sub_zero, abs_of_nonneg (by positivity)]
          push_cast
          congr 1
          ring
        have h2 : |∫ s in (0 : ℝ)..t, |s| ^ (j + 1)| = |t| ^ (j + 2) / (j + 2) := by
          rcases le_total 0 t with h0 | h0
          · rw [intervalIntegral.integral_congr (g := fun s => s ^ (j + 1)) fun s hs => by
              rw [Set.uIcc_of_le h0] at hs
              simp only [abs_of_nonneg hs.1], hp t h0, abs_of_nonneg h0]
          · rw [intervalIntegral.integral_congr (g := fun s => (-s) ^ (j + 1)) fun s hs => by
              rw [Set.uIcc_of_ge h0] at hs
              simp only [abs_of_nonpos hs.2],
              intervalIntegral.integral_comp_neg (fun s => s ^ (j + 1)), neg_zero,
              intervalIntegral.integral_symm, abs_neg, hp (-t) (neg_nonneg.mpr h0), abs_of_nonpos h0]
        rw [h2, abs_of_nonneg (by positivity), show (j + 2).factorial = (j + 2) * (j + 1).factorial from
          Nat.factorial_succ (j + 1)]
        push_cast
        have h4 : ((j : ℝ) + 2) ≠ 0 := by positivity
        have h5 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp
        rw [mul_pow, mul_pow, mul_pow]
        ring
      rw [← hint, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_abs_of_norm_le (Filter.Eventually.of_forall fun s => ?_) ?_
      · rw [norm_norm]; exact hbound s
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 := key (k - 1) (by omega) t
  rw [show k - 1 + 1 = k by omega, openWalls_self] at h1
  have h2 : openWalls K J k (k - 1) = K - J k := by
    have h3 := openWalls_succ K J (show k - 1 < k by omega)
    rw [show k - 1 + 1 = k by omega, openWalls_self] at h3
    rw [← h3]; abel
  rwa [h2] at h1

end Duhamel

section Nested
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- **A similarity of a telescoping sum over nested regions.** The difference `E (j + 1) - E j` lives on
`Ω (j + 1)` and has norm at most `ε j`. The gates in the cone of `Ω (j + 1)` have total cost at most
`κ (j + 1)`. -/
theorem norm_conj_sub_le_of_nested (E : ℕ → Op V q) (Ω : ℕ → Finset V) (N : List (Gate V q))
    {c : Gate V q → ℝ} {m : ℕ} {ε κ : ℕ → ℝ} (hs : ∀ j < m, SupportedOn (Ω (j + 1)) (E (j + 1) - E j))
    (hε : ∀ j < m, ‖E (j + 1) - E j‖ ≤ ε j)
    (hc : ∀ j < m, ∀ g ∈ hit N (Ω (j + 1)), g.CostLE (c g))
    (hκ : ∀ j < m, ((hit N (Ω (j + 1))).map c).sum ≤ κ (j + 1)) :
    ‖ginv N * (E m - E 0) * gprod N‖ ≤ ∑ j ∈ range m, ε j * Real.exp (2 * κ (j + 1)) := by
  have e : ginv N * (E m - E 0) * gprod N = ∑ j ∈ range m, ginv N * (E (j + 1) - E j) * gprod N := by
    rw [← sum_range_sub, Finset.mul_sum, Finset.sum_mul]
  rw [e]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  have hj := mem_range.mp hj
  refine (norm_conj_le (hs j hj) (hc j hj)).trans ?_
  exact mul_le_mul (hε j hj) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hκ j hj) zero_le_two))
    (Real.exp_pos _).le ((norm_nonneg _).trans (hε j hj))

/-- If the product misses the first region, the evolved operator is nearly unchanged by the similarity. -/
theorem norm_conj_sub_self_le_of_nested (E : ℕ → Op V q) (Ω : ℕ → Finset V) (N : List (Gate V q))
    {c : Gate V q → ℝ} {m : ℕ} {ε κ : ℕ → ℝ} (hE : SupportedOn (Ω 0) (E 0))
    (hN : ∀ g ∈ N, Disjoint g.supp (Ω 0)) (hs : ∀ j < m, SupportedOn (Ω (j + 1)) (E (j + 1) - E j))
    (hε : ∀ j < m, ‖E (j + 1) - E j‖ ≤ ε j)
    (hc : ∀ j < m, ∀ g ∈ hit N (Ω (j + 1)), g.CostLE (c g))
    (hκ : ∀ j < m, ((hit N (Ω (j + 1))).map c).sum ≤ κ (j + 1)) (hκ0 : ∀ j < m, 0 ≤ κ (j + 1)) :
    ‖ginv N * E m * gprod N - E m‖ ≤ 2 * ∑ j ∈ range m, ε j * Real.exp (2 * κ (j + 1)) := by
  have h0 : ginv N * E 0 * gprod N = E 0 := conj_eq_self_of_disjoint hE hN
  have e : ginv N * E m * gprod N - E m = ginv N * (E m - E 0) * gprod N - (E m - E 0) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h0]; abel
  have h1 : ‖E m - E 0‖ ≤ ∑ j ∈ range m, ε j * Real.exp (2 * κ (j + 1)) := by
    rw [← sum_range_sub]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    have hj := mem_range.mp hj
    exact (hε j hj).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hε j hj))
      (Real.one_le_exp (mul_nonneg zero_le_two (hκ0 j hj))))
  rw [e, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_conj_sub_le_of_nested E Ω N hs hε hc hκ) h1)

end Nested

end GibbsDepth
