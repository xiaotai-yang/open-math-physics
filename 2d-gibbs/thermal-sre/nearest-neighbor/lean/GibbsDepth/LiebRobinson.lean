import GibbsDepth.Evolution

/-!
# Lieb-Robinson bounds with explicit path sums

A Hamiltonian is a finite sum `∑ a ∈ J, h a` of Hermitian terms, and `S a` is the support of `h a`.
`pathSum J w S Y k X` is the total weight of the chains of `k` terms that lead from `X` to `Y`
through successively intersecting supports. In all applications the weights are `w a = ‖h a‖`.

* `commutator_evo_eq`, `commutator_evo_eq_sum`: Eq. (96), one step from `X` to the terms touching
  `X`. `norm_commutator_evo_step` is its norm form, Eq. (526) before suprema are taken.
* `lieb_robinson_finite`, `lieb_robinson`: the step iterated `N` times with a remainder, and the
  convergent series. For `A` on `X` and `B` on `Y`,
  `‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ ∑ k, (2 |t|)^k / k! * pathSum k X`.
* `lieb_robinson_factorial`: Eq. (97) with explicit constants. If the terms at every site have total
  norm at most `b` and act on at most `κ` sites, and no chain of fewer than `k₀` terms leads from
  `X` to `Y`, the bound is `2 ‖A‖ ‖B‖ |X| (2 κ b |t|)^k₀ / k₀!`. `lieb_robinson_decay` is Eq. (525).
* `evo_restrict`, `evo_restrict_exp`, `evo_restrict_crossing`: Eq. (245), the error of omitting
  terms from the Hamiltonian.
* `pathSum_eq_zero_of_level`, `pathSum_eq_zero_of_dist`: criteria for the absence of short chains.
* `Interaction.lieb_robinson`, `Interaction.evo_restrict`: the same for the model on the torus.

The iteration uses only that terms with disjoint supports commute. The theorems with suffix
`_of_commute` state it in this form. There `S a` can be any label, for example a set of blocks.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### Weights of chains of intersecting supports -/

section Paths
variable {V I : Type*} [DecidableEq V]

/-- The total weight of the chains `a₁, …, a_k` of terms in `J` such that `S a₁` meets `X`,
successive supports meet, and the last support (`X` itself if `k = 0`) meets `Y`. -/
def pathSum (J : Finset I) (w : I → ℝ) (S : I → Finset V) (Y : Finset V) : ℕ → Finset V → ℝ
  | 0, X => if (X ∩ Y).Nonempty then 1 else 0
  | k + 1, X => ∑ a ∈ J with (S a ∩ X).Nonempty, w a * pathSum J w S Y k (S a)

/-- The same weight without the condition at the last support. -/
def walkSum (J : Finset I) (w : I → ℝ) (S : I → Finset V) : ℕ → Finset V → ℝ
  | 0, _ => 1
  | k + 1, X => ∑ a ∈ J with (S a ∩ X).Nonempty, w a * walkSum J w S k (S a)

variable {J K : Finset I} {w : I → ℝ} {S : I → Finset V} {X Y : Finset V} {b : ℝ} {κ k : ℕ}

theorem pathSum_zero : pathSum J w S Y 0 X = if (X ∩ Y).Nonempty then 1 else 0 := rfl

theorem pathSum_succ : pathSum J w S Y (k + 1) X =
    ∑ a ∈ J with (S a ∩ X).Nonempty, w a * pathSum J w S Y k (S a) := rfl

theorem walkSum_zero : walkSum J w S 0 X = 1 := rfl

theorem walkSum_succ : walkSum J w S (k + 1) X =
    ∑ a ∈ J with (S a ∩ X).Nonempty, w a * walkSum J w S k (S a) := rfl

theorem pathSum_nonneg (hw : ∀ a ∈ J, 0 ≤ w a) (k : ℕ) (X : Finset V) :
    0 ≤ pathSum J w S Y k X := by
  induction k generalizing X with
  | zero => rw [pathSum_zero]; split_ifs <;> norm_num
  | succ k ih =>
    exact sum_nonneg fun a ha => mul_nonneg (hw a (mem_filter.mp ha).1) (ih _)

theorem walkSum_nonneg (hw : ∀ a ∈ J, 0 ≤ w a) (k : ℕ) (X : Finset V) :
    0 ≤ walkSum J w S k X := by
  induction k generalizing X with
  | zero => exact zero_le_one
  | succ k ih =>
    exact sum_nonneg fun a ha => mul_nonneg (hw a (mem_filter.mp ha).1) (ih _)

theorem pathSum_le_walkSum (hw : ∀ a ∈ J, 0 ≤ w a) (k : ℕ) (X : Finset V) :
    pathSum J w S Y k X ≤ walkSum J w S k X := by
  induction k generalizing X with
  | zero => rw [pathSum_zero, walkSum_zero]; split_ifs <;> norm_num
  | succ k ih =>
    exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (ih _) (hw a (mem_filter.mp ha).1)

/-- A crude bound, used only for convergence. -/
theorem walkSum_le_pow (hw : ∀ a ∈ J, 0 ≤ w a) (k : ℕ) (X : Finset V) :
    walkSum J w S k X ≤ (∑ a ∈ J, w a) ^ k := by
  induction k generalizing X with
  | zero => simp [walkSum_zero]
  | succ k ih =>
    rw [walkSum_succ, pow_succ', sum_mul]
    refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (ih _)
      (hw a (mem_filter.mp ha).1)).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
    exact fun a ha _ => mul_nonneg (hw a ha) (pow_nonneg (sum_nonneg hw) _)

/-- More terms and larger weights give larger path sums. -/
theorem pathSum_mono {w' : I → ℝ} (hJ : J ⊆ K) (hw : ∀ a ∈ J, 0 ≤ w a) (h : ∀ a ∈ J, w a ≤ w' a)
    (h' : ∀ a ∈ K, 0 ≤ w' a) (k : ℕ) (X : Finset V) :
    pathSum J w S Y k X ≤ pathSum K w' S Y k X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    refine (sum_le_sum fun a ha => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ hJ) fun a ha _ => mul_nonneg (h' a (mem_filter.mp ha).1)
        (pathSum_nonneg h' _ _))
    have ha := (mem_filter.mp ha).1
    exact mul_le_mul (h a ha) (ih _) (pathSum_nonneg hw _ _) (h' a (hJ ha))

/-- The terms that touch `X` have total weight at most `|X| b`. -/
theorem EvoAux.sum_touching_le (hw : ∀ a ∈ J, 0 ≤ w a)
    (hb : ∀ x ∈ X, ∑ a ∈ J with x ∈ S a, w a ≤ b) :
    ∑ a ∈ J with (S a ∩ X).Nonempty, w a ≤ X.card * b := by
  calc ∑ a ∈ J with (S a ∩ X).Nonempty, w a
      ≤ ∑ a ∈ J with (S a ∩ X).Nonempty, ∑ x ∈ X, if x ∈ S a then w a else 0 := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨haJ, x, hx⟩ := mem_filter.mp ha
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        refine (if_pos hx1).ge.trans (single_le_sum (f := fun x => if x ∈ S a then w a else 0)
          (fun y _ => ?_) hx2)
        dsimp only; split_ifs; exacts [hw a haJ, le_rfl]
    _ ≤ ∑ a ∈ J, ∑ x ∈ X, if x ∈ S a then w a else 0 := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a ha _ =>
          sum_nonneg fun x _ => ?_
        split_ifs; exacts [hw a ha, le_rfl]
    _ = ∑ x ∈ X, ∑ a ∈ J with x ∈ S a, w a := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => (sum_filter _ _).symm
    _ ≤ X.card * b := by
        rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hb

theorem pathSum_empty (k : ℕ) : pathSum J w S Y k ∅ = 0 := by
  cases k with
  | zero => simp [pathSum_zero]
  | succ k => simp [pathSum_succ]

/-- One step of the counting bound: the supports reached from `X` carry weight `|X| b`, and a
further factor is bounded uniformly over the terms that are reached. -/
theorem EvoAux.sum_touching_mul_le {f : I → ℝ} {C : ℝ} (hw : ∀ a ∈ J, 0 ≤ w a)
    (hb : ∀ x ∈ X, ∑ a ∈ J with x ∈ S a, w a ≤ b)
    (hf : 0 ≤ b → ∀ a ∈ J, w a ≠ 0 → f a ≤ C) (hC : 0 ≤ b → 0 ≤ C) :
    ∑ a ∈ J with (S a ∩ X).Nonempty, w a * f a ≤ X.card * b * C := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hb0 : 0 ≤ b := (sum_nonneg fun a ha => hw a (mem_filter.mp ha).1).trans (hb x hx)
  calc ∑ a ∈ J with (S a ∩ X).Nonempty, w a * f a
      ≤ ∑ a ∈ J with (S a ∩ X).Nonempty, w a * C := by
        refine sum_le_sum fun a ha => ?_
        have haJ := (mem_filter.mp ha).1
        by_cases h0 : w a = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hf hb0 a haJ h0) (hw a haJ)
    _ = (∑ a ∈ J with (S a ∩ X).Nonempty, w a) * C := (sum_mul _ _ _).symm
    _ ≤ X.card * b * C := mul_le_mul_of_nonneg_right (EvoAux.sum_touching_le hw hb) (hC hb0)

/-- **Counting bound.** If the terms at every site have total weight at most `b` and act on at
most `κ` sites each, chains of `k + 1` terms from `X` have weight at most `|X| b (κ b)^k`. -/
theorem walkSum_succ_le (hw : ∀ a ∈ J, 0 ≤ w a) (hb : ∀ x, ∑ a ∈ J with x ∈ S a, w a ≤ b)
    (hκ : ∀ a ∈ J, w a ≠ 0 → (S a).card ≤ κ) (k : ℕ) (X : Finset V) :
    walkSum J w S (k + 1) X ≤ X.card * b * (κ * b) ^ k := by
  induction k generalizing X with
  | zero => simpa [walkSum_succ, walkSum_zero] using EvoAux.sum_touching_le hw fun x _ => hb x
  | succ k ih =>
    rw [walkSum_succ]
    refine EvoAux.sum_touching_mul_le hw (fun x _ => hb x) (fun hb0 a ha h0 => (ih (S a)).trans ?_)
      fun hb0 => by positivity
    rw [pow_succ']
    gcongr
    exact_mod_cast hκ a ha h0

theorem pathSum_succ_le (hw : ∀ a ∈ J, 0 ≤ w a) (hb : ∀ x, ∑ a ∈ J with x ∈ S a, w a ≤ b)
    (hκ : ∀ a ∈ J, w a ≠ 0 → (S a).card ≤ κ) (k : ℕ) (X : Finset V) :
    pathSum J w S Y (k + 1) X ≤ X.card * b * (κ * b) ^ k :=
  (pathSum_le_walkSum hw _ _).trans (walkSum_succ_le hw hb hκ k X)

/-- The counting bound with one factor `κ b` for every term, including `k = 0`. -/
theorem walkSum_le (hw : ∀ a ∈ J, 0 ≤ w a) (hb : ∀ x, ∑ a ∈ J with x ∈ S a, w a ≤ b)
    (hκ : ∀ a ∈ J, w a ≠ 0 → (S a).card ≤ κ) (k : ℕ) (hX : X.Nonempty) :
    walkSum J w S k X ≤ X.card * (κ * b) ^ k := by
  induction k generalizing X with
  | zero =>
    rw [walkSum_zero, pow_zero, mul_one]
    exact_mod_cast hX.card_pos
  | succ k ih =>
    obtain ⟨x, hx⟩ := hX
    have hb0 : 0 ≤ b := (sum_nonneg fun a ha => hw a (mem_filter.mp ha).1).trans (hb x)
    calc walkSum J w S (k + 1) X
        ≤ ∑ a ∈ J with (S a ∩ X).Nonempty, w a * (κ * (κ * b) ^ k) := by
          refine sum_le_sum fun a ha => ?_
          obtain ⟨haJ, ha⟩ := mem_filter.mp ha
          by_cases h0 : w a = 0
          · rw [h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ((ih (ha.mono inter_subset_left)).trans ?_) (hw a haJ)
            gcongr
            exact_mod_cast hκ a haJ h0
      _ = (∑ a ∈ J with (S a ∩ X).Nonempty, w a) * (κ * (κ * b) ^ k) := (sum_mul _ _ _).symm
      _ ≤ X.card * b * (κ * (κ * b) ^ k) :=
          mul_le_mul_of_nonneg_right (EvoAux.sum_touching_le hw fun x _ => hb x) (by positivity)
      _ = X.card * (κ * b) ^ (k + 1) := by ring

/-- The recursion from the other end of the chain. -/
theorem pathSum_succ' (k : ℕ) (X : Finset V) : pathSum J w S Y (k + 1) X =
    ∑ a ∈ J with (S a ∩ Y).Nonempty, w a * pathSum J w S (S a) k X := by
  induction k generalizing X with
  | zero =>
    simp only [pathSum_succ, pathSum_zero, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, ← sum_filter, filter_filter, filter_filter]
    refine sum_congr (filter_congr fun a _ => ?_) fun _ _ => rfl
    rw [inter_comm X, and_comm]
  | succ k ih =>
    rw [pathSum_succ]
    simp only [ih, mul_sum, pathSum_succ (k := k) (X := X)]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring

/-- Reversing the chains exchanges `X` and `Y`. -/
theorem pathSum_comm (k : ℕ) (X Y : Finset V) :
    pathSum J w S Y k X = pathSum J w S X k Y := by
  induction k generalizing X Y with
  | zero => rw [pathSum_zero, pathSum_zero, inter_comm]
  | succ k ih =>
    rw [pathSum_succ, pathSum_succ']
    exact sum_congr rfl fun a _ => by rw [ih]

/-- The chains in `J` from `X` that are followed by a term outside `J` obey the same bound. The
strength is needed only at the sites that such chains can reach, and the size of the supports
outside `J` is arbitrary. -/
theorem EvoAux.sum_exit_le [DecidableEq I] {W : Finset V} (hJK : J ⊆ K) (hw : ∀ a ∈ K, 0 ≤ w a)
    (hXW : X ⊆ W) (hW : ∀ a ∈ J, w a ≠ 0 → S a ⊆ W)
    (hb : ∀ x ∈ W, ∑ a ∈ K with x ∈ S a, w a ≤ b)
    (hκ : ∀ a ∈ J, w a ≠ 0 → (S a).card ≤ κ) (k : ℕ) :
    ∑ c ∈ K \ J, w c * pathSum J w S (S c) k X ≤ X.card * b * (κ * b) ^ k := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero, mul_one]
    refine le_trans ?_ (EvoAux.sum_touching_le hw fun x hx => hb x (hXW hx))
    rw [sum_filter]
    refine (sum_le_sum fun c _ => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun a ha _ => ?_)
    · rw [pathSum_zero, inter_comm X, mul_ite, mul_one, mul_zero]
    · split_ifs; exacts [hw a ha, le_rfl]
  | succ k ih =>
    have hswap : ∑ c ∈ K \ J, w c * pathSum J w S (S c) (k + 1) X =
        ∑ a ∈ J with (S a ∩ X).Nonempty, w a * ∑ c ∈ K \ J, w c * pathSum J w S (S c) k (S a) := by
      simp only [pathSum_succ, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
    rw [hswap]
    refine EvoAux.sum_touching_mul_le (fun a ha => hw a (hJK ha)) (fun x hx => ?_)
      (fun hb0 a ha h0 => (ih (hW a ha h0)).trans ?_) fun hb0 => by positivity
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hJK) fun a ha _ =>
        hw a (mem_filter.mp ha).1).trans (hb x (hXW hx))
    · rw [pow_succ']
      gcongr
      exact_mod_cast hκ a ha h0

/-- **Vanishing by separation.** If `Y` misses `X` and all supports, there are no chains to `Y`. -/
theorem pathSum_eq_zero_of_disjoint (hX : Disjoint X Y)
    (hS : ∀ a ∈ J, w a ≠ 0 → Disjoint (S a) Y) (k : ℕ) : pathSum J w S Y k X = 0 := by
  induction k generalizing X with
  | zero =>
    rw [pathSum_zero, if_neg]
    exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hX)
  | succ k ih =>
    refine sum_eq_zero fun a ha => ?_
    by_cases h0 : w a = 0
    · rw [h0, zero_mul]
    · rw [ih (hS a (mem_filter.mp ha).1 h0), mul_zero]

/-- **Vanishing by a level function.** If `φ` varies by at most `r` on every support and `X` and
`Y` are separated by more than `k r` levels, no chain of `k` terms leads from `X` to `Y`. -/
theorem pathSum_eq_zero_of_level {φ : V → ℤ} {r m m' : ℤ}
    (hφ : ∀ a ∈ J, w a ≠ 0 → ∀ x ∈ S a, ∀ y ∈ S a, |φ x - φ y| ≤ r)
    (hX : ∀ x ∈ X, φ x ≤ m) (hY : ∀ y ∈ Y, m' ≤ φ y) (h : k * r < m' - m) :
    pathSum J w S Y k X = 0 := by
  induction k generalizing X m with
  | zero =>
    rw [pathSum_zero, if_neg]
    rintro ⟨x, hx⟩
    have h1 := hX x (mem_inter.mp hx).1
    have h2 := hY x (mem_inter.mp hx).2
    push_cast at h
    linarith
  | succ k ih =>
    refine sum_eq_zero fun a ha => ?_
    obtain ⟨haJ, z, hz⟩ := mem_filter.mp ha
    obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
    by_cases h0 : w a = 0
    · rw [h0, zero_mul]
    rw [ih (m := m + r) (fun x hx => ?_) (by push_cast at h; linarith), mul_zero]
    have h1 := (abs_le.mp (hφ a haJ h0 x hx z hz1)).2
    have h2 := hX z hz2
    linarith

/-- **Vanishing by distance.** The same statement for a function `d` with the triangle
inequality: if supports have diameter at most `r` and `d > k r` between `X` and `Y`, no chain of
`k` terms leads from `X` to `Y`. -/
theorem pathSum_eq_zero_of_dist {d : V → V → ℕ} {r : ℕ} (hd0 : ∀ x, d x x = 0)
    (hd : ∀ x y z, d x z ≤ d x y + d y z)
    (hr : ∀ a ∈ J, w a ≠ 0 → ∀ x ∈ S a, ∀ y ∈ S a, d x y ≤ r)
    (h : ∀ x ∈ X, ∀ y ∈ Y, k * r < d x y) : pathSum J w S Y k X = 0 := by
  induction k generalizing X with
  | zero =>
    rw [pathSum_zero, if_neg]
    rintro ⟨x, hx⟩
    have h1 := h x (mem_inter.mp hx).1 x (mem_inter.mp hx).2
    rw [hd0] at h1
    exact absurd h1 (Nat.not_lt_zero _)
  | succ k ih =>
    refine sum_eq_zero fun a ha => ?_
    obtain ⟨haJ, z, hz⟩ := mem_filter.mp ha
    obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
    by_cases h0 : w a = 0
    · rw [h0, zero_mul]
    rw [ih fun x hx y hy => ?_, mul_zero]
    have h1 := hr a haJ h0 z hz1 x hx
    have h2 := hd z x y
    have h3 := h z hz2 y hy
    rw [add_mul, one_mul] at h3
    omega

end Paths

/-! ### One step -/

section FirstStep
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem EvoAux.continuous_commutator {Z : ℝ → Matrix n n ℂ} (hZ : Continuous Z) (O : Matrix n n ℂ) :
    Continuous fun u => Z u * O - O * Z u := by fun_prop

/-- The derivative of the commutator with a fixed operator. -/
private theorem hasDerivAt_commutator {Z : ℝ → Matrix n n ℂ} {Z' : Matrix n n ℂ} {u : ℝ}
    (h : HasDerivAt Z Z' u) (O : Matrix n n ℂ) :
    HasDerivAt (fun u => Z u * O - O * Z u) (Z' * O - O * Z') u :=
  (h.mul_const O).sub (h.const_mul O)

/-- The derivative of the commutator (95), rotated by the terms that commute with `O`. -/
theorem hasDerivAt_commutator_evo {H₀ K O : Matrix n n ℂ} (hO : Commute H₀ O) (B : Matrix n n ℂ)
    (t u : ℝ) :
    HasDerivAt (fun u => evo H₀ (u - t) (evo (H₀ + K) (-u) B * O - O * evo (H₀ + K) (-u) B))
      (Complex.I • evo H₀ (u - t)
        ((evo (H₀ + K) (-u) B * K - K * evo (H₀ + K) (-u) B) * O -
          O * (evo (H₀ + K) (-u) B * K - K * evo (H₀ + K) (-u) B))) u := by
  have h1 := hasDerivAt_evo_comp (H := H₀ + K) (hasDerivAt_neg' u) (hasDerivAt_const u B)
  rw [zero_add, evo_smul, evo_commutator, evo_self] at h1
  refine (hasDerivAt_evo_comp ((hasDerivAt_id' u).sub_const t)
    (hasDerivAt_commutator h1 O)).congr_deriv ?_
  rw [← evo_smul]
  congr 1
  generalize evo (H₀ + K) (-u) B = Z
  have e : ∀ W, H₀ * (O * W) = O * (H₀ * W) := fun W => by
    rw [← Matrix.mul_assoc, hO.eq, Matrix.mul_assoc]
  push_cast
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.neg_mul, smul_sub, smul_add, Matrix.mul_assoc, hO.eq, e,
    mul_one, mul_neg, neg_smul]
  abel

/-- **Eq. (96).** The commutator `R_O(t) = [τ_{-t}^H(B), O]` of Eq. (95) for `H = H₀ + K`, if `H₀`
commutes with `O`. The operator `O` meets only the remaining terms `K`. -/
theorem commutator_evo_eq {H₀ K O : Matrix n n ℂ} (hO : Commute H₀ O) (B : Matrix n n ℂ) (t : ℝ) :
    evo (H₀ + K) (-t) B * O - O * evo (H₀ + K) (-t) B =
      evo H₀ (-t) (B * O - O * B) + Complex.I • ∫ u in (0 : ℝ)..t, evo H₀ (u - t)
        ((evo (H₀ + K) (-u) B * K - K * evo (H₀ + K) (-u) B) * O -
          O * (evo (H₀ + K) (-u) B * K - K * evo (H₀ + K) (-u) B)) := by
  have hc : Continuous fun u : ℝ => evo H₀ (u - t)
      ((evo (H₀ + K) (-u) B * K - K * evo (H₀ + K) (-u) B) * O -
        O * (evo (H₀ + K) (-u) B * K - K * evo (H₀ + K) (-u) B)) := by
    have h := (continuous_evo (H₀ + K) B).comp continuous_neg
    simp only [Function.comp_def] at h
    exact continuous_evo_comp H₀ (by fun_prop) (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_commutator_evo hO B t u)
    ((hc.const_smul Complex.I).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_smul, sub_self, evo_zero, zero_sub, neg_zero, evo_zero] at h
  rw [h]
  exact (add_sub_cancel _ _).symm

theorem EvoAux.norm_commutator_le (A B : Matrix n n ℂ) : ‖A * B - B * A‖ ≤ 2 * ‖A‖ * ‖B‖ :=
  (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring))

/-- The norm form of Eq. (96). -/
theorem norm_commutator_evo_le {H₀ K O : Matrix n n ℂ} (hH₀ : H₀.IsHermitian) (hO : Commute H₀ O)
    (B : Matrix n n ℂ) (t : ℝ) :
    ‖evo (H₀ + K) (-t) B * O - O * evo (H₀ + K) (-t) B‖ ≤ ‖B * O - O * B‖ +
      2 * ‖O‖ * |∫ u in (0 : ℝ)..t, ‖evo (H₀ + K) (-u) B * K - K * evo (H₀ + K) (-u) B‖| := by
  rw [commutator_evo_eq hO]
  refine (norm_add_le _ _).trans (add_le_add (norm_evo hH₀ _ _).le ?_)
  rw [norm_smul, Complex.norm_I, one_mul, ← abs_of_nonneg (by positivity : 0 ≤ 2 * ‖O‖), ← abs_mul,
    ← intervalIntegral.integral_const_mul]
  have h := (continuous_evo (H₀ + K) B).comp continuous_neg
  simp only [Function.comp_def] at h
  refine intervalIntegral.norm_integral_le_abs_of_norm_le (.of_forall fun u => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [norm_evo hH₀]
  exact (EvoAux.norm_commutator_le _ _).trans_eq (by ring)

end FirstStep

/-! ### Truncated series -/

section Truncated
variable {V I : Type*} [DecidableEq V]

/-- The first `N` terms of the series in Eq. (97), and the remainder after `N` steps. -/
private def trunc (J : Finset I) (w : I → ℝ) (S : I → Finset V) (Y : Finset V) (N : ℕ) (t : ℝ)
    (X : Finset V) : ℝ :=
  ∑ k ∈ range N, (2 * t) ^ k / k.factorial * pathSum J w S Y k X +
    (2 * t) ^ N / N.factorial * walkSum J w S N X

/-- Twice the integral of `trunc` from `0` to `t`. -/
private def truncInt (J : Finset I) (w : I → ℝ) (S : I → Finset V) (Y : Finset V) (N : ℕ) (t : ℝ)
    (X : Finset V) : ℝ :=
  ∑ k ∈ range N, (2 * t) ^ (k + 1) / (k + 1).factorial * pathSum J w S Y k X +
    (2 * t) ^ (N + 1) / (N + 1).factorial * walkSum J w S N X

variable {J : Finset I} {w : I → ℝ} {S : I → Finset V} {X Y : Finset V}

private theorem hasDerivAt_pow_div (k : ℕ) (c t : ℝ) :
    HasDerivAt (fun t : ℝ => (2 * t) ^ (k + 1) / (k + 1).factorial * c)
      (2 * ((2 * t) ^ k / k.factorial * c)) t := by
  have h := ((((hasDerivAt_id' t).const_mul 2).pow (k + 1)).div_const
    ((k + 1).factorial : ℝ)).mul_const c
  refine h.congr_deriv ?_
  rw [Nat.factorial_succ]
  push_cast
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp

private theorem hasDerivAt_truncInt (N : ℕ) (t : ℝ) :
    HasDerivAt (fun t => truncInt J w S Y N t X) (2 * trunc J w S Y N t X) t := by
  unfold truncInt trunc
  rw [mul_add, mul_sum]
  exact (HasDerivAt.fun_sum fun k _ => hasDerivAt_pow_div k _ t).add (hasDerivAt_pow_div N _ t)

private theorem continuous_trunc (N : ℕ) : Continuous fun t => trunc J w S Y N t X := by
  unfold trunc; fun_prop

private theorem integral_trunc (N : ℕ) (t : ℝ) :
    2 * ∫ u in (0 : ℝ)..t, trunc J w S Y N u X = truncInt J w S Y N t X := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_truncInt (J := J) (w := w) (S := S) (Y := Y) (X := X) N u)
    (((continuous_trunc N).const_mul 2).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at h
  rw [h, sub_eq_self]
  simp [truncInt]

private theorem trunc_succ (N : ℕ) (t : ℝ) :
    trunc J w S Y (N + 1) t X = pathSum J w S Y 0 X +
      ∑ a ∈ J with (S a ∩ X).Nonempty, w a * truncInt J w S Y N t (S a) := by
  have h : ∑ a ∈ J with (S a ∩ X).Nonempty, w a * truncInt J w S Y N t (S a) =
      ∑ k ∈ range N, (2 * t) ^ (k + 1) / (k + 1).factorial * pathSum J w S Y (k + 1) X +
        (2 * t) ^ (N + 1) / (N + 1).factorial * walkSum J w S (N + 1) X := by
    simp only [truncInt, pathSum_succ, walkSum_succ, mul_add, mul_sum, sum_add_distrib]
    rw [sum_comm]
    congr 1
    · exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => by ring
    · exact sum_congr rfl fun a _ => by ring
  rw [h, trunc, sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  ring

private theorem tendsto_remainder (hw : ∀ a ∈ J, 0 ≤ w a) (S : I → Finset V) (X : Finset V) {t : ℝ}
    (ht : 0 ≤ t) : Filter.Tendsto (fun N : ℕ => t ^ N / N.factorial * walkSum J w S N X)
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun N => mul_nonneg (by positivity) (walkSum_nonneg hw _ _)) (fun N => ?_)
    (FloorSemiring.tendsto_pow_div_factorial_atTop (t * ∑ a ∈ J, w a))
  rw [mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (walkSum_le_pow hw _ _) (by positivity)

/-- The series in Eq. (97) converges. -/
theorem summable_pathSum (hw : ∀ a ∈ J, 0 ≤ w a) (S : I → Finset V) (X Y : Finset V) {t : ℝ}
    (ht : 0 ≤ t) : Summable fun k : ℕ => t ^ k / k.factorial * pathSum J w S Y k X := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (pathSum_nonneg hw _ _))
    (fun k => ?_) (Real.summable_pow_div_factorial (t * ∑ a ∈ J, w a))
  rw [mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left ((pathSum_le_walkSum hw _ _).trans (walkSum_le_pow hw _ _))
    (by positivity)

private theorem tendsto_trunc (hw : ∀ a ∈ J, 0 ≤ w a) (S : I → Finset V) (X Y : Finset V) {t : ℝ}
    (ht : 0 ≤ t) : Filter.Tendsto (fun N => trunc J w S Y N t X) Filter.atTop
      (nhds (∑' k : ℕ, (2 * t) ^ k / k.factorial * pathSum J w S Y k X)) := by
  have h := (summable_pathSum hw S X Y (mul_nonneg zero_le_two ht)).hasSum.tendsto_sum_nat.add
    (tendsto_remainder hw S X (mul_nonneg zero_le_two ht))
  rwa [add_zero] at h

private theorem pow_succ_div_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    t ^ (k + 1) / (k + 1).factorial ≤ t * (t ^ k / k.factorial) := by
  rw [pow_succ', mul_div_assoc]
  gcongr
  exact Nat.le_succ k

/-- The integrated series converges as well. -/
theorem summable_pathSum_succ (hw : ∀ a ∈ J, 0 ≤ w a) (S : I → Finset V) (X Y : Finset V) {t : ℝ}
    (ht : 0 ≤ t) :
    Summable fun k : ℕ => t ^ (k + 1) / (k + 1).factorial * pathSum J w S Y k X := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (pathSum_nonneg hw _ _))
    (fun k => ?_) ((summable_pathSum hw S X Y ht).mul_left t)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_succ_div_le ht k) (pathSum_nonneg hw _ _)

private theorem tendsto_truncInt (hw : ∀ a ∈ J, 0 ≤ w a) (S : I → Finset V) (X Y : Finset V) {t : ℝ}
    (ht : 0 ≤ t) : Filter.Tendsto (fun N => truncInt J w S Y N t X) Filter.atTop
      (nhds (∑' k : ℕ, (2 * t) ^ (k + 1) / (k + 1).factorial * pathSum J w S Y k X)) := by
  have ht2 : 0 ≤ 2 * t := mul_nonneg zero_le_two ht
  have h0 : Filter.Tendsto (fun N : ℕ => (2 * t) ^ (N + 1) / (N + 1).factorial * walkSum J w S N X)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_remainder hw S X ht2).const_mul (2 * t)
    rw [mul_zero] at h
    refine squeeze_zero (fun N => mul_nonneg (by positivity) (walkSum_nonneg hw _ _))
      (fun N => ?_) h
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_succ_div_le ht2 N) (walkSum_nonneg hw _ _)
  have h := (summable_pathSum_succ hw S X Y ht2).hasSum.tendsto_sum_nat.add h0
  rwa [add_zero] at h

end Truncated

/-! ### Tails of the exponential series -/

namespace EvoAux

theorem summable_exp_tail (x : ℝ) (m : ℕ) :
    Summable fun k : ℕ => x ^ (k + m) / (k + m).factorial :=
  (summable_nat_add_iff m).mpr (Real.summable_pow_div_factorial x)

theorem pow_div_factorial_le_exp_tail {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ m / m.factorial ≤ ∑' k : ℕ, x ^ (k + m) / (k + m).factorial := by
  have h := (summable_exp_tail x m).sum_le_tsum {0} fun k _ => by positivity
  simpa using h

theorem exp_tail_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ∑' k : ℕ, x ^ (k + m) / (k + m).factorial ≤ x ^ m / m.factorial * Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  refine (summable_exp_tail x m).tsum_le_tsum (fun k => ?_)
    ((Real.summable_pow_div_factorial x).mul_left _)
  rw [div_mul_div_comm, ← pow_add, add_comm m k]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  rw [mul_comm]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.factorial_mul_factorial_dvd_factorial_add k m)

/-- The numerical bound `x^m / m! ≤ (e x / m)^m`. -/
theorem pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ m / m.factorial ≤ (Real.exp 1 * x / m) ^ m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have h1 : (m : ℝ) ^ m / m.factorial ≤ Real.exp 1 ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp m (Nat.cast_nonneg m) m
  have h2 : (0 : ℝ) < m ^ m := by positivity
  rw [div_pow, mul_pow, le_div_iff₀ h2]
  calc x ^ m / m.factorial * m ^ m = m ^ m / m.factorial * x ^ m := by ring
    _ ≤ Real.exp 1 ^ m * x ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- An exponentially decaying form of `x^m / m!`, for any rate `μ`. -/
theorem pow_div_factorial_le_decay {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) (μ : ℝ) :
    x ^ m / m.factorial ≤ Real.exp (-μ * m) * (Real.exp (Real.exp μ * x) - 1) := by
  have h1 : (Real.exp μ * x) ^ m / m.factorial ≤ Real.exp (Real.exp μ * x) - 1 := by
    have h2 := Real.sum_le_exp_of_nonneg (mul_nonneg (Real.exp_nonneg μ) hx) (m + 1)
    have h3 := single_le_sum (f := fun i => (Real.exp μ * x) ^ (i + 1) / (i + 1).factorial)
      (fun i _ => by positivity) (mem_range.mpr (Nat.sub_lt hm one_pos))
    rw [sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h2
    simp only [Nat.sub_add_cancel hm] at h3
    linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _))
  rw [mul_pow, ← Real.exp_nat_mul, mul_div_assoc, ← mul_assoc, ← Real.exp_add]
  simp [mul_comm μ]

end EvoAux

/-! ### The iteration -/

namespace EvoAux

theorem isHermitian_sum {n I : Type*} {J : Finset I} {h : I → Matrix n n ℂ}
    (hh : ∀ a ∈ J, (h a).IsHermitian) : (∑ a ∈ J, h a).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun a ha => (hh a ha).eq

end EvoAux

section Iteration
variable {n V I : Type*} [Fintype n] [DecidableEq n] [DecidableEq V]
  {J K : Finset I} {h : I → Matrix n n ℂ} {S : I → Finset V} {X Y : Finset V} {A B : Matrix n n ℂ}

omit [DecidableEq V] in
private theorem abs_integral_commutator_sum_le {Z : ℝ → Matrix n n ℂ} (hZ : Continuous Z)
    (F : Finset I) (h : I → Matrix n n ℂ) (t : ℝ) :
    |∫ u in (0 : ℝ)..t, ‖Z u * ∑ a ∈ F, h a - (∑ a ∈ F, h a) * Z u‖| ≤
      ∑ a ∈ F, |∫ u in (0 : ℝ)..t, ‖Z u * h a - h a * Z u‖| := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le
    (g := fun u => ∑ a ∈ F, ‖Z u * h a - h a * Z u‖)
    (.of_forall fun u => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
  · rw [norm_norm, Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib]
    exact norm_sum_le _ _
  · rw [intervalIntegral.integral_finset_sum fun a _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    exact abs_sum_le_sum_abs _ _

/-- Integrating a truncated series that bounds a commutator. -/
private theorem abs_integral_norm_le {Z : ℝ → Matrix n n ℂ} (hZ : Continuous Z) {C : ℝ} {N : ℕ}
    {w : I → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ u, 0 ≤ u → ‖Z u‖ ≤ 2 * C * trunc J w S Y N u X) :
    |∫ u in (0 : ℝ)..t, ‖Z u‖| ≤ C * truncInt J w S Y N t X := by
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht fun u _ => norm_nonneg _),
    ← integral_trunc]
  refine (intervalIntegral.integral_mono_on ht (hZ.norm.intervalIntegrable _ _)
    (((continuous_trunc N).const_mul (2 * C)).intervalIntegrable _ _)
    fun u hu => h u hu.1).trans_eq ?_
  rw [intervalIntegral.integral_const_mul]
  ring

omit [Fintype n] [DecidableEq n] in
theorem EvoAux.sum_touching_add_sum_far (J : Finset I) (h : I → Matrix n n ℂ) (S : I → Finset V)
    (X : Finset V) :
    ∑ a ∈ J with ¬ (S a ∩ X).Nonempty, h a + ∑ a ∈ J with (S a ∩ X).Nonempty, h a =
      ∑ a ∈ J, h a := by
  rw [add_comm]; exact sum_filter_add_sum_filter_not _ _ _

omit [DecidableEq n] in
theorem EvoAux.commute_far (hA : ∀ a ∈ J, Disjoint (S a) X → Commute (h a) A) :
    Commute (∑ a ∈ J with ¬ (S a ∩ X).Nonempty, h a) A :=
  Commute.sum_left _ _ _ fun a ha => by
    obtain ⟨haJ, ha⟩ := mem_filter.mp ha
    exact hA a haJ (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp ha))

/-- **Eq. (96)**, with the sum over the terms that touch the support `X` of `A`. The terms that miss
`X` generate the outer evolution. -/
theorem commutator_evo_eq_sum (hA : ∀ a ∈ J, Disjoint (S a) X → Commute (h a) A)
    (B : Matrix n n ℂ) (t : ℝ) :
    evo (∑ a ∈ J, h a) (-t) B * A - A * evo (∑ a ∈ J, h a) (-t) B =
      evo (∑ a ∈ J with ¬ (S a ∩ X).Nonempty, h a) (-t) (B * A - A * B) +
        Complex.I • ∑ a ∈ J with (S a ∩ X).Nonempty, ∫ u in (0 : ℝ)..t,
          evo (∑ a ∈ J with ¬ (S a ∩ X).Nonempty, h a) (u - t)
            ((evo (∑ a ∈ J, h a) (-u) B * h a - h a * evo (∑ a ∈ J, h a) (-u) B) * A -
              A * (evo (∑ a ∈ J, h a) (-u) B * h a - h a * evo (∑ a ∈ J, h a) (-u) B)) := by
  have h0 := commutator_evo_eq (K := ∑ a ∈ J with (S a ∩ X).Nonempty, h a)
    (EvoAux.commute_far hA) B t
  rw [EvoAux.sum_touching_add_sum_far] at h0
  rw [h0, ← intervalIntegral.integral_finset_sum fun a _ => ?_]
  · congr 2
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [← evo_sum, Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib]
  · have hc := EvoAux.continuous_commutator (EvoAux.continuous_commutator
      ((continuous_evo (∑ a ∈ J, h a) B).comp continuous_neg) (h a)) A
    exact (continuous_evo_comp _ (continuous_id.sub continuous_const) hc).intervalIntegrable _ _

/-- **Eq. (526)**, before suprema are taken. One step of the iteration from `X` to the terms that
touch `X`. -/
theorem norm_commutator_evo_step (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hA : ∀ a ∈ J, Disjoint (S a) X → Commute (h a) A) (B : Matrix n n ℂ) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) (-t) B * A - A * evo (∑ a ∈ J, h a) (-t) B‖ ≤ ‖B * A - A * B‖ +
      2 * ‖A‖ * ∑ a ∈ J with (S a ∩ X).Nonempty, |∫ u in (0 : ℝ)..t,
        ‖evo (∑ a ∈ J, h a) (-u) B * h a - h a * evo (∑ a ∈ J, h a) (-u) B‖| := by
  have hc : Continuous fun u : ℝ => evo (∑ a ∈ J, h a) (-u) B :=
    (continuous_evo _ B).comp continuous_neg
  have h0 := norm_commutator_evo_le (K := ∑ a ∈ J with (S a ∩ X).Nonempty, h a)
    (EvoAux.isHermitian_sum fun a ha => hh a (mem_filter.mp ha).1) (EvoAux.commute_far hA) B t
  rw [EvoAux.sum_touching_add_sum_far] at h0
  refine h0.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  exact abs_integral_commutator_sum_le hc _ h t

/-- The iterated bound after `N` steps, for nonnegative times. -/
private theorem norm_commutator_evo_le_trunc (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hc : ∀ a ∈ J, ∀ c ∈ J, Disjoint (S a) (S c) → Commute (h a) (h c))
    (hB : ∀ a ∈ J, Disjoint (S a) Y → Commute (h a) B) (N : ℕ) :
    ∀ (A : Matrix n n ℂ) (X : Finset V), (∀ a ∈ J, Disjoint (S a) X → Commute (h a) A) →
      (Disjoint X Y → Commute A B) → ∀ t : ℝ, 0 ≤ t →
      ‖evo (∑ a ∈ J, h a) (-t) B * A - A * evo (∑ a ∈ J, h a) (-t) B‖ ≤
        2 * ‖A‖ * ‖B‖ * trunc J (fun a => ‖h a‖) S Y N t X := by
  have hH := EvoAux.isHermitian_sum hh
  induction N with
  | zero =>
    intro A X _ _ t _
    refine (EvoAux.norm_commutator_le _ _).trans_eq ?_
    rw [norm_evo hH]
    simp [trunc, walkSum_zero]
    ring
  | succ N ih =>
    intro A X hA hAB t ht
    refine (norm_commutator_evo_step hh hA B t).trans ?_
    have h0 : ‖B * A - A * B‖ ≤ 2 * ‖A‖ * ‖B‖ * pathSum J (fun a => ‖h a‖) S Y 0 X := by
      rw [pathSum_zero]
      split_ifs with hXY
      · exact (EvoAux.norm_commutator_le _ _).trans_eq (by ring)
      · rw [(hAB (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hXY))).eq, sub_self,
          norm_zero, mul_zero]
    have h1 : ∀ a ∈ J, |∫ u in (0 : ℝ)..t,
        ‖evo (∑ a ∈ J, h a) (-u) B * h a - h a * evo (∑ a ∈ J, h a) (-u) B‖| ≤
          ‖B‖ * (‖h a‖ * truncInt J (fun a => ‖h a‖) S Y N t (S a)) := by
      intro a ha
      have hZ := EvoAux.continuous_commutator
        ((continuous_evo (∑ a ∈ J, h a) B).comp continuous_neg) (h a)
      refine (abs_integral_norm_le (C := ‖h a‖ * ‖B‖) hZ ht fun u hu => ?_).trans_eq (by ring)
      rw [← mul_assoc]
      exact ih (h a) (S a) (fun c hcJ => hc c hcJ a ha) (hB a ha) u hu
    rw [trunc_succ, mul_add]
    refine add_le_add h0 ?_
    rw [mul_assoc, mul_assoc, mul_assoc, mul_sum (a := ‖B‖)]
    gcongr with a ha
    exact h1 a (mem_filter.mp ha).1

/-- **The finite form of Eq. (97).** After `N` steps the commutator is bounded by the chains of at
most `N - 1` terms from `X` to `Y` and by all chains of `N` terms from `X`. Only commutation is
used, so `S` may be any labels for which terms with disjoint labels commute. -/
theorem lieb_robinson_finite_of_commute (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hc : ∀ a ∈ J, ∀ c ∈ J, Disjoint (S a) (S c) → Commute (h a) (h c))
    (hA : ∀ a ∈ J, Disjoint (S a) X → Commute (h a) A)
    (hB : ∀ a ∈ J, Disjoint (S a) Y → Commute (h a) B) (hAB : Disjoint X Y → Commute A B)
    (N : ℕ) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤ 2 * ‖A‖ * ‖B‖ *
      (∑ k ∈ range N, (2 * |t|) ^ k / k.factorial * pathSum J (fun a => ‖h a‖) S Y k X +
        (2 * |t|) ^ N / N.factorial * walkSum J (fun a => ‖h a‖) S N X) := by
  rw [norm_commutator_evo (EvoAux.isHermitian_sum hh)]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact norm_commutator_evo_le_trunc hh hc hB N A X hA hAB t ht
  · have h1 := norm_commutator_evo_le_trunc (h := fun a => -h a) (S := S) (B := B) (Y := Y)
      (fun a ha => (hh a ha).neg) (fun a ha c hc' hd => (hc a ha c hc' hd).neg_left.neg_right)
      (fun a ha hd => (hB a ha hd).neg_left) N A X (fun a ha hd => (hA a ha hd).neg_left) hAB (-t)
      (neg_nonneg.mpr ht)
    simp only [sum_neg_distrib, evo_neg_ham, norm_neg, neg_neg] at h1
    rwa [abs_of_nonpos ht]

/-- **Lieb-Robinson bound**, Eqs. (96), (97) and (526), under commutation hypotheses only. -/
theorem lieb_robinson_of_commute (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hc : ∀ a ∈ J, ∀ c ∈ J, Disjoint (S a) (S c) → Commute (h a) (h c))
    (hA : ∀ a ∈ J, Disjoint (S a) X → Commute (h a) A)
    (hB : ∀ a ∈ J, Disjoint (S a) Y → Commute (h a) B) (hAB : Disjoint X Y → Commute A B) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤ 2 * ‖A‖ * ‖B‖ *
      ∑' k : ℕ, (2 * |t|) ^ k / k.factorial * pathSum J (fun a => ‖h a‖) S Y k X :=
  ge_of_tendsto' ((tendsto_trunc (J := J) (fun a _ => norm_nonneg (h a)) S X Y
    (abs_nonneg t)).const_mul _) fun N => lieb_robinson_finite_of_commute hh hc hA hB hAB N t

/-! #### Omitting terms -/

/-- The error of omitting terms, as a sum of integrated commutators. Only Hermiticity is used. -/
theorem evo_restrict_integral [DecidableEq I] (hJK : J ⊆ K)
    (hh : ∀ a ∈ K, (h a).IsHermitian) (A : Matrix n n ℂ) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤ ∑ c ∈ K \ J, |∫ u in (0 : ℝ)..t,
      ‖evo (∑ a ∈ J, h a) u A * h c - h c * evo (∑ a ∈ J, h a) u A‖| := by
  have hd : ∑ a ∈ K, h a - ∑ a ∈ J, h a = ∑ c ∈ K \ J, h c :=
    sub_eq_of_eq_add (sum_sdiff hJK).symm
  refine (norm_evo_sub_evo_le _ A (EvoAux.isHermitian_sum hh) t).trans ?_
  rw [hd]
  simp only [norm_sub_rev (_ * evo _ _ _)]
  exact abs_integral_commutator_sum_le (continuous_evo _ A) _ h t

/-- The restriction estimate for nonnegative times. -/
private theorem evo_restrict_le_trunc [DecidableEq I] (hJK : J ⊆ K)
    (hh : ∀ a ∈ K, (h a).IsHermitian)
    (hc : ∀ a ∈ J, ∀ c ∈ K, Disjoint (S a) (S c) → Commute (h a) (h c))
    (hA : ∀ a ∈ K, Disjoint (S a) X → Commute (h a) A) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤
      ‖A‖ * ∑ c ∈ K \ J, ‖h c‖ * truncInt J (fun a => ‖h a‖) S (S c) N t X := by
  have hJ : ∀ a ∈ J, (h a).IsHermitian := fun a ha => hh a (hJK ha)
  refine (evo_restrict_integral hJK hh A t).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun c hcK => ?_
  have hcK := (mem_sdiff.mp hcK).1
  have hZ := EvoAux.continuous_commutator (continuous_evo (∑ a ∈ J, h a) A) (h c)
  refine (abs_integral_norm_le (C := ‖A‖ * ‖h c‖) hZ ht fun u hu => ?_).trans_eq (by ring)
  rw [norm_commutator_evo (EvoAux.isHermitian_sum hJ), ← mul_assoc]
  exact norm_commutator_evo_le_trunc hJ (fun a ha a' ha' => hc a ha a' (hJK ha'))
    (fun a ha hd => hc a ha c hcK hd) N A X (fun a ha => hA a (hJK ha))
    (fun hd => (hA c hcK hd.symm).symm) u hu

/-- **Restriction, finite form.** The first `N` terms of the next series and a remainder. -/
theorem evo_restrict_finite_of_commute [DecidableEq I] (hJK : J ⊆ K)
    (hh : ∀ a ∈ K, (h a).IsHermitian)
    (hc : ∀ a ∈ J, ∀ c ∈ K, Disjoint (S a) (S c) → Commute (h a) (h c))
    (hA : ∀ a ∈ K, Disjoint (S a) X → Commute (h a) A) (N : ℕ) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤ ‖A‖ * ∑ c ∈ K \ J, ‖h c‖ *
      (∑ k ∈ range N, (2 * |t|) ^ (k + 1) / (k + 1).factorial *
          pathSum J (fun a => ‖h a‖) S (S c) k X +
        (2 * |t|) ^ (N + 1) / (N + 1).factorial * walkSum J (fun a => ‖h a‖) S N X) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact evo_restrict_le_trunc hJK hh hc hA N ht
  · have h1 := evo_restrict_le_trunc (h := fun a => -h a) (S := S) (A := A) (X := X) hJK
      (fun a ha => (hh a ha).neg) (fun a ha c hc' hd => (hc a ha c hc' hd).neg_left.neg_right)
      (fun a ha hd => (hA a ha hd).neg_left) N (neg_nonneg.mpr ht)
    simp only [sum_neg_distrib, evo_neg_ham, norm_neg, neg_neg] at h1
    rwa [abs_of_nonpos ht]

/-- **Restriction**, Eq. (245). The error of omitting the terms outside `J` is bounded by the
chains in `J` that lead from `X` to an omitted term. -/
theorem evo_restrict_of_commute [DecidableEq I] (hJK : J ⊆ K)
    (hh : ∀ a ∈ K, (h a).IsHermitian)
    (hc : ∀ a ∈ J, ∀ c ∈ K, Disjoint (S a) (S c) → Commute (h a) (h c))
    (hA : ∀ a ∈ K, Disjoint (S a) X → Commute (h a) A) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤ ‖A‖ * ∑ c ∈ K \ J, ‖h c‖ *
      ∑' k : ℕ, (2 * |t|) ^ (k + 1) / (k + 1).factorial *
        pathSum J (fun a => ‖h a‖) S (S c) k X :=
  ge_of_tendsto' ((tendsto_finset_sum _ fun c _ => (tendsto_truncInt (J := J)
    (fun a _ => norm_nonneg (h a)) S X (S c) (abs_nonneg t)).const_mul ‖h c‖).const_mul _)
    fun N => evo_restrict_finite_of_commute hJK hh hc hA N t

/-! #### Explicit bounds -/

variable {b : ℝ} {κ k₀ : ℕ}

/-- **Eq. (97), explicit.** If all chains of fewer than `k₀` terms vanish, the commutator is at most
`2 ‖A‖ ‖B‖ |X| (2 κ b |t|)^k₀ / k₀!`. -/
theorem lieb_robinson_factorial_of_commute (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hc : ∀ a ∈ J, ∀ c ∈ J, Disjoint (S a) (S c) → Commute (h a) (h c))
    (hA : ∀ a ∈ J, Disjoint (S a) X → Commute (h a) A)
    (hB : ∀ a ∈ J, Disjoint (S a) Y → Commute (h a) B) (hAB : Disjoint X Y → Commute A B)
    (hb : ∀ x, ∑ a ∈ J with x ∈ S a, ‖h a‖ ≤ b) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hfar : ∀ k < k₀, pathSum J (fun a => ‖h a‖) S Y k X = 0) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤
      2 * ‖A‖ * ‖B‖ * (X.card * ((2 * κ * b * |t|) ^ k₀ / k₀.factorial)) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · refine (lieb_robinson_of_commute hh hc hA hB hAB t).trans ?_
    simp [pathSum_empty]
  refine (lieb_robinson_finite_of_commute hh hc hA hB hAB k₀ t).trans ?_
  rw [sum_eq_zero fun k hk => by rw [hfar k (mem_range.mp hk), mul_zero], zero_add]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (walkSum_le
    (fun a _ => norm_nonneg (h a)) hb (fun a ha h0 => hκ a ha (norm_ne_zero_iff.mp h0)) k₀ hX)
      (by positivity)).trans_eq ?_) (by positivity)
  rw [show 2 * (κ : ℝ) * b * |t| = 2 * |t| * (κ * b) by ring, mul_pow (2 * |t|)]
  ring

/-- **Eq. (245), explicit.** Let the terms of `J` and `X` lie in a region `W`, where all terms of
`K` have strength at most `b`. If no chain of fewer than `k₀` terms of `J` leads from `X` to an
omitted term, the error of omitting them is at most `‖A‖ |X|` times the tail of the exponential
series at `2 κ b |t|` from `k₀ + 1` on. The omitted terms can have supports of any size, and those
that miss `W` can have any norm. -/
theorem evo_restrict_tail_of_commute [DecidableEq I] {W : Finset V} (hJK : J ⊆ K)
    (hh : ∀ a ∈ K, (h a).IsHermitian)
    (hc : ∀ a ∈ J, ∀ c ∈ K, Disjoint (S a) (S c) → Commute (h a) (h c))
    (hA : ∀ a ∈ K, Disjoint (S a) X → Commute (h a) A)
    (hXW : X ⊆ W) (hW : ∀ a ∈ J, h a ≠ 0 → S a ⊆ W)
    (hb : ∀ x ∈ W, ∑ a ∈ K with x ∈ S a, ‖h a‖ ≤ b)
    (hκ1 : 1 ≤ κ) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hfar : ∀ c ∈ K \ J, h c ≠ 0 → ∀ k < k₀, pathSum J (fun a => ‖h a‖) S (S c) k X = 0) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤ ‖A‖ * (X.card *
      ∑' k : ℕ, (2 * κ * b * |t|) ^ (k + (k₀ + 1)) / (k + (k₀ + 1)).factorial) := by
  refine (evo_restrict_of_commute hJK hh hc hA t).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg A))
  set w : I → ℝ := fun a => ‖h a‖ with hw
  have hw0 : ∀ a, 0 ≤ w a := fun a => norm_nonneg _
  have hne : ∀ {a}, w a ≠ 0 → h a ≠ 0 := fun h0 => norm_ne_zero_iff.mp h0
  set E : ℕ → ℝ := fun k => ∑ c ∈ K \ J, w c * pathSum J w S (S c) k X with hE
  have hs : ∀ c, Summable fun k : ℕ => (2 * |t|) ^ (k + 1) / (k + 1).factorial *
      pathSum J w S (S c) k X := fun c =>
    summable_pathSum_succ (fun a _ => hw0 a) S X (S c) (by positivity)
  have h1 : ∑ c ∈ K \ J, w c * ∑' k : ℕ, (2 * |t|) ^ (k + 1) / (k + 1).factorial *
      pathSum J w S (S c) k X = ∑' k : ℕ, (2 * |t|) ^ (k + 1) / (k + 1).factorial * E k := by
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun c _ => (hs c).mul_left (w c)]
    refine tsum_congr fun k => ?_
    rw [hE, mul_sum]
    exact sum_congr rfl fun c _ => by ring
  have hsE : Summable fun k : ℕ => (2 * |t|) ^ (k + 1) / (k + 1).factorial * E k := by
    refine (summable_sum fun c (_ : c ∈ K \ J) => (hs c).mul_left (w c)).congr fun k => ?_
    rw [hE, mul_sum]
    exact sum_congr rfl fun c _ => by ring
  have hE0 : ∀ k < k₀, E k = 0 := fun k hk => sum_eq_zero fun c hc => by
    by_cases h0 : w c = 0
    · rw [h0, zero_mul]
    · rw [hfar c hc (hne h0) k hk, mul_zero]
  have hE1 : ∀ k, E k ≤ X.card * (κ * b) ^ (k + 1) := fun k => by
    refine (EvoAux.sum_exit_le hJK (fun a _ => hw0 a) hXW (fun a ha h0 => hW a ha (hne h0)) hb
      (fun a ha h0 => hκ a ha (hne h0)) k).trans ?_
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hb0 : 0 ≤ b := (sum_nonneg fun a _ => hw0 a).trans (hb x (hXW hx))
    have hκ1' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ1
    rw [mul_assoc, pow_succ']
    gcongr
    exact le_mul_of_one_le_left hb0 hκ1'
  rw [h1, ← hsE.sum_add_tsum_nat_add k₀, sum_eq_zero fun k hk => by
    rw [hE0 k (mem_range.mp hk), mul_zero], zero_add, ← tsum_mul_left]
  refine ((summable_nat_add_iff k₀).mpr hsE).tsum_le_tsum (fun k => ?_)
    ((EvoAux.summable_exp_tail _ _).mul_left _)
  refine (mul_le_mul_of_nonneg_left (hE1 (k + k₀)) (by positivity)).trans_eq ?_
  rw [show k + (k₀ + 1) = k + k₀ + 1 by ring,
    show 2 * (κ : ℝ) * b * |t| = 2 * |t| * (κ * b) by ring, mul_pow (2 * |t|)]
  ring

/-- The previous bound with the smaller of `|X|` and `|Y|`. The path may start at either operator,
so one of them can have a large support. -/
theorem lieb_robinson_factorial_min_of_commute (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hc : ∀ a ∈ J, ∀ c ∈ J, Disjoint (S a) (S c) → Commute (h a) (h c))
    (hA : ∀ a ∈ J, Disjoint (S a) X → Commute (h a) A)
    (hB : ∀ a ∈ J, Disjoint (S a) Y → Commute (h a) B) (hAB : Disjoint X Y → Commute A B)
    (hb : ∀ x, ∑ a ∈ J with x ∈ S a, ‖h a‖ ≤ b) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hfar : ∀ k < k₀, pathSum J (fun a => ‖h a‖) S Y k X = 0) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤ 2 * ‖A‖ * ‖B‖ *
      ((min X.card Y.card : ℕ) * ((2 * κ * b * |t|) ^ k₀ / k₀.factorial)) := by
  rcases le_total X.card Y.card with hXY | hXY
  · rw [min_eq_left hXY]
    exact lieb_robinson_factorial_of_commute hh hc hA hB hAB hb hκ hfar t
  · rw [min_eq_right hXY, norm_commutator_evo (EvoAux.isHermitian_sum hh)]
    refine (lieb_robinson_factorial_of_commute hh hc hB hA (fun hd => (hAB hd.symm).symm) hb hκ
      (fun k hk => (pathSum_comm k Y X).trans (hfar k hk)) (-t)).trans_eq ?_
    rw [abs_neg]
    ring

/-- The integral of a power bound. -/
private theorem abs_integral_norm_le_pow {Z : ℝ → Matrix n n ℂ} {C : ℝ} {k : ℕ}
    (hZ : ∀ u, ‖Z u‖ ≤ C * |u| ^ k) (t : ℝ) :
    |∫ u in (0 : ℝ)..t, ‖Z u‖| ≤ C * (|t| ^ (k + 1) / (k + 1)) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hZ 1)
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le (g := fun u => C * |u| ^ k)
    (.of_forall fun u => (norm_norm _).trans_le (hZ u))
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hC,
    intervalIntegral.abs_intervalIntegral_eq]
  have h := integral_pow_abs_sub_uIoc (a := 0) (b := t) (n := k)
  simp only [sub_zero] at h
  rw [h, abs_of_nonneg (by positivity)]

/-- **Eq. (245) by crossing terms.** Let the terms of `J` and `X` lie in a region `W`. Only the
omitted terms that touch `W` contribute, each with its norm and the smaller of its size and `|X|`.
The strength bound `b` concerns only the terms of `J`. -/
theorem evo_restrict_crossing_of_commute [DecidableEq I] {W : Finset V} (hJK : J ⊆ K)
    (hh : ∀ a ∈ K, (h a).IsHermitian)
    (hc : ∀ a ∈ J, ∀ c ∈ K, Disjoint (S a) (S c) → Commute (h a) (h c))
    (hA : ∀ a ∈ K, Disjoint (S a) X → Commute (h a) A)
    (hXW : X ⊆ W) (hW : ∀ a ∈ J, h a ≠ 0 → S a ⊆ W)
    (hb : ∀ x, ∑ a ∈ J with x ∈ S a, ‖h a‖ ≤ b) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hfar : ∀ c ∈ K \ J, h c ≠ 0 → ∀ k < k₀, pathSum J (fun a => ‖h a‖) S (S c) k X = 0) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤ 2 * ‖A‖ *
      (∑ c ∈ K \ J with (S c ∩ W).Nonempty, ‖h c‖ * (min X.card (S c).card : ℕ)) *
        (|t| * (2 * κ * b * |t|) ^ k₀ / (k₀ + 1).factorial) := by
  refine (evo_restrict_integral hJK hh A t).trans ?_
  rw [mul_sum, sum_mul, sum_filter]
  refine sum_le_sum fun c hcKJ => ?_
  have hcK := (mem_sdiff.mp hcKJ).1
  split_ifs with hcW
  · by_cases h0 : h c = 0
    · simp [h0]
    refine (abs_integral_norm_le_pow (k := k₀) (C := 2 * ‖A‖ * ‖h c‖ *
      ((min X.card (S c).card : ℕ) * ((2 * κ * b) ^ k₀ / k₀.factorial)))
      (fun u => ?_) t).trans_eq ?_
    · refine (lieb_robinson_factorial_min_of_commute (fun a ha => hh a (hJK ha))
        (fun a ha a' ha' => hc a ha a' (hJK ha')) (fun a ha => hA a (hJK ha))
        (fun a ha hd => hc a ha c hcK hd) (fun hd => (hA c hcK hd.symm).symm) hb hκ
        (hfar c hcKJ h0) u).trans_eq ?_
      rw [mul_pow _ |u|]
      ring
    · rw [Nat.factorial_succ, mul_pow _ |t|]
      push_cast
      field_simp
      ring
  · have hd : Disjoint (S c) W := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hcW)
    have h1 : Commute (h c) (∑ a ∈ J, h a) := Commute.sum_right _ _ _ fun a ha => by
      by_cases h0 : h a = 0
      · rw [h0]; exact Commute.zero_right _
      · exact (hc a ha c hcK (hd.symm.mono_left (hW a ha h0))).symm
    have h2 : ∀ u, evo (∑ a ∈ J, h a) u A * h c - h c * evo (∑ a ∈ J, h a) u A = 0 := fun u => by
      rw [(commute_evo u h1 (hA c hcK (hd.mono_right hXW))).eq, sub_self]
    simp [h2]

end Iteration

/-! ### Operators with supports -/

namespace EvoAux

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Entries of a product of operators with disjoint supports. The only intermediate word is `j` on
`Z` and `i` off `Z`. -/
private theorem mul_apply_of_disjoint {Z W : Finset V} {A B : Op V q} (hA : SupportedOn Z A)
    (hB : SupportedOn W B) (hd : Disjoint Z W) (i j : Word V q) :
    (A * B) i j = A i (Z.piecewise j i) * B (Z.piecewise j i) j := by
  rw [Matrix.mul_apply, sum_eq_single (Z.piecewise j i) (fun k _ hk => ?_) (by simp)]
  by_contra h0
  refine hk (funext fun x => ?_)
  by_cases hx : x ∈ Z
  · rw [piecewise_eq_of_mem _ _ _ hx]
    by_contra hne
    exact h0 (by rw [hB.zero k j fun h => hne (h x (disjoint_left.mp hd hx)), mul_zero])
  · rw [piecewise_eq_of_notMem _ _ _ hx]
    by_contra hne
    exact h0 (by rw [hA.zero i k fun h => hne (h x hx).symm, zero_mul])

/-- Operators with disjoint supports commute. -/
theorem commute_of_disjoint {Z W : Finset V} {A B : Op V q} (hA : SupportedOn Z A)
    (hB : SupportedOn W B) (hd : Disjoint Z W) : Commute A B := by
  have hZ : ∀ x ∈ Z, x ∉ W := fun x hx => Finset.disjoint_left.mp hd hx
  have hW : ∀ x ∈ W, x ∉ Z := fun x hx => Finset.disjoint_right.mp hd hx
  ext i j
  rw [mul_apply_of_disjoint hA hB hd, mul_apply_of_disjoint hB hA hd.symm]
  by_cases hij : ∀ x, x ∉ Z → x ∉ W → i x = j x
  · rw [hA.same i (Z.piecewise j i) (W.piecewise j i) j (fun x hx => by simp [hx])
        (fun x hx => ?_) (fun x hx => by simp [hZ x hx]) (fun x hx => by simp [hx]),
      hB.same (Z.piecewise j i) j i (W.piecewise j i) (fun x hx => ?_) (fun x hx => by simp [hx])
        (fun x hx => by simp [hW x hx]) (fun x hx => by simp [hx]), mul_comm]
    · by_cases hxZ : x ∈ Z
      · simp [hxZ]
      · simp [hxZ, hij x hxZ hx]
    · by_cases hxW : x ∈ W
      · simp [hxW]
      · simp [hxW, hij x hx hxW]
  · push Not at hij
    obtain ⟨x, hxZ, hxW, hx⟩ := hij
    rw [hB.zero (Z.piecewise j i) j fun h => hx (by simpa [hxZ] using h x hxW),
      hA.zero (W.piecewise j i) j fun h => hx (by simpa [hxW] using h x hxZ), mul_zero, mul_zero]

end EvoAux

section Spins
variable {V I : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {J K : Finset I} {h : I → Op V q}
  {S : I → Finset V} {X Y W : Finset V} {A B : Op V q} {b : ℝ} {κ k₀ : ℕ}

/-- **The finite form of Eq. (97).** The first `N` terms of the series and a remainder. -/
theorem lieb_robinson_finite (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hS : ∀ a ∈ J, SupportedOn (S a) (h a)) (hA : SupportedOn X A) (hB : SupportedOn Y B)
    (N : ℕ) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤ 2 * ‖A‖ * ‖B‖ *
      (∑ k ∈ range N, (2 * |t|) ^ k / k.factorial * pathSum J (fun a => ‖h a‖) S Y k X +
        (2 * |t|) ^ N / N.factorial * walkSum J (fun a => ‖h a‖) S N X) :=
  lieb_robinson_finite_of_commute hh
    (fun a ha c hc => EvoAux.commute_of_disjoint (hS a ha) (hS c hc))
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hA)
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hB) (EvoAux.commute_of_disjoint hA hB) N t

/-- **Lieb-Robinson bound with path sums**, Eqs. (96), (97) and (526). The series converges by
`summable_pathSum`. -/
theorem lieb_robinson (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hS : ∀ a ∈ J, SupportedOn (S a) (h a)) (hA : SupportedOn X A) (hB : SupportedOn Y B) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤ 2 * ‖A‖ * ‖B‖ *
      ∑' k : ℕ, (2 * |t|) ^ k / k.factorial * pathSum J (fun a => ‖h a‖) S Y k X :=
  lieb_robinson_of_commute hh
    (fun a ha c hc => EvoAux.commute_of_disjoint (hS a ha) (hS c hc))
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hA)
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hB) (EvoAux.commute_of_disjoint hA hB) t

/-- **Eq. (97), explicit.** Every site carries terms of total norm at most `b`, and every nonzero
term acts on at most `κ` sites. If no chain of fewer than `k₀` terms leads from `X` to `Y`, the
commutator is at most `2 ‖A‖ ‖B‖ |X| (2 κ b |t|)^k₀ / k₀!`. -/
theorem lieb_robinson_factorial (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hS : ∀ a ∈ J, SupportedOn (S a) (h a)) (hA : SupportedOn X A) (hB : SupportedOn Y B)
    (hb : ∀ x, ∑ a ∈ J with x ∈ S a, ‖h a‖ ≤ b) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hfar : ∀ k < k₀, pathSum J (fun a => ‖h a‖) S Y k X = 0) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤
      2 * ‖A‖ * ‖B‖ * (X.card * ((2 * κ * b * |t|) ^ k₀ / k₀.factorial)) :=
  lieb_robinson_factorial_of_commute hh
    (fun a ha c hc => EvoAux.commute_of_disjoint (hS a ha) (hS c hc))
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hA)
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hB) (EvoAux.commute_of_disjoint hA hB)
    hb hκ hfar t

/-- The same bound with the smaller of `|X|` and `|Y|`, for the case that one support is large. -/
theorem lieb_robinson_factorial_min (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hS : ∀ a ∈ J, SupportedOn (S a) (h a)) (hA : SupportedOn X A) (hB : SupportedOn Y B)
    (hb : ∀ x, ∑ a ∈ J with x ∈ S a, ‖h a‖ ≤ b) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hfar : ∀ k < k₀, pathSum J (fun a => ‖h a‖) S Y k X = 0) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤ 2 * ‖A‖ * ‖B‖ *
      ((min X.card Y.card : ℕ) * ((2 * κ * b * |t|) ^ k₀ / k₀.factorial)) :=
  lieb_robinson_factorial_min_of_commute hh
    (fun a ha c hc => EvoAux.commute_of_disjoint (hS a ha) (hS c hc))
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hA)
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hB) (EvoAux.commute_of_disjoint hA hB)
    hb hκ hfar t

/-- The criterion `pathSum_eq_zero_of_level` for all chains of at most `n` terms. -/
private theorem pathSum_eq_zero_of_level_lt {φ : V → ℤ} {m : ℤ} {r n k : ℕ}
    (hφ : ∀ a ∈ J, h a ≠ 0 → ∀ x ∈ S a, ∀ y ∈ S a, |φ x - φ y| ≤ r)
    (hX : ∀ x ∈ X, φ x ≤ m) (hY : ∀ y ∈ Y, m + n * r < φ y) (hk : k ≤ n) :
    pathSum J (fun a => ‖h a‖) S Y k X = 0 := by
  refine pathSum_eq_zero_of_level (m' := m + n * r + 1)
    (fun a ha h0 => hφ a ha (norm_ne_zero_iff.mp h0)) hX (fun y hy => hY y hy) ?_
  have h1 : (k : ℤ) * r ≤ n * r := by exact_mod_cast Nat.mul_le_mul_right r hk
  linarith

/-- The strength bound `b` is nonnegative as soon as there is a site, so estimates that need its
sign can be made under the factor `|X|`. -/
private theorem card_mul_le_card_mul (hb : ∀ x ∈ X, ∑ a ∈ J with x ∈ S a, ‖h a‖ ≤ b) {u v : ℝ}
    (huv : 0 ≤ b → u ≤ v) : X.card * u ≤ X.card * v := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact mul_le_mul_of_nonneg_left
      (huv ((sum_nonneg fun a _ => norm_nonneg (h a)).trans (hb x hx))) (Nat.cast_nonneg _)

/-- The bound as a tail of the exponential series. -/
theorem lieb_robinson_tail (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hS : ∀ a ∈ J, SupportedOn (S a) (h a)) (hA : SupportedOn X A) (hB : SupportedOn Y B)
    (hb : ∀ x, ∑ a ∈ J with x ∈ S a, ‖h a‖ ≤ b) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hfar : ∀ k < k₀, pathSum J (fun a => ‖h a‖) S Y k X = 0) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤ 2 * ‖A‖ * ‖B‖ *
      (X.card * ∑' k : ℕ, (2 * κ * b * |t|) ^ (k + k₀) / (k + k₀).factorial) :=
  (lieb_robinson_factorial hh hS hA hB hb hκ hfar t).trans <| mul_le_mul_of_nonneg_left
    (card_mul_le_card_mul (fun x _ => hb x) fun hb0 =>
      EvoAux.pow_div_factorial_le_exp_tail (by positivity) k₀) (by positivity)

/-- The tail in the previous bound is at most its first term times an exponential. -/
theorem lieb_robinson_exp (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hS : ∀ a ∈ J, SupportedOn (S a) (h a)) (hA : SupportedOn X A) (hB : SupportedOn Y B)
    (hb : ∀ x, ∑ a ∈ J with x ∈ S a, ‖h a‖ ≤ b) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hfar : ∀ k < k₀, pathSum J (fun a => ‖h a‖) S Y k X = 0) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤ 2 * ‖A‖ * ‖B‖ *
      (X.card * ((2 * κ * b * |t|) ^ k₀ / k₀.factorial * Real.exp (2 * κ * b * |t|))) :=
  (lieb_robinson_tail hh hS hA hB hb hκ hfar t).trans <| mul_le_mul_of_nonneg_left
    (card_mul_le_card_mul (fun x _ => hb x) fun hb0 =>
      EvoAux.exp_tail_le (by positivity) k₀) (by positivity)

/-- **Eq. (525).** The bound with exponential decay at any rate `μ` in the number `k₀` of steps. -/
theorem lieb_robinson_decay (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hS : ∀ a ∈ J, SupportedOn (S a) (h a)) (hA : SupportedOn X A) (hB : SupportedOn Y B)
    (hb : ∀ x, ∑ a ∈ J with x ∈ S a, ‖h a‖ ≤ b) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hk₀ : 1 ≤ k₀) (hfar : ∀ k < k₀, pathSum J (fun a => ‖h a‖) S Y k X = 0) (μ t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤ 2 * ‖A‖ * ‖B‖ *
      (X.card * (Real.exp (-μ * k₀) * (Real.exp (Real.exp μ * (2 * κ * b * |t|)) - 1))) :=
  (lieb_robinson_factorial hh hS hA hB hb hκ hfar t).trans <| mul_le_mul_of_nonneg_left
    (card_mul_le_card_mul (fun x _ => hb x) fun hb0 =>
      EvoAux.pow_div_factorial_le_decay (by positivity) hk₀ μ) (by positivity)

/-- **Eq. (97) with a level function.** If `φ` varies by at most `r` on every nonzero term, `φ ≤ m`
on `X` and `φ > m + n r` on `Y`, a chain from `X` to `Y` has at least `n + 1` terms. -/
theorem lieb_robinson_of_level (hh : ∀ a ∈ J, (h a).IsHermitian)
    (hS : ∀ a ∈ J, SupportedOn (S a) (h a)) (hA : SupportedOn X A) (hB : SupportedOn Y B)
    (hb : ∀ x, ∑ a ∈ J with x ∈ S a, ‖h a‖ ≤ b) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    {φ : V → ℤ} {m : ℤ} {r n : ℕ}
    (hφ : ∀ a ∈ J, h a ≠ 0 → ∀ x ∈ S a, ∀ y ∈ S a, |φ x - φ y| ≤ r)
    (hX : ∀ x ∈ X, φ x ≤ m) (hY : ∀ y ∈ Y, m + n * r < φ y) (t : ℝ) :
    ‖evo (∑ a ∈ J, h a) t A * B - B * evo (∑ a ∈ J, h a) t A‖ ≤
      2 * ‖A‖ * ‖B‖ * (X.card * ((2 * κ * b * |t|) ^ (n + 1) / (n + 1).factorial)) :=
  lieb_robinson_factorial hh hS hA hB hb hκ
    (fun _ hk => pathSum_eq_zero_of_level_lt hφ hX hY (Nat.lt_succ_iff.mp hk)) t

/-! #### Omitting terms -/

variable [DecidableEq I]

/-- **Restriction, finite form.** The first `N` terms of the next series and a remainder. -/
theorem evo_restrict_finite (hJK : J ⊆ K) (hh : ∀ a ∈ K, (h a).IsHermitian)
    (hS : ∀ a ∈ K, SupportedOn (S a) (h a)) (hA : SupportedOn X A) (N : ℕ) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤ ‖A‖ * ∑ c ∈ K \ J, ‖h c‖ *
      (∑ k ∈ range N, (2 * |t|) ^ (k + 1) / (k + 1).factorial *
          pathSum J (fun a => ‖h a‖) S (S c) k X +
        (2 * |t|) ^ (N + 1) / (N + 1).factorial * walkSum J (fun a => ‖h a‖) S N X) :=
  evo_restrict_finite_of_commute hJK hh
    (fun a ha c hc => EvoAux.commute_of_disjoint (hS a (hJK ha)) (hS c hc))
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hA) N t

/-- **Restriction**, Eq. (245). The error of omitting the terms of `K` outside `J` is bounded by
the chains in `J` that lead from `X` to an omitted term. The series converges by
`summable_pathSum_succ`. -/
theorem evo_restrict (hJK : J ⊆ K) (hh : ∀ a ∈ K, (h a).IsHermitian)
    (hS : ∀ a ∈ K, SupportedOn (S a) (h a)) (hA : SupportedOn X A) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤ ‖A‖ * ∑ c ∈ K \ J, ‖h c‖ *
      ∑' k : ℕ, (2 * |t|) ^ (k + 1) / (k + 1).factorial *
        pathSum J (fun a => ‖h a‖) S (S c) k X :=
  evo_restrict_of_commute hJK hh
    (fun a ha c hc => EvoAux.commute_of_disjoint (hS a (hJK ha)) (hS c hc))
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hA) t

/-- **Eq. (245), explicit.** Let `X` and the terms of `J` lie in a region `W` where all terms of
`K` have strength at most `b`. If no chain of fewer than `k₀` terms of `J` leads from `X` to an
omitted term, the error is `‖A‖ |X|` times the tail of the exponential series at `2 κ b |t|` from
`k₀ + 1` on. The omitted terms can have supports of any size, and those that miss `W` can have any
norm. -/
theorem evo_restrict_tail (hJK : J ⊆ K) (hh : ∀ a ∈ K, (h a).IsHermitian)
    (hS : ∀ a ∈ K, SupportedOn (S a) (h a)) (hA : SupportedOn X A)
    (hXW : X ⊆ W) (hW : ∀ a ∈ J, h a ≠ 0 → S a ⊆ W)
    (hb : ∀ x ∈ W, ∑ a ∈ K with x ∈ S a, ‖h a‖ ≤ b)
    (hκ1 : 1 ≤ κ) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hfar : ∀ c ∈ K \ J, h c ≠ 0 → ∀ k < k₀, pathSum J (fun a => ‖h a‖) S (S c) k X = 0) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤ ‖A‖ * (X.card *
      ∑' k : ℕ, (2 * κ * b * |t|) ^ (k + (k₀ + 1)) / (k + (k₀ + 1)).factorial) :=
  evo_restrict_tail_of_commute hJK hh
    (fun a ha c hc => EvoAux.commute_of_disjoint (hS a (hJK ha)) (hS c hc))
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hA) hXW hW hb hκ1 hκ hfar t

/-- The previous bound with the tail estimated by its first term times an exponential. -/
theorem evo_restrict_exp (hJK : J ⊆ K) (hh : ∀ a ∈ K, (h a).IsHermitian)
    (hS : ∀ a ∈ K, SupportedOn (S a) (h a)) (hA : SupportedOn X A)
    (hXW : X ⊆ W) (hW : ∀ a ∈ J, h a ≠ 0 → S a ⊆ W)
    (hb : ∀ x ∈ W, ∑ a ∈ K with x ∈ S a, ‖h a‖ ≤ b)
    (hκ1 : 1 ≤ κ) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hfar : ∀ c ∈ K \ J, h c ≠ 0 → ∀ k < k₀, pathSum J (fun a => ‖h a‖) S (S c) k X = 0) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤ ‖A‖ * (X.card *
      ((2 * κ * b * |t|) ^ (k₀ + 1) / (k₀ + 1).factorial * Real.exp (2 * κ * b * |t|))) :=
  (evo_restrict_tail hJK hh hS hA hXW hW hb hκ1 hκ hfar t).trans <| mul_le_mul_of_nonneg_left
    (card_mul_le_card_mul (fun x hx => hb x (hXW hx)) fun hb0 =>
      EvoAux.exp_tail_le (by positivity) (k₀ + 1)) (norm_nonneg A)

/-- **Eq. (245) with a level function.** If `φ` varies by at most `r` on every nonzero term of `J`,
`φ ≤ m` on `X` and `φ > m + n r` on every omitted term, at least `n + 2` commutators are needed. -/
theorem evo_restrict_of_level (hJK : J ⊆ K) (hh : ∀ a ∈ K, (h a).IsHermitian)
    (hS : ∀ a ∈ K, SupportedOn (S a) (h a)) (hA : SupportedOn X A)
    (hXW : X ⊆ W) (hW : ∀ a ∈ J, h a ≠ 0 → S a ⊆ W)
    (hb : ∀ x ∈ W, ∑ a ∈ K with x ∈ S a, ‖h a‖ ≤ b)
    (hκ1 : 1 ≤ κ) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ) {φ : V → ℤ} {m : ℤ} {r n : ℕ}
    (hφ : ∀ a ∈ J, h a ≠ 0 → ∀ x ∈ S a, ∀ y ∈ S a, |φ x - φ y| ≤ r)
    (hX : ∀ x ∈ X, φ x ≤ m) (hfar : ∀ c ∈ K \ J, h c ≠ 0 → ∀ y ∈ S c, m + n * r < φ y) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤ ‖A‖ * (X.card *
      ((2 * κ * b * |t|) ^ (n + 2) / (n + 2).factorial * Real.exp (2 * κ * b * |t|))) :=
  evo_restrict_exp hJK hh hS hA hXW hW hb hκ1 hκ
    (fun c hc h0 _ hk => pathSum_eq_zero_of_level_lt hφ hX (hfar c hc h0) (Nat.lt_succ_iff.mp hk)) t

/-- **Eq. (245) by crossing terms.** Let `X` and the terms of `J` lie in a region `W`. Only the
omitted terms that touch `W` contribute, each with its norm and the smaller of its size and `|X|`.
The strength bound `b` concerns only the terms of `J`. There is no exponential factor. -/
theorem evo_restrict_crossing (hJK : J ⊆ K) (hh : ∀ a ∈ K, (h a).IsHermitian)
    (hS : ∀ a ∈ K, SupportedOn (S a) (h a)) (hA : SupportedOn X A)
    (hXW : X ⊆ W) (hW : ∀ a ∈ J, h a ≠ 0 → S a ⊆ W)
    (hb : ∀ x, ∑ a ∈ J with x ∈ S a, ‖h a‖ ≤ b) (hκ : ∀ a ∈ J, h a ≠ 0 → (S a).card ≤ κ)
    (hfar : ∀ c ∈ K \ J, h c ≠ 0 → ∀ k < k₀, pathSum J (fun a => ‖h a‖) S (S c) k X = 0) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t A - evo (∑ a ∈ J, h a) t A‖ ≤ 2 * ‖A‖ *
      (∑ c ∈ K \ J with (S c ∩ W).Nonempty, ‖h c‖ * (min X.card (S c).card : ℕ)) *
        (|t| * (2 * κ * b * |t|) ^ k₀ / (k₀ + 1).factorial) :=
  evo_restrict_crossing_of_commute hJK hh
    (fun a ha c hc => EvoAux.commute_of_disjoint (hS a (hJK ha)) (hS c hc))
    (fun a ha => EvoAux.commute_of_disjoint (hS a ha) hA) hXW hW hb hκ hfar t

end Spins

/-! ### The torus -/

namespace EvoAux

variable {L : ℕ}

theorem site_dist_self (x : Site L) : Site.dist x x = 0 := by simp [Site.dist, cyc]

theorem cyc_add_le (a b : ZMod L) : cyc (a + b) ≤ cyc a + cyc b :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

theorem site_dist_triangle (x y z : Site L) :
    Site.dist x z ≤ Site.dist x y + Site.dist y z := by
  have h1 := cyc_add_le (x.1 - y.1) (y.1 - z.1)
  have h2 := cyc_add_le (x.2 - y.2) (y.2 - z.2)
  rw [sub_add_sub_cancel] at h1 h2
  unfold Site.dist
  omega

theorem site_dist_comm (x y : Site L) : Site.dist x y = Site.dist y x := by
  unfold Site.dist cyc
  rw [← neg_sub y.1, ← neg_sub y.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

/-- A set of diameter `r` on the torus has at most `(2 r + 1)²` sites. -/
theorem card_le_of_diamLE {Z : Finset (Site L)} {r : ℕ} (h : DiamLE Z r) :
    Z.card ≤ (2 * r + 1) ^ 2 := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have h1 := card_le_card_of_injOn (s := Z) (t := Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r)
    (fun x => ((x.1 - z.1).valMinAbs, (x.2 - z.2).valMinAbs)) (fun x hx => ?_) ?_
  · refine h1.trans_eq ?_
    rw [card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  · have h2 := h x hx z hz
    unfold Site.dist cyc at h2
    simp only [coe_product, Set.mem_prod, coe_Icc, Set.mem_Icc]
    omega
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq, ZMod.valMinAbs_inj, sub_left_inj] at hxy
    exact Prod.ext hxy.1 hxy.2

end EvoAux

section Torus
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b)
  {X Y W : Finset (Site L)} {A B : Op (Site L) q} {m : ℕ}

/-- **Lieb-Robinson bound on the torus**, for the sum over any set `F` of terms. For `F = univ` the
sum is `H.energy`. If `X` and `Y` have distance more than `m r₀`, the commutator is at most
`2 ‖A‖ ‖B‖ min(|X|, |Y|) x^(m + 1) / (m + 1)!` with `x = 2 (2 r₀ + 1)² b |t|`. -/
theorem Interaction.lieb_robinson (F : Finset (Finset (Site L))) (hA : SupportedOn X A)
    (hB : SupportedOn Y B) (hXY : ∀ x ∈ X, ∀ y ∈ Y, m * r₀ < Site.dist x y) (t : ℝ) :
    ‖evo (∑ Z ∈ F, H.term Z) t A * B - B * evo (∑ Z ∈ F, H.term Z) t A‖ ≤
      2 * ‖A‖ * ‖B‖ * ((min X.card Y.card : ℕ) *
        ((2 * (2 * r₀ + 1) ^ 2 * b * |t|) ^ (m + 1) / (m + 1).factorial)) := by
  have h := lieb_robinson_factorial_min (J := F) (h := H.term) (S := id) (κ := (2 * r₀ + 1) ^ 2)
    (k₀ := m + 1) (fun Z _ => H.hermitian Z) (fun Z _ => H.support Z) hA hB
    (fun x => (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ F))
      fun Z _ _ => norm_nonneg _).trans (H.strength x))
    (fun Z _ h0 => EvoAux.card_le_of_diamLE (H.range Z h0))
    (fun k hk => pathSum_eq_zero_of_dist EvoAux.site_dist_self EvoAux.site_dist_triangle
      (fun Z _ h0 => H.range Z (norm_ne_zero_iff.mp h0)) fun x hx y hy =>
        (Nat.mul_le_mul_right r₀ (Nat.lt_succ_iff.mp hk)).trans_lt (hXY x hx y hy)) t
  push_cast at h ⊢
  exact h

/-- **Eq. (245) on the torus.** If all terms in `G \ F` have distance more than `m r₀` from `X`,
omitting them changes the evolution of `A` by at most `‖A‖ |X| x^(m + 2) / (m + 2)! e^x` with
`x = 2 (2 r₀ + 1)² b |t|`. -/
theorem Interaction.evo_restrict {F G : Finset (Finset (Site L))} (hFG : F ⊆ G)
    (hA : SupportedOn X A)
    (hfar : ∀ Z ∈ G \ F, H.term Z ≠ 0 → ∀ x ∈ X, ∀ z ∈ Z, m * r₀ < Site.dist x z) (t : ℝ) :
    ‖evo (∑ Z ∈ G, H.term Z) t A - evo (∑ Z ∈ F, H.term Z) t A‖ ≤ ‖A‖ * (X.card *
      ((2 * (2 * r₀ + 1) ^ 2 * b * |t|) ^ (m + 2) / (m + 2).factorial *
        Real.exp (2 * (2 * r₀ + 1) ^ 2 * b * |t|))) := by
  have h := evo_restrict_exp (h := H.term) (S := id) (κ := (2 * r₀ + 1) ^ 2) (k₀ := m + 1)
    (W := univ) hFG (fun Z _ => H.hermitian Z) (fun Z _ => H.support Z) hA (subset_univ X)
    (fun Z _ _ => subset_univ _)
    (fun x _ => (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ G))
      fun Z _ _ => norm_nonneg _).trans (H.strength x)) (Nat.one_le_pow _ _ (by omega))
    (fun Z _ h0 => EvoAux.card_le_of_diamLE (H.range Z h0))
    (fun c hc h0 k hk => pathSum_eq_zero_of_dist EvoAux.site_dist_self EvoAux.site_dist_triangle
      (fun Z _ h0 => H.range Z (norm_ne_zero_iff.mp h0)) fun x hx z hz =>
        (Nat.mul_le_mul_right r₀ (Nat.lt_succ_iff.mp hk)).trans_lt (hfar c hc h0 x hx z hz)) t
  push_cast at h ⊢
  exact h

/-- The same for the terms that are not contained in a region `W`, if `W` contains the ball of
radius `(m + 1) r₀` around `X`. -/
theorem Interaction.evo_restrict_region (hA : SupportedOn X A)
    (hW : ∀ x ∈ X, ∀ y, Site.dist x y ≤ (m + 1) * r₀ → y ∈ W) (t : ℝ) :
    ‖evo H.energy t A - evo (∑ Z with Z ⊆ W, H.term Z) t A‖ ≤ ‖A‖ * (X.card *
      ((2 * (2 * r₀ + 1) ^ 2 * b * |t|) ^ (m + 2) / (m + 2).factorial *
        Real.exp (2 * (2 * r₀ + 1) ^ 2 * b * |t|))) := by
  refine H.evo_restrict (filter_subset _ _) hA (fun Z hZ h0 x hx z hz => ?_) t
  obtain ⟨y, hy, hyW⟩ := not_subset.mp (by simpa using hZ : ¬ Z ⊆ W)
  have h1 := EvoAux.site_dist_triangle x z y
  have h2 := H.range Z h0 z hz y hy
  have h3 : (m + 1) * r₀ < Site.dist x y := lt_of_not_ge fun hle => hyW (hW x hx y hle)
  rw [add_mul, one_mul] at h3
  omega

end Torus

end GibbsDepth
