import GibbsDepth.BlockRegisters
import GibbsDepth.ResidualBlocks
import GibbsDepth.IntervalDyson

/-!
# Blocks for sums along chains, and for truncated Dyson series

The dense operators of the thermal gates are sums over paths `x₀ → x 1 → ⋯ → x T` of states. The weight of a
path is a product of transitions between consecutive states, and its operator is a product of letters on the
left and on the right of a middle operator. One circuit prepares the superposition of the paths step by step,
applies the letters under the control of the states, and undoes the preparation.

* `pathWeight`, `pathOp`, `chainSum`: sums over paths, in any algebra. `chainSum_zero` and `chainSum_succ`
  are the recursion in the first step, whose letters are next to the middle operator.
* `hasBlock_chainSum`: **an exact block for a chain sum.** The states are the elements of any finite type,
  and every letter has its own block. The scale is any number that bounds the total weight of the chain,
  which is the chain sum of the scales of the letters (in `ℝ`). `chainSum_le_prod` bounds it by the product
  of the largest row sums. `ChainBlocks.chain_family` is the version with registers of digits, for all
  initial states at once.
* `autSum`, `hasBlock_autSum`: the same for the runs of an automaton, where the letter determines the next
  state. `hasBlock_autSum_of_zero`: letters that vanish need no block.
* `dysonSum S g n deg L R M`: the sum over the words of at most `n` letters with the weights `1 / (S + j + m₁
  + ⋯ + m_j)` of a Dyson series, with an offset `S` of the running sums and a function `g` of the total
  degree. `dysonSum_right` and `dysonSum_left` are the truncated solutions of `X' = X D(s)` and `X' = D(s) X`.
* `hasBlock_dysonSum`: exact blocks of these sums. `dysonWeight_le`: the scale is at most `exp (∑_i β_i ∫₀^τ
  s ^ deg i ds)`.
* `hasBlock_list_prod`: products of many blocks with the same work.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase Blocks

universe u v

/-! ### Sums along chains -/

section Defs
variable {𝕜 A σ : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A] {T : ℕ}

/-- The product of the transitions along the path `x₀ → x 0 → x 1 → ⋯`. -/
def pathWeight (f : Fin T → σ → σ → 𝕜) (x₀ : σ) (x : Fin T → σ) : 𝕜 :=
  ∏ t : Fin T, f t ((Fin.cons x₀ x : Fin (T + 1) → σ) t.castSucc) (x t)

/-- **The operator of a path**: the letters `UL t (x t)` on the left of `M`, the latest one first, and the
letters `UR t (x t)` on the right of `M`, the earliest one first. -/
def pathOp (UL UR : Fin T → σ → A) (M : A) (x : Fin T → σ) : A :=
  (List.ofFn fun t => UL t (x t)).reverse.prod * M * (List.ofFn fun t => UR t (x t)).prod

/-- **Chain sums.** The sum over all paths of `T` states that start at `x₀`. -/
def chainSum [Fintype σ] (UL UR : Fin T → σ → A) (M : A) (f : Fin T → σ → σ → 𝕜) (x₀ : σ) : A :=
  ∑ x : Fin T → σ, pathWeight f x₀ x • pathOp UL UR M x

theorem pathWeight_zero (f : Fin 0 → σ → σ → 𝕜) (x₀ : σ) (x : Fin 0 → σ) : pathWeight f x₀ x = 1 := by
  simp [pathWeight]

theorem pathWeight_cons (f : Fin (T + 1) → σ → σ → 𝕜) (x₀ s : σ) (x : Fin T → σ) :
    pathWeight f x₀ (Fin.cons s x : Fin (T + 1) → σ) = f 0 x₀ s * pathWeight (fun t => f t.succ) s x := by
  rw [pathWeight, Fin.prod_univ_succ]
  rfl

theorem pathOp_cons (UL UR : Fin (T + 1) → σ → A) (M : A) (s : σ) (x : Fin T → σ) :
    pathOp UL UR M (Fin.cons s x : Fin (T + 1) → σ) =
      pathOp (fun t => UL t.succ) (fun t => UR t.succ) (UL 0 s * M * UR 0 s) x := by
  simp only [pathOp, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.reverse_cons, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one, mul_assoc]

theorem sum_paths_succ [Fintype σ] {M : Type*} [AddCommMonoid M] (F : (Fin (T + 1) → σ) → M) :
    ∑ x, F x = ∑ s, ∑ x : Fin T → σ, F (Fin.cons s x : Fin (T + 1) → σ) := by
  rw [← (Fin.consEquiv fun _ => σ).sum_comp, Fintype.sum_prod_type]
  rfl

theorem chainSum_zero [Fintype σ] (UL UR : Fin 0 → σ → A) (M : A) (f : Fin 0 → σ → σ → 𝕜) (x₀ : σ) :
    chainSum UL UR M f x₀ = M := by
  simp [chainSum, pathWeight, pathOp]

/-- **The first step of a chain.** Its letters are next to the middle operator. -/
theorem chainSum_succ [Fintype σ] (UL UR : Fin (T + 1) → σ → A) (M : A) (f : Fin (T + 1) → σ → σ → 𝕜)
    (x₀ : σ) :
    chainSum UL UR M f x₀ = ∑ s, f 0 x₀ s •
      chainSum (fun t => UL t.succ) (fun t => UR t.succ) (UL 0 s * M * UR 0 s) (fun t => f t.succ) s := by
  simp only [chainSum, sum_paths_succ, pathWeight_cons, pathOp_cons, SemigroupAction.mul_smul, smul_sum]

/-- A chain sum depends linearly on the middle operator. -/
theorem chainSum_smul [Fintype σ] (UL UR : Fin T → σ → A) (c : 𝕜) (M : A) (f : Fin T → σ → σ → 𝕜) (x₀ : σ) :
    chainSum UL UR (c • M) f x₀ = c • chainSum UL UR M f x₀ := by
  simp only [chainSum, pathOp, mul_smul_comm, smul_mul_assoc, smul_sum]
  exact sum_congr rfl fun x _ => smul_comm _ _ _

theorem chainSum_middle_sum [Fintype σ] {J : Type*} (s : Finset J) (UL UR : Fin T → σ → A) (M : J → A)
    (f : Fin T → σ → σ → 𝕜) (x₀ : σ) :
    chainSum UL UR (∑ j ∈ s, M j) f x₀ = ∑ j ∈ s, chainSum UL UR (M j) f x₀ := by
  simp only [chainSum, pathOp, mul_sum, sum_mul, smul_sum]
  exact sum_comm

/-- The previous state of a path. -/
theorem cons_castSucc (x₀ : σ) (x : Fin T → σ) (t : Fin T) : (Fin.cons x₀ x : Fin (T + 1) → σ) t.castSucc =
    if _h : (t : ℕ) = 0 then x₀ else x ⟨t - 1, by omega⟩ := by
  obtain ⟨t, ht⟩ := t
  rcases t with _ | t <;> rfl

/-- **Row sums.** If the weights of every step have the sum at most `r t` for every state, then the total
weight of the chain is at most the product of these numbers. -/
theorem chainSum_le_prod [Fintype σ] {βL βR : Fin T → σ → ℝ} {βM : ℝ} {g : Fin T → σ → σ → ℝ}
    (hg : ∀ t y x, 0 ≤ g t y x)
    (hL : ∀ t x, 0 ≤ βL t x) (hR : ∀ t x, 0 ≤ βR t x) (hM : 0 ≤ βM) {r : Fin T → ℝ}
    (hr : ∀ t y, ∑ x, g t y x * (βL t x * βR t x) ≤ r t) (x₀ : σ) : chainSum βL βR βM g x₀ ≤ βM * ∏ t, r t :=
        by
  induction T generalizing βM x₀ with
  | zero => rw [chainSum_zero, Finset.prod_of_isEmpty, mul_one]
  | succ T ih =>
    have hr0 (t : Fin (T + 1)) : 0 ≤ r t := (sum_nonneg fun x _ => mul_nonneg (hg t x₀ x)
      (mul_nonneg (hL t x) (hR t x))).trans (hr t x₀)
    have h0 : 0 ≤ βM * ∏ t : Fin T, r t.succ := mul_nonneg hM (prod_nonneg fun t _ => hr0 _)
    rw [chainSum_succ, Fin.prod_univ_succ]
    calc _ ≤ ∑ s, g 0 x₀ s * (βL 0 s * βM * βR 0 s * ∏ t : Fin T, r t.succ) := sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (ih (fun t => hg t.succ) (fun t => hL t.succ) (fun t => hR t.succ)
            (mul_nonneg (mul_nonneg (hL 0 s) hM) (hR 0 s)) (fun t => hr t.succ) s) (hg 0 x₀ s)
      _ = (βM * ∏ t : Fin T, r t.succ) * ∑ s, g 0 x₀ s * (βL 0 s * βR 0 s) := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      _ ≤ (βM * ∏ t : Fin T, r t.succ) * r 0 := mul_le_mul_of_nonneg_left (hr 0 x₀) h0
      _ = _ := by ring

end Defs

namespace ChainBlocks

/-! ### The sum over the paths of a register -/

section PathSum
variable {V : Type*} [Fintype V] [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q] {q : ℕ} [NeZero q]
  {d w : ℕ} {α ε : ℝ}

/-- The registers of the later steps come after the register of the first step. -/
def shiftReg (B Q : Type*) (T : ℕ) : B ⊕ (Fin (T + 1) × Q) ↪ (B ⊕ Q) ⊕ (Fin T × Q) where
  toFun := Sum.elim (fun b => Sum.inl (Sum.inl b)) fun p =>
    Fin.cases (motive := fun _ => (B ⊕ Q) ⊕ (Fin T × Q)) (Sum.inl (Sum.inr p.2)) (fun t => Sum.inr (t, p.2))
        p.1
  inj' := by
    refine Function.LeftInverse.injective (g := Sum.elim (Sum.elim Sum.inl fun i => Sum.inr (0, i)) fun p =>
      Sum.inr (p.1.succ, p.2)) fun x => ?_
    rcases x with b | ⟨t, i⟩
    · rfl
    · induction t using Fin.cases <;> rfl

omit [Fintype Q] [DecidableEq Q] [NeZero q] in
theorem elim_shiftReg {B : Type*} {T : ℕ} (b : Word B q) (y : Word Q q) (x : Fin T → Word Q q) :
    (fun z => (Sum.elim (Sum.elim b y) fun p => x p.1 p.2 : Word ((B ⊕ Q) ⊕ (Fin T × Q)) q)
        (shiftReg B Q T z)) =
      Sum.elim b fun p => (Fin.cons y x : Fin (T + 1) → Word Q q) p.1 p.2 := by
  funext z
  rcases z with b | ⟨t, i⟩
  · rfl
  · induction t using Fin.cases <;> rfl

/-- **Sums over the paths of a register of states.** The registers `Fin T × Q` hold a path of `T` states. For
every state the coefficients of the next step have the absolute sum at most one. The first state is chosen by
a few of the outer registers. -/
theorem path_sum (hq : 2 ≤ q) {T : ℕ} : ∀ {B : Type u} [Fintype B] [DecidableEq B] {Q₀ : Type} [Fintype Q₀]
    [DecidableEq Q₀], Fintype.card Q₀ ≤ Fintype.card Q → ∀ (e : Q₀ ↪ B) (ξ : Word Q₀ q → Word Q q)
    {c : Fin T → Word Q q → Word Q q → ℂ}, (∀ t y, ∑ x, ‖c t y x‖ ≤ 1) →
        ∀ {A : Word (B ⊕ (Fin T × Q)) q → Op V q},
    HasFamily d w α ε A →
    HasFamily (d + T * (2 * synthDepth q (2 * Fintype.card Q + 2))) (w + T * (Fintype.card Q + 2)) α ε
      fun b : Word B q => ∑ x : Fin T → Word Q q, pathWeight c (ξ fun i => b (e i)) x •
        A (Sum.elim b fun p => x p.1 p.2) := by
  induction T with
  | zero =>
    intro B _ _ Q₀ _ _ _ e ξ c _ A h
    let g : B ⊕ (Fin 0 × Q) ↪ B := ⟨Sum.elim id fun p => p.1.elim0, by
      rintro (b | ⟨t, i⟩) (b' | ⟨t', i'⟩) h
      · exact congrArg Sum.inl h
      · exact t'.elim0
      · exact t.elim0
      · exact t.elim0⟩
    refine (h.reindex g).of_eq (by omega) (by omega) rfl le_rfl fun b => ?_
    rw [Fintype.sum_unique, pathWeight_zero, one_smul]
    congr 1
    funext x
    rcases x with x | ⟨t, i⟩
    · rfl
    · exact t.elim0
  | succ T ih =>
    intro B _ _ Q₀ _ _ hQ e ξ c hc A h
    -- the later steps, for a given first state
    have h1 := ih (B := B ⊕ Q) le_rfl (Function.Embedding.inr : Q ↪ B ⊕ Q) id (c := fun t => c t.succ)
      (fun t => hc t.succ) (h.reindex (shiftReg B Q T))
    -- the first step
    have h2 := h1.sum_register hq e (c := fun b y => c 0 (ξ b) y) one_pos fun b => hc 0 (ξ b)
    have h3 : synthDepth q (Fintype.card Q₀ + (Fintype.card Q + 2)) ≤ synthDepth q (2 * Fintype.card Q + 2) :=
      synthDepth_mono (by omega)
    refine h2.of_eq ?_ (by rw [Nat.add_one_mul T]; omega) (one_mul α) le_rfl fun b => ?_
    · rw [Nat.add_one_mul T]; omega
    · rw [sum_paths_succ]
      refine sum_congr rfl fun y _ => ?_
      rw [smul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [pathWeight_cons, SemigroupAction.mul_smul, ← elim_shiftReg]
      rfl

omit [NeZero q] in
/-- The operator of a path as one operator on the spins and on the registers of the path. -/
theorem choice_pathOp {T : ℕ} (UL UR : Fin T → Word Q q → Op V q) (M : Op V q) :
    choice (fun z : Word (Fin T × Q) q => pathOp UL UR M fun t i => z (t, i)) =
      ((List.ofFn fun t => choice fun z : Word (Fin T × Q) q => UL t fun i => z (t, i)).reverse ++
        (choice fun _ => M) :: List.ofFn fun t => choice fun z : Word (Fin T × Q) q => UR t fun i => z
            (t, i)).prod := by
  have e : (fun z : Word (Fin T × Q) q => pathOp UL UR M fun t i => z (t, i)) =
      ((List.ofFn fun t => fun z : Word (Fin T × Q) q => UL t fun i => z (t, i)).reverse ++
        (fun _ => M) :: List.ofFn fun t => fun z : Word (Fin T × Q) q => UR t fun i => z (t, i)).prod := by
    funext z
    have h1 := map_list_prod (Pi.evalMonoidHom (fun _ : Word (Fin T × Q) q => Op V q) z)
      ((List.ofFn fun t => fun z : Word (Fin T × Q) q => UL t fun i => z (t, i)).reverse ++
        (fun _ => M) :: List.ofFn fun t => fun z : Word (Fin T × Q) q => UR t fun i => z (t, i))
    refine Eq.trans ?_ h1.symm
    rw [List.map_append, List.map_reverse, List.map_cons, List.map_ofFn, List.map_ofFn, List.prod_append,
        List.prod_cons,
      pathOp, mul_assoc]
    rfl
  rw [e, ← choiceHom_apply, map_list_prod, List.map_append, List.map_reverse, List.map_cons, List.map_ofFn,
      List.map_ofFn]
  rfl

/-- The depth of a chain of `T` steps with states of `b` digits, for letters of depth `d` with `w` work
spins. -/
def chainDepth (q T b d w : ℕ) : ℕ := (2 * T + 1) * d +
  2 * (2 * T + 1) * (2 * (w + Nat.clog 2 (2 * T + 1)) ^ 2 + 2) + T * (2 * synthDepth q (2 * b + 2))

/-- The work of a chain. -/
def chainWork (T b w : ℕ) : ℕ := w + Nat.clog 2 (2 * T + 1) + T * (b + 2)

/-- **Chains with a register for every state.** The letters are families over the register of one state, and
the coefficients of every step have the absolute sum at most one. The initial state is chosen by outer
registers. -/
theorem chain_family (hq : 2 ≤ q) {T : ℕ} {B : Type u} [Fintype B] [DecidableEq B] {Q₀ : Type} [Fintype Q₀]
    [DecidableEq Q₀] (hQ : Fintype.card Q₀ ≤ Fintype.card Q) (e : Q₀ ↪ B) (ξ : Word Q₀ q → Word Q q)
    {UL UR : Fin T → Word Q q → Op V q} {M : Op V q} (hL : ∀ t, HasBlock d w 1 (choice (UL t)))
    (hR : ∀ t, HasBlock d w 1 (choice (UR t))) (hM : HasBlock d w 1 M) {c : Fin T → Word Q q → Word Q q → ℂ}
    (hc : ∀ t y, ∑ x, ‖c t y x‖ ≤ 1) :
    HasFamily (chainDepth q T (Fintype.card Q) d w) (chainWork T (Fintype.card Q) w) 1 0
      fun b : Word B q => chainSum UL UR M c (ξ fun i => b (e i)) := by
  set l := (List.ofFn fun t => choice fun z : Word (Fin T × Q) q => UL t fun i => z (t, i)).reverse ++
    (choice fun _ => M) :: List.ofFn fun t => choice fun z : Word (Fin T × Q) q => UR t fun i => z (t, i)
        with hl
  have hreg (t : Fin T) {U : Word Q q → Op V q} (hU : HasBlock d w 1 (choice U)) :
      HasBlock d w 1 (choice fun z : Word (Fin T × Q) q => U fun i => z (t, i)) := by
    have h := hU.extend ((Function.Embedding.refl V).sumMap
        (⟨fun i => (t, i), fun i j h => (Prod.ext_iff.mp h).2⟩ :
      Q ↪ Fin T × Q))
    rwa [← choice_comp] at h
  have h1 : ∀ U ∈ l, HasBlock d w 1 U := fun U hU => by
    rcases List.mem_append.mp hU with hU | hU
    · obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).mp (List.mem_reverse.mp hU)
      exact hreg t (hL t)
    · rcases List.mem_cons.mp hU with rfl | hU
      · rw [choice_const]
        exact hM.extend _
      · obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).mp hU
        exact hreg t (hR t)
  have h2 := HasBlock.list_prod_log hq (l := l) (B := id) (D := fun _ => d) (β := fun _ => 1) h1
  have hlen : l.length = 2 * T + 1 := by
    simp only [hl, List.length_append, List.length_reverse, List.length_ofFn, List.length_cons]
    omega
  rw [List.map_id, ← choice_pathOp] at h2
  simp only [List.map_const', List.prod_replicate, one_pow, List.sum_replicate, smul_eq_mul, hlen] at h2
  exact (path_sum hq hQ e ξ hc
      (h2.hasFamily.reindex (Function.Embedding.inr : Fin T × Q ↪ B ⊕ (Fin T × Q)))).of_eq
    (le_of_eq (by rw [chainDepth])) (le_of_eq (by rw [chainWork])) rfl le_rfl fun b => rfl

end PathSum

/-! ### Potentials -/

section Potentials
variable {σ : Type*} [Fintype σ]

/-- The total weights of the remaining steps of a chain. -/
theorem exists_potential {T : ℕ} (g : Fin T → σ → σ → ℝ) (hg : ∀ t y x, 0 ≤ g t y x) :
    ∃ φ : Fin (T + 1) → σ → ℝ, (∀ t y, 0 ≤ φ t y) ∧ (∀ t y, ∑ x, g t y x * φ t.succ x = φ t.castSucc y) ∧
      (∀ y, φ (Fin.last T) y = 1) ∧ ∀ y, φ 0 y = ∑ x, pathWeight g y x := by
  induction T with
  | zero => exact ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun t => t.elim0, fun _ => rfl, fun y => by simp
              [pathWeight]⟩
  | succ T ih =>
    obtain ⟨φ, h1, h2, h3, h4⟩ := ih (fun t => g t.succ) fun t => hg t.succ
    refine ⟨Fin.cons (fun y => ∑ x, g 0 y x * φ 0 x) φ, fun t => ?_, fun t => ?_, fun y => ?_, fun y => ?_⟩
    · refine Fin.cases (fun y => ?_) (fun t y => ?_) t
      · exact sum_nonneg fun x _ => mul_nonneg (hg _ _ _) (h1 _ _)
      · exact h1 t y
    · refine Fin.cases (fun y => rfl) (fun t y => ?_) t
      exact h2 t y
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact h3 y
    · rw [Fin.cons_zero, sum_paths_succ]
      refine sum_congr rfl fun x _ => ?_
      rw [h4, mul_sum]
      exact sum_congr rfl fun x' _ => (pathWeight_cons g y x x').symm

omit [Fintype σ] in
/-- **The change of the weights by a potential.** -/
theorem pathWeight_potential {T : ℕ} (f : Fin T → σ → σ → ℂ) (φ : Fin (T + 1) → σ → ℝ)
    (h : ∀ t y x, φ t.castSucc y = 0 → f t y x * φ t.succ x = 0) (x₀ : σ) (x : Fin T → σ) :
    (φ 0 x₀ : ℂ) * pathWeight (fun t y s => f t y s * φ t.succ s / φ t.castSucc y) x₀ x =
      pathWeight f x₀ x * φ (Fin.last T) ((Fin.cons x₀ x : Fin (T + 1) → σ) (Fin.last T)) := by
  induction T generalizing x₀ with
  | zero =>
    rw [pathWeight_zero, pathWeight_zero, mul_one, one_mul]
    rfl
  | succ T ih =>
    obtain ⟨s, x, rfl⟩ : ∃ s x', x = (Fin.cons s x' : Fin (T + 1) → σ) :=
        ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    have h1 := ih (fun t => f t.succ) (fun t => φ t.succ) (fun t => h t.succ) s x
    rw [pathWeight_cons, pathWeight_cons]
    have e : (Fin.cons x₀ (Fin.cons s x : Fin (T + 1) → σ) : Fin (T + 2) → σ) (Fin.last (T + 1)) =
        (Fin.cons s x : Fin (T + 1) → σ) (Fin.last T) := rfl
    rw [e, mul_assoc, ← Fin.succ_last, ← h1]
    by_cases h0 : φ (0 : Fin (T + 1)).castSucc x₀ = 0
    · have h2 := h 0 x₀ s h0
      have h3 : φ 0 x₀ = 0 := h0
      rw [h3, Complex.ofReal_zero, zero_mul, ← mul_assoc]
      refine (mul_eq_zero_of_left h2 _).symm
    · have h3 : (φ 0 x₀ : ℂ) ≠ 0 := by exact_mod_cast h0
      change (φ 0 x₀ : ℂ) * (f 0 x₀ s * φ (Fin.succ 0) s / φ 0 x₀ * _) = f 0 x₀ s * (φ (Fin.succ 0) s * _)
      field_simp
      rfl

omit [Fintype σ] in
/-- The transition weights of two factors. -/
theorem pathWeight_mul {𝕜 : Type*} [CommSemiring 𝕜] {T : ℕ} (f : Fin T → σ → σ → 𝕜) (g : Fin T → σ → 𝕜)
    (x₀ : σ)
    (x : Fin T → σ) : pathWeight (fun t y s => f t y s * g t s) x₀ x = pathWeight f x₀ x * ∏ t, g t (x t) :=
        by
  rw [pathWeight, prod_mul_distrib, pathWeight]

omit [Fintype σ] in
theorem pathOp_smul {𝕜 A : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A] {T : ℕ} (βL βR : Fin T → σ → 𝕜)
    (βM : 𝕜)
    (UL UR : Fin T → σ → A) (M : A) (x : Fin T → σ) :
    pathOp (fun t s => βL t s • UL t s) (fun t s => βR t s • UR t s) (βM • M) x =
      (βM * ∏ t, βL t (x t) * βR t (x t)) • pathOp UL UR M x := by
  have h1 (n : ℕ) (β : Fin n → 𝕜) (U : Fin n → A) :
      (List.ofFn fun t => β t • U t).prod = (∏ t, β t) • (List.ofFn U).prod := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, ih, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons,
          smul_mul_smul_comm]
  have h2 (n : ℕ) (β : Fin n → 𝕜) (U : Fin n → A) :
      (List.ofFn fun t => β t • U t).reverse.prod = (∏ t, β t) • (List.ofFn U).reverse.prod := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, List.reverse_cons, List.prod_append, ih, Fin.prod_univ_succ, List.ofFn_succ,
          List.reverse_cons,
        List.prod_append, List.prod_singleton, List.prod_singleton, smul_mul_smul_comm, mul_comm (β 0)]
  rw [pathOp, h1, h2, smul_mul_smul_comm, smul_mul_smul_comm, prod_mul_distrib, pathOp]
  congr 1
  ring

end Potentials

/-! ### States of any finite type -/

section Extension
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Type*} [Fintype σ] {q : ℕ} [NeZero q] {T d w : ℕ}

omit [Fintype σ] in
/-- The transitions on the words that code the states. -/
def extCoef {W : Type*} (ι : σ ↪ W) (c : Fin T → σ → σ → ℂ) (t : Fin T) (y x : W) : ℂ :=
  Function.extend ι (fun s => Function.extend ι (c t s) 0) 0 y x

omit [Fintype σ] in
theorem extCoef_apply {W : Type*} (ι : σ ↪ W) (c : Fin T → σ → σ → ℂ) (t : Fin T) (s s' : σ) :
    extCoef ι c t (ι s) (ι s') = c t s s' := by
  rw [extCoef, ι.injective.extend_apply, ι.injective.extend_apply]

omit [Fintype σ] in
theorem extCoef_eq_zero {W : Type*} (ι : σ ↪ W) (c : Fin T → σ → σ → ℂ) (t : Fin T) (y : W) {x : W}
    (hx : ¬ ∃ s, ι s = x) : extCoef ι c t y x = 0 := by
  rw [extCoef]
  by_cases hy : ∃ s, ι s = y
  · obtain ⟨s, rfl⟩ := hy
    rw [ι.injective.extend_apply, Function.extend_apply' _ _ _ hx, Pi.zero_apply]
  · rw [Function.extend_apply' _ _ _ hy, Pi.zero_apply, Pi.zero_apply]

theorem sum_norm_extCoef_le {W : Type*} [Fintype W] (ι : σ ↪ W) {c : Fin T → σ → σ → ℂ}
    (hc : ∀ t y, ∑ x, ‖c t y x‖ ≤ 1) (t : Fin T) (y : W) : ∑ x, ‖extCoef ι c t y x‖ ≤ 1 := by
  by_cases hy : ∃ s, ι s = y
  · obtain ⟨s, rfl⟩ := hy
    refine le_trans (le_of_eq ?_) (hc t s)
    refine (Fintype.sum_of_injective ι ι.injective _ _ (fun x hx => ?_) fun s' => ?_).symm
    · rw [extCoef_eq_zero ι c t _ hx, norm_zero]
    · rw [extCoef_apply]
  · refine (sum_eq_zero fun x _ => ?_).trans_le zero_le_one
    rw [extCoef, Function.extend_apply' _ _ _ hy, Pi.zero_apply, Pi.zero_apply, norm_zero]

theorem chainSum_ext {W : Type*} [Fintype W] {A : Type*} [Semiring A] [Algebra ℂ A] (ι : σ ↪ W)
    (UL UR : Fin T → σ → A)
    (M : A) (c : Fin T → σ → σ → ℂ) (x₀ : σ) :
    chainSum (fun t => Function.extend ι (UL t) 1) (fun t => Function.extend ι (UR t) 1) M (extCoef ι c)
        (ι x₀) =
      chainSum UL UR M c x₀ := by
  have hinj : Function.Injective fun (x : Fin T → σ) t => ι (x t) := fun x y h =>
    funext fun t => ι.injective (congrFun h t)
  refine (Fintype.sum_of_injective _ hinj _ _ (fun x hx => ?_) fun x => ?_).symm
  · obtain ⟨t, ht⟩ : ∃ t, ¬ ∃ s, ι s = x t := by
      by_contra h
      push Not at h
      choose y hy using h
      exact hx ⟨y, funext hy⟩
    have : pathWeight (extCoef ι c) (ι x₀) x = 0 := prod_eq_zero (mem_univ t) (extCoef_eq_zero ι c t _ ht)
    rw [this, zero_smul]
  · congr 1
    · refine prod_congr rfl fun t _ => ?_
      rw [show (Fin.cons (ι x₀) (fun t => ι (x t)) : Fin (T + 1) → W) t.castSucc =
        ι ((Fin.cons x₀ x : Fin (T + 1) → σ) t.castSucc) from ?_, extCoef_apply]
      obtain ⟨t, ht⟩ := t
      rcases t with _ | t <;> rfl
    · simp only [pathOp, ι.injective.extend_apply]

end Extension

end ChainBlocks

section Blocks
open ChainBlocks
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- Zero has a block at every scale. -/
theorem HasBlock.zero (hq : 2 ≤ q) {α : ℝ} (hα : 0 < α) : HasBlock (synthDepth q 1) 1 α (0 : Op V q) := by
  have h := HasBlock.of_norm_le (V := V) (q := q) hq (Z := ∅) (A := 0) (supportedOn_zero ∅) hα
    (by rw [norm_zero]; exact hα.le)
  simpa using h

/-- **Blocks of chain sums, exact costs.** The states are the elements of a finite type `σ`, which is coded
by words of `b` digits, and every letter has its own block. The scale is any number that bounds the total
weight, which is the chain sum of the scales. -/
theorem HasBlock.chainSum_of_embedding (hq : 2 ≤ q) {σ : Type*} [Fintype σ] {T b d w : ℕ}
    (ι : σ ↪ Word (Fin b) q)
    {UL UR : Fin T → σ → Op V q} {M : Op V q} {βL βR : Fin T → σ → ℝ} {βM : ℝ}
    (hL : ∀ t x, HasBlock d w (βL t x) (UL t x)) (hR : ∀ t x, HasBlock d w (βR t x) (UR t x))
    (hM : HasBlock d w βM M) (f : Fin T → σ → σ → ℂ) (x₀ : σ) {α : ℝ} (hα : 0 < α)
    (h : chainSum βL βR βM (fun t y x => ‖f t y x‖) x₀ ≤ α) :
    HasBlock (chainDepth q T b (q ^ b * d * ((Fintype.card V + w + 1) * synthDepth q (b + 2)) + d) w +
        synthDepth q 1 + 1)
      (chainWork T b w + 1) α (chainSum UL UR M f x₀) := by
  set g : Fin T → σ → ℝ := fun t s => βL t s * βR t s with hg
  have hg0 (t : Fin T) (s : σ) : 0 < g t s := mul_pos (hL t s).pos (hR t s).pos
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_potential (fun t y s => ‖f t y s‖ * g t s) fun t y s =>
    mul_nonneg (norm_nonneg _) (hg0 t s).le
  -- the normalized letters and transitions
  let nL : Fin T → σ → Op V q := fun t s => (βL t s : ℂ)⁻¹ • UL t s
  let nR : Fin T → σ → Op V q := fun t s => (βR t s : ℂ)⁻¹ • UR t s
  let nM : Op V q := (βM : ℂ)⁻¹ • M
  let c : Fin T → σ → σ → ℂ := fun t y s => f t y s * (g t s : ℂ) * φ t.succ s / φ t.castSucc y
  have hn (t : Fin T) (y s : σ) : ‖f t y s * (g t s : ℂ) * φ t.succ s‖ = ‖f t y s‖ * g t s * φ t.succ s := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hg0 t s).le,
      Real.norm_of_nonneg (h1 _ _)]
  have hc (t : Fin T) (y : σ) : ∑ s, ‖c t y s‖ ≤ 1 := by
    simp only [c, norm_div, hn, Complex.norm_real, Real.norm_of_nonneg (h1 _ y)]
    rw [← sum_div, h2]
    exact div_self_le_one _
  have hc' (t : Fin T) (y s : σ) (h0 : φ t.castSucc y = 0) : f t y s * (g t s : ℂ) * φ t.succ s = 0 := by
    rw [← h2, sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (mul_nonneg (norm_nonneg _) (hg0 t s).le)
        (h1 _ _)] at h0
    rw [← norm_eq_zero, hn]
    exact h0 s (mem_univ s)
  have hsum : chainSum UL UR M f x₀ = ((βM * φ 0 x₀ : ℝ) : ℂ) • chainSum nL nR nM c x₀ := by
    have e1 (t : Fin T) (s : σ) : UL t s = (βL t s : ℂ) • nL t s := by
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast (hL t s).pos.ne'), one_smul]
    have e2 (t : Fin T) (s : σ) : UR t s = (βR t s : ℂ) • nR t s := by
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast (hR t s).pos.ne'), one_smul]
    have e3 : M = (βM : ℂ) • nM := by
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hM.pos.ne'), one_smul]
    have e4 (x : Fin T → σ) : pathOp UL UR M x = ((βM : ℂ) * ∏ t, (g t (x t) : ℂ)) • pathOp nL nR nM x := by
      have := pathOp_smul (fun t s => (βL t s : ℂ)) (fun t s => (βR t s : ℂ)) (βM : ℂ) nL nR nM x
      simp only [← e1, ← e2, ← e3] at this
      rw [this]
      simp only [hg, Complex.ofReal_mul]
    rw [chainSum, chainSum, smul_sum]
    refine sum_congr rfl fun x _ => ?_
    have h5 := pathWeight_potential (fun t y s => f t y s * (g t s : ℂ)) φ hc' x₀ x
    rw [h3, Complex.ofReal_one, mul_one, pathWeight_mul f (fun t s => (g t s : ℂ))] at h5
    rw [e4, smul_smul, smul_smul, Complex.ofReal_mul, mul_assoc (βM : ℂ), h5]
    congr 1
    ring
  have hweight : βM * φ 0 x₀ ≤ α := by
    refine le_trans (le_of_eq ?_) h
    have e4 (x : Fin T → σ) : pathOp βL βR βM x = βM * ∏ t, g t (x t) := by
      have := pathOp_smul βL βR βM (fun (_ : Fin T) (_ : σ) => (1 : ℝ)) (fun _ _ => 1) 1 x
      simp only [smul_eq_mul, mul_one] at this
      rw [this, pathOp]
      simp [hg]
    rw [h4, chainSum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [e4, pathWeight_mul (fun t y s => ‖f t y s‖) g, smul_eq_mul]
    ring
  rcases (h1 0 x₀).eq_or_lt with h0 | h0
  · rw [hsum, ← h0, mul_zero, Complex.ofReal_zero, zero_smul]
    exact (HasBlock.zero hq hα).mono (by omega) (by rw [chainWork]; omega)
  -- the chain on the register
  have hext {U : σ → Op V q} (hU : ∀ s, HasBlock d w 1 (U s)) :
      HasBlock (q ^ b * d * ((Fintype.card V + w + 1) * synthDepth q (b + 2)) + d) w 1
        (GibbsDepth.choice (Function.extend ι U (1 : Word (Fin b) q → Op V q))) := by
    have := HasBlock.choice (A := Function.extend ι U (1 : Word (Fin b) q → Op V q)) (D := fun _ => d)
        (w := w) one_pos
      fun a => by
        by_cases ha : ∃ s, ι s = a
        · obtain ⟨s, rfl⟩ := ha
          rw [ι.injective.extend_apply]
          exact hU s
        · rw [Function.extend_apply' _ _ _ ha, Pi.one_apply]
          exact HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
    refine this.mono (le_trans (le_of_eq ?_) (Nat.le_add_right _ _)) le_rfl
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  have h5 := chain_family (B := Fin 0) (Q₀ := Fin 0) (Q := Fin b) hq (by simp) (Function.Embedding.refl _)
      (fun _ => ι x₀)
    (fun t => hext (U := nL t) fun s => (hL t s).to_unit)
        (fun t => hext (U := nR t) fun s => (hR t s).to_unit)
    (hM.to_unit.mono (Nat.le_add_left _ _) le_rfl) (sum_norm_extCoef_le ι hc)
  obtain ⟨S, h6, h7⟩ := h5.of_isEmpty fun x => x.elim0
  rw [mul_zero] at h7
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp h7), chainSum_ext, Fintype.card_fin] at h6
  have h8 := (h6.smul_pos (mul_pos hM.pos h0))
  rw [mul_one, ← hsum] at h8
  exact (h8.mono_scale hq hweight).mono (by omega) le_rfl

/-- **Blocks of chain sums.** The states are the elements of any finite type `σ`, and every letter has its
own block. The scale is any number that bounds the total weight, which is the chain sum of the scales. The
depth is polynomial in the number of the steps and of the states. Every step has its own register of `C log
#σ` blank spins, and the letters use the same `w` blank spins. -/
theorem hasBlock_chainSum (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type u} [Fintype V]
    [DecidableEq V]
    {σ : Type v} [Fintype σ] {T d w : ℕ} {UL UR : Fin T → σ → Op V q} {M : Op V q} {βL βR : Fin T → σ → ℝ}
    {βM : ℝ}, (∀ t x, HasBlock d w (βL t x) (UL t x)) → (∀ t x, HasBlock d w (βR t x) (UR t x)) → HasBlock d w
        βM M →
    ∀ (f : Fin T → σ → σ → ℂ) (x₀ : σ) (α : ℝ), 0 < α → chainSum βL βR βM (fun t y x => ‖f t y x‖) x₀ ≤ α →
    HasBlock (C * (Fintype.card V + Fintype.card σ + T + d + w + 1) ^ K)
      (w + C * (T + 1) * indexSize (Fintype.card σ)) α (chainSum UL UR M f x₀) := by
  -- the parameters are `(v, n, T, d, w)`
  let s : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2
  have key : PolyBound s fun p => chainDepth q p.2.2.1 (indexSize p.2.1)
      (q ^ indexSize p.2.1 * p.2.2.2.1 * ((p.1 + p.2.2.2.2 + 1) * synthDepth q (indexSize p.2.1 + 2)) +
          p.2.2.2.1)
        p.2.2.2.2 + synthDepth q 1 + 1 := by
    have hv : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have hn : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have hT : PolyBound s fun p => p.2.2.1 := .of_le fun p => by simp only [s]; omega
    have hd : PolyBound s fun p => p.2.2.2.1 := .of_le fun p => by simp only [s]; omega
    have hw : PolyBound s fun p => p.2.2.2.2 := .of_le fun p => by simp only [s]; omega
    have h1 : PolyBound s fun p => q ^ indexSize p.2.1 := (hn.synthDepth q 0).mono fun p => by
      rw [add_zero, synthDepth]
      exact Nat.pow_le_pow_left (by nlinarith) _
    have h2 : PolyBound s fun p => 2 * p.2.2.1 + 1 := ((PolyBound.const 2).mul hT).add (.const 1)
    have h3 : PolyBound s fun p => Nat.clog 2 (2 * p.2.2.1 + 1) := h2.mono fun p =>
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have h4 : PolyBound s fun p => synthDepth q (2 * indexSize p.2.1 + 2) := ((hn.synthDepth q 1).pow 2).mono
        fun p => by
      rw [synthDepth, synthDepth, ← pow_mul]
      exact le_of_eq (congrArg _ (by ring))
    exact (((h2.mul (((h1.mul hd).mul (((hv.add hw).add (.const 1)).mul (hn.synthDepth q 2))).add hd)).add
      (((PolyBound.const 2).mul h2).mul (((PolyBound.const 2).mul ((hw.add h3).pow 2)).add (.const 2)))).add
        (hT.mul ((PolyBound.const 2).mul h4))).add (.const (synthDepth q 1)) |>.add (.const 1)
  obtain ⟨C, K, key⟩ := key
  refine ⟨max C 5, K, fun {V} _ _ {σ} _ {T d w} UL UR M βL βR βM hL hR hM f x₀ α hα h => ?_⟩
  obtain ⟨ι⟩ : Nonempty (σ ↪ Word (Fin (indexSize (Fintype.card σ))) q) :=
      Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact ((Nat.le_add_right _ 2).trans (indexSize_spec _)).trans (Nat.pow_le_pow_left hq _))
  refine (HasBlock.chainSum_of_embedding hq ι hL hR hM f x₀ hα h).mono ?_ ?_
  · exact (key (Fintype.card V, Fintype.card σ, T, d, w)).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · have h1 : Nat.clog 2 (2 * T + 1) ≤ 2 * T + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have h2 : 1 ≤ indexSize (Fintype.card σ) := Nat.clog_pos (by norm_num) (by omega)
    calc chainWork T (indexSize (Fintype.card σ)) w + 1
        ≤ w + 5 * (T + 1) * indexSize (Fintype.card σ) := by
          rw [chainWork]
          nlinarith [Nat.mul_le_mul_left (T + 1) h2]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))) _

end Blocks

/-! ### Automata -/

section Automaton
variable {𝕜 A Y Λ : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A] [Fintype Λ]

/-- **Sums over the runs of an automaton.** In the state `y` the letter `x` has the weight `g y x` and leads
to the state `δ y x`. The first letters are next to the middle operator. -/
def autSum (UL UR : Λ → A) (g : Y → Λ → 𝕜) (δ : Y → Λ → Y) : ℕ → Y → A → A
  | 0, _, M => M
  | T + 1, y, M => ∑ x, g y x • autSum UL UR g δ T (δ y x) (UL x * M * UR x)

/-- An automaton as a chain. The states of the chain contain the last letter. -/
theorem chainSum_automaton [Fintype Y] [DecidableEq Y] (UL UR : Λ → A) (g : Y → Λ → 𝕜) (δ : Y → Λ → Y) (T : ℕ)
    (y : Y)
    (o : Option Λ) (M : A) :
    chainSum (T := T) (fun _ p => p.2.elim 1 UL) (fun _ p => p.2.elim 1 UR) M
      (fun _ (p p' : Y × Option Λ) => p'.2.elim 0 fun x => if p'.1 = δ p.1 x then g p.1 x else 0) (y, o) =
        autSum UL UR g δ T y M := by
  induction T generalizing y o M with
  | zero => rw [chainSum_zero, autSum]
  | succ T ih =>
    rw [chainSum_succ, autSum, Fintype.sum_prod_type_right, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, zero_smul, sum_const_zero, zero_add]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (δ y x)]
    · rw [if_pos rfl]
      congr 1
      exact ih (δ y x) (some x) _
    · intro y' _ hy
      rw [if_neg hy, zero_smul]
    · exact fun h => absurd (mem_univ _) h

theorem autSum_map {B : Type*} [Semiring B] [Algebra 𝕜 B] (φ : A →ₐ[𝕜] B) (UL UR : Λ → A) (g : Y → Λ → 𝕜)
    (δ : Y → Λ → Y)
    (T : ℕ) (y : Y) (M : A) : φ (autSum UL UR g δ T y M) =
      autSum (fun x => φ (UL x)) (fun x => φ (UR x)) g δ T y (φ M) := by
  induction T generalizing y M with
  | zero => rw [autSum, autSum]
  | succ T ih => simp only [autSum, map_sum, map_smul, ih, map_mul]

end Automaton

/-- **Blocks of automata.** The scale is any number that bounds the total weight of the runs, and the cost is
polynomial in the number of the states and of the letters. -/
theorem hasBlock_autSum (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type u} [Fintype V]
    [DecidableEq V]
    {Y Λ : Type v} [Fintype Y] [Fintype Λ] {T D : ℕ} {UL UR : Λ → Op V q} {M : Op V q} {βL βR : Λ → ℝ}
        {βM : ℝ},
    (∀ x, HasBlock D D (βL x) (UL x)) → (∀ x, HasBlock D D (βR x) (UR x)) → HasBlock D D βM M →
    ∀ (g : Y → Λ → ℂ) (δ : Y → Λ → Y) (y : Y) (α : ℝ), 0 < α → autSum βL βR (fun y x => ‖g y x‖) δ T y βM ≤
        α →
    HasBlock (C * (Fintype.card V + Fintype.card Y + Fintype.card Λ + T + D + 1) ^ K)
      (C * (Fintype.card V + Fintype.card Y + Fintype.card Λ + T + D + 1) ^ K) α (autSum UL UR g δ T y M) :=
          by
  classical
  obtain ⟨C, K, key⟩ := hasBlock_chainSum.{u, v} q hq
  refine ⟨C * 4 ^ K + (2 * C + 1), 2 * K + 3,
    fun {V} _ _ {Y Λ} _ _ {T D} UL UR M βL βR βM hL hR hM g δ y α hα h => ?_⟩
  have hletter {U : Λ → Op V q} {β : Λ → ℝ} (hU : ∀ x, HasBlock D D (β x) (U x)) (p : Y × Option Λ) :
      HasBlock D D (p.2.elim 1 β) (p.2.elim 1 U) := by
    obtain ⟨y, _ | x⟩ := p
    · exact HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
    · exact hU x
  have hnorm (p p' : Y × Option Λ) : ‖(p'.2.elim 0 fun x => if p'.1 = δ p.1 x then g p.1 x else 0 : ℂ)‖ =
      p'.2.elim 0 fun x => if p'.1 = δ p.1 x then ‖g p.1 x‖ else 0 := by
    obtain ⟨y', _ | x⟩ := p'
    · exact norm_zero
    · simp only [Option.elim_some]
      split_ifs
      · rfl
      · exact norm_zero
  have h1 := key (T := T) (fun _ => hletter hL) (fun _ => hletter hR) hM
    (fun _ (p p' : Y × Option Λ) => p'.2.elim 0 fun x => if p'.1 = δ p.1 x then g p.1 x else 0) (y, none) α hα
        (by
      simp only [hnorm]
      exact (chainSum_automaton βL βR (fun y x => ‖g y x‖) δ T y none βM).trans_le h)
  have h0 := chainSum_automaton UL UR g δ T y none M
  rw [h0, Fintype.card_prod, Fintype.card_option] at h1
  set x := Fintype.card V + Fintype.card Y + Fintype.card Λ + T + D + 1 with hx
  have h2 : Fintype.card Y * (Fintype.card Λ + 1) ≤ x ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h3 : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
  have hx1 : 1 ≤ x := by omega
  have h4 : x ^ (2 * K) ≤ x ^ (2 * K + 3) := Nat.pow_le_pow_right hx1 (by omega)
  have h5 : x ^ 3 ≤ x ^ (2 * K + 3) := Nat.pow_le_pow_right hx1 (by omega)
  refine h1.mono ?_ ?_
  · calc C * (Fintype.card V + Fintype.card Y * (Fintype.card Λ + 1) + T + D + D + 1) ^ K ≤ C * (4 * x ^ 2) ^
      K :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = C * 4 ^ K * x ^ (2 * K) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (C * 4 ^ K + (2 * C + 1)) * x ^ (2 * K + 3) := Nat.mul_le_mul (Nat.le_add_right _ _) h4
  · have h6 := indexSize_le (Fintype.card Y * (Fintype.card Λ + 1))
    have h7 : indexSize (Fintype.card Y * (Fintype.card Λ + 1)) ≤ 2 * x ^ 2 := by omega
    calc D + C * (T + 1) * indexSize (Fintype.card Y * (Fintype.card Λ + 1)) ≤ x ^ 3 + C * x * (2 * x ^ 2) :=
           by
          refine Nat.add_le_add ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h7)
          exact (show D ≤ x by omega).trans (Nat.le_self_pow (by norm_num) x)
      _ = (2 * C + 1) * x ^ 3 := by ring
      _ ≤ (C * 4 ^ K + (2 * C + 1)) * x ^ (2 * K + 3) := Nat.mul_le_mul (Nat.le_add_left _ _) h5

section ZeroLetters
variable {𝕜 A Y Λ : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A] [Fintype Λ]

theorem autSum_zero (UL UR : Λ → A) (g : Y → Λ → 𝕜) (δ : Y → Λ → Y) (T : ℕ) (y : Y) :
    autSum UL UR g δ T y 0 = 0 := by
  induction T generalizing y with
  | zero => rfl
  | succ T ih => simp only [autSum, mul_zero, zero_mul, ih, smul_zero, sum_const_zero]

/-- Letters that vanish can be replaced by the identity if their transitions get the weight zero. -/
theorem autSum_dropZero [DecidableEq A] (UL UR : Λ → A) (g : Y → Λ → 𝕜) (δ : Y → Λ → Y) (T : ℕ) (y : Y)
    (M : A) :
    autSum (fun x => if UL x = 0 ∨ UR x = 0 then 1 else UL x)
        (fun x => if UL x = 0 ∨ UR x = 0 then 1 else UR x)
      (fun y x => if UL x = 0 ∨ UR x = 0 then 0 else g y x) δ T y M = autSum UL UR g δ T y M := by
  induction T generalizing y M with
  | zero => rfl
  | succ T ih =>
    simp only [autSum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [zero_smul]
      rcases h with h | h <;> simp [h, autSum_zero]
    · rw [ih]

theorem autSum_nonneg {UL UR : Λ → ℝ} {g : Y → Λ → ℝ} (hL : ∀ x, 0 ≤ UL x) (hR : ∀ x, 0 ≤ UR x)
    (hg : ∀ y x, 0 ≤ g y x) (δ : Y → Λ → Y) (T : ℕ) (y : Y) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ autSum UL UR g δ T y
        M := by
  induction T generalizing y M with
  | zero => exact hM
  | succ T ih => exact sum_nonneg fun x _ => mul_nonneg (hg y x)
                   (ih _ (mul_nonneg (mul_nonneg (hL x) hM) (hR x)))

/-- Dropping letters does not increase the weight. -/
theorem autSum_mono {UL UR UL' UR' : Λ → ℝ} {g g' : Y → Λ → ℝ} (hL : ∀ x, 0 ≤ UL x) (hR : ∀ x, 0 ≤ UR x)
    (hg : ∀ y x, 0 ≤ g y x) (h : ∀ y x, g' y x = 0 ∨ (g' y x = g y x ∧ UL' x = UL x ∧ UR' x = UR x))
    (δ : Y → Λ → Y) (T : ℕ) (y : Y) {M : ℝ} (hM : 0 ≤ M) : autSum UL' UR' g' δ T y M ≤ autSum UL UR g δ T y
        M := by
  induction T generalizing y M with
  | zero => exact le_rfl
  | succ T ih =>
    refine sum_le_sum fun x _ => ?_
    rcases h y x with h | ⟨h1, h2, h3⟩
    · rw [h, zero_smul]
      exact mul_nonneg (hg y x) (autSum_nonneg hL hR hg δ T _ (mul_nonneg (mul_nonneg (hL x) hM) (hR x)))
    · rw [smul_eq_mul, smul_eq_mul, h1, h2, h3]
      exact mul_le_mul_of_nonneg_left (ih _ (mul_nonneg (mul_nonneg (hL x) hM) (hR x))) (hg y x)

end ZeroLetters

/-- **Blocks of automata whose letters may vanish.** Only the letters that do not vanish need blocks, and the
scales of the others may be any numbers `≥ 0`. -/
theorem hasBlock_autSum_of_zero (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type u} [Fintype V]
    [DecidableEq V] {Y Λ : Type v} [Fintype Y] [Fintype Λ] {T D : ℕ} {UL UR : Λ → Op V q} {M : Op V q}
    {βL βR : Λ → ℝ} {βM : ℝ}, (∀ x, 0 ≤ βL x) → (∀ x, 0 ≤ βR x) →
        (∀ x, UL x ≠ 0 → HasBlock D D (βL x) (UL x)) →
    (∀ x, UR x ≠ 0 → HasBlock D D (βR x) (UR x)) → HasBlock D D βM M →
    ∀ (g : Y → Λ → ℂ) (δ : Y → Λ → Y) (y : Y) (α : ℝ), 0 < α → autSum βL βR (fun y x => ‖g y x‖) δ T y βM ≤
        α →
    HasBlock (C * (Fintype.card V + Fintype.card Y + Fintype.card Λ + T + D + 1) ^ K)
      (C * (Fintype.card V + Fintype.card Y + Fintype.card Λ + T + D + 1) ^ K) α (autSum UL UR g δ T y M) :=
          by
  classical
  obtain ⟨C, K, key⟩ := hasBlock_autSum.{u, v} q hq
  refine ⟨C, K, fun {V} _ _ {Y Λ} _ _ {T D} UL UR M βL βR βM hL0 hR0 hL hR hM g δ y α hα h => ?_⟩
  have h1 := key (T := T) (UL := fun x => if UL x = 0 ∨ UR x = 0 then 1 else UL x)
    (UR := fun x => if UL x = 0 ∨ UR x = 0 then 1 else UR x)
    (βL := fun x => if UL x = 0 ∨ UR x = 0 then 1 else βL x)
        (βR := fun x => if UL x = 0 ∨ UR x = 0 then 1 else βR x)
    (fun x => by
      dsimp only
      split_ifs with hx
      · exact HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
      · exact hL x fun h' => hx (Or.inl h')) (fun x => by
      dsimp only
      split_ifs with hx
      · exact HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
      · exact hR x fun h' => hx (Or.inr h')) hM (fun y x => if UL x = 0 ∨ UR x = 0 then 0 else g y x) δ y α hα
          (by
      refine le_trans (autSum_mono hL0 hR0 (fun y x => norm_nonneg (g y x)) (fun y x => ?_) δ T y hM.pos.le) h
      dsimp only
      split_ifs with hx
      · exact Or.inl norm_zero
      · exact Or.inr ⟨rfl, rfl, rfl⟩)
  rwa [autSum_dropZero] at h1

/-! ### Dyson series -/

/-- **The weight of a word whose running sums start at `S`**: the product of the numbers `1 / (S + j + m₁ + ⋯
+ m_j)`. For `S = 0` this is `simplexWeight`. -/
def offsetWeight (𝕜 : Type*) [Field 𝕜] : ℕ → List ℕ → 𝕜
  | _, [] => 1
  | S, m :: l => ((S + (m + 1) : ℕ) : 𝕜)⁻¹ * offsetWeight 𝕜 (S + (m + 1)) l

/-- The operator of a word with letters on both sides of a middle operator, the first letter innermost. -/
def dysonWord {ι A : Type*} [Monoid A] (L R : ι → A) (M : A) (l : List ι) : A :=
  (l.map L).reverse.prod * M * (l.map R).prod

/-- **The truncated Dyson series**: the sum over all words of at most `n` letters. The running sums of the
degrees start at `S`, and `g` is a function of the total degree, where every letter `i` counts as `deg i +
1`. -/
def dysonSum {ι 𝕜 A : Type*} [Fintype ι] [Field 𝕜] [Ring A] [Algebra 𝕜 A] (S : ℕ) (g : ℕ → 𝕜) (n : ℕ)
    (deg : ι → ℕ)
    (L R : ι → A) (M : A) : A :=
  ∑ r ∈ range (n + 1), ∑ a : Fin r → ι, (g ((List.ofFn a).map fun i => deg i + 1).sum *
    offsetWeight 𝕜 S ((List.ofFn a).map deg)) • dysonWord L R M (List.ofFn a)

namespace ChainBlocks

section OffsetWeight
variable {𝕜 : Type*} [Field 𝕜]

theorem offsetWeight_eq (S : ℕ) (m : List ℕ) : offsetWeight 𝕜 S m =
    ((List.range m.length).map fun k => ((S + (k + 1 + (m.take (k + 1)).sum) : ℕ) : 𝕜)⁻¹).prod := by
  induction m generalizing S with
  | nil => simp [offsetWeight]
  | cons a m ih =>
    rw [offsetWeight, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.prod_cons,
        List.map_map]
    congr 1
    · simp [add_comm, add_left_comm]
    · congr 1
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, List.take_succ_cons, List.sum_cons]
      congr 2
      omega

theorem offsetWeight_zero (m : List ℕ) : offsetWeight ℝ 0 m = simplexWeight m := by
  rw [offsetWeight_eq, simplexWeight]
  simp only [zero_add]

theorem ofReal_offsetWeight (S : ℕ) (m : List ℕ) : ((offsetWeight ℝ S m : ℝ) : ℂ) = offsetWeight ℂ S m := by
  induction m generalizing S with
  | nil => simp [offsetWeight]
  | cons a m ih => rw [offsetWeight, offsetWeight, Complex.ofReal_mul, ih, Complex.ofReal_inv,
                     Complex.ofReal_natCast]

theorem offsetWeight_pos (S : ℕ) (m : List ℕ) : 0 < offsetWeight ℝ S m := by
  induction m generalizing S with
  | nil => exact zero_lt_one
  | cons a m ih => exact mul_pos (inv_pos.mpr (by positivity)) (ih _)

theorem offsetWeight_anti {S S' : ℕ} (h : S ≤ S') (m : List ℕ) : offsetWeight ℝ S' m ≤ offsetWeight ℝ S m :=
    by
  induction m generalizing S S' with
  | nil => exact le_rfl
  | cons a m ih =>
    refine mul_le_mul (inv_anti₀ (by positivity) ?_) (ih (by omega)) (offsetWeight_pos _ _).le (by positivity)
    exact_mod_cast Nat.add_le_add_right h _

end OffsetWeight

/-! The states of the chain for a Dyson series: `none` is the end of the word, and `some (o, s)` is the last
letter with the sum of the degrees. -/

section Dyson
variable {ι 𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {N : ℕ}

/-- The transitions of the Dyson chain. The Boolean allows a further letter. -/
def dysonStep (S : ℕ) (g : ℕ → 𝕜) (deg : ι → ℕ) (b : Bool) :
    Option (Option ι × Fin (N + 1)) → Option (Option ι × Fin (N + 1)) → 𝕜
  | none, none => 1
  | none, some _ => 0
  | some (_, s), none => g s
  | some _, some (none, _) => 0
  | some (_, s), some (some i, s') => if b ∧ (s' : ℕ) = s + (deg i + 1) then ((S + s' : ℕ) : 𝕜)⁻¹ else 0

/-- The letters of the Dyson chain. -/
def dysonLetter (D : ι → A) : Option (Option ι × Fin (N + 1)) → A
  | some (some i, _) => D i
  | _ => 1

omit [Field 𝕜] [Algebra 𝕜 A] in
theorem dysonWord_cons (L R : ι → A) (M : A) (i : ι) (l : List ι) : dysonWord L R M (i :: l) =
    dysonWord L R (L i * M * R i) l := by
  simp only [dysonWord, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one,
    mul_assoc]

variable [Fintype ι]

/-- After the end of the word nothing happens. -/
theorem chainSum_dyson_none (S : ℕ) (g : ℕ → 𝕜) (deg : ι → ℕ) {UL UR : Option (Option ι × Fin (N + 1)) → A}
    (hL : UL none = 1) (hR : UR none = 1) {T : ℕ} (b : Fin T → Bool) (M : A) :
    chainSum (fun _ => UL) (fun _ => UR) M (fun t => dysonStep (N := N) S g deg (b t)) none = M := by
  induction T generalizing M with
  | zero => exact chainSum_zero _ _ _ _ _
  | succ T ih =>
    rw [chainSum_succ, Fintype.sum_option]
    simp only [dysonStep, one_smul, zero_smul, sum_const_zero, add_zero]
    rw [ih (fun t => b t.succ), hL, hR, one_mul, mul_one]

/-- The chain for the words of at most `n` letters, after a word with the total degree `s`. -/
theorem chainSum_dyson (S : ℕ) (g : ℕ → 𝕜) (deg : ι → ℕ) (L R : ι → A) {Δ : ℕ} (hΔ : ∀ i, deg i ≤ Δ) (n : ℕ)
    (o : Option ι) (s : Fin (N + 1)) (hs : s + n * (Δ + 1) ≤ N) (M : A) :
    chainSum (T := n + 1) (fun _ => dysonLetter (N := N) L) (fun _ => dysonLetter (N := N) R) M
      (fun t : Fin (n + 1) => dysonStep (N := N) S g deg (decide ((t : ℕ) + 1 < n + 1))) (some (o, s)) =
        dysonSum (S + s) (fun i => g (s + i)) n deg L R M := by
  classical
  induction n generalizing o s M with
  | zero =>
    rw [chainSum_succ, Fintype.sum_option, chainSum_zero]
    have h0 : ∑ x : Option ι × Fin (N + 1), dysonStep (N := N) S g deg
        (decide (((0 : Fin 1) : ℕ) + 1 < 0 + 1))
        (some (o, s)) (some x) • chainSum (T := 0) (fun _ => dysonLetter (N := N) L)
            (fun _ => dysonLetter (N := N) R)
          (dysonLetter L (some x) * M * dysonLetter R (some x))
          (fun t : Fin 0 => dysonStep (N := N) S g deg (decide ((t.succ : ℕ) + 1 < 0 + 1))) (some x) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      obtain ⟨_ | i, s'⟩ := x <;> simp [dysonStep]
    rw [h0, add_zero]
    simp [dysonStep, dysonLetter, dysonSum, dysonWord, offsetWeight]
  | succ n ih =>
    have h0 := chainSum_dyson_none (N := N) (A := A) S g deg (UL := dysonLetter L) (UR := dysonLetter R) rfl
        rfl
      (T := n + 1) (fun t => decide ((t.succ : ℕ) + 1 < n + 1 + 1))
    have e0 : (fun t : Fin (n + 1) => dysonStep (N := N) S g deg (decide ((t.succ : ℕ) + 1 < n + 1 + 1))) =
        fun t : Fin (n + 1) => dysonStep (N := N) S g deg (decide ((t : ℕ) + 1 < n + 1)) := by
      funext t
      congr 1
      simp [Fin.val_succ]
    rw [chainSum_succ, Fintype.sum_option, h0, Fintype.sum_prod_type, Fintype.sum_option, e0]
    have h2 (i : ι) : ∑ s' : Fin (N + 1), dysonStep (N := N) S g deg
        (decide (((0 : Fin (n + 2)) : ℕ) + 1 < n + 1 + 1))
        (some (o, s)) (some (some i, s')) • chainSum (T := n + 1) (fun _ => dysonLetter (N := N) L)
          (fun _ => dysonLetter (N := N) R)
              (dysonLetter L (some (some i, s')) * M * dysonLetter R (some (some i, s')))
          (fun t : Fin (n + 1) => dysonStep (N := N) S g deg (decide ((t : ℕ) + 1 < n + 1)))
              (some (some i, s')) =
        ∑ r ∈ range (n + 1), ∑ a : Fin r → ι, (g (s + ((List.ofFn (Fin.cons i a : Fin (r + 1) → ι)).map
          fun i => deg i + 1).sum) * offsetWeight 𝕜 (S + s)
              ((List.ofFn (Fin.cons i a : Fin (r + 1) → ι)).map deg)) •
            dysonWord L R M (List.ofFn (Fin.cons i a : Fin (r + 1) → ι)) := by
      have h4 : (n + 1) * (Δ + 1) = n * (Δ + 1) + (Δ + 1) := by ring
      have h5 := hΔ i
      have h3 : (s : ℕ) + (deg i + 1) < N + 1 := by omega
      rw [sum_eq_single (⟨s + (deg i + 1), h3⟩ : Fin (N + 1))]
      · have h6 := ih (some i) ⟨s + (deg i + 1), h3⟩ (by dsimp only; omega) (L i * M * R i)
        have h7 : dysonStep (N := N) S g deg (decide (((0 : Fin (n + 2)) : ℕ) + 1 < n + 1 + 1)) (some (o, s))
            (some (some i, ⟨s + (deg i + 1), h3⟩)) = ((S + (s + (deg i + 1)) : ℕ) : 𝕜)⁻¹ := by
          simp only [dysonStep]
          exact if_pos ⟨by simp, trivial⟩
        change _ • chainSum _ _ (L i * M * R i) _ _ = _
        rw [h6, h7, dysonSum, smul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [smul_sum]
        refine sum_congr rfl fun a _ => ?_
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, dysonWord_cons, List.map_cons, List.sum_cons,
          offsetWeight, smul_smul, ← add_assoc]
        congr 1
        ring
      · intro s' _ hs'
        simp only [dysonStep]
        rw [if_neg fun h => hs' (Fin.ext h.2), zero_smul]
      · exact fun h => absurd (mem_univ _) h
    rw [sum_congr rfl fun i _ => h2 i, sum_comm]
    have h8 : ∑ s' : Fin (N + 1), dysonStep (N := N) S g deg
        (decide (((0 : Fin (n + 2)) : ℕ) + 1 < n + 1 + 1))
        (some (o, s)) (some ((none : Option ι), s')) • chainSum (T := n + 1) (fun _ => dysonLetter (N := N) L)
          (fun _ => dysonLetter (N := N) R) (dysonLetter L (some ((none : Option ι), s')) * M *
            dysonLetter R (some ((none : Option ι), s')))
          (fun t : Fin (n + 1) => dysonStep (N := N) S g deg (decide ((t : ℕ) + 1 < n + 1)))
              (some ((none : Option ι), s')) = 0 :=
      sum_eq_zero fun s' _ => by simp only [dysonStep, zero_smul]
    rw [h8, zero_add, dysonSum, sum_range_succ' _ (n + 1), add_comm]
    simp only [sum_paths_succ]
    congr 1
    simp [dysonStep, dysonLetter, dysonWord, offsetWeight]

end Dyson

end ChainBlocks

namespace ChainBlocks

/-- The number of the states of the Dyson chain. -/
theorem card_dysonState_le {c n Δ x : ℕ} (hx : c + n + Δ + 1 ≤ x) :
    (c + 1) * (n * (Δ + 1) + 1) + 1 ≤ x ^ 3 + 1 := by
  have h1 : n * (Δ + 1) + 1 ≤ x ^ 2 := by nlinarith
  calc (c + 1) * (n * (Δ + 1) + 1) + 1 ≤ x * x ^ 2 + 1 := Nat.add_le_add_right (Nat.mul_le_mul (by omega) h1)
         1
    _ = _ := by ring

theorem indexSize_dysonState_le (c n Δ : ℕ) :
    indexSize ((c + 1) * (n * (Δ + 1) + 1) + 1) ≤ 4 * indexSize (c + n + Δ) := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 := indexSize_spec (c + n + Δ)
  have h2 := card_dysonState_le (c := c) (n := n) (Δ := Δ) (x := c + n + Δ + 1) le_rfl
  rw [pow_mul' 2 4]
  refine le_trans ?_ (Nat.pow_le_pow_left h1 4)
  have h3 : (c + n + Δ + 2) ^ 4 = ((c + n + Δ + 1) + 1) ^ 4 := rfl
  rw [h3]
  nlinarith [pow_pos (Nat.succ_pos (c + n + Δ)) 3, pow_pos (Nat.succ_pos (c + n + Δ)) 2]

end ChainBlocks

open ChainBlocks in
/-- **Blocks of truncated Dyson series.** The letters come from a finite family with degrees at most `Δ`. The
words have at most `n` letters, the running sums start at any number `S`, and `g` is any function of the
total degree. The scale is any number that bounds the total weight, which is the same series for the scales.
-/
theorem hasBlock_dysonSum (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type u} [Fintype V]
    [DecidableEq V]
    {ι : Type v} [Fintype ι] {n Δ d w : ℕ} {L R : ι → Op V q} {M : Op V q} {βL βR : ι → ℝ} {βM : ℝ},
    (∀ i, HasBlock d w (βL i) (L i)) → (∀ i, HasBlock d w (βR i) (R i)) → HasBlock d w βM M →
    ∀ (deg : ι → ℕ), (∀ i, deg i ≤ Δ) → ∀ (S : ℕ) (g : ℕ → ℂ) (α : ℝ), 0 < α →
    dysonSum S (fun i => ‖g i‖) n deg βL βR βM ≤ α →
    HasBlock (C * (Fintype.card V + Fintype.card ι + n + Δ + d + w + 1) ^ K)
      (w + C * (n + 1) * indexSize (Fintype.card ι + n + Δ)) α (dysonSum S g n deg L R M) := by
  obtain ⟨C, K, key⟩ := hasBlock_chainSum.{u, v} q hq
  refine ⟨C * (4 ^ K + 8), 3 * K, fun {V} _ _ {ι} _ {n Δ d w} L R M βL βR βM hL hR hM deg hΔ S g α hα h => ?_⟩
  have hletter {U : ι → Op V q} {β : ι → ℝ} (hU : ∀ i, HasBlock d w (β i) (U i))
      (x : Option (Option ι × Fin (n * (Δ + 1) + 1))) : HasBlock d w (dysonLetter β x) (dysonLetter U x) := by
    rcases x with _ | ⟨_ | i, s⟩
    · exact HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
    · exact HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
    · exact hU i
  have hnorm (b : Bool) (y x : Option (Option ι × Fin (n * (Δ + 1) + 1))) :
      ‖dysonStep S g deg b y x‖ = dysonStep S (fun i => ‖g i‖) deg b y x := by
    rcases y with _ | ⟨o, s⟩ <;> rcases x with _ | ⟨_ | i, s'⟩ <;> simp only [dysonStep, norm_one, norm_zero]
    split_ifs
    · rw [norm_inv, Complex.norm_natCast]
    · exact norm_zero
  have h1 := chainSum_dyson (N := n * (Δ + 1)) S g deg L R hΔ n none 0 (by simp) M
  have h2 := chainSum_dyson (N := n * (Δ + 1)) S (fun i => ‖g i‖) deg βL βR hΔ n none 0 (by simp) βM
  simp only [Fin.val_zero, add_zero, zero_add] at h1 h2
  have h3 := key (T := n + 1) (fun _ => hletter hL) (fun _ => hletter hR) hM
    (fun t => dysonStep S g deg (decide ((t : ℕ) + 1 < n + 1))) (some (none, 0)) α hα (by
      simp only [hnorm]
      rw [h2]
      exact h)
  rw [h1] at h3
  have hcard : Fintype.card (Option (Option ι × Fin (n * (Δ + 1) + 1))) =
      (Fintype.card ι + 1) * (n * (Δ + 1) + 1) + 1 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  rw [hcard] at h3
  set x := Fintype.card V + Fintype.card ι + n + Δ + d + w + 1 with hx
  refine h3.mono ?_ ?_
  · have h4 := card_dysonState_le (c := Fintype.card ι) (n := n) (Δ := Δ) (x := x) (by omega)
    have h5 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
    have h6 : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc C * (Fintype.card V + ((Fintype.card ι + 1) * (n * (Δ + 1) + 1) + 1) + (n + 1) + d + w + 1) ^ K
        ≤ C * (4 * x ^ 3) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = C * 4 ^ K * x ^ (3 * K) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · have h4 := indexSize_dysonState_le (Fintype.card ι) n Δ
    calc w + C * (n + 1 + 1) * indexSize ((Fintype.card ι + 1) * (n * (Δ + 1) + 1) + 1)
        ≤ w + C * (2 * (n + 1)) * (4 * indexSize (Fintype.card ι + n + Δ)) :=
          Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h4) _
      _ = w + C * 8 * (n + 1) * indexSize (Fintype.card ι + n + Δ) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.le_add_left _ _)))) _

/-! ### The weight of a Dyson series -/

section DysonWeight
open IntervalDyson
variable {ι : Type*} [Fintype ι] {deg : ι → ℕ} {τ : ℝ}

omit [Fintype ι] in
theorem dysonWord_comm {A : Type*} [CommRing A] (L R : ι → A) (M : A) (l : List ι) :
    dysonWord L R M l = M * (l.map fun i => L i * R i).prod := by
  rw [dysonWord, List.prod_reverse, List.prod_map_mul]
  ring

omit [Fintype ι] in
theorem sum_map_succ (deg : ι → ℕ) (l : List ι) : (l.map fun i => deg i + 1).sum = l.length +
    (l.map deg).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, List.map_cons, List.sum_cons];
                     omega

omit [Fintype ι] in
/-- The coefficients of `IntervalDyson.lean`. -/
theorem coef_eq_offsetWeight (l : List ι) :
    τ ^ (l.map fun i => deg i + 1).sum * offsetWeight ℝ 0 (l.map deg) = coef deg τ l := by
  rw [ChainBlocks.offsetWeight_zero, sum_map_succ, coef]

/-- **The total weight of a Dyson series.** For `|g i| ≤ τ ^ i` it is at most `βM exp (∑_i βL_i βR_i ∫₀^τ s ^
deg i ds)`, for every offset `S` of the running sums. -/
theorem dysonWeight_le (hτ : 0 ≤ τ) {βL βR : ι → ℝ} {βM : ℝ} (hL : ∀ i, 0 ≤ βL i) (hR : ∀ i, 0 ≤ βR i)
    (hM : 0 ≤ βM)
    {g : ℕ → ℝ} (hg : ∀ i, g i ≤ τ ^ i) (S n : ℕ) :
    dysonSum S g n deg βL βR βM ≤ βM * Real.exp (∑ i, βL i * βR i * (τ ^ (deg i + 1) / (deg i + 1))) := by
  have hβ (i : ι) : 0 ≤ βL i * βR i := mul_nonneg (hL i) (hR i)
  have hs : ∀ ρ : ℝ, Summable fun i => βL i * βR i * ρ ^ deg i := fun ρ => Summable.of_finite
  have hm : mass deg (fun i => βL i * βR i) τ = ∑ i, βL i * βR i * (τ ^ (deg i + 1) / (deg i + 1)) :=
      tsum_fintype _
  have hm0 : 0 ≤ mass deg (fun i => βL i * βR i) τ := by
    rw [hm]
    exact sum_nonneg fun i _ => mul_nonneg (hβ i) (by positivity)
  have h1 (r : ℕ) : ∑ a : Fin r → ι, (g ((List.ofFn a).map fun i => deg i + 1).sum *
      offsetWeight ℝ S ((List.ofFn a).map deg)) • dysonWord βL βR βM (List.ofFn a) ≤
        βM * (mass deg (fun i => βL i * βR i) τ ^ r / r.factorial) := by
    rw [← (hasSum_coef_mul_prod hβ hs r τ).tsum_eq, tsum_fintype, mul_sum]
    refine sum_le_sum fun a _ => ?_
    have h2 : 0 ≤ ((List.ofFn a).map fun i => βL i * βR i).prod := List.prod_nonneg fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact hβ i
    rw [dysonWord_comm, smul_eq_mul, ← coef_eq_offsetWeight]
    calc _ ≤ τ ^ ((List.ofFn a).map fun i => deg i + 1).sum * offsetWeight ℝ 0 ((List.ofFn a).map deg) *
          (βM * ((List.ofFn a).map fun i => βL i * βR i).prod) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM h2)
          exact mul_le_mul (hg _) (ChainBlocks.offsetWeight_anti (Nat.zero_le S) _)
            (ChainBlocks.offsetWeight_pos _ _).le (by positivity)
      _ = _ := by ring
  refine (sum_le_sum fun r _ => h1 r).trans ?_
  rw [← mul_sum, ← hm]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hm0 _) hM

section Solutions
variable {A : Type*} [Ring A] [Algebra ℝ A] [Algebra ℂ A] [IsScalarTower ℝ ℂ A]

omit [Fintype ι] in
theorem dyson_smul (τ : ℝ) (l : List ι) (X : A) :
    ((τ : ℂ) ^ (l.map fun i => deg i + 1).sum * offsetWeight ℂ 0 (l.map deg)) • X = coef deg τ l • X := by
  rw [← ChainBlocks.ofReal_offsetWeight, ← Complex.ofReal_pow, ← Complex.ofReal_mul, coef_eq_offsetWeight]
  have h := smul_assoc (coef deg τ l) (1 : ℂ) X
  rwa [one_smul, Complex.real_smul, mul_one] at h

/-- The truncated solution of `X' = X D(s)`, in the form of `DriftDyson.hasSum_mul_right`. -/
theorem dysonSum_right (τ : ℝ) (n : ℕ) (D : ι → A) (X : A) : dysonSum 0 (fun i => (τ : ℂ) ^ i) n deg
    (fun _ => 1) D X =
    ∑ r ∈ range (n + 1), ∑ a : Fin r → ι, coef deg τ (List.ofFn a) • (X * ((List.ofFn a).map D).prod) := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => (dyson_smul τ _ _).trans ?_
  rw [dysonWord, List.map_const', List.reverse_replicate, List.prod_replicate, one_pow, one_mul]

/-- The truncated solution of `X' = D(s) X`: the product in the reversed order. -/
theorem dysonSum_left (τ : ℝ) (n : ℕ) (D : ι → A) (X : A) : dysonSum 0 (fun i => (τ : ℂ) ^ i) n deg D
    (fun _ => 1) X =
    ∑ r ∈ range (n + 1), ∑ a : Fin r → ι, coef deg τ (List.ofFn a) •
        (((List.ofFn a).map D).reverse.prod * X) := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => (dyson_smul τ _ _).trans ?_
  rw [dysonWord, List.map_const', List.prod_replicate, one_pow, mul_one]

end Solutions

end DysonWeight

/-! ### Products -/

/-- **Products of many blocks with polynomial cost.** The factors use the same work, with a counter. -/
theorem hasBlock_list_prod : ∃ C : ℕ, ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {ι : Type v}
    {l : List ι} {d w : ℕ} {β : ι → ℝ} {B : ι → Op V q}, (∀ i ∈ l, HasBlock d w (β i) (B i)) →
    HasBlock (C * (l.length + d + w + 1) ^ 3) (w + Nat.clog 2 l.length) (l.map β).prod (l.map B).prod := by
  refine ⟨16, fun {q} _ hq {V} _ _ {ι} {l d w β B} h => ?_⟩
  refine (HasBlock.list_prod_log hq (D := fun _ => d) h).mono ?_ le_rfl
  have h1 : Nat.clog 2 l.length ≤ l.length := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  rw [List.map_const', List.sum_replicate, smul_eq_mul]
  generalize l.length = n at h1 ⊢
  generalize Nat.clog 2 n = k at h1 ⊢
  set x := n + d + w + 1 with hx
  have h2 : 2 * (w + k) ^ 2 + 2 ≤ 4 * x ^ 2 := by nlinarith
  calc n * d + 2 * n * (2 * (w + k) ^ 2 + 2) ≤ x * x + 2 * x * (4 * x ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) h2)
    _ ≤ 16 * x ^ 3 := by nlinarith
        [Nat.one_le_iff_ne_zero.mpr (show x ≠ 0 by omega), pow_pos (show 0 < x by omega) 2]

end GibbsDepth
