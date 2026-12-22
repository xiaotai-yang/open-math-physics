import GibbsDepth.BufferDecay

/-!
# Words of evolutions and their ordered norm

The analytic part of the proof of Lemma 22, which is in `GibbsDepth/ManyStrips.lean`.

* `WithinSteps`, `ClearBall`, `CrossesCut`: chains of interaction terms, balls around a term, and the terms
  that cross a cut.
* `ex` is the propagator `e^{-isK}`. `seminorm_mvt` is a mean value inequality for every seminorm on matrices,
  and `absorb` improves a bound that implies itself with half the constant. They replace all Dyson series.
* `ProdU`, `seminorm_expand`: products of one-site unitaries, and local operators expanded in them.
* `nuS` is the ordered norm of Eq. (125) for two disjoint sets of spins as the ends. By `nuS_mono` it
  increases when spins of the buffer are moved to the ends.
* `Letter`, `ev`, `AdmW`: finite words of evolutions with Hamiltonians that do not depend on time and of
  pulses. Pulses are unitaries inside one end or on one site. `ev F Z w` is the evolution of the word `w` with
  the terms and pulses inside `Z`. These words replace the time-dependent evolutions of the paper.
* `tw O P Q = O P - P (Q† O Q)` is the operator `D_X(s)` of Section 15.3.
* `lr_site`, `lr_ball`: the iteration (385), (386), for every seminorm that absorbs contractions on the right.
  The ordered norm gives the bound for the cuts of ordinary strips. The operator norm gives the commutators
  that are needed for Eq. (377).
* `chamber_bound` is Eq. (379), `commutator_bound` is Eq. (377).
* `one_step` is Eqs. (381), (382), `big_cross` is Eq. (383), `expand_terms` and `insertion` are the Dyson
  insertions and the change of the partition behind Eq. (384).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace ManyStrips

/-! ### Chains of terms -/

section Chains
variable {V ι : Type*}

/-- `f` is reached from `e` by a chain of at most `n` steps: consecutive terms are in `E` and have
intersecting supports. -/
def WithinSteps (E : Finset ι) (S : ι → Finset V) : ℕ → ι → ι → Prop
  | 0, e, f => f = e
  | n + 1, e, f => WithinSteps E S n e f ∨ ∃ g ∈ E, WithinSteps E S n e g ∧ ¬ Disjoint (S g) (S f)

/-- The ball of radius `n` around the term `e` is ordinary, and no term in it meets an end: this holds for
every term that is reached from `e` by a chain of at most `n` steps. -/
def ClearBall (A C : Finset V) (E : Finset ι) (S : ι → Finset V) (ord : ι → Prop) (n : ℕ) (e : ι) : Prop :=
  ∀ f ∈ E, WithinSteps E S n e f → ord f ∧ Disjoint (S f) A ∧ Disjoint (S f) C

/-- The term `e` lies in the strip `Λ` and crosses its cut `j`, from the chamber `j` to the chamber `j + 1`.
Here `ch v` is the number of the chamber of `v`. -/
def CrossesCut (S : ι → Finset V) (Λ : Finset V) (ch : V → ℕ) (j : ℕ) (e : ι) : Prop :=
  S e ⊆ Λ ∧ (∃ x ∈ S e, ch x = j) ∧ ∃ x ∈ S e, ch x = j + 1

instance [DecidableEq V] (S : ι → Finset V) (Λ : Finset V) (ch : V → ℕ) (j : ℕ) :
    DecidablePred (CrossesCut S Λ ch j) := fun e => by unfold CrossesCut; infer_instance

variable {E : Finset ι} {S : ι → Finset V} {n m : ℕ} {e f : ι}

theorem WithinSteps.refl (n : ℕ) (e : ι) : WithinSteps E S n e e := by
  induction n with
  | zero => exact rfl
  | succ n ih => exact Or.inl ih

theorem WithinSteps.mono (h : WithinSteps E S n e f) (hm : n ≤ m) : WithinSteps E S m e f := by
  induction hm with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem WithinSteps.step {g : ι} (h : WithinSteps E S n e g) (hg : g ∈ E) (hd : ¬ Disjoint (S g) (S f)) :
    WithinSteps E S (n + 1) e f := Or.inr ⟨g, hg, h, hd⟩

end Chains

/-! ### Propagators -/

section Propagators
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The propagator `e^{-isK}`. -/
def ex (K : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ := NormedSpace.exp (-(Complex.I * s) • K)

theorem ex_zero (K : Matrix n n ℂ) : ex K 0 = 1 := by simp [ex]

theorem ex_zero_left (s : ℝ) : ex (0 : Matrix n n ℂ) s = 1 := by simp [ex]

theorem ex_add (K : Matrix n n ℂ) (s t : ℝ) : ex K (s + t) = ex K s * ex K t := by
  rw [ex, ex, ex, ← EvoAux.exp_smul_add]
  congr 2
  push_cast; ring

theorem ex_mul_neg (K : Matrix n n ℂ) (s : ℝ) : ex K s * ex K (-s) = 1 := by
  rw [← ex_add, add_neg_cancel, ex_zero]

theorem ex_neg_mul (K : Matrix n n ℂ) (s : ℝ) : ex K (-s) * ex K s = 1 := by
  rw [← ex_add, neg_add_cancel, ex_zero]

theorem ex_mem_unitary {K : Matrix n n ℂ} (hK : K.IsHermitian) (s : ℝ) :
    ex K s ∈ unitary (Matrix n n ℂ) := exp_neg_I_smul_mem_unitary hK s

theorem ex_conjTranspose {K : Matrix n n ℂ} (hK : K.IsHermitian) (s : ℝ) : (ex K s)ᴴ = ex K (-s) := by
  rw [ex, ex, ← EvoAux.conjTranspose_exp_I hK, conjTranspose_conjTranspose]
  congr 2
  push_cast; ring

theorem commute_ex (K : Matrix n n ℂ) (s : ℝ) : Commute K (ex K s) :=
  ((Commute.refl K).smul_right _).exp_right

theorem commute_ex_right {K X : Matrix n n ℂ} (h : Commute X K) (s : ℝ) : Commute X (ex K s) :=
  (h.smul_right _).exp_right

theorem ex_add_of_commute {K K' : Matrix n n ℂ} (h : Commute K K') (s : ℝ) :
    ex (K + K') s = ex K s * ex K' s := by
  rw [ex, smul_add, Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)]; rfl

theorem hasDerivAt_ex (K : Matrix n n ℂ) {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun s => ex K (f s)) ((-Complex.I * f') • (K * ex K (f s))) s := by
  have h := EvoAux.hasDerivAt_exp_comp K (-Complex.I) hf
  simp only [neg_mul] at h ⊢
  exact h

theorem hasDerivAt_ex_sub (K : Matrix n n ℂ) (a s : ℝ) :
    HasDerivAt (fun s => ex K (a - s)) (Complex.I • (ex K (a - s) * K)) s := by
  have h := hasDerivAt_ex K ((hasDerivAt_id' s).const_sub a)
  rw [(commute_ex K _).eq] at h
  refine h.congr_deriv ?_
  push_cast
  ring_nf

theorem hasDerivAt_ex_id (K : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun s => ex K s) (-(Complex.I • (K * ex K s))) s := by
  refine (hasDerivAt_ex K (hasDerivAt_id' s)).congr_deriv ?_
  push_cast
  rw [mul_one, neg_smul]

/-- The derivative behind Eqs. (383) and (385): an operator is moved through the propagator of `K` while it is
evolved with `K'`. -/
theorem hasDerivAt_double (K K' X : Matrix n n ℂ) (a b s : ℝ) :
    HasDerivAt (fun s => ex K (a - s) * (ex K' (s - b) * X * ex K' (b - s)) * ex K s)
      (Complex.I • (ex K (a - s) * ((K - K') * (ex K' (s - b) * X * ex K' (b - s)) -
        ex K' (s - b) * X * ex K' (b - s) * (K - K')) * ex K s)) s := by
  have h1 := hasDerivAt_ex_sub K a s
  have h2 := hasDerivAt_ex K' ((hasDerivAt_id' s).sub_const b)
  have h3 := hasDerivAt_ex_sub K' b s
  have h4 := hasDerivAt_ex_id K s
  refine ((h1.mul ((h2.mul_const X).mul h3)).mul h4).congr_deriv ?_
  push_cast
  simp only [Pi.mul_apply, mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, smul_sub, neg_smul,
    Matrix.mul_assoc]
  abel

theorem hasDerivAt_sandwich (K X : Matrix n n ℂ) (a s : ℝ) :
    HasDerivAt (fun s => ex K (a - s) * X * ex K s)
      (Complex.I • (ex K (a - s) * (K * X - X * K) * ex K s)) s := by
  simpa [ex_zero_left] using hasDerivAt_double K 0 X a 0 s

/-- The derivative used to expand a part of the Hamiltonian. -/
theorem hasDerivAt_expand (K K' : Matrix n n ℂ) (a s : ℝ) :
    HasDerivAt (fun s => ex K' (a - s) * ex K s)
      (-(Complex.I • (ex K' (a - s) * (K - K') * ex K s))) s := by
  refine ((hasDerivAt_ex_sub K' a s).mul (hasDerivAt_ex_id K s)).congr_deriv ?_
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, smul_sub,
    Matrix.mul_assoc]
  abel

/-- The derivative of the interpolation between `e^{-itK}` and `e^{-itK₁} e^{itK₂} e^{-itK₃}`. -/
theorem hasDerivAt_telescope {K K₁ K₂ K₃ : Matrix n n ℂ} (h : K - K₁ = K₃ - K₂) (P R : Matrix n n ℂ)
    (a s : ℝ) :
    HasDerivAt (fun s => ex K (a - s) * (ex K₁ s * P * ex K₂ (-s)) * (ex K₃ s * R))
      (Complex.I • (ex K (a - s) * ((K - K₁) * (ex K₁ s * P * ex K₂ (-s)) -
        ex K₁ s * P * ex K₂ (-s) * (K - K₁)) * (ex K₃ s * R))) s := by
  have h1 := hasDerivAt_ex_sub K a s
  have h2 := hasDerivAt_ex_id K₁ s
  have h3 := hasDerivAt_ex_sub K₂ 0 s
  simp only [zero_sub] at h3
  have h4 := hasDerivAt_ex_id K₃ s
  refine ((h1.mul ((h2.mul_const P).mul h3)).mul (h4.mul_const R)).congr_deriv ?_
  have e : ∀ X Y : Matrix n n ℂ, X * (K - K₁) * Y = X * (K₃ - K₂) * Y := fun X Y => by rw [h]
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (ex K (a - s)) _ (K - K₁),
    e (ex K (a - s) * (ex K₁ s * P * ex K₂ (-s)))]
  simp only [Pi.mul_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, smul_sub, Matrix.mul_assoc]
  abel

end Propagators

/-! ### A mean value inequality for seminorms -/

/-- The mean value inequality for a seminorm on a finite-dimensional space. -/
theorem seminorm_mvt {m : Type*} [Fintype m] [DecidableEq m] (N : Seminorm ℂ (Matrix m m ℂ))
    {f f' : ℝ → Matrix m m ℂ} {g g' : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (h : ∀ s, 0 ≤ s → s ≤ τ → N (f' s) ≤ g' s) :
    N (f τ) ≤ N (f 0) + (g τ - g 0) := by
  -- a real functional below `N` that agrees with `N` at the increment
  obtain ⟨φ, h1, h2⟩ : ∃ φ : Matrix m m ℂ →ₗ[ℝ] ℝ, φ (f τ - f 0) = N (f τ - f 0) ∧ ∀ x, φ x ≤ N x := by
    rcases eq_or_ne (f τ - f 0) 0 with h0 | h0
    · exact ⟨0, by simp [h0], fun x => apply_nonneg N x⟩
    obtain ⟨φ, h1, h2⟩ := exists_extension_of_le_sublinear
      (LinearPMap.mkSpanSingleton (K := ℝ) (f τ - f 0) (N (f τ - f 0)) h0) N
      (fun c hc x => by
        have := map_smul_eq_mul N (c : ℂ) x
        rwa [Complex.coe_smul, Complex.norm_real, Real.norm_of_nonneg hc.le] at this)
      (map_add_le_add N) (by
        rintro ⟨x, hx⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [LinearPMap.mkSpanSingleton'_apply]
        have := map_smul_eq_mul N (c : ℂ) (f τ - f 0)
        rw [Complex.coe_smul, Complex.norm_real] at this
        exact (mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg N _)).trans_eq this.symm)
    refine ⟨φ, ?_, h2⟩
    have h3 := h1 ⟨f τ - f 0, Submodule.mem_span_singleton_self _⟩
    have h4 := LinearPMap.mkSpanSingleton_apply ℝ h0 (N (f τ - f 0))
    exact h3.trans h4
  let L : Matrix m m ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap φ
  have hd : ∀ s, HasDerivAt (fun s => g s - φ (f s)) (g' s - φ (f' s)) s := fun s =>
    (hg s).sub (L.hasFDerivAt.comp_hasDerivAt s (hf s))
  have hm : MonotoneOn (fun s => g s - φ (f s)) (Set.Icc 0 τ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 τ) (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => by
        rw [interior_Icc] at hs
        rw [(hd s).deriv]
        linarith [h s hs.1.le hs.2.le, h2 (f' s)]
  have h3 := hm (Set.left_mem_Icc.mpr hτ) (Set.right_mem_Icc.mpr hτ) hτ
  have h4 := map_add_le_add N (f 0) (f τ - f 0)
  rw [add_sub_cancel] at h4
  rw [map_sub] at h1
  dsimp only at h3
  linarith

/-- The mean value inequality with an exponential majorant. -/
theorem seminorm_mvt_exp {m : Type*} [Fintype m] [DecidableEq m] (N : Seminorm ℂ (Matrix m m ℂ))
    {f f' : ℝ → Matrix m m ℂ} {τ c a b : ℝ} (hτ : 0 ≤ τ) (hf : ∀ s, HasDerivAt f (f' s) s)
    (h : ∀ s, 0 ≤ s → s ≤ τ → N (f' s) ≤ c * (a * Real.exp (a * (s + b)))) :
    N (f τ) ≤ N (f 0) + c * (Real.exp (a * (τ + b)) - Real.exp (a * b)) := by
  have hg : ∀ s, HasDerivAt (fun s => c * Real.exp (a * (s + b))) (c * (a * Real.exp (a * (s + b)))) s :=
    fun s => by
      have := ((((hasDerivAt_id' s).add_const b).const_mul a).exp).const_mul c
      refine this.congr_deriv ?_
      ring
  have := seminorm_mvt N hτ hf hg h
  rw [zero_add] at this
  linarith

/-- The mean value inequality with a constant majorant. -/
theorem seminorm_mvt_const {m : Type*} [Fintype m] [DecidableEq m] (N : Seminorm ℂ (Matrix m m ℂ))
    {f f' : ℝ → Matrix m m ℂ} {τ c : ℝ} (hτ : 0 ≤ τ) (hf : ∀ s, HasDerivAt f (f' s) s)
    (h : ∀ s, 0 ≤ s → s ≤ τ → N (f' s) ≤ c) : N (f τ) ≤ N (f 0) + τ * c := by
  have hg : ∀ s, HasDerivAt (fun s => s * c) c s := fun s => by
    simpa using (hasDerivAt_id' s).mul_const c
  have := seminorm_mvt N hτ hf hg h
  linarith

/-- Bounds of the form `f ≤ M g` improve to the fixed point of `M ↦ a + M / 2`. -/
theorem absorb {α : Type*} {f g : α → ℝ} {a : ℝ} (ha : 0 ≤ a) (hg : ∀ i, 0 ≤ g i)
    (h0 : ∃ M, ∀ i, f i ≤ M * g i)
    (h : ∀ M, 0 ≤ M → (∀ i, f i ≤ M * g i) → ∀ i, f i ≤ (a + M / 2) * g i) (i : α) : f i ≤ 2 * a * g i := by
  obtain ⟨M₀, hM₀⟩ := h0
  set M := max M₀ 0 with hM
  have h1 : ∀ i, f i ≤ M * g i := fun i =>
    (hM₀ i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg i))
  have h2 : ∀ n : ℕ, ∀ i, f i ≤ (2 * a + M / 2 ^ n) * g i := by
    intro n
    induction n with
    | zero =>
      intro i
      refine (h1 i).trans (mul_le_mul_of_nonneg_right ?_ (hg i))
      rw [pow_zero, div_one]; linarith
    | succ n ih =>
      intro i
      have hM0 : 0 ≤ M := le_max_right _ _
      refine (h _ (by positivity) ih i).trans_eq ?_
      rw [pow_succ]; ring
  have h3 : Filter.Tendsto (fun n : ℕ => (2 * a + M / 2 ^ n) * g i) Filter.atTop
      (nhds ((2 * a + M * 0) * g i)) := by
    refine ((Filter.Tendsto.const_mul M ?_).const_add _).mul_const _
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    refine this.congr fun n => ?_
    rw [one_div, inv_pow]
  rw [mul_zero, add_zero] at h3
  exact ge_of_tendsto' h3 fun n => h2 n i

theorem seminorm_sum_le {E J : Type*} [AddCommGroup E] [Module ℂ E] (N : Seminorm ℂ E) (s : Finset J)
    (f : J → E) : N (∑ j ∈ s, f j) ≤ ∑ j ∈ s, N (f j) :=
  le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) s f

/-! ### Products of one-site unitaries -/

section ProductUnitaries
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} {Z L : Finset V} {P : Op V q}

/-- Products of one-site unitaries, with one factor for each site of `Z`. -/
inductive ProdU : Finset V → Op V q → Prop
  | one : ProdU ∅ 1
  | mul {x : V} {Z : Finset V} {u P : Op V q} (hx : x ∉ Z) (hu : u ∈ unitary (Op V q))
      (hs : SupportedOn {x} u) (h : ProdU Z P) : ProdU (insert x Z) (u * P)

theorem ProdU.mem_unitary (h : ProdU Z P) : P ∈ unitary (Op V q) := by
  induction h with
  | one => exact one_mem _
  | mul _ hu _ _ ih => exact mul_mem hu ih

theorem ProdU.supportedOn (h : ProdU Z P) : SupportedOn Z P := by
  induction h with
  | one => exact SupportedOn.one _
  | mul _ _ hs _ ih =>
    exact (hs.mono (by simp)).mul (ih.mono (subset_insert _ _))

/-- A product unitary splits along every set of sites. -/
theorem ProdU.split (h : ProdU Z P) (L : Finset V) :
    ∃ P₁ P₂, ProdU (Z ∩ L) P₁ ∧ ProdU (Z \ L) P₂ ∧ P = P₁ * P₂ := by
  induction h with
  | one => exact ⟨1, 1, by simpa using ProdU.one, by simpa using ProdU.one, by simp⟩
  | @mul x Z u P hx hu hs h ih =>
    obtain ⟨P₁, P₂, h1, h2, rfl⟩ := ih
    by_cases hL : x ∈ L
    · refine ⟨u * P₁, P₂, ?_, ?_, (Matrix.mul_assoc _ _ _).symm⟩
      · rw [insert_inter_of_mem hL]
        exact ProdU.mul (fun h' => hx (mem_inter.mp h').1) hu hs h1
      · rwa [insert_sdiff_of_mem _ hL]
    · refine ⟨P₁, u * P₂, ?_, ?_, ?_⟩
      · rwa [insert_inter_of_notMem hL]
      · rw [insert_sdiff_of_notMem _ hL]
        exact ProdU.mul (fun h' => hx (mem_sdiff.mp h').1) hu hs h2
      · have h3 : Disjoint {x} (Z ∩ L) := by
          rw [disjoint_singleton_left]; exact fun h' => hx (mem_inter.mp h').1
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hs.mul_comm h1.supportedOn h3]

theorem supportedOn_productOp {M : V → Matrix (Fin q) (Fin q) ℂ} (h : ∀ x ∉ Z, M x = 1) :
    SupportedOn Z (productOp M) where
  zero i j hij := by
    simp only [AgreeOff, not_forall] at hij
    obtain ⟨x, hx, h1⟩ := hij
    rw [productOp_apply]
    exact prod_eq_zero (mem_univ x) (by rw [h x hx, one_apply_ne h1])
  same i j i' j' hij hij' hi hj := by
    rw [productOp_apply, productOp_apply]
    refine prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Z
    · rw [hi x hx, hj x hx]
    · rw [h x hx, hij x hx, hij' x hx, one_apply_eq, one_apply_eq]

theorem prodU_productOp (Z : Finset V) : ∀ {M : V → Matrix (Fin q) (Fin q) ℂ},
    (∀ x, M x ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) → (∀ x ∉ Z, M x = 1) → ProdU Z (productOp M) := by
  induction Z using Finset.induction_on with
  | empty =>
    intro M _ h1
    have : productOp M = 1 := by
      rw [← productOp_one]; exact congrArg productOp (funext fun x => h1 x (notMem_empty x))
    rw [this]; exact ProdU.one
  | insert x Z hx ih =>
    intro M hM h1
    have e : productOp M = productOp (Function.update (fun _ => 1) x (M x)) *
        productOp (Function.update M x 1) := by
      rw [productOp_mul]
      refine congrArg productOp (funext fun y => ?_)
      rcases eq_or_ne y x with rfl | hy
      · simp
      · simp [hy]
    rw [e]
    refine ProdU.mul hx (productOp_mem_unitary fun y => ?_) (supportedOn_productOp fun y hy => ?_)
      (ih (fun y => ?_) fun y hy => ?_)
    · rcases eq_or_ne y x with rfl | hy
      · simpa using hM y
      · simp [hy]
    · rw [Function.update_of_ne (by simpa using hy)]
    · rcases eq_or_ne y x with rfl | hyx
      · simp
      · simpa [hyx] using hM y
    · rcases eq_or_ne y x with rfl | hyx
      · simp
      · simpa [hyx] using h1 y (by simp [hyx, hy])

theorem prodU_weyl (w : Z → Fin q × Fin q) : ProdU Z (weyl w) := by
  rw [BufferDecay.weyl_eq_productOp]
  refine prodU_productOp Z (fun x => ?_) fun x hx => ?_
  · unfold BufferDecay.weylFactor
    split_ifs
    exacts [siteWeyl_mem_unitary _, one_mem _]
  · rw [BufferDecay.weylFactor, dif_neg hx]

/-- The expansion of a local operator in product unitaries, for a seminorm of a linear image. -/
theorem seminorm_expand [NeZero q] (N : Seminorm ℂ (Op V q)) {S : Finset V} {O : Op V q} {κ : ℕ}
    (hO : SupportedOn S O) (hκ : #S ≤ κ) {T : Op V q → Op V q} (hT : IsLinearMap ℂ T) {b : ℝ}
    (h : ∀ P, ProdU S P → N (T P) ≤ b) : N (T O) ≤ (q : ℝ) ^ (2 * κ) * ‖O‖ * b := by
  have hb : 0 ≤ b := (apply_nonneg N _).trans (h _ (prodU_weyl (fun _ => (0, 0))))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h1 : T O = ∑ w : S → Fin q × Fin q, weylCoeff O w • T (weyl w) := by
    conv_lhs => rw [← hO.sum_weyl]
    rw [← hT.mk'_apply, map_sum]
    exact sum_congr rfl fun w _ => by rw [map_smul]; rfl
  rw [h1]
  calc N (∑ w : S → Fin q × Fin q, weylCoeff O w • T (weyl w))
      ≤ ∑ w : S → Fin q × Fin q, ‖weylCoeff O w‖ * b := by
        refine (seminorm_sum_le N _ _).trans (sum_le_sum fun w _ => ?_)
        rw [map_smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (h _ (prodU_weyl w)) (norm_nonneg _)
    _ = (∑ w : S → Fin q × Fin q, ‖weylCoeff O w‖) * b := (sum_mul _ _ _).symm
    _ ≤ (q : ℝ) ^ (2 * κ) * ‖O‖ * b := by
        refine mul_le_mul_of_nonneg_right ((sum_norm_weylCoeff_le S O).trans ?_) hb
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega)) (norm_nonneg _)

end ProductUnitaries

/-! ### The ordered norm for two sets of spins -/

section OrderedNorm
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The algebra of the operators supported on `Z`. -/
def supAlg (q : ℕ) (Z : Finset V) : Subalgebra ℂ (Op V q) where
  carrier := {O | SupportedOn Z O}
  mul_mem' h h' := SupportedOn.mul h h'
  one_mem' := SupportedOn.one Z
  add_mem' h h' := SupportedOn.add h h'
  zero_mem' := supportedOn_zero Z
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]; exact (SupportedOn.one Z).smul c

theorem mem_supAlg {Z : Finset V} {O : Op V q} : O ∈ supAlg q Z ↔ SupportedOn Z O := Iff.rfl

theorem orderedSpan_spins {A C : Finset V} (h : Disjoint A C) :
    OrderedSpan (supAlg q Cᶜ) (supAlg q Aᶜ) := by
  intro W
  choose P₁ P₂ h1 h2 h3 using fun w : ↥(univ : Finset V) → Fin q × Fin q => (prodU_weyl w).split Cᶜ
  refine ⟨_, (↥(univ : Finset V) → Fin q × Fin q), inferInstance, fun w => weylCoeff W w • P₁ w, P₂,
    fun w => ?_, fun w => ?_, ?_, rfl⟩
  · exact ((h1 w).supportedOn.mono inter_subset_right).smul _
  · refine (h2 w).supportedOn.mono fun x hx => ?_
    have hx' : x ∈ C := by simpa using hx
    exact mem_compl.mpr fun hA => Finset.disjoint_left.mp h hA hx'
  · conv_lhs => rw [← (SupportedOn.univ W).sum_weyl]
    exact sum_congr rfl fun w _ => by rw [h3 w, Matrix.smul_mul]

/-- The ordered norm `ν` of Eq. (125) for the ends `A` and `C`, as a seminorm. -/
def nuS (q : ℕ) {A C : Finset V} (h : Disjoint A C) : Seminorm ℂ (Op V q) :=
  orderedSeminorm (orderedSpan_spins h)

variable {A C A' C' : Finset V} {h : Disjoint A C} {W X R : Op V q}

theorem nuS_apply : nuS q h W = orderedNorm (supAlg q Cᶜ) (supAlg q Aᶜ) W := rfl

theorem norm_le_one_of_unitary {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) : ‖U‖ ≤ 1 := PressureIntegral.norm_unitary_le hU

/-- Contractions on `BC` are absorbed on the right. -/
theorem nuS_mul_le (hR : SupportedOn Aᶜ R) (h1 : ‖R‖ ≤ 1) : nuS q h (W * R) ≤ nuS q h W :=
  (orderedNorm_mul_right_le (orderedSpan_spins h) (mem_supAlg.mpr hR) W).trans
    (mul_le_of_le_one_right (orderedNorm_nonneg _ _ _) h1)

theorem nuS_product_le (hX : SupportedOn Cᶜ X) (hR : SupportedOn Aᶜ R) :
    nuS q h (X * R) ≤ ‖X‖ * ‖R‖ := orderedNorm_mul_le (mem_supAlg.mpr hX) (mem_supAlg.mpr hR)

theorem nuS_one_le : nuS q h 1 ≤ 1 := orderedNorm_one_le

/-- Moving spins of the buffer to the ends increases the ordered norm. -/
theorem nuS_mono {h' : Disjoint A' C'} (hA : A ⊆ A') (hC : C ⊆ C') (W : Op V q) :
    nuS q h W ≤ nuS q h' W := by
  refine csInf_le_csInf ⟨‖W‖, fun _ => norm_le_of_mem_orderedCosts⟩ (orderedSpan_spins h' W) ?_
  rintro c ⟨J, _, L, R, hL, hR, e, rfl⟩
  exact ⟨J, inferInstance, L, R,
    fun j => SupportedOn.mono (mem_supAlg.mp (hL j)) (compl_subset_compl.mpr hC),
    fun j => SupportedOn.mono (mem_supAlg.mp (hR j)) (compl_subset_compl.mpr hA), e, rfl⟩

/-- A bound for all partitions at once. -/
theorem exists_nuS_le (V : Type) [Fintype V] [DecidableEq V] (q : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (A C : Finset V) (h : Disjoint A C) (W : Op V q), nuS q h W ≤ M * ‖W‖ := by
  classical
  choose! M h1 h2 using fun (p : {p : Finset V × Finset V // Disjoint p.1 p.2}) =>
    exists_orderedNorm_le (orderedSpan_spins (q := q) p.2)
  refine ⟨1 + ∑ p, M p, le_add_of_nonneg_right (sum_nonneg fun p _ => zero_le_one.trans (h1 p)),
    fun A C h W => ?_⟩
  refine (h2 ⟨(A, C), h⟩ W).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have := single_le_sum (f := M) (fun p _ => zero_le_one.trans (h1 p)) (mem_univ ⟨(A, C), h⟩)
  linarith

/-- The ordered norm on the spins bounds the one on three systems. -/
theorem nu_submatrix_le [NeZero q] (h : Disjoint A C) (W : Op V q) :
    nu (W.submatrix (BufferDecay.spinTri A C h q) (BufferDecay.spinTri A C h q)) ≤ nuS q h W := by
  set e := BufferDecay.spinTri A C h q with he
  let c₀ : Word C q := fun _ => 0
  let a₀ : Word A q := fun _ => 0
  have hA : ∀ p, ∀ v (hv : v ∈ A), e p v = p.1.1 ⟨v, hv⟩ := fun p v hv => by
    simp [he, BufferDecay.spinTri, hv]
  have hC : ∀ p, ∀ v (hv : v ∈ C), e p v = p.2 ⟨v, hv⟩ := fun p v hv => by
    have : v ∉ A := Finset.disjoint_right.mp h hv
    simp [he, BufferDecay.spinTri, hv, this]
  have hB : ∀ p, ∀ v (hv : v ∈ BufferDecay.buffer A C), e p v = p.1.2 ⟨v, hv⟩ := fun p v hv => by
    have h1 : v ∉ A ∧ v ∉ C := by simpa using hv
    simp [he, BufferDecay.spinTri, h1.1, h1.2]
  -- operators off `C` and off `A`
  have hL : ∀ L : Op V q, SupportedOn Cᶜ L → ∃ L' : Matrix (Word A q × Word (BufferDecay.buffer A C) q)
      (Word A q × Word (BufferDecay.buffer A C) q) ℂ, L.submatrix e e = onAB (Word C q) L' := by
    intro L hL
    refine ⟨of fun p p' => L (e (p, c₀)) (e (p', c₀)), ?_⟩
    ext ⟨p, c⟩ ⟨p', c'⟩
    rw [submatrix_apply, onAB_apply, of_apply]
    split_ifs with hc
    · subst hc
      refine hL.same _ _ _ _ (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
      · have hv' : v ∈ C := by simpa using hv
        rw [hC _ v hv', hC _ v hv']
      · have hv' : v ∈ C := by simpa using hv
        rw [hC _ v hv', hC _ v hv']
      all_goals
        have hv' : v ∉ C := by simpa using hv
        by_cases hvA : v ∈ A
        · rw [hA _ v hvA, hA _ v hvA]
        · have hvB : v ∈ BufferDecay.buffer A C := by simp [hvA, hv']
          rw [hB _ v hvB, hB _ v hvB]
    · refine hL.zero _ _ fun h1 => hc (funext fun v => ?_)
      have := h1 v.1 (by simp)
      rwa [hC _ v.1 v.2, hC _ v.1 v.2] at this
  have hR : ∀ R : Op V q, SupportedOn Aᶜ R → ∃ R' : Matrix (Word (BufferDecay.buffer A C) q × Word C q)
      (Word (BufferDecay.buffer A C) q × Word C q) ℂ, R.submatrix e e = onBC (Word A q) R' := by
    intro R hR
    refine ⟨of fun p p' => R (e ((a₀, p.1), p.2)) (e ((a₀, p'.1), p'.2)), ?_⟩
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    rw [submatrix_apply, onBC_apply, of_apply]
    split_ifs with ha
    · subst ha
      refine hR.same _ _ _ _ (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
      · have hv' : v ∈ A := by simpa using hv
        rw [hA _ v hv', hA _ v hv']
      · have hv' : v ∈ A := by simpa using hv
        rw [hA _ v hv', hA _ v hv']
      all_goals
        have hv' : v ∉ A := by simpa using hv
        by_cases hvC : v ∈ C
        · rw [hC _ v hvC, hC _ v hvC]
        · have hvB : v ∈ BufferDecay.buffer A C := by simp [hvC, hv']
          rw [hB _ v hvB, hB _ v hvB]
    · refine hR.zero _ _ fun h1 => ha (funext fun v => ?_)
      have := h1 v.1 (by simp)
      rwa [hA _ v.1 v.2, hA _ v.1 v.2] at this
  haveI : Nonempty (Word A q) := ⟨a₀⟩
  haveI : Nonempty (Word C q) := ⟨c₀⟩
  refine le_csInf (orderedSpan_spins h W) ?_
  rintro _ ⟨J, _, L, M, hL1, hM1, rfl, rfl⟩
  choose L' hL' using fun j => hL (L j) (hL1 j)
  choose M' hM' using fun j => hR (M j) (hM1 j)
  let φ : Op V q →⋆ₐ[ℂ] _ := Gibbs.renameOp e
  have hφ : ∀ O : Op V q, φ O = O.submatrix e e := fun _ => rfl
  have e1 : (∑ j, L j * M j).submatrix e e = ∑ j, onAB (Word C q) (L' j) * onBC (Word A q) (M' j) := by
    rw [← hφ, map_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul, hφ, hφ, hL', hM']
  rw [e1]
  refine (nu_sum_mul_le L' M').trans (sum_le_sum fun j _ => ?_)
  have h1 : ‖L' j‖ ≤ ‖L j‖ := by
    rw [← PressureIntegral.norm_onAB (C := Word C q) (L' j), ← hL', ← hφ]; exact norm_starAlgHom_le _ _
  have h2 : ‖M' j‖ ≤ ‖M j‖ := by
    rw [← PressureIntegral.norm_onBC (A := Word A q) (M' j), ← hM', ← hφ]; exact norm_starAlgHom_le _ _
  exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

end OrderedNorm

/-! ### Words of evolutions and pulses -/

/-- One letter of a word: an evolution of duration `τ` with the terms `k e`, or an instantaneous unitary
`u` on the spins in `Z`. -/
inductive Letter (V : Type) (ι : Type*) (q : ℕ)
  | evol (τ : ℝ) (k : ι → Op V q)
  | pulse (Z : Finset V) (u : Op V q)

/-- The supports of the terms, the ordinary terms, and bounds on the norms of the ordinary terms. -/
structure Frame (V : Type) (ι : Type*) where
  S : ι → Finset V
  ord : ι → Prop
  wt : ι → ℝ

/-- The two ends of a partition, and the terms that are deleted from all Hamiltonians. -/
structure Ends (V : Type) (ι : Type*) where
  A : Finset V
  C : Finset V
  X : ι → Prop

section Words
variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ}

/-- The duration of a letter. Pulses are instantaneous. -/
def Letter.time : Letter V ι q → ℝ
  | .evol τ _ => τ
  | .pulse _ _ => 0

/-- The duration of a word. -/
def dur (w : List (Letter V ι q)) : ℝ := (w.map Letter.time).sum

variable (F : Frame V ι)

/-- The terms inside `Z`. -/
def gen (Z : Finset V) (k : ι → Op V q) : Op V q := ∑ e with F.S e ⊆ Z, k e

/-- The part of a letter inside `Z`. -/
def op (Z : Finset V) : Letter V ι q → Op V q
  | .evol τ k => ex (gen F Z k) τ
  | .pulse Z' u => if Z' ⊆ Z then u else 1

/-- The evolution of a word inside `Z`. The first letter is the last one in time. -/
def ev (Z : Finset V) (w : List (Letter V ι q)) : Op V q := (w.map (op F Z)).prod

/-- The families of terms that are admitted in a Hamiltonian. -/
structure Fam (X : ι → Prop) (k : ι → Op V q) : Prop where
  herm : ∀ e, (k e).IsHermitian
  supp : ∀ e, SupportedOn (F.S e) (k e)
  le : ∀ e, F.ord e → ‖k e‖ ≤ F.wt e
  del : ∀ e, X e → k e = 0

/-- The admissible pulses: unitaries inside one end, and one-site unitaries. -/
structure Pul (A C : Finset V) (Z : Finset V) (u : Op V q) : Prop where
  unit : u ∈ unitary (Op V q)
  supp : SupportedOn Z u
  small : Z ⊆ A ∨ Z ⊆ C ∨ #Z ≤ 1

/-- The admissible letters. -/
def Adm (σ : Ends V ι) : Letter V ι q → Prop
  | .evol τ k => 0 ≤ τ ∧ Fam F σ.X k
  | .pulse Z u => Pul σ.A σ.C Z u

/-- The admissible words. -/
def AdmW (σ : Ends V ι) (w : List (Letter V ι q)) : Prop := ∀ l ∈ w, Adm F σ l

variable {F} {σ : Ends V ι} {Z Z' : Finset V} {k : ι → Op V q} {l : Letter V ι q}
  {w w' : List (Letter V ι q)} {s v T : ℝ}

omit [Fintype V] [DecidableEq V] [Fintype ι] in
@[simp] theorem dur_nil : dur ([] : List (Letter V ι q)) = 0 := rfl

omit [Fintype V] [DecidableEq V] [Fintype ι] in
@[simp] theorem dur_cons : dur (l :: w) = l.time + dur w := by simp [dur]

omit [Fintype V] [DecidableEq V] [Fintype ι] in
@[simp] theorem dur_append : dur (w ++ w') = dur w + dur w' := by simp [dur]

@[simp] theorem ev_nil : ev F Z ([] : List (Letter V ι q)) = 1 := rfl

@[simp] theorem ev_cons : ev F Z (l :: w) = op F Z l * ev F Z w := by simp [ev]

theorem ev_append : ev F Z (w ++ w') = ev F Z w * ev F Z w' := by simp [ev]

theorem op_evol : op F Z (.evol s k) = ex (gen F Z k) s := rfl

omit [Fintype ι] in
theorem admW_nil : AdmW F σ ([] : List (Letter V ι q)) := by simp [AdmW]

omit [Fintype ι] in
theorem admW_cons : AdmW F σ (l :: w) ↔ Adm F σ l ∧ AdmW F σ w := by simp [AdmW]

omit [Fintype ι] in
theorem admW_append : AdmW F σ (w ++ w') ↔ AdmW F σ w ∧ AdmW F σ w' := by
  simp [AdmW, or_imp, forall_and]

omit [Fintype ι] in
theorem Adm.time_nonneg (h : Adm F σ l) : 0 ≤ l.time := by
  cases l with
  | evol τ k => exact h.1
  | pulse Z u => exact le_rfl

omit [Fintype ι] in
theorem AdmW.dur_nonneg (h : AdmW F σ w) : 0 ≤ dur w := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [admW_cons] at h
    rw [dur_cons]
    exact add_nonneg h.1.time_nonneg (ih h.2)

theorem gen_isHermitian {X : ι → Prop} (h : Fam F X k) (Z : Finset V) : (gen F Z k).IsHermitian := by
  rw [IsHermitian, gen, conjTranspose_sum]
  exact sum_congr rfl fun e _ => (h.herm e).eq

theorem gen_supportedOn {X : ι → Prop} (h : Fam F X k) (Z : Finset V) : SupportedOn Z (gen F Z k) :=
  SupportedOn.sum fun e he => (h.supp e).mono (mem_filter.mp he).2

theorem supportedOn_ex {K : Op V q} (h : SupportedOn Z K) (s : ℝ) : SupportedOn Z (ex K s) :=
  (h.smul _).exp

theorem Adm.op_mem_unitary (h : Adm F σ l) (Z : Finset V) : op F Z l ∈ unitary (Op V q) := by
  cases l with
  | evol τ k => exact ex_mem_unitary (gen_isHermitian h.2 Z) τ
  | pulse Z' u =>
    change (if Z' ⊆ Z then u else 1) ∈ _
    split_ifs
    exacts [h.unit, one_mem _]

theorem Adm.op_supportedOn (h : Adm F σ l) (Z : Finset V) : SupportedOn Z (op F Z l) := by
  cases l with
  | evol τ k => exact supportedOn_ex (gen_supportedOn h.2 Z) τ
  | pulse Z' u =>
    change SupportedOn Z (if Z' ⊆ Z then u else 1)
    split_ifs with h1
    exacts [h.supp.mono h1, SupportedOn.one _]

theorem AdmW.ev_mem_unitary (h : AdmW F σ w) (Z : Finset V) : ev F Z w ∈ unitary (Op V q) := by
  induction w with
  | nil => exact one_mem _
  | cons l w ih =>
    rw [admW_cons] at h
    rw [ev_cons]
    exact mul_mem (h.1.op_mem_unitary Z) (ih h.2)

theorem AdmW.ev_supportedOn (h : AdmW F σ w) (Z : Finset V) : SupportedOn Z (ev F Z w) := by
  induction w with
  | nil => exact SupportedOn.one _
  | cons l w ih =>
    rw [admW_cons] at h
    rw [ev_cons]
    exact (h.1.op_supportedOn Z).mul (ih h.2)

/-! #### Deleting terms -/

open Classical in
/-- The letter without the terms and pulses that are not inside `Z`. -/
def Letter.cut (F : Frame V ι) (Z : Finset V) : Letter V ι q → Letter V ι q
  | .evol τ k => .evol τ fun e => if F.S e ⊆ Z then k e else 0
  | .pulse Z' u => if Z' ⊆ Z then .pulse Z' u else .pulse ∅ 1

theorem op_cut (l : Letter V ι q) : op F univ (l.cut F Z) = op F Z l := by
  cases l with
  | evol τ k =>
    rw [Letter.cut, op_evol, op_evol]
    congr 1
    simp [gen, sum_filter]
  | pulse Z' u =>
    rw [Letter.cut]
    split_ifs with h <;> simp [op, h]

omit [Fintype ι] in
theorem time_cut (l : Letter V ι q) : (l.cut F Z).time = l.time := by
  cases l with
  | evol τ k => rfl
  | pulse Z' u =>
    rw [Letter.cut]
    split_ifs <;> rfl

omit [Fintype ι] in
theorem Fam.ite {X Y : ι → Prop} (h : Fam F X k) [DecidablePred Y] :
    Fam F X fun e => if Y e then k e else 0 where
  herm e := by split_ifs; exacts [h.herm e, isHermitian_zero]
  supp e := by split_ifs; exacts [h.supp e, supportedOn_zero _]
  le e he := by
    split_ifs
    · exact h.le e he
    · rw [norm_zero]; exact (norm_nonneg _).trans (h.le e he)
  del e he := by rw [h.del e he, ite_self]

omit [Fintype ι] in
theorem Adm.cut (h : Adm F σ l) (Z : Finset V) : Adm F σ (l.cut F Z) := by
  cases l with
  | evol τ k => exact ⟨h.1, h.2.ite⟩
  | pulse Z' u =>
    rw [Letter.cut]
    split_ifs
    · exact h
    · exact ⟨one_mem _, SupportedOn.one _, Or.inl (empty_subset _)⟩

/-! #### Prefixes with a time budget -/

/-- `W` is the evolution of an admissible word that leaves the time `v` of the total budget `T`. -/
def Pre (F : Frame V ι) (σ : Ends V ι) (T v : ℝ) (W : Op V q) : Prop :=
  ∃ w, AdmW F σ w ∧ dur w + v ≤ T ∧ W = ev F univ w

namespace Pre
variable {W : Op V q}

theorem one (h : v ≤ T) : Pre F σ T v (1 : Op V q) := ⟨[], admW_nil, by simpa using h, rfl⟩

theorem mono (h : Pre F σ T v W) {v' : ℝ} (hv : v' ≤ v) : Pre F σ T v' W := by
  obtain ⟨w, h1, h2, h3⟩ := h
  exact ⟨w, h1, by linarith, h3⟩

theorem mul_op (h : Pre F σ T (l.time + v) W) (hl : Adm F σ l) (Z : Finset V) :
    Pre F σ T v (W * op F Z l) := by
  obtain ⟨w, h1, h2, rfl⟩ := h
  refine ⟨w ++ [l.cut F Z], ?_, ?_, ?_⟩
  · rw [admW_append, admW_cons]
    exact ⟨h1, hl.cut Z, admW_nil⟩
  · rw [dur_append, dur_cons, dur_nil, time_cut]; linarith
  · rw [ev_append, ev_cons, ev_nil, op_cut, Matrix.mul_one]

theorem mul_ex (h : Pre F σ T (s + v) W) (hs : 0 ≤ s) (hk : Fam F σ.X k) (Z : Finset V) :
    Pre F σ T v (W * ex (gen F Z k) s) :=
  mul_op (l := .evol s k) h ⟨hs, hk⟩ Z

theorem mul_pulse (h : Pre F σ T v W) {u : Op V q} (hu : Pul σ.A σ.C Z u) : Pre F σ T v (W * u) := by
  have := mul_op (l := .pulse Z u) (by simpa [Letter.time] using h) hu univ
  simpa [op] using this

theorem mul_site (h : Pre F σ T v W) {u : Op V q} {x : V} (hu : u ∈ unitary (Op V q))
    (hx : SupportedOn {x} u) : Pre F σ T v (W * u) :=
  h.mul_pulse ⟨hu, hx, Or.inr (Or.inr (card_singleton x).le)⟩

theorem mul_prodU {P : Op V q} (hP : ProdU Z P) : ∀ {W : Op V q}, Pre F σ T v W → Pre F σ T v (W * P) := by
  induction hP with
  | one => intro W h; rwa [Matrix.mul_one]
  | mul _ hu hs _ ih =>
    intro W h
    rw [← Matrix.mul_assoc]
    exact ih (h.mul_site hu hs)

theorem mul_ev (Z : Finset V) : ∀ {w : List (Letter V ι q)} {W : Op V q} {v : ℝ}, AdmW F σ w →
    Pre F σ T (dur w + v) W → Pre F σ T v (W * ev F Z w) := by
  intro w
  induction w with
  | nil => intro W v _ h; simpa using h
  | cons l w ih =>
    intro W v hw h
    rw [admW_cons] at hw
    rw [ev_cons, ← Matrix.mul_assoc]
    refine ih hw.2 (mul_op ?_ hw.1 Z)
    rwa [dur_cons, add_assoc] at h

theorem mem_unitary (h : Pre F σ T v W) : W ∈ unitary (Op V q) := by
  obtain ⟨w, h1, -, rfl⟩ := h
  exact h1.ev_mem_unitary univ

end Pre

end Words

/-! ### Twisted commutators -/

section Twisted
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The operator `D_O = O P - P (Q† O Q)` of Section 15.3, for two propagators `P` and `Q`. -/
def tw (O P Q : Matrix n n ℂ) : Matrix n n ℂ := O * P - P * (Qᴴ * O * Q)

variable {P Q : Matrix n n ℂ}

omit [DecidableEq n] in
theorem isLinearMap_tw (W P Q R : Matrix n n ℂ) : IsLinearMap ℂ fun O => W * tw O P Q * R where
  map_add O O' := by
    simp only [tw, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul]; abel
  map_smul c O := by
    simp only [tw, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]

/-- **The product rule in Eq. (385).** -/
theorem tw_mul (hQ : Q ∈ unitary (Matrix n n ℂ)) (O O' : Matrix n n ℂ) :
    tw (O * O') P Q = O * tw O' P Q + tw O P Q * (Qᴴ * O' * Q) := by
  have h1 : ∀ X : Matrix n n ℂ, Q * (Qᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, show Q * Qᴴ = 1 from Unitary.mul_star_self_of_mem hQ, Matrix.one_mul]
  simp only [tw, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1]
  abel

theorem tw_one (hQ : Q ∈ unitary (Matrix n n ℂ)) : tw 1 P Q = 0 := by
  rw [tw, Matrix.mul_one, show Qᴴ * Q = 1 from Unitary.star_mul_self_of_mem hQ, Matrix.mul_one,
    Matrix.one_mul, sub_self]

omit [DecidableEq n] in
/-- A common factor of both propagators is moved to the left. -/
theorem tw_move {O a a' : Matrix n n ℂ} (h : O * a = a * (a'ᴴ * O * a')) (P Q : Matrix n n ℂ) :
    tw O (a * P) (a' * Q) = a * tw (a'ᴴ * O * a') P Q := by
  simp only [tw, conjTranspose_mul, Matrix.mul_sub, ← Matrix.mul_assoc, h]

omit [DecidableEq n] in
/-- Right factors that commute with both propagators. -/
theorem tw_mul_right {O Y : Matrix n n ℂ} (hP : Commute Y P) (hQ : Commute Y Q) :
    tw (O * Y) P Q = tw O P Q * Y := by
  have h1 : ∀ X : Matrix n n ℂ, Y * (P * X) = P * (Y * X) := fun X => by
    rw [← Matrix.mul_assoc, hP.eq, Matrix.mul_assoc]
  simp only [tw, Matrix.sub_mul, Matrix.mul_assoc, hP.eq, hQ.eq]

theorem tw_eq_zero (hQ : Q ∈ unitary (Matrix n n ℂ)) {O : Matrix n n ℂ} (hP : Commute O P)
    (hOQ : Commute O Q) : tw O P Q = 0 := by
  rw [tw, Matrix.mul_assoc, hOQ.eq, ← Matrix.mul_assoc Qᴴ,
    show Qᴴ * Q = 1 from Unitary.star_mul_self_of_mem hQ, Matrix.one_mul, hP.eq, sub_self]

end Twisted

section SiteBounds
variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ}

/-- The product rule for products of one-site unitaries. -/
theorem tw_prodU_le (N : Seminorm ℂ (Op V q)) {Φ : Op V q → Prop} {Z₁ Z' : Finset V} {P Q : Op V q}
    {b : ℝ} (hQ : Q ∈ unitary (Op V q)) (hQZ : SupportedOn Z' Q) (hZ : Z₁ ⊆ Z')
    (hΦ : ∀ W u x, x ∈ Z₁ → u ∈ unitary (Op V q) → SupportedOn {x} u → Φ W → Φ (W * u))
    (hb : ∀ x ∈ Z₁, ∀ u ∈ unitary (Op V q), SupportedOn {x} u → ∀ W R, Φ W → ‖R‖ ≤ 1 →
      SupportedOn Z' R → N (W * tw u P Q * R) ≤ b)
    {Z₂ : Finset V} {U : Op V q} (hU : ProdU Z₂ U) : Z₂ ⊆ Z₁ → ∀ W R, Φ W → ‖R‖ ≤ 1 →
      SupportedOn Z' R → N (W * tw U P Q * R) ≤ #Z₂ * b := by
  induction hU with
  | one =>
    intro _ W R _ _ _
    rw [tw_one hQ, Matrix.mul_zero, Matrix.zero_mul, map_zero, card_empty, Nat.cast_zero, zero_mul]
  | @mul x Z₂ u U hx hu hs hU ih =>
    intro hZ₂ W R hW hR hRZ
    have hxZ : x ∈ Z₁ := hZ₂ (mem_insert_self _ _)
    have hZ₂' : Z₂ ⊆ Z₁ := (subset_insert _ _).trans hZ₂
    have hR' : ‖Qᴴ * U * Q * R‖ ≤ 1 := by
      refine (norm_mul_le _ _).trans (mul_le_one₀ (norm_le_one_of_unitary ?_) (norm_nonneg _) hR)
      exact mul_mem (mul_mem (Unitary.star_mem hQ) hU.mem_unitary) hQ
    have hRZ' : SupportedOn Z' (Qᴴ * U * Q * R) :=
      ((hQZ.conjTranspose.mul (hU.supportedOn.mono (hZ₂'.trans hZ))).mul hQZ).mul hRZ
    have h1 := ih hZ₂' (W * u) R (hΦ W u x hxZ hu hs hW) hR hRZ
    have h2 := hb x hxZ u hu hs W _ hW hR' hRZ'
    have e : W * tw (u * U) P Q * R = W * u * tw U P Q * R + W * tw u P Q * (Qᴴ * U * Q * R) := by
      rw [tw_mul hQ]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [e, card_insert_of_notMem hx]
    refine (map_add_le_add N _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast; ring

variable {F : Frame V ι} {σ : Ends V ι}

/-- Conjugation of a one-site unitary by a pulse. -/
theorem pulse_move {Z Z' Z₀ : Finset V} {p u : Op V q} {x : V} (hp : Pul σ.A σ.C Z₀ p)
    (hZ : Z' ⊆ Z) (hA : Disjoint Z' σ.A) (hC : Disjoint Z' σ.C) (hx : x ∈ Z') (hu : SupportedOn {x} u) :
    u * op F Z (.pulse Z₀ p) = op F Z (.pulse Z₀ p) * ((op F Z' (.pulse Z₀ p))ᴴ * u *
      op F Z' (.pulse Z₀ p)) ∧
    SupportedOn {x} ((op F Z' (.pulse Z₀ p))ᴴ * u * op F Z' (.pulse Z₀ p)) := by
  have hunit : (op F Z' (.pulse Z₀ p))ᴴ * op F Z' (.pulse Z₀ p) = 1 :=
    Unitary.star_mul_self_of_mem (Adm.op_mem_unitary (σ := σ) (l := .pulse Z₀ p) hp Z')
  by_cases hx0 : x ∈ Z₀
  · -- a pulse at the same site
    have h1 : Z₀ = {x} := by
      rcases hp.small with h | h | h
      · exact absurd (h hx0) (Finset.disjoint_left.mp hA hx)
      · exact absurd (h hx0) (Finset.disjoint_left.mp hC hx)
      · exact Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hx0, fun y hy => Finset.card_le_one.mp h y hy x hx0⟩
    subst h1
    have h2 : ({x} : Finset V) ⊆ Z' := singleton_subset_iff.mpr hx
    have e : ∀ Z'' : Finset V, {x} ⊆ Z'' → op F Z'' (.pulse {x} p) = p := fun Z'' h => if_pos h
    rw [e Z' h2, e Z (h2.trans hZ)]
    refine ⟨?_, (hp.supp.conjTranspose.mul hu).mul hp.supp⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show p * pᴴ = 1 from
      Unitary.mul_star_self_of_mem hp.unit, Matrix.one_mul]
  · -- all other pulses commute with `u`
    have h1 : Commute u p := hu.commute hp.supp (disjoint_singleton_left.mpr hx0)
    have h2 : ∀ Z'' : Finset V, Commute u (op F Z'' (.pulse Z₀ p)) := fun Z'' => by
      change Commute u (if Z₀ ⊆ Z'' then p else 1)
      split_ifs
      exacts [h1, Commute.one_right u]
    have h3 : (op F Z' (.pulse Z₀ p))ᴴ * u * op F Z' (.pulse Z₀ p) = u := by
      rw [Matrix.mul_assoc, (h2 Z').eq, ← Matrix.mul_assoc, hunit, Matrix.one_mul]
    rw [h3]
    exact ⟨(h2 Z).eq, hu⟩

end SiteBounds

section LiebRobinson
variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ} [NeZero q]

/-- One commutator with a local operator, in terms of the bounds `b` for one-site unitaries. -/
theorem tw_commutator_le (N : Seminorm ℂ (Op V q)) {Φ : Op V q → Prop} {Z₁ Z' S : Finset V}
    {P Q O u : Op V q} {b : ℝ} {κ : ℕ} {x : V} (hQ : Q ∈ unitary (Op V q)) (hQZ : SupportedOn Z' Q)
    (hZ : Z₁ ⊆ Z')
    (hΦ : ∀ W u x, x ∈ Z₁ → u ∈ unitary (Op V q) → SupportedOn {x} u → Φ W → Φ (W * u))
    (hb : ∀ x ∈ Z₁, ∀ u ∈ unitary (Op V q), SupportedOn {x} u → ∀ W R, Φ W → ‖R‖ ≤ 1 →
      SupportedOn Z' R → N (W * tw u P Q * R) ≤ b)
    (hx : x ∈ Z₁) (hu : u ∈ unitary (Op V q)) (hux : SupportedOn {x} u) (hO : SupportedOn S O)
    (hS : S ⊆ Z₁) (hκ : #S ≤ κ) {W R : Op V q} (hW : Φ W) (hR : ‖R‖ ≤ 1) (hRZ : SupportedOn Z' R) :
    N (W * tw (O * u - u * O) P Q * R) ≤ 2 * (κ + 1) * (q : ℝ) ^ (2 * κ) * ‖O‖ * b := by
  have hb0 : 0 ≤ b := (apply_nonneg N _).trans (hb x hx u hu hux W R hW hR hRZ)
  have hL := isLinearMap_tw W P Q R
  have hprod : ∀ {U : Op V q}, ProdU S U → ∀ W R, Φ W → ‖R‖ ≤ 1 → SupportedOn Z' R →
      N (W * tw U P Q * R) ≤ κ * b := fun hU W R h1 h2 h3 =>
    (tw_prodU_le N hQ hQZ hZ hΦ hb hU hS W R h1 h2 h3).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hκ) hb0)
  have hΦU : ∀ {S' : Finset V} {U : Op V q}, ProdU S' U → S' ⊆ Z₁ → ∀ W, Φ W → Φ (W * U) := by
    intro S' U hU
    induction hU with
    | one => intro _ W h; rwa [Matrix.mul_one]
    | mul _ hu hs _ ih =>
      intro hS' W h
      rw [← Matrix.mul_assoc]
      exact ih ((subset_insert _ _).trans hS') _ (hΦ _ _ _ (hS' (mem_insert_self _ _)) hu hs h)
  -- right factors
  have hright : ∀ {S' : Finset V} {U : Op V q}, S' ⊆ Z₁ → U ∈ unitary (Op V q) → SupportedOn S' U →
      ‖Qᴴ * U * Q * R‖ ≤ 1 ∧ SupportedOn Z' (Qᴴ * U * Q * R) := fun hS' hU hUS => by
    refine ⟨(norm_mul_le _ _).trans (mul_le_one₀ (norm_le_one_of_unitary ?_) (norm_nonneg _) hR), ?_⟩
    · exact mul_mem (mul_mem (Unitary.star_mem hQ) hU) hQ
    · exact ((hQZ.conjTranspose.mul (hUS.mono (hS'.trans hZ))).mul hQZ).mul hRZ
  have e : ∀ O₁ O₂ : Op V q, W * tw (O₁ * O₂) P Q * R =
      W * O₁ * tw O₂ P Q * R + W * tw O₁ P Q * (Qᴴ * O₂ * Q * R) := fun O₁ O₂ => by
    rw [tw_mul hQ]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have h1 : N (W * tw (O * u) P Q * R) ≤ (q : ℝ) ^ (2 * κ) * ‖O‖ * ((κ + 1) * b) := by
    refine seminorm_expand N hO hκ (T := fun O => W * tw (O * u) P Q * R)
      ⟨fun O O' => by rw [Matrix.add_mul]; exact hL.map_add _ _,
        fun c O => by rw [Matrix.smul_mul]; exact hL.map_smul c _⟩ fun U hU => ?_
    beta_reduce
    rw [e]
    have h2 := hright (singleton_subset_iff.mpr hx) hu hux
    refine (map_add_le_add N _ _).trans ((add_le_add (hb x hx u hu hux _ R (hΦU hU hS W hW) hR hRZ)
      (hprod hU W _ hW h2.1 h2.2)).trans_eq (by ring))
  have h2 : N (W * tw (u * O) P Q * R) ≤ (q : ℝ) ^ (2 * κ) * ‖O‖ * ((κ + 1) * b) := by
    refine seminorm_expand N hO hκ (T := fun O => W * tw (u * O) P Q * R)
      ⟨fun O O' => by rw [Matrix.mul_add]; exact hL.map_add _ _,
        fun c O => by rw [Matrix.mul_smul]; exact hL.map_smul c _⟩ fun U hU => ?_
    beta_reduce
    rw [e]
    have h2 := hright hS hU.mem_unitary hU.supportedOn
    refine (map_add_le_add N _ _).trans ((add_le_add (hprod hU _ R (hΦ W u x hx hu hux hW) hR hRZ)
      (hb x hx u hu hux W _ hW h2.1 h2.2)).trans_eq (by ring))
  have h3 : W * tw (O * u - u * O) P Q * R = W * tw (O * u) P Q * R - W * tw (u * O) P Q * R := by
    have := (hL.mk').map_sub (O * u) (u * O)
    exact this
  rw [h3]
  refine (map_sub_le_add N _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- The speed in the bounds on ordinary regions. -/
def speed (q κ : ℕ) (d : ℝ) : ℝ := 2 * (κ + 1) * (q : ℝ) ^ (2 * κ) * d * Real.exp 1

variable {F : Frame V ι} {σ : Ends V ι}

omit [NeZero q] in
theorem gen_commutator (Z : Finset V) (k : ι → Op V q) (u : Op V q) :
    gen F Z k * u - u * gen F Z k = ∑ e, if F.S e ⊆ Z then k e * u - u * k e else 0 := by
  rw [gen, sum_mul, mul_sum, ← sum_sub_distrib, sum_filter]

open Classical in
/-- **Eqs. (385) and (386).** A Lieb-Robinson bound for any seminorm that absorbs contractions on `Z'` on the
right. The sets `g m` are nested: every term that meets `g (m + 1)` is ordinary and lies in `g m`. -/
theorem lr_site (N : Seminorm ℂ (Op V q)) {Φ : ℝ → Op V q → Prop} {Z Z' : Finset V} {Y : Op V q}
    {G d : ℝ} {g : ℕ → Finset V} {κ : ℕ} (hG : 0 ≤ G) (hd : 0 ≤ d)
    (hΦ : ∀ (l : Letter V ι q) v W, Adm F σ l → Φ (l.time + v) W → Φ v (W * op F Z l))
    (hΦu : ∀ v W u x, x ∈ Z' → u ∈ unitary (Op V q) → SupportedOn {x} u → Φ v W → Φ v (W * u))
    (hN : ∀ w W R, AdmW F σ w → Φ (dur w) W → ‖R‖ ≤ 1 → SupportedOn Z' R →
      N (W * (ev F Z w * Y) * R) ≤ G)
    (hZ : Z' ⊆ Z) (hA : Disjoint Z' σ.A) (hC : Disjoint Z' σ.C) (hgZ : ∀ m, g m ⊆ Z')
    (hg : ∀ m, ∀ x ∈ g (m + 1), ∀ e, ¬ σ.X e → F.S e ⊆ Z → x ∈ F.S e →
      F.S e ⊆ g m ∧ F.ord e ∧ #(F.S e) ≤ κ)
    (hinc : ∀ m, ∀ x ∈ g (m + 1), ∑ e with F.ord e ∧ x ∈ F.S e, F.wt e ≤ d)
    (hwt : ∀ e, F.ord e → 0 ≤ F.wt e)
    (hY : ∀ m, ∀ x ∈ g (m + 1), ∀ u : Op V q, SupportedOn {x} u → Commute u Y) (m : ℕ) :
    ∀ x ∈ g (m + 1), ∀ u ∈ unitary (Op V q), SupportedOn {x} u → ∀ w W R, AdmW F σ w → Φ (dur w) W →
      ‖R‖ ≤ 1 → SupportedOn Z' R → N (W * tw u (ev F Z w * Y) (ev F Z' w) * R) ≤
        2 * G * Real.exp (-(m + 1 : ℕ)) * (Real.exp (speed q κ d * dur w) - 1) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  set Λ := speed q κ d with hΛ
  have hΛ0 : 0 ≤ Λ := by rw [hΛ, speed]; positivity
  -- the a priori bound
  have htriv : ∀ x ∈ Z', ∀ u ∈ unitary (Op V q), SupportedOn {x} u → ∀ w W R, AdmW F σ w → Φ (dur w) W →
      ‖R‖ ≤ 1 → SupportedOn Z' R → N (W * tw u (ev F Z w * Y) (ev F Z' w) * R) ≤ 2 * G := by
    intro x hx u hu hux w W R hw hW hR hRZ
    have e : W * tw u (ev F Z w * Y) (ev F Z' w) * R = W * u * (ev F Z w * Y) * R -
        W * (ev F Z w * Y) * ((ev F Z' w)ᴴ * u * ev F Z' w * R) := by
      simp only [tw, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hQ := hw.ev_mem_unitary Z'
    have hQZ := hw.ev_supportedOn Z'
    rw [e]
    refine (map_sub_le_add N _ _).trans ((add_le_add (hN w _ R hw (hΦu _ W u x hx hu hux hW) hR hRZ)
      (hN w W _ hw hW ?_ ?_)).trans_eq (by ring))
    · refine (norm_mul_le _ _).trans (mul_le_one₀ (norm_le_one_of_unitary ?_) (norm_nonneg _) hR)
      exact mul_mem (mul_mem (Unitary.star_mem hQ) hu) hQ
    · exact ((hQZ.conjTranspose.mul (hux.mono (singleton_subset_iff.mpr hx))).mul hQZ).mul hRZ
  -- one more step
  have key : ∀ m : ℕ, (∀ x ∈ g m, ∀ u ∈ unitary (Op V q), SupportedOn {x} u → ∀ w W R, AdmW F σ w →
      Φ (dur w) W → ‖R‖ ≤ 1 → SupportedOn Z' R → N (W * tw u (ev F Z w * Y) (ev F Z' w) * R) ≤
        2 * G * Real.exp (-(m : ℕ)) * Real.exp (Λ * dur w)) →
      ∀ x ∈ g (m + 1), ∀ w, AdmW F σ w → ∀ u ∈ unitary (Op V q), SupportedOn {x} u → ∀ W R,
        Φ (dur w) W → ‖R‖ ≤ 1 → SupportedOn Z' R → N (W * tw u (ev F Z w * Y) (ev F Z' w) * R) ≤
          2 * G * Real.exp (-(m + 1 : ℕ)) * (Real.exp (Λ * dur w) - 1) := by
    intro m ih x hx w
    induction w with
    | nil =>
      intro _ u hu hux W R _ _ _
      have : tw u (ev F Z ([] : List (Letter V ι q)) * Y) (ev F Z' ([] : List (Letter V ι q))) = 0 := by
        simp only [ev_nil, tw, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, (hY m x hx u hux).eq,
          sub_self]
      rw [this, Matrix.mul_zero, Matrix.zero_mul, map_zero]
      simp
    | cons l w ihw =>
      intro hw u hu hux W R hW hR hRZ
      rw [admW_cons] at hw
      obtain ⟨hl, hw⟩ := hw
      have hxZ : x ∈ Z' := hgZ _ hx
      cases l with
      | pulse Z₀ p =>
        obtain ⟨h1, h2⟩ := pulse_move (F := F) hl hZ hA hC hxZ hux
        have h3 : (op F Z' (.pulse Z₀ p))ᴴ * u * op F Z' (.pulse Z₀ p) ∈ unitary (Op V q) :=
          mul_mem (mul_mem (Unitary.star_mem (hl.op_mem_unitary Z')) hu) (hl.op_mem_unitary Z')
        have h4 : Φ (dur w) (W * op F Z (.pulse Z₀ p)) :=
          hΦ _ _ W hl (by rwa [dur_cons] at hW)
        have h5 := ihw hw _ h3 h2 _ R h4 hR hRZ
        rw [ev_cons, ev_cons, Matrix.mul_assoc (op F Z _), tw_move h1, dur_cons, ← Matrix.mul_assoc W]
        simpa [Letter.time] using h5
      | evol τ k =>
        obtain ⟨hτ, hk⟩ := hl
        set K := gen F Z k with hK
        set K' := gen F Z' k with hK'
        set P₀ := ev F Z w * Y with hP₀
        set Q₀ := ev F Z' w with hQ₀
        set c := K * u - u * K with hc
        have hKh : K.IsHermitian := gen_isHermitian hk Z
        have hKh' : K'.IsHermitian := gen_isHermitian hk Z'
        -- the same terms act on `u` in both regions
        have hterm : ∀ e, ¬ F.S e ⊆ Z' → F.S e ⊆ Z → k e * u - u * k e = 0 := by
          intro e h1 h2
          by_cases hX : σ.X e
          · rw [hk.del e hX]; simp
          · have hxe : x ∉ F.S e := fun h => h1 ((hg m x hx e hX h2 h).1.trans (hgZ m))
            rw [((hk.supp e).commute hux (Finset.disjoint_singleton_right.mpr hxe)).eq, sub_self]
        have hcK : c = ∑ e, if F.S e ⊆ Z then k e * u - u * k e else 0 := gen_commutator Z k u
        have hc' : K' * u - u * K' = c := by
          rw [hcK, gen_commutator Z' k u]
          refine sum_congr rfl fun e _ => ?_
          by_cases h1 : F.S e ⊆ Z'
          · rw [if_pos h1, if_pos (h1.trans hZ)]
          · rw [if_neg h1]
            by_cases h2 : F.S e ⊆ Z
            · rw [if_pos h2, hterm e h1 h2]
            · rw [if_neg h2]
        -- the interpolation
        let f : ℝ → Op V q := fun s => W * (ex K (τ - s) * u * ex K s) * (P₀ * R) -
          W * ex K τ * P₀ * Q₀ᴴ * (ex K' (0 - s) * u * ex K' s) * (Q₀ * R)
        let f' : ℝ → Op V q := fun s =>
          Complex.I • (W * ex K (τ - s) * tw c (ex K s * P₀) (ex K' s * Q₀) * R)
        have hf : ∀ s, HasDerivAt f (f' s) s := by
          intro s
          have h1 := ((hasDerivAt_sandwich K u τ s).const_mul W).mul_const (P₀ * R)
          have h2 := ((hasDerivAt_sandwich K' u 0 s).const_mul (W * ex K τ * P₀ * Q₀ᴴ)).mul_const (Q₀ * R)
          refine (h1.sub h2).congr_deriv ?_
          have h3 : ∀ X : Op V q, ex K (τ - s) * (ex K s * X) = ex K τ * X := fun X => by
            rw [← Matrix.mul_assoc, ← ex_add, sub_add_cancel]
          rw [hc', ← hc]
          simp only [f', tw, conjTranspose_mul, ex_conjTranspose hKh', zero_sub, Matrix.mul_sub,
            Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, Matrix.mul_assoc, h3]
        have hf1 : f τ = W * tw u (ex K τ * P₀) (ex K' τ * Q₀) * R := by
          simp only [f, tw, sub_self, ex_zero, Matrix.one_mul, conjTranspose_mul, ex_conjTranspose hKh',
            zero_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        have hf0 : f 0 = W * ex K τ * tw u P₀ Q₀ * R := by
          simp only [f, tw, sub_zero, ex_zero, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_assoc]
        -- the bound on the derivative
        have hbound : ∀ s, 0 ≤ s → s ≤ τ → N (f' s) ≤
            2 * G * Real.exp (-(m + 1 : ℕ)) * (Λ * Real.exp (Λ * (s + dur w))) := by
          intro s hs hs'
          set b := 2 * G * Real.exp (-(m : ℕ)) * Real.exp (Λ * (s + dur w)) with hb
          have hb0 : 0 ≤ b := by positivity
          have hws : AdmW F σ (.evol s k :: w) := admW_cons.mpr ⟨⟨hs, hk⟩, hw⟩
          have hds : dur (.evol s k :: w) = s + dur w := by rw [dur_cons]; rfl
          have hWs : Φ (s + dur w) (W * ex K (τ - s)) := by
            refine hΦ (.evol (τ - s) k) (s + dur w) W ⟨by linarith, hk⟩ ?_
            have e1 : Letter.time (.evol (τ - s) k : Letter V ι q) + (s + dur w) =
                dur (.evol τ k :: w) := by
              rw [dur_cons]; simp only [Letter.time]; ring
            rwa [e1]
          have e2 : ex K s * P₀ = ev F Z (.evol s k :: w) * Y := by
            rw [ev_cons, hP₀, op_evol, Matrix.mul_assoc]
          have e3 : ex K' s * Q₀ = ev F Z' (.evol s k :: w) := by rw [ev_cons, op_evol]
          have hL := isLinearMap_tw (W * ex K (τ - s)) (ex K s * P₀) (ex K' s * Q₀) R
          have h1 : N (f' s) ≤ ∑ e, N (W * ex K (τ - s) *
              tw (if F.S e ⊆ Z then k e * u - u * k e else 0) (ex K s * P₀) (ex K' s * Q₀) * R) := by
            have h2 : N (f' s) = N (W * ex K (τ - s) * tw c (ex K s * P₀) (ex K' s * Q₀) * R) := by
              simp only [f']
              rw [map_smul_eq_mul, Complex.norm_I, one_mul]
            rw [h2, hcK]
            have h3 := map_sum hL.mk' (fun e => if F.S e ⊆ Z then k e * u - u * k e else 0) univ
            exact (congrArg N h3).trans_le (seminorm_sum_le N _ _)
          have h2 : ∀ e, N (W * ex K (τ - s) * tw (if F.S e ⊆ Z then k e * u - u * k e else 0)
              (ex K s * P₀) (ex K' s * Q₀) * R) ≤
              if F.ord e ∧ x ∈ F.S e then 2 * (κ + 1) * (q : ℝ) ^ (2 * κ) * F.wt e * b else 0 := by
            intro e
            have hz : N (W * ex K (τ - s) * tw 0 (ex K s * P₀) (ex K' s * Q₀) * R) = 0 := by
              simp [tw]
            have hrhs : 0 ≤ if F.ord e ∧ x ∈ F.S e then
                2 * (κ + 1) * (q : ℝ) ^ (2 * κ) * F.wt e * b else 0 := by
              split_ifs with h
              · have := hwt e h.1; positivity
              · exact le_rfl
            by_cases h1 : F.S e ⊆ Z
            · rw [if_pos h1]
              by_cases h2 : x ∈ F.S e
              · by_cases hX : σ.X e
                · rw [hk.del e hX, Matrix.zero_mul, Matrix.mul_zero, sub_self, hz]; exact hrhs
                · obtain ⟨h3, h4, h5⟩ := hg m x hx e hX h1 h2
                  rw [if_pos ⟨h4, h2⟩]
                  have h6 := tw_commutator_le N (Φ := Φ (s + dur w)) (Z₁ := g m) (Z' := Z')
                    (P := ex K s * P₀) (Q := ex K' s * Q₀) (O := k e) (u := u) (b := b) (κ := κ) (x := x)
                    (e3 ▸ hws.ev_mem_unitary Z') (e3 ▸ hws.ev_supportedOn Z') (hgZ m)
                    (fun W u y hy => hΦu _ W u y (hgZ m hy))
                    (fun y hy v hv hvy W R hW hR hRZ => by
                      have := ih y hy v hv hvy (.evol s k :: w) W R hws (by rwa [hds]) hR hRZ
                      rwa [hds, ← e2, ← e3] at this)
                    (h3 h2) hu hux (hk.supp e) h3 h5 hWs hR hRZ
                  refine h6.trans ?_
                  have := hk.le e h4
                  gcongr
              · rw [((hk.supp e).commute hux (Finset.disjoint_singleton_right.mpr h2)).eq, sub_self, hz]
                exact hrhs
            · rw [if_neg h1, hz]; exact hrhs
          refine h1.trans ((sum_le_sum fun e _ => h2 e).trans ?_)
          rw [← sum_filter, ← sum_mul, ← mul_sum]
          have h3 : (2 * (κ + 1) * (q : ℝ) ^ (2 * κ) * ∑ e with F.ord e ∧ x ∈ F.S e, F.wt e) * b ≤
              (2 * (κ + 1) * (q : ℝ) ^ (2 * κ) * d) * b := by
            gcongr
            exact hinc m x hx
          refine h3.trans_eq ?_
          have h4 : Real.exp (-(m : ℕ)) = Real.exp 1 * Real.exp (-(m + 1 : ℕ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [hb, hΛ, speed, h4]
          ring
        have h1 := seminorm_mvt_exp N hτ hf hbound
        have h2 := ihw hw u hu hux (W * ex K τ) R (hΦ (.evol τ k) (dur w) W ⟨hτ, hk⟩ hW) hR hRZ
        rw [hf1, hf0] at h1
        rw [ev_cons, ev_cons, op_evol, op_evol, Matrix.mul_assoc (ex _ _), dur_cons]
        refine h1.trans ((add_le_add_left h2 _).trans_eq ?_)
        simp only [Letter.time]
        ring
  have hall : ∀ m : ℕ, ∀ x ∈ g m, ∀ u ∈ unitary (Op V q), SupportedOn {x} u → ∀ w W R, AdmW F σ w →
      Φ (dur w) W → ‖R‖ ≤ 1 → SupportedOn Z' R → N (W * tw u (ev F Z w * Y) (ev F Z' w) * R) ≤
        2 * G * Real.exp (-(m : ℕ)) * Real.exp (Λ * dur w) := by
    intro m
    induction m with
    | zero =>
      intro x hx u hu hux w W R hw hW hR hRZ
      refine (htriv x (hgZ 0 hx) u hu hux w W R hw hW hR hRZ).trans ?_
      have : 1 ≤ Real.exp (Λ * dur w) := Real.one_le_exp (mul_nonneg hΛ0 hw.dur_nonneg)
      simp only [Nat.cast_zero, neg_zero, Real.exp_zero, mul_one]
      nlinarith
    | succ m ih =>
      intro x hx u hu hux w W R hw hW hR hRZ
      refine (key m ih x hx w hw u hu hux W R hW hR hRZ).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
  intro x hx u hu hux w W R hw hW hR hRZ
  exact key m (hall m) x hx w hw u hu hux W R hW hR hRZ

end LiebRobinson

section Balls
variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ} [NeZero q]
  {F : Frame V ι} {σ : Ends V ι}

open Classical in
/-- The sites in `Z` that belong to a term within `n - m` steps from `e`. -/
def shell (F : Frame V ι) (Z : Finset V) (n : ℕ) (e : ι) (m : ℕ) : Finset V :=
  if m ≤ n then Z.filter fun x => ∃ f, WithinSteps univ F.S (n - m) e f ∧ x ∈ F.S f else ∅

omit [Fintype V] in
theorem mem_shell {Z : Finset V} {n m : ℕ} {e : ι} {x : V} :
    x ∈ shell F Z n e m ↔ m ≤ n ∧ x ∈ Z ∧ ∃ f, WithinSteps univ F.S (n - m) e f ∧ x ∈ F.S f := by
  unfold shell
  split_ifs with h
  · simp [h]
  · simp [h]

open Classical in
/-- **Eq. (386)** for the product unitaries on a term `e₀` with an ordinary ball of radius `n`. -/
theorem lr_ball (N : Seminorm ℂ (Op V q)) {Φ : ℝ → Op V q → Prop} {Z Z' : Finset V} {Y : Op V q}
    {G d : ℝ} {κ n : ℕ} {e₀ : ι} (hn : 1 ≤ n) (hG : 0 ≤ G) (hd : 0 ≤ d)
    (hΦ : ∀ (l : Letter V ι q) v W, Adm F σ l → Φ (l.time + v) W → Φ v (W * op F Z l))
    (hΦu : ∀ v W u x, x ∈ Z' → u ∈ unitary (Op V q) → SupportedOn {x} u → Φ v W → Φ v (W * u))
    (hN : ∀ w W R, AdmW F σ w → Φ (dur w) W → ‖R‖ ≤ 1 → SupportedOn Z' R →
      N (W * (ev F Z w * Y) * R) ≤ G)
    (hZ : Z' ⊆ Z) (hA : Disjoint Z' σ.A) (hC : Disjoint Z' σ.C)
    (hclear : ∀ f, WithinSteps univ F.S n e₀ f → F.S f ⊆ Z → ¬ Disjoint (F.S f) Z' → F.ord f ∧ F.S f ⊆ Z')
    (hcard : ∀ e, F.ord e → #(F.S e) ≤ κ)
    (hinc : ∀ x ∈ Z', ∑ e with F.ord e ∧ x ∈ F.S e, F.wt e ≤ d)
    (hwt : ∀ e, F.ord e → 0 ≤ F.wt e)
    (hY : ∀ x ∈ Z', ∀ f, WithinSteps univ F.S (n - 1) e₀ f → x ∈ F.S f → ∀ u : Op V q, SupportedOn {x} u →
      Commute u Y)
    {S₁ : Finset V} {P : Op V q} (hP : ProdU S₁ P) (hS₁ : S₁ ⊆ F.S e₀ ∩ Z') (hκ : #S₁ ≤ κ)
    {w : List (Letter V ι q)} {W R : Op V q} (hw : AdmW F σ w) (hW : Φ (dur w) W) (hR : ‖R‖ ≤ 1)
    (hRZ : SupportedOn Z' R) :
    N (W * tw P (ev F Z w * Y) (ev F Z' w) * R) ≤
      κ * (2 * G * Real.exp (-n) * (Real.exp (speed q κ d * dur w) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsub : S₁ ⊆ shell F Z' (m + 1) e₀ (m + 1) := fun x hx => by
    have := mem_inter.mp (hS₁ hx)
    exact mem_shell.mpr ⟨le_rfl, this.2, e₀, WithinSteps.refl _ _, this.1⟩
  have h1 := lr_site N (g := shell F Z' (m + 1) e₀) (κ := κ) hG hd hΦ hΦu hN hZ hA hC
    (fun j x hx => (mem_shell.mp hx).2.1)
    (fun j x hx e _ he hxe => by
      obtain ⟨h2, h3, f, h4, h5⟩ := mem_shell.mp hx
      have h6 : WithinSteps univ F.S (m + 1 - j) e₀ e := by
        have := h4.step (mem_univ f) (Finset.not_disjoint_iff.mpr ⟨x, h5, hxe⟩)
        rwa [show m + 1 - (j + 1) + 1 = m + 1 - j by omega] at this
      obtain ⟨h7, h8⟩ := hclear e (h6.mono (by omega)) he (Finset.not_disjoint_iff.mpr ⟨x, hxe, h3⟩)
      exact ⟨fun y hy => mem_shell.mpr ⟨by omega, h8 hy, e, h6, hy⟩, h7, hcard e h7⟩)
    (fun j x hx => hinc x (mem_shell.mp hx).2.1) hwt
    (fun j x hx u hu => by
      obtain ⟨h2, h3, f, h4, h5⟩ := mem_shell.mp hx
      exact hY x h3 f (h4.mono (by omega)) h5 u hu) m
  set b := 2 * G * Real.exp (-(m + 1 : ℕ)) * (Real.exp (speed q κ d * dur w) - 1) with hb
  have hs : 0 ≤ speed q κ d := by unfold speed; positivity
  have hb0 : 0 ≤ b := by
    have := Real.one_le_exp (mul_nonneg hs hw.dur_nonneg)
    have h2 : 0 ≤ Real.exp (speed q κ d * dur w) - 1 := by linarith
    positivity
  have h2 := tw_prodU_le N (Φ := Φ (dur w)) (Z₁ := S₁) (Z' := Z') (P := ev F Z w * Y) (Q := ev F Z' w)
    (b := b) (hw.ev_mem_unitary Z') (hw.ev_supportedOn Z') (hS₁.trans inter_subset_right)
    (fun W u x hx => hΦu _ W u x (mem_inter.mp (hS₁ hx)).2)
    (fun x hx u hu hux W R hW hR hRZ => h1 x (hsub hx) u hu hux w W R hw hW hR hRZ) hP
    subset_rfl W R hW hR hRZ
  exact h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hκ) hb0)

end Balls

/-! ### A chain of chambers -/

section Chambers
variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ}
  {F : Frame V ι} {σ : Ends V ι}

theorem norm_commutator_le {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    ‖A * B - B * A‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  have h1 := norm_mul_le A B
  have h2 := norm_mul_le B A
  linarith [norm_sub_le (A * B) (B * A)]

theorem norm_conj_unitary {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) : ‖Uᴴ * A * U‖ = ‖A‖ := by
  rw [← star_eq_conjTranspose, CStarRing.norm_mul_mem_unitary _ hU,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]

/-- Conjugation with a pulse does not enlarge a set of sites. -/
theorem pulse_conj_supportedOn {Λ D Z₀ : Finset V} {p O : Op V q} (hp : Pul σ.A σ.C Z₀ p)
    (hA : Disjoint Λ σ.A) (hC : Disjoint Λ σ.C) (hD : D ⊆ Λ) (hO : SupportedOn D O) :
    SupportedOn D ((op F Λ (.pulse Z₀ p))ᴴ * O * op F Λ (.pulse Z₀ p)) := by
  have hunit : (op F Λ (.pulse Z₀ p))ᴴ * op F Λ (.pulse Z₀ p) = 1 :=
    Unitary.star_mul_self_of_mem (Adm.op_mem_unitary (σ := σ) (l := .pulse Z₀ p) hp Λ)
  have hdisj : Disjoint D Z₀ → SupportedOn D ((op F Λ (.pulse Z₀ p))ᴴ * O * op F Λ (.pulse Z₀ p)) := by
    intro h
    have h1 : Commute O (op F Λ (.pulse Z₀ p)) := by
      change Commute O (if Z₀ ⊆ Λ then p else 1)
      split_ifs
      exacts [hO.commute hp.supp h, Commute.one_right O]
    rw [Matrix.mul_assoc, h1.eq, ← Matrix.mul_assoc, hunit, Matrix.one_mul]
    exact hO
  rcases hp.small with h | h | h
  · exact hdisj ((hA.mono_right h).mono_left hD)
  · exact hdisj ((hC.mono_right h).mono_left hD)
  · by_cases h1 : Z₀ ⊆ D
    · have h2 : SupportedOn D (op F Λ (.pulse Z₀ p)) := by
        change SupportedOn D (if Z₀ ⊆ Λ then p else 1)
        split_ifs
        exacts [hp.supp.mono h1, SupportedOn.one _]
      exact (h2.conjTranspose.mul hO).mul h2
    · obtain ⟨y, hy, hyD⟩ := Finset.not_subset.mp h1
      refine hdisj (Finset.disjoint_right.mpr fun z hz => ?_)
      rwa [Finset.card_le_one.mp h z hz y hy]

open Classical in
/-- **Eq. (379).** The commutator iteration on a chain of nested regions `c m`. The terms that cross the
boundary of `c (m + 1)` have total norm at most `β` and lie in `c m`. No dimension of a chamber enters. -/
theorem chamber_bound {Λ : Finset V} {c : ℕ → Finset V} {Y : Op V q} {β : ℝ} {M : ℕ} (hβ : 0 ≤ β)
    (hA : Disjoint Λ σ.A) (hC : Disjoint Λ σ.C) (hcΛ : ∀ m, c m ⊆ Λ) (hnest : ∀ m, c (m + 1) ⊆ c m)
    (hc : ∀ m < M, ∀ e, ¬ σ.X e → F.S e ⊆ Λ → ¬ Disjoint (F.S e) (c (m + 1)) → ¬ F.S e ⊆ c (m + 1) →
      F.S e ⊆ c m ∧ F.ord e)
    (hsum : ∀ m < M, ∑ e with ¬ σ.X e ∧ F.S e ⊆ Λ ∧ ¬ Disjoint (F.S e) (c (m + 1)) ∧
      ¬ F.S e ⊆ c (m + 1), F.wt e ≤ β)
    (hY : ∀ m < M, ∀ O : Op V q, SupportedOn (c (m + 1)) O → Commute O Y) :
    ∀ m ≤ M, ∀ w, AdmW F σ w → ∀ O : Op V q, SupportedOn (c m) O →
      ‖(ev F Λ w)ᴴ * O * ev F Λ w * Y - Y * ((ev F Λ w)ᴴ * O * ev F Λ w)‖ ≤
        2 * ‖O‖ * ‖Y‖ * Real.exp (-m) * Real.exp (2 * Real.exp 1 * β * dur w) := by
  intro m
  induction m with
  | zero =>
    intro _ w hw O _
    refine (norm_commutator_le _ _).trans ?_
    rw [norm_conj_unitary (hw.ev_mem_unitary Λ)]
    have h1 : 1 ≤ Real.exp (2 * Real.exp 1 * β * dur w) :=
      Real.one_le_exp (mul_nonneg (by positivity) hw.dur_nonneg)
    simp only [Nat.cast_zero, neg_zero, Real.exp_zero, mul_one]
    exact le_mul_of_one_le_right (by positivity) h1
  | succ m ihm =>
    intro hm w
    have hm' : m < M := by omega
    induction w with
    | nil =>
      intro _ O hO
      have : ‖(ev F Λ ([] : List (Letter V ι q)))ᴴ * O * ev F Λ ([] : List (Letter V ι q)) * Y -
          Y * ((ev F Λ ([] : List (Letter V ι q)))ᴴ * O * ev F Λ ([] : List (Letter V ι q)))‖ = 0 := by
        simp only [ev_nil, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, (hY m hm' O hO).eq, sub_self,
          norm_zero]
      rw [this]; positivity
    | cons l w ihw =>
      intro hw O hO
      rw [admW_cons] at hw
      obtain ⟨hl, hw⟩ := hw
      set Q₀ := ev F Λ w with hQ₀
      have hQu : Q₀ ∈ unitary (Op V q) := hw.ev_mem_unitary Λ
      cases l with
      | pulse Z₀ p =>
        have h1 := pulse_conj_supportedOn (F := F) hl hA hC (hcΛ (m + 1)) hO
        have h2 := ihw hw _ h1
        rw [norm_conj_unitary (hl.op_mem_unitary Λ)] at h2
        rw [ev_cons, conjTranspose_mul, dur_cons]
        simpa only [Letter.time, zero_add, Matrix.mul_assoc] using h2
      | evol τ k =>
        obtain ⟨hτ, hk⟩ := hl
        set K := gen F Λ k with hK
        set K' := gen F (c (m + 1)) k with hK'
        have hKh : K.IsHermitian := gen_isHermitian hk Λ
        have hKh' : K'.IsHermitian := gen_isHermitian hk _
        let Os : ℝ → Op V q := fun s => ex K' (s - τ) * O * ex K' (τ - s)
        have hOs : ∀ s, SupportedOn (c (m + 1)) (Os s) ∧ ‖Os s‖ = ‖O‖ := fun s => by
          have h1 : ∀ s, SupportedOn (c (m + 1)) (ex K' s) := supportedOn_ex (gen_supportedOn hk _)
          refine ⟨((h1 _).mul hO).mul (h1 _), ?_⟩
          rw [CStarRing.norm_mul_mem_unitary _ (ex_mem_unitary hKh' _),
            CStarRing.norm_mem_unitary_mul _ (ex_mem_unitary hKh' _)]
        let f : ℝ → Op V q := fun s =>
          Q₀ᴴ * (ex K (0 - s) * (ex K' (s - τ) * O * ex K' (τ - s)) * ex K s) * (Q₀ * Y) -
          Y * Q₀ᴴ * (ex K (0 - s) * (ex K' (s - τ) * O * ex K' (τ - s)) * ex K s) * Q₀
        let C : ℝ → Op V q := fun s => (K - K') * Os s - Os s * (K - K')
        let U : ℝ → Op V q := fun s => ex K s * Q₀
        let f' : ℝ → Op V q := fun s => Complex.I • ((U s)ᴴ * C s * U s * Y - Y * ((U s)ᴴ * C s * U s))
        have hf : ∀ s, HasDerivAt f (f' s) s := by
          intro s
          have h1 := hasDerivAt_double K K' O 0 τ s
          refine (((h1.const_mul Q₀ᴴ).mul_const (Q₀ * Y)).sub
            ((h1.const_mul (Y * Q₀ᴴ)).mul_const Q₀)).congr_deriv ?_
          simp only [f', C, U, Os, conjTranspose_mul, ex_conjTranspose hKh, zero_sub, Matrix.mul_smul,
            Matrix.smul_mul, smul_sub, Matrix.mul_assoc]
        have hf1 : f τ = (ev F Λ (.evol τ k :: w))ᴴ * O * ev F Λ (.evol τ k :: w) * Y -
            Y * ((ev F Λ (.evol τ k :: w))ᴴ * O * ev F Λ (.evol τ k :: w)) := by
          simp only [f, ev_cons, op_evol, sub_self, ex_zero, Matrix.one_mul, conjTranspose_mul, ← hK, ← hQ₀,
            ex_conjTranspose hKh, zero_sub, Matrix.mul_assoc]
        have hf0 : f 0 = Q₀ᴴ * Os 0 * Q₀ * Y - Y * (Q₀ᴴ * Os 0 * Q₀) := by
          simp only [f, Os, sub_zero, ex_zero, Matrix.one_mul, Matrix.mul_assoc]
        have hbound : ∀ s, 0 ≤ s → s ≤ τ → normSeminorm ℂ (Op V q) (f' s) ≤
            2 * ‖O‖ * ‖Y‖ * Real.exp (-(m + 1 : ℕ)) * (2 * Real.exp 1 * β *
              Real.exp (2 * Real.exp 1 * β * (s + dur w))) := by
          intro s hs _
          rw [coe_normSeminorm]
          -- the commutator with the crossing terms
          have hC1 : C s = ∑ e, if F.S e ⊆ Λ ∧ ¬ F.S e ⊆ c (m + 1) then k e * Os s - Os s * k e else 0 := by
            have h1 : K - K' = ∑ e, if F.S e ⊆ Λ ∧ ¬ F.S e ⊆ c (m + 1) then k e else 0 := by
              rw [hK, hK', gen, gen, sum_filter, sum_filter, ← sum_sub_distrib]
              refine sum_congr rfl fun e _ => ?_
              by_cases h2 : F.S e ⊆ c (m + 1)
              · simp [h2, h2.trans (hcΛ _)]
              · by_cases h3 : F.S e ⊆ Λ <;> simp [h2, h3]
            simp only [C]
            rw [h1, sum_mul, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun e _ => ?_
            split_ifs <;> simp
          have hterm : ∀ e, (if F.S e ⊆ Λ ∧ ¬ F.S e ⊆ c (m + 1) then k e * Os s - Os s * k e else 0) =
              if ¬ σ.X e ∧ F.S e ⊆ Λ ∧ ¬ Disjoint (F.S e) (c (m + 1)) ∧ ¬ F.S e ⊆ c (m + 1) then
                k e * Os s - Os s * k e else 0 := by
            intro e
            by_cases hX : σ.X e
            · simp [hX, hk.del e hX]
            · by_cases hd : Disjoint (F.S e) (c (m + 1))
              · have h1 : k e * Os s - Os s * k e = 0 := by
                  rw [((hk.supp e).commute (hOs s).1 hd).eq, sub_self]
                simp [h1]
              · simp [hX, hd]
          have hC2 : SupportedOn (c m) (C s) := by
            rw [hC1]
            refine SupportedOn.sum fun e _ => ?_
            rw [hterm]
            split_ifs with h
            · have h1 := (hc m hm' e h.1 h.2.1 h.2.2.1 h.2.2.2).1
              have h2 : SupportedOn (c m) (Os s) := (hOs s).1.mono (hnest m)
              exact (((hk.supp e).mono h1).mul h2).sub (h2.mul ((hk.supp e).mono h1))
            · exact supportedOn_zero _
          have hC3 : ‖C s‖ ≤ 2 * β * ‖O‖ := by
            rw [hC1]
            refine (norm_sum_le _ _).trans ?_
            have h1 : ∀ e ∈ univ, ‖(if F.S e ⊆ Λ ∧ ¬ F.S e ⊆ c (m + 1) then
                k e * Os s - Os s * k e else 0)‖ ≤
                if ¬ σ.X e ∧ F.S e ⊆ Λ ∧ ¬ Disjoint (F.S e) (c (m + 1)) ∧ ¬ F.S e ⊆ c (m + 1) then
                  F.wt e * (2 * ‖O‖) else 0 := by
              intro e _
              rw [hterm]
              split_ifs with h
              · have h2 := hk.le e (hc m hm' e h.1 h.2.1 h.2.2.1 h.2.2.2).2
                refine (norm_commutator_le _ _).trans ?_
                rw [(hOs s).2]
                nlinarith [norm_nonneg O]
              · rw [norm_zero]
            refine (sum_le_sum h1).trans ?_
            rw [← sum_filter, ← sum_mul]
            have := mul_le_mul_of_nonneg_right (hsum m hm') (by positivity : 0 ≤ 2 * ‖O‖)
            linarith
          have hws : AdmW F σ (.evol s k :: w) := admW_cons.mpr ⟨⟨hs, hk⟩, hw⟩
          have h1 := ihm (by omega) (.evol s k :: w) hws (C s) hC2
          have h2 : ev F Λ (.evol s k :: w) = U s := by rw [ev_cons, op_evol]
          rw [h2, dur_cons] at h1
          simp only [f']
          rw [norm_smul, Complex.norm_I, one_mul]
          refine h1.trans ?_
          have h3 : Real.exp (-(m : ℕ)) = Real.exp 1 * Real.exp (-(m + 1 : ℕ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [h3]
          simp only [Letter.time]
          calc 2 * ‖C s‖ * ‖Y‖ * (Real.exp 1 * Real.exp (-(m + 1 : ℕ))) *
                Real.exp (2 * Real.exp 1 * β * (s + dur w))
              ≤ 2 * (2 * β * ‖O‖) * ‖Y‖ * (Real.exp 1 * Real.exp (-(m + 1 : ℕ))) *
                Real.exp (2 * Real.exp 1 * β * (s + dur w)) := by gcongr
            _ = _ := by ring
        have h1 := seminorm_mvt_exp (normSeminorm ℂ (Op V q)) hτ hf hbound
        have h2 := ihw hw (Os 0) (hOs 0).1
        rw [coe_normSeminorm, hf1, hf0] at h1
        rw [(hOs 0).2] at h2
        rw [dur_cons]
        refine h1.trans ((add_le_add_left h2 _).trans_eq ?_)
        simp only [Letter.time]
        ring

end Chambers

/-! ### The commutator inside the left part of one strip -/

section Deletion
variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ}
  {F : Frame V ι} {σ : Ends V ι} {D : ι → Prop}

open Classical in
/-- The letter without the terms in `D`. -/
def Letter.kill (D : ι → Prop) : Letter V ι q → Letter V ι q
  | .evol τ k => .evol τ fun e => if D e then 0 else k e
  | .pulse Z u => .pulse Z u

/-- The same ends with more deleted terms. -/
def Ends.del (σ : Ends V ι) (D : ι → Prop) : Ends V ι := ⟨σ.A, σ.C, fun e => σ.X e ∨ D e⟩

omit [Fintype ι] in
theorem Fam.kill {X : ι → Prop} {k : ι → Op V q} (h : Fam F X k) [DecidablePred D] :
    Fam F (fun e => X e ∨ D e) fun e => if D e then 0 else k e where
  herm e := by split_ifs; exacts [isHermitian_zero, h.herm e]
  supp e := by split_ifs; exacts [supportedOn_zero _, h.supp e]
  le e he := by
    split_ifs
    · rw [norm_zero]; exact (norm_nonneg _).trans (h.le e he)
    · exact h.le e he
  del e he := by
    split_ifs with h1
    · rfl
    · exact h.del e (he.resolve_right h1)

open Classical in
omit [Fintype ι] in
theorem Adm.kill {l : Letter V ι q} (h : Adm F σ l) (D : ι → Prop) : Adm F (σ.del D) (l.kill D) := by
  cases l with
  | evol τ k => exact ⟨h.1, h.2.kill⟩
  | pulse Z u => exact h

omit [Fintype ι] in
theorem AdmW.kill {w : List (Letter V ι q)} (h : AdmW F σ w) (D : ι → Prop) :
    AdmW F (σ.del D) (w.map (Letter.kill D)) := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  exact (h l' hl').kill D

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem dur_kill (w : List (Letter V ι q)) : dur (w.map (Letter.kill D)) = dur w := by
  rw [dur, dur, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  cases l <;> rfl

/-- The commutator with an evolved operator, in terms of `tw`. -/
theorem norm_tw_conj {U : Op V q} (hU : U ∈ unitary (Op V q)) (O Y : Op V q) :
    ‖O * (U * Y * Uᴴ) - U * Y * Uᴴ * O‖ = ‖tw O (U * Y) U‖ := by
  have e : tw O (U * Y) U = (O * (U * Y * Uᴴ) - U * Y * Uᴴ * O) * U := by
    simp only [tw, Matrix.sub_mul, Matrix.mul_assoc, show Uᴴ * U = 1 from Unitary.star_mul_self_of_mem hU,
      Matrix.mul_one]
  rw [e, CStarRing.norm_mul_mem_unitary _ hU]

open Classical in
/-- Deleting the terms in `D` from the evolution of `Y`, if they almost commute with the evolved operator. -/
theorem conj_deletion {Λ : Finset V} {Y : Op V q} {δ : ι → ℝ} {T : ℝ}
    (hδ : ∀ w, AdmW F σ w → dur w ≤ T → ∀ k, Fam F σ.X k → ∀ e, D e → F.S e ⊆ Λ →
      ‖k e * (ev F Λ w * Y * (ev F Λ w)ᴴ) - ev F Λ w * Y * (ev F Λ w)ᴴ * k e‖ ≤ δ e) :
    ∀ w, AdmW F σ w → dur w ≤ T → ‖ev F Λ w * Y * (ev F Λ w)ᴴ -
      ev F Λ (w.map (Letter.kill D)) * Y * (ev F Λ (w.map (Letter.kill D)))ᴴ‖ ≤
        dur w * ∑ e with D e ∧ F.S e ⊆ Λ, δ e := by
  intro w
  induction w with
  | nil => intro _ _; simp
  | cons l w ih =>
    intro hw hT
    rw [admW_cons] at hw
    obtain ⟨hl, hw⟩ := hw
    have hlt := hl.time_nonneg
    rw [dur_cons] at hT
    have ih' := ih hw (by linarith)
    set Y₁ := ev F Λ w * Y * (ev F Λ w)ᴴ with hY₁
    set Y₂ := ev F Λ (w.map (Letter.kill D)) * Y * (ev F Λ (w.map (Letter.kill D)))ᴴ with hY₂
    have e1 : ∀ a b : Op V q, a * b * Y * (a * b)ᴴ = a * (b * Y * bᴴ) * aᴴ := fun a b => by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [List.map_cons, ev_cons, ev_cons, e1, e1, ← hY₁, ← hY₂, dur_cons]
    have hconj : ∀ {a : Op V q}, a ∈ unitary (Op V q) → ‖a * (Y₁ - Y₂) * aᴴ‖ = ‖Y₁ - Y₂‖ := fun ha => by
      have := norm_conj_unitary (Unitary.star_mem ha) (Y₁ - Y₂)
      rwa [star_eq_conjTranspose, conjTranspose_conjTranspose] at this
    cases l with
    | pulse Z u =>
      have h1 : op F Λ (Letter.kill D (.pulse Z u : Letter V ι q)) = op F Λ (.pulse Z u) := rfl
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, hconj (hl.op_mem_unitary Λ)]
      simpa [Letter.time] using ih'
    | evol τ k =>
      obtain ⟨hτ, hk⟩ := hl
      have hk' := hk.kill (D := D)
      set K := gen F Λ k with hK
      set K' := gen F Λ (fun e => if D e then 0 else k e) with hK'
      have hKh : K.IsHermitian := gen_isHermitian hk Λ
      have hKh' : K'.IsHermitian := gen_isHermitian hk' Λ
      change ‖ex K τ * Y₁ * (ex K τ)ᴴ - ex K' τ * Y₂ * (ex K' τ)ᴴ‖ ≤ _
      rw [ex_conjTranspose hKh, ex_conjTranspose hKh']
      let Ys : ℝ → Op V q := fun s => ex K (s - 0) * Y₁ * ex K (0 - s)
      let c := ex K' τ * Y₂ * ex K' (-τ)
      let f : ℝ → Op V q := fun s =>
        ex K' (τ - s) * (ex K (s - 0) * Y₁ * ex K (0 - s)) * ex K' s * ex K' (-τ) - c
      let f' : ℝ → Op V q := fun s =>
        Complex.I • (ex K' (τ - s) * ((K' - K) * Ys s - Ys s * (K' - K)) * ex K' s) * ex K' (-τ)
      have hf : ∀ s, HasDerivAt f (f' s) s := fun s =>
        ((hasDerivAt_double K' K Y₁ τ 0 s).mul_const (ex K' (-τ))).sub_const c
      have hf1 : f τ = ex K τ * Y₁ * ex K (-τ) - c := by
        simp only [f, sub_self, sub_zero, zero_sub, ex_zero, Matrix.one_mul]
        rw [Matrix.mul_assoc _ (ex K' τ), ex_mul_neg, Matrix.mul_one]
      have hf0 : f 0 = ex K' τ * (Y₁ - Y₂) * ex K' (-τ) := by
        simp only [f, c, sub_zero, ex_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
      have hbound : ∀ s, 0 ≤ s → s ≤ τ → normSeminorm ℂ (Op V q) (f' s) ≤
          ∑ e with D e ∧ F.S e ⊆ Λ, δ e := by
        intro s hs hs'
        rw [coe_normSeminorm]
        simp only [f']
        rw [Matrix.smul_mul, norm_smul, Complex.norm_I, one_mul,
          CStarRing.norm_mul_mem_unitary _ (ex_mem_unitary hKh' _),
          CStarRing.norm_mul_mem_unitary _ (ex_mem_unitary hKh' _),
          CStarRing.norm_mem_unitary_mul _ (ex_mem_unitary hKh' _), norm_sub_rev]
        have h1 : Ys s * (K' - K) - (K' - K) * Ys s =
            ∑ e with D e ∧ F.S e ⊆ Λ, (k e * Ys s - Ys s * k e) := by
          have h2 : K' - K = -∑ e with D e ∧ F.S e ⊆ Λ, k e := by
            rw [hK, hK', gen, gen, sum_filter, sum_filter, sum_filter, ← sum_sub_distrib,
              ← sum_neg_distrib]
            refine sum_congr rfl fun e _ => ?_
            by_cases h3 : D e <;> by_cases h4 : F.S e ⊆ Λ <;> simp [h3, h4]
          rw [h2, sum_sub_distrib, ← sum_mul, ← mul_sum, Matrix.mul_neg, Matrix.neg_mul]
          abel
        rw [h1]
        refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
        have h3 := (mem_filter.mp he).2
        have hws : AdmW F σ (.evol s k :: w) := admW_cons.mpr ⟨⟨hs, hk⟩, hw⟩
        have h4 := hδ _ hws (by
          rw [dur_cons]
          simp only [Letter.time] at hT ⊢
          linarith) k hk e h3.1 h3.2
        have h5 : ev F Λ (.evol s k :: w) * Y * (ev F Λ (.evol s k :: w))ᴴ = Ys s := by
          rw [ev_cons, e1, ← hY₁, op_evol, ← hK, ex_conjTranspose hKh]
          simp only [Ys, sub_zero, zero_sub]
        rwa [h5] at h4
      have h1 := seminorm_mvt_const (normSeminorm ℂ (Op V q)) hτ hf hbound
      rw [coe_normSeminorm, hf1, hf0, ← ex_conjTranspose hKh', hconj (ex_mem_unitary hKh' τ)] at h1
      refine h1.trans ?_
      simp only [Letter.time]
      linarith

end Deletion

section Commutator
variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ} [NeZero q]
  {F : Frame V ι} {σ : Ends V ι}

/-- The error in Eq. (377). -/
def commErr (q κ : ℕ) (d β tot T : ℝ) (H M : ℕ) : ℝ :=
  2 * (T * ((q : ℝ) ^ (2 * κ) * tot * (κ * (2 * Real.exp (-H) * Real.exp (speed q κ d * T))))) +
    2 * Real.exp (-M) * Real.exp (2 * Real.exp 1 * β * T)

open Classical in
/-- **Eq. (377).** Inside the left part `Λ` of one strip an operator in the last chamber `M` almost commutes,
after its evolution, with an operator `Y` on the part of a coupling `f₀` in the chamber `0`. At each of the
`M` cuts the crossing terms are exceptional with total norm at most `β`, or have an ordinary ball of radius
`H` that does not contain `f₀`. -/
theorem commutator_bound {Λ : Finset V} {ch : V → ℕ} {M H κ : ℕ} {d β tot T : ℝ} {exc : ι → Prop}
    [DecidablePred exc] {Y X₀ : Op V q} {f₀ : ι} (hH : 1 ≤ H) (hd : 0 ≤ d) (hβ : 0 ≤ β)
    (hA : Disjoint Λ σ.A) (hC : Disjoint Λ σ.C) (hcard : ∀ e, F.ord e → #(F.S e) ≤ κ)
    (hwt : ∀ e, F.ord e → 0 ≤ F.wt e) (hinc : ∀ x ∈ Λ, ∑ e with F.ord e ∧ x ∈ F.S e, F.wt e ≤ d)
    (htot : ∑ e with F.ord e, F.wt e ≤ tot)
    (hstep : ∀ e, ¬ σ.X e → F.S e ⊆ Λ → ∀ x ∈ F.S e, ∀ y ∈ F.S e, ch x ≤ ch y + 1)
    (hcross : ∀ j < M, ∀ e, ¬ σ.X e → CrossesCut F.S Λ ch j e → F.ord e ∧
      (¬ exc e → (∀ f, WithinSteps univ F.S H e f → F.S f ⊆ Λ → (F.S f).Nonempty → F.ord f) ∧
        ¬ WithinSteps univ F.S H e f₀))
    (hexc : ∀ j < M, ∑ e with F.ord e ∧ exc e ∧ CrossesCut F.S Λ ch j e, F.wt e ≤ β)
    (hY : SupportedOn (F.S f₀) Y) (hY0 : SupportedOn (Λ.filter fun x => ch x = 0) Y) (hY1 : ‖Y‖ ≤ 1)
    (hX : SupportedOn (Λ.filter fun x => M ≤ ch x) X₀) (hX1 : ‖X₀‖ ≤ 1) {w : List (Letter V ι q)}
    (hw : AdmW F σ w) (hwT : dur w ≤ T) :
    ‖(ev F Λ w)ᴴ * X₀ * ev F Λ w * Y - Y * ((ev F Λ w)ᴴ * X₀ * ev F Λ w)‖ ≤ commErr q κ d β tot T H M := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hT : 0 ≤ T := hw.dur_nonneg.trans hwT
  have htot0 : 0 ≤ tot := (sum_nonneg fun e he => hwt e (mem_filter.mp he).2).trans htot
  -- the crossing terms with ordinary balls
  obtain ⟨D, hD⟩ : ∃ D : ι → Prop, ∀ e, D e ↔ ¬ σ.X e ∧ ¬ exc e ∧ ∃ j < M, CrossesCut F.S Λ ch j e :=
    ⟨_, fun _ => Iff.rfl⟩
  set b : ℝ := κ * (2 * Real.exp (-H) * Real.exp (speed q κ d * T)) with hb
  have hs : 0 ≤ speed q κ d := by unfold speed; positivity
  -- they almost commute with the evolved operator
  have h1 : ∀ w : List (Letter V ι q), AdmW F σ w → dur w ≤ T → ∀ k, Fam F σ.X k → ∀ e, D e →
      F.S e ⊆ Λ → ‖k e * (ev F Λ w * Y * (ev F Λ w)ᴴ) - ev F Λ w * Y * (ev F Λ w)ᴴ * k e‖ ≤
        (q : ℝ) ^ (2 * κ) * F.wt e * b := by
    intro w hw hwT k hk e he _
    obtain ⟨hX, hne, j, hj, hcr⟩ := (hD e).mp he
    obtain ⟨hord, h2⟩ := hcross j hj e hX hcr
    obtain ⟨hball, hfar⟩ := h2 hne
    rw [norm_tw_conj (hw.ev_mem_unitary Λ)]
    have h3 := seminorm_expand (normSeminorm ℂ (Op V q)) (hk.supp e) (hcard e hord)
      (isLinearMap_tw 1 (ev F Λ w * Y) (ev F Λ w) 1) (b := b) fun P hP => by
        have h4 := lr_ball (normSeminorm ℂ (Op V q)) (Φ := fun _ W => ‖W‖ ≤ 1) (Z := Λ) (Z' := Λ) (Y := Y)
          (G := 1) (d := d) (κ := κ) (n := H) (e₀ := e) hH zero_le_one hd
          (fun l v W hl hW => (norm_mul_le _ _).trans
            (mul_le_one₀ hW (norm_nonneg _) (norm_le_one_of_unitary (hl.op_mem_unitary Λ))))
          (fun v W u x _ hu _ hW => (norm_mul_le _ _).trans
            (mul_le_one₀ hW (norm_nonneg _) (norm_le_one_of_unitary hu)))
          (fun w W R hw hW hR _ => by
            rw [coe_normSeminorm]
            refine (norm_mul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) hR)
            refine (norm_mul_le _ _).trans (mul_le_one₀ hW (norm_nonneg _) ?_)
            exact (norm_mul_le _ _).trans
              (mul_le_one₀ (norm_le_one_of_unitary (hw.ev_mem_unitary Λ)) (norm_nonneg _) hY1))
          subset_rfl hA hC (fun f hf hfΛ hd => ⟨hball f hf hfΛ (Finset.nonempty_iff_ne_empty.mpr fun h =>
            hd (h ▸ Finset.disjoint_empty_left _)), hfΛ⟩) hcard hinc hwt
          (fun x _ f hf hxf u hu => by
            refine hu.commute hY (Finset.disjoint_singleton_left.mpr fun hx => hfar ?_)
            have h5 := hf.step (mem_univ f) (Finset.not_disjoint_iff.mpr ⟨x, hxf, hx⟩)
            rwa [show H - 1 + 1 = H by omega] at h5)
          hP (subset_inter subset_rfl hcr.1) (hcard e hord) hw
          (W := 1) (R := 1) (norm_le_one_of_unitary (one_mem _)) (norm_le_one_of_unitary (one_mem _))
          (SupportedOn.one _)
        refine h4.trans ?_
        rw [hb, mul_one]
        have h6 : Real.exp (speed q κ d * dur w) ≤ Real.exp (speed q κ d * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwT hs)
        gcongr
        linarith
    simp only [Matrix.one_mul, Matrix.mul_one, coe_normSeminorm] at h3
    refine h3.trans ?_
    have h7 := hk.le e hord
    have hb0 : 0 ≤ b := by positivity
    gcongr
  -- so they can be deleted
  have h2 := conj_deletion h1 w hw hwT
  have h3 : ∑ e with D e ∧ F.S e ⊆ Λ, (q : ℝ) ^ (2 * κ) * F.wt e * b ≤ (q : ℝ) ^ (2 * κ) * tot * b := by
    rw [← sum_mul, ← mul_sum]
    have hb0 : 0 ≤ b := by positivity
    gcongr
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e he _ => ?_) htot
    · obtain ⟨hX, _, j, hj, hcr⟩ := (hD e).mp (mem_filter.mp he).2.1
      exact mem_filter.mpr ⟨mem_univ e, (hcross j hj e hX hcr).1⟩
    · exact hwt e (mem_filter.mp he).2
  -- the chain of chambers
  set w' := w.map (Letter.kill D) with hw'
  have hw1 : AdmW F (σ.del D) w' := hw.kill D
  have h4 := chamber_bound (F := F) (σ := σ.del D) (Λ := Λ) (c := fun m => Λ.filter fun x => m ≤ ch x)
    (Y := Y) (β := β) (M := M) hβ hA hC (fun m => filter_subset _ _)
    (fun m x hx => by
      have := mem_filter.mp hx
      exact mem_filter.mpr ⟨this.1, by omega⟩)
    (fun m hm e he heΛ h5 h6 => by
      have hX : ¬ σ.X e := fun h => he (Or.inl h)
      obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h5
      obtain ⟨y, hy, hy'⟩ := Finset.not_subset.mp h6
      have hx1 := (mem_filter.mp hx').2
      have hy1 : ¬ m + 1 ≤ ch y := fun h => hy' (mem_filter.mpr ⟨heΛ hy, h⟩)
      have h7 := hstep e hX heΛ x hx y hy
      have hcr : CrossesCut F.S Λ ch m e := ⟨heΛ, ⟨y, hy, by omega⟩, x, hx, by omega⟩
      refine ⟨fun z hz => mem_filter.mpr ⟨heΛ hz, ?_⟩, (hcross m hm e hX hcr).1⟩
      have := hstep e hX heΛ x hx z hz
      omega)
    (fun m hm => by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e he _ => ?_) (hexc m hm)
      · obtain ⟨-, h5, heΛ, h6, h7⟩ := mem_filter.mp he
        have hX : ¬ σ.X e := fun h => h5 (Or.inl h)
        obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h6
        obtain ⟨y, hy, hy'⟩ := Finset.not_subset.mp h7
        have hx1 := (mem_filter.mp hx').2
        have hy1 : ¬ m + 1 ≤ ch y := fun h => hy' (mem_filter.mpr ⟨heΛ hy, h⟩)
        have h8 := hstep e hX heΛ x hx y hy
        have hcr : CrossesCut F.S Λ ch m e := ⟨heΛ, ⟨y, hy, by omega⟩, x, hx, by omega⟩
        refine mem_filter.mpr ⟨mem_univ e, (hcross m hm e hX hcr).1, ?_, hcr⟩
        by_contra h9
        exact h5 (Or.inr ((hD e).mpr ⟨hX, h9, m, hm, hcr⟩))
      · exact hwt e (mem_filter.mp he).2.1)
    (fun m _ O hO => hO.commute hY0 (Finset.disjoint_left.mpr fun x hx hx' => by
      have h5 := (mem_filter.mp hx).2
      have h6 := (mem_filter.mp hx').2
      omega)) M le_rfl w' hw1 X₀ hX
  rw [hw', dur_kill, ← hw'] at h4
  -- the two evolutions of `Y`
  set U := ev F Λ w with hU
  set U' := ev F Λ w' with hU'
  have hUu : U ∈ unitary (Op V q) := hw.ev_mem_unitary Λ
  have hUu' : U' ∈ unitary (Op V q) := hw1.ev_mem_unitary Λ
  have hswap : ∀ {U : Op V q}, U ∈ unitary (Op V q) → ‖Uᴴ * X₀ * U * Y - Y * (Uᴴ * X₀ * U)‖ =
      ‖X₀ * (U * Y * Uᴴ) - U * Y * Uᴴ * X₀‖ := by
    intro U hU
    rw [norm_tw_conj hU]
    have e : tw X₀ (U * Y) U = U * (Uᴴ * X₀ * U * Y - Y * (Uᴴ * X₀ * U)) := by
      have h8 : ∀ X : Op V q, U * (Uᴴ * X) = X := fun X => by
        rw [← Matrix.mul_assoc, show U * Uᴴ = 1 from Unitary.mul_star_self_of_mem hU, Matrix.one_mul]
      simp only [tw, Matrix.mul_sub, Matrix.mul_assoc, h8]
    rw [e, CStarRing.norm_mem_unitary_mul _ hU]
  rw [hswap hUu]
  rw [hswap hUu'] at h4
  have e2 : X₀ * (U * Y * Uᴴ) - U * Y * Uᴴ * X₀ =
      (X₀ * (U * Y * Uᴴ - U' * Y * U'ᴴ) - (U * Y * Uᴴ - U' * Y * U'ᴴ) * X₀) +
        (X₀ * (U' * Y * U'ᴴ) - U' * Y * U'ᴴ * X₀) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_commutator_le _ _).trans ?_
    have h5 : ‖U * Y * Uᴴ - U' * Y * U'ᴴ‖ ≤ T * ((q : ℝ) ^ (2 * κ) * tot * b) := by
      refine h2.trans (mul_le_mul hwT h3 (sum_nonneg fun e he => ?_) hT)
      obtain ⟨hX, _, j, hj, hcr⟩ := (hD e).mp (mem_filter.mp he).2.1
      have := hwt e (hcross j hj e hX hcr).1
      positivity
    calc 2 * ‖X₀‖ * ‖U * Y * Uᴴ - U' * Y * U'ᴴ‖ ≤ 2 * 1 * (T * ((q : ℝ) ^ (2 * κ) * tot * b)) := by
          gcongr
      _ = _ := by ring
  · refine h4.trans ?_
    have h5 : Real.exp (2 * Real.exp 1 * β * dur w) ≤ Real.exp (2 * Real.exp 1 * β * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwT (by positivity))
    calc 2 * ‖X₀‖ * ‖Y‖ * Real.exp (-M) * Real.exp (2 * Real.exp 1 * β * dur w) ≤
          2 * 1 * 1 * Real.exp (-M) * Real.exp (2 * Real.exp 1 * β * T) := by gcongr
      _ = _ := by ring

end Commutator

/-! ### The central cuts -/

section CentralCuts
variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ} [NeZero q]
  {F : Frame V ι} {σ : Ends V ι}

omit [Fintype ι] [NeZero q] in
/-- Moving a pulse through the comparison evolution. -/
theorem pulse_telescope {L Z₀ : Finset V} {p M : Op V q} (hp : Pul σ.A σ.C Z₀ p) (hAL : σ.A ⊆ L)
    (hCL : Disjoint σ.C L) (hM : SupportedOn L M) :
    (if Z₀ ⊆ L then p else 1) * M * (if Z₀ ⊆ L \ σ.A then p else 1)ᴴ * (if Z₀ ⊆ σ.Aᶜ then p else 1) =
      p * M := by
  by_cases h1 : Z₀ ⊆ L
  · by_cases h2 : Z₀ ⊆ σ.Aᶜ
    · have h3 : Z₀ ⊆ L \ σ.A := fun x hx => mem_sdiff.mpr ⟨h1 hx, by simpa using h2 hx⟩
      rw [if_pos h1, if_pos h2, if_pos h3, Matrix.mul_assoc _ _ p,
        show pᴴ * p = 1 from Unitary.star_mul_self_of_mem hp.unit, Matrix.mul_one]
    · have h3 : ¬ Z₀ ⊆ L \ σ.A := fun h => h2 fun x hx => by simpa using (mem_sdiff.mp (h hx)).2
      rw [if_pos h1, if_neg h2, if_neg h3, conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
  · -- the pulse acts to the right of the cuts
    have h2 : Disjoint Z₀ L := by
      rcases hp.small with h | h | h
      · exact absurd (h.trans hAL) h1
      · exact hCL.mono_left h
      · obtain ⟨y, hy, hyL⟩ := Finset.not_subset.mp h1
        exact Finset.disjoint_left.mpr fun z hz => by rwa [Finset.card_le_one.mp h z hz y hy]
    have h3 : Z₀ ⊆ σ.Aᶜ := fun x hx => mem_compl.mpr fun h => Finset.disjoint_left.mp h2 hx (hAL h)
    have h4 : ¬ Z₀ ⊆ L \ σ.A := fun h => h1 (h.trans sdiff_subset)
    rw [if_neg h1, if_neg h4, if_pos h3, conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
      hM.mul_comm hp.supp h2.symm]

open Classical in
/-- **Eqs. (381)-(382).** The evolution is compared with `U_L U_{L \ A}† U_{BC}`, where `L` is the part of the
system to the left of the central cuts. The first factor acts on `AB` and the others on `BC`. The difference
is an integral over the operators `D_P` for the terms that cross the cuts. -/
theorem one_step (hdis : Disjoint σ.A σ.C) {L : Finset V} {T η tot : ℝ} {κ : ℕ} (hAL : σ.A ⊆ L)
    (hCL : Disjoint σ.C L) (hleft : ∀ e, ¬ σ.X e → ¬ Disjoint (F.S e) σ.A → F.S e ⊆ L)
    (hord : ∀ e, ¬ σ.X e → ¬ Disjoint (F.S e) L → ¬ F.S e ⊆ L → F.ord e)
    (hcard : ∀ e, F.ord e → #(F.S e) ≤ κ) (hwt : ∀ e, F.ord e → 0 ≤ F.wt e)
    (htot : ∑ e with F.ord e, F.wt e ≤ tot) (hη : 0 ≤ η)
    (hcr : ∀ e, ¬ σ.X e → ¬ Disjoint (F.S e) L → ¬ F.S e ⊆ L → ∀ P, ProdU (F.S e ∩ L) P →
      ∀ w W, AdmW F σ w → Pre F σ T (dur w) W →
        nuS q hdis (W * tw P (ev F L w) (ev F (L \ σ.A) w)) ≤ dur w * η)
    {w : List (Letter V ι q)} (hw : AdmW F σ w) (hwT : dur w ≤ T) :
    nuS q hdis (ev F univ w) ≤ 1 + dur w * (dur w * ((q : ℝ) ^ (2 * κ) * tot * η)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  set N := nuS q hdis with hN
  set D₀ := dur w with hD₀
  have hD0 : 0 ≤ D₀ := hw.dur_nonneg
  have htot0 : 0 ≤ tot := (sum_nonneg fun e he => hwt e (mem_filter.mp he).2).trans htot
  have hLA : L \ σ.A ⊆ σ.Aᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have key : ∀ w : List (Letter V ι q), AdmW F σ w → dur w ≤ D₀ → ∀ W, Pre F σ T (dur w) W →
      N (W * ev F univ w - W * (ev F L w * (ev F (L \ σ.A) w)ᴴ * ev F σ.Aᶜ w)) ≤
        dur w * (D₀ * ((q : ℝ) ^ (2 * κ) * tot * η)) := by
    intro w
    induction w with
    | nil => intro _ _ W _; simp
    | cons l w ih =>
      intro hw hwD W hW
      rw [admW_cons] at hw
      obtain ⟨hl, hw⟩ := hw
      have hlt := hl.time_nonneg
      rw [dur_cons] at hwD hW ⊢
      have hWl := hW.mul_op hl univ
      have ih' := ih hw (by linarith) _ hWl
      set P := ev F L w with hP
      set Q := ev F (L \ σ.A) w with hQ
      set R := ev F σ.Aᶜ w with hR
      have hPs : SupportedOn L P := hw.ev_supportedOn L
      have hQs : SupportedOn (L \ σ.A) Q := hw.ev_supportedOn _
      cases l with
      | pulse Z₀ p =>
        have h1 := pulse_telescope hl hAL hCL (hPs.mul (hQs.conjTranspose.mono sdiff_subset))
        have e1 : op F L (.pulse Z₀ p : Letter V ι q) * P * (op F (L \ σ.A) (.pulse Z₀ p) * Q)ᴴ *
            (op F σ.Aᶜ (.pulse Z₀ p) * R) = op F univ (.pulse Z₀ p) * (P * Qᴴ * R) := by
          have e2 : op F univ (.pulse Z₀ p : Letter V ι q) = p := if_pos (subset_univ _)
          rw [e2, ← Matrix.mul_assoc p, ← h1]
          simp only [op, conjTranspose_mul, Matrix.mul_assoc]
        rw [ev_cons, ev_cons, ev_cons, ev_cons, e1, ← Matrix.mul_assoc W, ← Matrix.mul_assoc W]
        simpa [Letter.time] using ih'
      | evol τ k =>
        obtain ⟨hτ, hk⟩ := hl
        set K := gen F univ k with hK
        set K₁ := gen F L k with hK₁
        set K₂ := gen F (L \ σ.A) k with hK₂
        set K₃ := gen F σ.Aᶜ k with hK₃
        have hKh₂ : K₂.IsHermitian := gen_isHermitian hk _
        -- no crossing term meets `A`
        have hKK : K - K₁ = K₃ - K₂ := by
          rw [hK, hK₁, hK₂, hK₃]
          simp only [gen, sum_filter]
          rw [← sum_sub_distrib, ← sum_sub_distrib]
          refine sum_congr rfl fun e _ => ?_
          by_cases hX : σ.X e
          · simp [hk.del e hX]
          by_cases h1 : F.S e ⊆ L
          · by_cases h2 : F.S e ⊆ σ.Aᶜ
            · have h3 : F.S e ⊆ L \ σ.A := fun x hx => mem_sdiff.mpr ⟨h1 hx, by simpa using h2 hx⟩
              simp [h1, h2, h3]
            · have h3 : ¬ F.S e ⊆ L \ σ.A := fun h => h2 (h.trans hLA)
              simp [h1, h2, h3]
          · have h2 : F.S e ⊆ σ.Aᶜ := by
              by_contra h2
              refine h1 (hleft e hX fun hd => h2 fun x hx => ?_)
              exact mem_compl.mpr (Finset.disjoint_left.mp hd hx)
            have h3 : ¬ F.S e ⊆ L \ σ.A := fun h => h1 (h.trans sdiff_subset)
            simp [h1, h2, h3]
        have hKK' : K - K₁ = ∑ e, if F.S e ⊆ L then 0 else k e := by
          rw [hK, hK₁]
          simp only [gen, sum_filter]
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun e _ => ?_
          by_cases h1 : F.S e ⊆ L <;> simp [h1]
        let f : ℝ → Op V q := fun s => W * ex K τ * ev F univ w -
          W * (ex K (τ - s) * (ex K₁ s * (P * Qᴴ) * ex K₂ (-s)) * (ex K₃ s * R))
        let f' : ℝ → Op V q := fun s => -(W * (Complex.I • (ex K (τ - s) * ((K - K₁) *
          (ex K₁ s * (P * Qᴴ) * ex K₂ (-s)) - ex K₁ s * (P * Qᴴ) * ex K₂ (-s) * (K - K₁)) *
            (ex K₃ s * R))))
        have hf : ∀ s, HasDerivAt f (f' s) s := fun s =>
          ((hasDerivAt_telescope hKK (P * Qᴴ) R τ s).const_mul W).const_sub _
        have hf1 : f τ = W * ev F univ (.evol τ k :: w) - W * (ev F L (.evol τ k :: w) *
            (ev F (L \ σ.A) (.evol τ k :: w))ᴴ * ev F σ.Aᶜ (.evol τ k :: w)) := by
          simp only [f, ev_cons, op_evol, sub_self, ex_zero, Matrix.one_mul, conjTranspose_mul, ← hK,
            ← hK₁, ← hK₂, ← hK₃, ← hP, ← hQ, ← hR, ex_conjTranspose hKh₂, Matrix.mul_assoc]
        have hf0 : f 0 = W * ex K τ * ev F univ w - W * ex K τ * (P * Qᴴ * R) := by
          simp only [f, sub_zero, neg_zero, ex_zero, Matrix.one_mul, Matrix.mul_assoc]
        have hbound : ∀ s, 0 ≤ s → s ≤ τ → N (f' s) ≤ D₀ * ((q : ℝ) ^ (2 * κ) * tot * η) := by
          intro s hs hs'
          have hws : AdmW F σ (.evol s k :: w) := admW_cons.mpr ⟨⟨hs, hk⟩, hw⟩
          have hds : dur (.evol s k :: w) = s + dur w := by rw [dur_cons]; rfl
          have hdsD : s + dur w ≤ D₀ := by simp only [Letter.time] at hwD; linarith
          set Ps := ev F L (.evol s k :: w) with hPs'
          set Qs := ev F (L \ σ.A) (.evol s k :: w) with hQs'
          set Rs := ev F σ.Aᶜ (.evol s k :: w) with hRs'
          set Ws := W * ex K (τ - s) with hWs'
          have hWs : Pre F σ T (s + dur w) Ws := by
            refine Pre.mul_ex ?_ (by linarith : 0 ≤ τ - s) hk univ
            have : τ - s + (s + dur w) = τ + dur w := by ring
            rw [this]; exact hW
          have hQu : Qs ∈ unitary (Op V q) := hws.ev_mem_unitary _
          have hQs2 : SupportedOn (L \ σ.A) Qs := hws.ev_supportedOn _
          have hPs2 : SupportedOn L Ps := hws.ev_supportedOn _
          have e1 : ex K₁ s * (P * Qᴴ) * ex K₂ (-s) = Ps * Qsᴴ := by
            rw [hPs', hQs', ev_cons, ev_cons, conjTranspose_mul, op_evol, op_evol, ← hK₁, ← hK₂,
              ex_conjTranspose hKh₂]
            simp only [Matrix.mul_assoc, ← hP, ← hQ]
          have e2 : f' s = -(Complex.I • (Ws * tw (K - K₁) Ps Qs * (Qsᴴ * Rs))) := by
            have h1 : ∀ X : Op V q, Qs * (Qsᴴ * X) = X := fun X => by
              rw [← Matrix.mul_assoc, show Qs * Qsᴴ = 1 from Unitary.mul_star_self_of_mem hQu,
                Matrix.one_mul]
            have h2 : Rs = ex K₃ s * R := by rw [hRs', ev_cons, op_evol]
            simp only [f', e1]
            rw [← h2]
            simp only [tw, hWs', Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1]
          have h3 : N (f' s) ≤ N (Ws * tw (K - K₁) Ps Qs * 1) := by
            rw [e2, map_neg_eq_map, map_smul_eq_mul, Complex.norm_I, one_mul, Matrix.mul_one]
            refine nuS_mul_le ((hQs2.conjTranspose.mono hLA).mul (hws.ev_supportedOn _)) ?_
            exact norm_le_one_of_unitary (mul_mem (Unitary.star_mem hQu) (hws.ev_mem_unitary _))
          have hL := isLinearMap_tw Ws Ps Qs 1
          have h4 : N (Ws * tw (K - K₁) Ps Qs * 1) ≤
              ∑ e, N (Ws * tw (if F.S e ⊆ L then 0 else k e) Ps Qs * 1) := by
            rw [hKK']
            have := map_sum hL.mk' (fun e => if F.S e ⊆ L then 0 else k e) univ
            exact (congrArg N this).trans_le (seminorm_sum_le N _ _)
          have hz : N (Ws * tw 0 Ps Qs * 1) = 0 := by simp [tw]
          have h5 : ∀ e, N (Ws * tw (if F.S e ⊆ L then 0 else k e) Ps Qs * 1) ≤
              if F.ord e then (q : ℝ) ^ (2 * κ) * F.wt e * (D₀ * η) else 0 := by
            intro e
            have hrhs : 0 ≤ if F.ord e then (q : ℝ) ^ (2 * κ) * F.wt e * (D₀ * η) else 0 := by
              split_ifs with h
              · have := hwt e h; positivity
              · exact le_rfl
            by_cases h1 : F.S e ⊆ L
            · rw [if_pos h1, hz]; exact hrhs
            rw [if_neg h1]
            by_cases hX : σ.X e
            · rw [hk.del e hX, hz]; exact hrhs
            by_cases h2 : Disjoint (F.S e) L
            · rw [tw_eq_zero hQu ((hk.supp e).commute hPs2 h2)
                ((hk.supp e).commute hQs2 (h2.mono_right sdiff_subset)), Matrix.mul_zero, Matrix.zero_mul,
                map_zero]
              exact hrhs
            have ho := hord e hX h2 h1
            rw [if_pos ho]
            have h6 := seminorm_expand N (hk.supp e) (hcard e ho) hL (b := D₀ * η) fun P' hP' => by
              obtain ⟨P₁, P₂, h7, h8, rfl⟩ := hP'.split L
              have h9 : Disjoint (F.S e \ L) L := sdiff_disjoint
              have h10 : F.S e \ L ⊆ σ.Aᶜ := fun x hx =>
                mem_compl.mpr fun h => (mem_sdiff.mp hx).2 (hAL h)
              rw [tw_mul_right (h8.supportedOn.commute hPs2 h9)
                (h8.supportedOn.commute hQs2 (h9.mono_right sdiff_subset)), Matrix.mul_one,
                ← Matrix.mul_assoc]
              refine (nuS_mul_le (h8.supportedOn.mono h10) (norm_le_one_of_unitary h8.mem_unitary)).trans ?_
              refine (hcr e hX h2 h1 P₁ h7 _ Ws hws (by rwa [hds])).trans ?_
              rw [hds]
              exact mul_le_mul_of_nonneg_right hdsD hη
            refine h6.trans ?_
            have := hk.le e ho
            gcongr
          refine h3.trans (h4.trans ((sum_le_sum fun e _ => h5 e).trans ?_))
          rw [← sum_filter, ← sum_mul, ← mul_sum]
          calc (q : ℝ) ^ (2 * κ) * (∑ e with F.ord e, F.wt e) * (D₀ * η) ≤
                (q : ℝ) ^ (2 * κ) * tot * (D₀ * η) := by gcongr
            _ = _ := by ring
        have h1 := seminorm_mvt_const N hτ hf hbound
        rw [hf1, hf0] at h1
        refine h1.trans ?_
        have h2 : N (W * ex K τ * ev F univ w - W * ex K τ * (P * Qᴴ * R)) ≤
            dur w * (D₀ * ((q : ℝ) ^ (2 * κ) * tot * η)) := ih'
        simp only [Letter.time]
        linarith
  have h1 := key w hw le_rfl 1 (Pre.one hwT)
  simp only [Matrix.one_mul] at h1
  have h2 : N (ev F L w * (ev F (L \ σ.A) w)ᴴ * ev F σ.Aᶜ w) ≤ 1 := by
    rw [Matrix.mul_assoc]
    refine (nuS_product_le ((hw.ev_supportedOn L).mono fun x hx => mem_compl.mpr
      (Finset.disjoint_right.mp hCL hx)) (((hw.ev_supportedOn _).conjTranspose.mono hLA).mul
        (hw.ev_supportedOn _))).trans ?_
    refine mul_le_one₀ (norm_le_one_of_unitary (hw.ev_mem_unitary L)) (norm_nonneg _)
      (norm_le_one_of_unitary (mul_mem (Unitary.star_mem (hw.ev_mem_unitary _)) (hw.ev_mem_unitary _)))
  have h3 := map_add_le_add N (ev F univ w - ev F L w * (ev F (L \ σ.A) w)ᴴ * ev F σ.Aᶜ w)
    (ev F L w * (ev F (L \ σ.A) w)ᴴ * ev F σ.Aᶜ w)
  rw [sub_add_cancel] at h3
  linarith

end CentralCuts

/-! ### One extra insertion -/

section Insertion
variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ} [NeZero q]
  {F : Frame V ι} {σ : Ends V ι}

open Classical in
/-- **Dyson insertions.** The terms in `D` have total norm at most `β`. If all evolutions without them have
seminorm at most `G`, the evolutions with them have seminorm at most `2 G exp(2 q^{2κ} β t)`. -/
theorem expand_terms (N : Seminorm ℂ (Op V q)) (hbd : ∃ M : ℝ, 1 ≤ M ∧ ∀ W, N W ≤ M * ‖W‖) {D : ι → Prop}
    {T G β : ℝ} {κ : ℕ} (hG : 0 ≤ G) (hD : ∀ e, D e → ¬ σ.X e → F.ord e)
    (hcard : ∀ e, F.ord e → #(F.S e) ≤ κ) (hwt : ∀ e, F.ord e → 0 ≤ F.wt e)
    (hsum : ∑ e with F.ord e ∧ D e, F.wt e ≤ β)
    (hNG : ∀ w, AdmW F (σ.del D) w → dur w ≤ T → N (ev F univ w) ≤ G) {w : List (Letter V ι q)}
    (hw : AdmW F σ w) (hwT : dur w ≤ T) :
    N (ev F univ w) ≤ 2 * G * Real.exp (2 * ((q : ℝ) ^ (2 * κ) * β) * dur w) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hβ : 0 ≤ β := (sum_nonneg fun e he => hwt e (mem_filter.mp he).2.1).trans hsum
  set μ := (q : ℝ) ^ (2 * κ) * β with hμ
  have hμ0 : 0 ≤ μ := by positivity
  obtain ⟨M₀, hM₀, hM₁⟩ := hbd
  let α := {p : Op V q × List (Letter V ι q) // AdmW F σ p.2 ∧ Pre F (σ.del D) T (dur p.2) p.1}
  have h := absorb (α := α) (f := fun p => N (p.1.1 * ev F univ p.1.2))
    (g := fun p => Real.exp (2 * μ * dur p.1.2)) (a := G) hG (fun p => (Real.exp_pos _).le)
    ⟨M₀, fun p => by
      have h1 : ‖p.1.1 * ev F univ p.1.2‖ ≤ 1 :=
        norm_le_one_of_unitary (mul_mem p.2.2.mem_unitary (p.2.1.ev_mem_unitary univ))
      have h2 : 1 ≤ Real.exp (2 * μ * dur p.1.2) :=
        Real.one_le_exp (mul_nonneg (by positivity) p.2.1.dur_nonneg)
      calc N (p.1.1 * ev F univ p.1.2) ≤ M₀ * ‖p.1.1 * ev F univ p.1.2‖ := hM₁ _
        _ ≤ M₀ * 1 := by gcongr
        _ ≤ M₀ * Real.exp (2 * μ * dur p.1.2) := by gcongr⟩
    (fun M hM hMb => by
      have hMb' : ∀ w, AdmW F σ w → ∀ W, Pre F (σ.del D) T (dur w) W →
          N (W * ev F univ w) ≤ M * Real.exp (2 * μ * dur w) := fun w hw W hW =>
        hMb ⟨(W, w), hw, hW⟩
      have key : ∀ w : List (Letter V ι q), AdmW F σ w → ∀ W, Pre F (σ.del D) T (dur w) W →
          N (W * ev F univ w) ≤ G + M / 2 * (Real.exp (2 * μ * dur w) - 1) := by
        intro w
        induction w with
        | nil =>
          intro _ W hW
          obtain ⟨w', h1, h2, rfl⟩ := hW
          rw [ev_nil, Matrix.mul_one]
          simp only [dur_nil, mul_zero, Real.exp_zero, sub_self, add_zero] at h2 ⊢
          exact hNG w' h1 h2
        | cons l w ih =>
          intro hw W hW
          rw [admW_cons] at hw
          obtain ⟨hl, hw⟩ := hw
          rw [dur_cons] at hW ⊢
          rw [ev_cons, ← Matrix.mul_assoc]
          cases l with
          | pulse Z u =>
            have h1 : Adm F (σ.del D) (.pulse Z u) := hl
            simpa [Letter.time] using ih hw _ (hW.mul_op h1 univ)
          | evol τ k =>
            obtain ⟨hτ, hk⟩ := hl
            have hk' := hk.kill (D := D)
            set K := gen F univ k with hK
            set K' := gen F univ (fun e => if D e then 0 else k e) with hK'
            have hKK : K - K' = ∑ e, if D e then k e else 0 := by
              rw [hK, hK']
              simp only [gen, sum_filter]
              rw [← sum_sub_distrib]
              refine sum_congr rfl fun e _ => ?_
              by_cases h1 : D e <;> simp [h1]
            let f : ℝ → Op V q := fun s => W * (ex K' (τ - s) * ex K s) * ev F univ w
            let f' : ℝ → Op V q := fun s =>
              W * -(Complex.I • (ex K' (τ - s) * (K - K') * ex K s)) * ev F univ w
            have hf : ∀ s, HasDerivAt f (f' s) s := fun s =>
              ((hasDerivAt_expand K K' τ s).const_mul W).mul_const _
            have hbound : ∀ s, 0 ≤ s → s ≤ τ → N (f' s) ≤
                M / 2 * (2 * μ * Real.exp (2 * μ * (s + dur w))) := by
              intro s hs hs'
              have hws : AdmW F σ (.evol s k :: w) := admW_cons.mpr ⟨⟨hs, hk⟩, hw⟩
              have hds : dur (.evol s k :: w) = s + dur w := by rw [dur_cons]; rfl
              set Ws := W * ex K' (τ - s) with hWs'
              have hWs : Pre F (σ.del D) T (dur (.evol s k :: w)) Ws := by
                rw [hds]
                refine Pre.mul_ex ?_ (by linarith : 0 ≤ τ - s) hk' univ
                have : τ - s + (s + dur w) = τ + dur w := by ring
                rw [this]; exact hW
              have e1 : f' s = -(Complex.I • ∑ e, Ws * (if D e then k e else 0) *
                  ev F univ (.evol s k :: w)) := by
                simp only [f']
                rw [hKK, ev_cons, op_evol, ← hK, ← sum_mul, ← mul_sum, hWs']
                simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_assoc]
              rw [e1, map_neg_eq_map, map_smul_eq_mul, Complex.norm_I, one_mul]
              refine (seminorm_sum_le N _ _).trans ?_
              have h2 : ∀ e, N (Ws * (if D e then k e else 0) * ev F univ (.evol s k :: w)) ≤
                  if F.ord e ∧ D e then (q : ℝ) ^ (2 * κ) * F.wt e * (M * Real.exp (2 * μ * (s + dur w)))
                    else 0 := by
                intro e
                have hrhs : 0 ≤ if F.ord e ∧ D e then
                    (q : ℝ) ^ (2 * κ) * F.wt e * (M * Real.exp (2 * μ * (s + dur w))) else 0 := by
                  split_ifs with h
                  · have := hwt e h.1; positivity
                  · exact le_rfl
                by_cases h3 : D e
                · rw [if_pos h3]
                  by_cases hX : σ.X e
                  · rw [hk.del e hX, Matrix.mul_zero, Matrix.zero_mul, map_zero]; exact hrhs
                  · have ho := hD e h3 hX
                    rw [if_pos ⟨ho, h3⟩]
                    have h4 := seminorm_expand N (hk.supp e) (hcard e ho)
                      (T := fun O => Ws * O * ev F univ (.evol s k :: w))
                      ⟨fun O O' => by rw [Matrix.mul_add, Matrix.add_mul],
                        fun c O => by rw [Matrix.mul_smul, Matrix.smul_mul]⟩
                      (b := M * Real.exp (2 * μ * (s + dur w))) fun P hP => by
                        have := hMb' _ hws _ (hWs.mul_prodU hP)
                        rwa [hds] at this
                    refine h4.trans ?_
                    have := hk.le e ho
                    gcongr
                · rw [if_neg h3, Matrix.mul_zero, Matrix.zero_mul, map_zero]; exact hrhs
              refine (sum_le_sum fun e _ => h2 e).trans ?_
              rw [← sum_filter, ← sum_mul, ← mul_sum]
              calc (q : ℝ) ^ (2 * κ) * (∑ e with F.ord e ∧ D e, F.wt e) *
                    (M * Real.exp (2 * μ * (s + dur w))) ≤
                    (q : ℝ) ^ (2 * κ) * β * (M * Real.exp (2 * μ * (s + dur w))) := by gcongr
                _ = _ := by rw [hμ]; ring
            have h1 := seminorm_mvt_exp N hτ hf hbound
            have hf1 : f τ = W * op F univ (.evol τ k) * ev F univ w := by
              simp only [f, sub_self, ex_zero, Matrix.one_mul, op_evol, ← hK]
            have hf0 : f 0 = W * ex K' τ * ev F univ w := by
              simp only [f, sub_zero, ex_zero, Matrix.mul_one]
            have h2 := ih hw (W * ex K' τ) (Pre.mul_ex hW hτ hk' univ)
            rw [hf1, hf0] at h1
            refine h1.trans ((add_le_add_left h2 _).trans_eq ?_)
            simp only [Letter.time]
            ring
      intro p
      refine (key p.1.2 p.2.1 p.1.1 p.2.2).trans ?_
      have h2 : 1 ≤ Real.exp (2 * μ * dur p.1.2) :=
        Real.one_le_exp (mul_nonneg (by positivity) p.2.1.dur_nonneg)
      nlinarith)
  have h1 := h ⟨(1, w), hw, Pre.one hwT⟩
  simpa using h1

omit [NeZero q] [Fintype ι] in
/-- An operator on `Z` is a combination of four unitaries on `Z`. -/
theorem exists_four_unitary {Z : Finset V} {M : Op V q} (hM : SupportedOn Z M) :
    ∃ (c : Fin 4 → ℂ) (u : Fin 4 → Op V q), M = ∑ i, c i • u i ∧ (∀ i, u i ∈ unitary (Op V q)) ∧
      (∀ i, SupportedOn Z (u i)) ∧ ∑ i, ‖c i‖ ≤ 2 * ‖M‖ := by
  letI : CStarAlgebra (Matrix (Z → Fin q) (Z → Fin q) ℂ) := {}
  obtain ⟨u, c, h1, h2⟩ := CStarAlgebra.exists_sum_four_unitary (restrict Z M)
  refine ⟨c, fun i => embed Z (u i), ?_, fun i => Unitary.map_mem (embed Z) (u i).2,
    fun i => supportedOn_embed _ _, ?_⟩
  · conv_lhs => rw [← embed_restrict hM, h1, map_sum]
    exact sum_congr rfl fun i _ => map_smul _ _ _
  · refine (sum_le_sum fun i _ => (h2 i).trans
      (div_le_div_of_nonneg_right (norm_restrict_le Z M) zero_le_two)).trans_eq ?_
    simp; ring

open Classical in
/-- **Eq. (384), one insertion.** The partition is changed so that the operator `M` acts on the new left end
`A'`, after the terms in `D` have been expanded. -/
theorem insertion (hdis : Disjoint σ.A σ.C) {A' C' : Finset V} (hdis' : Disjoint A' C') (hA : σ.A ⊆ A')
    (hC : σ.C ⊆ C') {D : ι → Prop} {T G β : ℝ} {κ : ℕ} (hG : 0 ≤ G)
    (hD : ∀ e, D e → ¬ σ.X e → F.ord e) (hcard : ∀ e, F.ord e → #(F.S e) ≤ κ)
    (hwt : ∀ e, F.ord e → 0 ≤ F.wt e) (hsum : ∑ e with F.ord e ∧ D e, F.wt e ≤ β)
    (hNG : ∀ w, AdmW F ⟨A', C', fun e => σ.X e ∨ D e⟩ w → dur w ≤ T → nuS q hdis' (ev F univ w) ≤ G)
    {M W : Op V q} {w : List (Letter V ι q)} {L : Finset V} (hM : SupportedOn A' M)
    (hW : Pre F σ T (dur w) W) (hw : AdmW F σ w) :
    nuS q hdis (W * M * ev F L w) ≤
      ‖M‖ * (4 * G * Real.exp (2 * ((q : ℝ) ^ (2 * κ) * β) * T)) := by
  have hβ : 0 ≤ β := (sum_nonneg fun e he => hwt e (mem_filter.mp he).2.1).trans hsum
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  let σ₁ : Ends V ι := ⟨A', C', σ.X⟩
  have hmono : ∀ {l : Letter V ι q}, Adm F σ l → Adm F σ₁ l := fun {l} hl => by
    cases l with
    | evol τ k => exact hl
    | pulse Z u =>
      exact ⟨hl.unit, hl.supp, hl.small.imp (fun h => h.trans hA) (Or.imp_left fun h => h.trans hC)⟩
  have hW₁ : Pre F σ₁ T (dur w) W := by
    obtain ⟨w', h1, h2, h3⟩ := hW
    exact ⟨w', fun l hl => hmono (h1 l hl), h2, h3⟩
  have hw₁ : AdmW F σ₁ w := fun l hl => hmono (hw l hl)
  obtain ⟨M₀, hM₀, hM₁⟩ := exists_nuS_le V q
  set B := 2 * G * Real.exp (2 * ((q : ℝ) ^ (2 * κ) * β) * T) with hB
  have hB0 : 0 ≤ B := by positivity
  -- unitaries on the new end
  have hu : ∀ u ∈ unitary (Op V q), SupportedOn A' u → nuS q hdis' (W * u * ev F L w) ≤ B := by
    intro u hu huA
    have h1 : Pre F σ₁ T (dur w + 0) (W * u) := by
      rw [add_zero]; exact hW₁.mul_pulse ⟨hu, huA, Or.inl subset_rfl⟩
    obtain ⟨w', h2, h3, h4⟩ := h1.mul_ev L hw₁
    rw [h4]
    refine (expand_terms (σ := σ₁) (nuS q hdis') ⟨M₀, hM₀, hM₁ _ _ hdis'⟩ hG hD hcard hwt hsum hNG h2
      (by linarith)).trans ?_
    rw [hB]
    have : dur w' ≤ T := by linarith
    gcongr
  obtain ⟨c, u, h1, h2, h3, h4⟩ := exists_four_unitary hM
  refine (nuS_mono (h' := hdis') hA hC _).trans ?_
  have e : W * M * ev F L w = ∑ i, c i • (W * u i * ev F L w) := by
    conv_lhs => rw [h1]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  calc nuS q hdis' (∑ i, c i • (W * u i * ev F L w)) ≤ ∑ i, ‖c i‖ * B := by
        refine (seminorm_sum_le _ _ _).trans (sum_le_sum fun i _ => ?_)
        rw [map_smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hu _ (h2 i) (h3 i)) (norm_nonneg _)
    _ = (∑ i, ‖c i‖) * B := (sum_mul _ _ _).symm
    _ ≤ 2 * ‖M‖ * B := mul_le_mul_of_nonneg_right h4 hB0
    _ = _ := by rw [hB]; ring

omit [NeZero q] in
/-- **Eq. (383).** The operator `D_X` for an operator on `L \ A`, in terms of commutators with the terms that
meet the left end. -/
theorem big_cross (N : Seminorm ℂ (Op V q)) {L : Finset V} {T ζ : ℝ} {X₀ : Op V q}
    (hCL : Disjoint σ.C L) (hX₀ : SupportedOn (L \ σ.A) X₀)
    (hins : ∀ (w₁ w₂ : List (Letter V ι q)) (W : Op V q) (k : ι → Op V q), AdmW F σ w₁ → AdmW F σ w₂ →
      Fam F σ.X k → dur w₁ + dur w₂ ≤ T → Pre F σ T (dur w₂) W →
      N (W * ((gen F L k - gen F (L \ σ.A) k) * ((ev F (L \ σ.A) w₁)ᴴ * X₀ * ev F (L \ σ.A) w₁) -
        (ev F (L \ σ.A) w₁)ᴴ * X₀ * ev F (L \ σ.A) w₁ * (gen F L k - gen F (L \ σ.A) k)) *
          ev F L w₂) ≤ ζ) :
    ∀ w, AdmW F σ w → ∀ w₁ W, AdmW F σ w₁ → dur w₁ + dur w ≤ T → Pre F σ T (dur w) W →
      N (W * tw ((ev F (L \ σ.A) w₁)ᴴ * X₀ * ev F (L \ σ.A) w₁) (ev F L w) (ev F (L \ σ.A) w)) ≤
        dur w * ζ := by
  intro w
  induction w with
  | nil =>
    intro _ w₁ W _ _ _
    simp only [ev_nil]
    rw [tw_eq_zero (one_mem _) (Commute.one_right _) (Commute.one_right _), Matrix.mul_zero, map_zero]
    simp
  | cons l w ih =>
    intro hw w₁ W hw₁ hT hW
    rw [admW_cons] at hw
    obtain ⟨hl, hw⟩ := hw
    rw [dur_cons] at hT hW ⊢
    have hw₁l : AdmW F σ (w₁ ++ [l]) := admW_append.mpr ⟨hw₁, admW_cons.mpr ⟨hl, admW_nil⟩⟩
    have hdl : dur (w₁ ++ [l]) = dur w₁ + l.time := by simp
    have ih' := ih hw (w₁ ++ [l]) (W * op F L l) hw₁l (by rw [hdl]; linarith) (hW.mul_op hl L)
    set X₁ := (ev F (L \ σ.A) w₁)ᴴ * X₀ * ev F (L \ σ.A) w₁ with hX₁
    have hX₁s : SupportedOn (L \ σ.A) X₁ :=
      ((hw₁.ev_supportedOn _).conjTranspose.mul hX₀).mul (hw₁.ev_supportedOn _)
    have e1 : (ev F (L \ σ.A) (w₁ ++ [l]))ᴴ * X₀ * ev F (L \ σ.A) (w₁ ++ [l]) =
        (op F (L \ σ.A) l)ᴴ * X₁ * op F (L \ σ.A) l := by
      simp only [ev_append, ev_cons, ev_nil, Matrix.mul_one, conjTranspose_mul, hX₁, Matrix.mul_assoc]
    rw [e1] at ih'
    rw [ev_cons, ev_cons]
    set P := ev F L w with hP
    set Q := ev F (L \ σ.A) w with hQ
    cases l with
    | pulse Z₀ p =>
      have h1 : X₁ * op F L (.pulse Z₀ p) = op F L (.pulse Z₀ p) *
          ((op F (L \ σ.A) (.pulse Z₀ p))ᴴ * X₁ * op F (L \ σ.A) (.pulse Z₀ p)) := by
        change X₁ * (if Z₀ ⊆ L then p else 1) = (if Z₀ ⊆ L then p else 1) *
          ((if Z₀ ⊆ L \ σ.A then p else 1)ᴴ * X₁ * (if Z₀ ⊆ L \ σ.A then p else 1))
        by_cases h2 : Z₀ ⊆ L \ σ.A
        · rw [if_pos h2, if_pos (h2.trans sdiff_subset), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            show p * pᴴ = 1 from Unitary.mul_star_self_of_mem hl.unit, Matrix.one_mul]
        · rw [if_neg h2, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
          split_ifs with h3
          · -- the pulse acts on the left end
            refine hX₁s.mul_comm hl.supp ?_
            rcases hl.small with h | h | h
            · exact disjoint_sdiff_self_left.mono_right h
            · have : Z₀ = ∅ := Finset.disjoint_self_iff_empty Z₀ |>.mp ((hCL.mono_left h).mono_right h3)
              exact absurd (this ▸ empty_subset _) h2
            · obtain ⟨y, hy, hyL⟩ := Finset.not_subset.mp h2
              exact Finset.disjoint_right.mpr fun z hz => by rwa [Finset.card_le_one.mp h z hz y hy]
          · rw [Matrix.mul_one, Matrix.one_mul]
      rw [tw_move h1, ← Matrix.mul_assoc]
      simpa [Letter.time] using ih'
    | evol τ k =>
      obtain ⟨hτ, hk⟩ := hl
      set K := gen F L k with hK
      set K' := gen F (L \ σ.A) k with hK'
      have hKh' : K'.IsHermitian := gen_isHermitian hk _
      simp only [op_evol, ← hK, ← hK'] at ih' ⊢
      rw [ex_conjTranspose hKh'] at ih'
      let f : ℝ → Op V q := fun s =>
        W * (ex K (τ - s) * (ex K' (s - τ) * X₁ * ex K' (τ - s)) * ex K s) * P -
          W * ex K τ * P * Qᴴ * (ex K' (-τ) * X₁ * ex K' τ) * Q
      let f' : ℝ → Op V q := fun s =>
        W * (Complex.I • (ex K (τ - s) * ((K - K') * (ex K' (s - τ) * X₁ * ex K' (τ - s)) -
          ex K' (s - τ) * X₁ * ex K' (τ - s) * (K - K')) * ex K s)) * P
      have hf : ∀ s, HasDerivAt f (f' s) s := fun s =>
        (((hasDerivAt_double K K' X₁ τ τ s).const_mul W).mul_const P).sub_const _
      have hf1 : f τ = W * tw X₁ (ex K τ * P) (ex K' τ * Q) := by
        simp only [f, tw, sub_self, ex_zero, Matrix.one_mul, conjTranspose_mul, ex_conjTranspose hKh',
          Matrix.mul_sub, Matrix.mul_assoc]
      have hf0 : f 0 = W * ex K τ * tw (ex K' (-τ) * X₁ * ex K' τ) P Q := by
        simp only [f, tw, sub_zero, zero_sub, ex_zero, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
      have hbound : ∀ s, 0 ≤ s → s ≤ τ → N (f' s) ≤ ζ := by
        intro s hs hs'
        have hws : AdmW F σ (.evol s k :: w) := admW_cons.mpr ⟨⟨hs, hk⟩, hw⟩
        have hds : dur (.evol s k :: w) = s + dur w := by rw [dur_cons]; rfl
        have hlt : Adm F σ (.evol (τ - s) k : Letter V ι q) := ⟨by linarith, hk⟩
        have hw₂ : AdmW F σ (w₁ ++ [.evol (τ - s) k]) :=
          admW_append.mpr ⟨hw₁, admW_cons.mpr ⟨hlt, admW_nil⟩⟩
        have h1 := hins (w₁ ++ [.evol (τ - s) k]) (.evol s k :: w) (W * ex K (τ - s)) k hw₂ hws hk
          (by
            rw [hds]
            simp only [dur_append, dur_cons, dur_nil, Letter.time] at hT ⊢
            linarith)
          (by
            rw [hds]
            refine Pre.mul_ex ?_ (by linarith : 0 ≤ τ - s) hk L
            have : τ - s + (s + dur w) = τ + dur w := by ring
            rw [this]; exact hW)
        have e2 : (ev F (L \ σ.A) (w₁ ++ [.evol (τ - s) k]))ᴴ * X₀ *
            ev F (L \ σ.A) (w₁ ++ [.evol (τ - s) k]) = ex K' (s - τ) * X₁ * ex K' (τ - s) := by
          simp only [ev_append, ev_cons, ev_nil, Matrix.mul_one, conjTranspose_mul, hX₁, op_evol, ← hK',
            ex_conjTranspose hKh', neg_sub, Matrix.mul_assoc]
        rw [e2, ev_cons, op_evol] at h1
        have e3 : f' s = Complex.I • (W * ex K (τ - s) * ((K - K') * (ex K' (s - τ) * X₁ * ex K' (τ - s)) -
            ex K' (s - τ) * X₁ * ex K' (τ - s) * (K - K')) * (ex K s * P)) := by
          simp only [f', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        rw [e3, map_smul_eq_mul, Complex.norm_I, one_mul]
        exact h1
      have h1 := seminorm_mvt_const N hτ hf hbound
      rw [hf1, hf0] at h1
      refine h1.trans ((add_le_add_left ih' _).trans_eq ?_)
      simp only [Letter.time]
      ring

end Insertion

end ManyStrips
end GibbsDepth
