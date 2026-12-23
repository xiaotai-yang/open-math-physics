import GibbsDepth.TileCodes
import GibbsDepth.Absorption

/-!
# Codes that hide a message exactly from all operators on few sites

The codes of `HidingCode.lean` hide product densities up to a small error, since the densities are noisy at
the storage sites too. Here the densities are maximally mixed at a set `U` of storage sites, and arbitrary at
the other sites, up to a restriction on their form (`IsFrame`). Then the hiding is exact.

**The construction.** A linear code over `ℤ/q` (`Code`) maps a seed `s` and a message `y` to a string with `J
+ 1` letters at every site. At the storage sites the first letter is written in the computational basis
(`store`). At any other site the letters choose a unit vector `f y x u`. The vector of the message is the
superposition over the seeds of these product vectors, with a phase (`Code.vec`). The projectors on the
vectors of a frame have the mean `ρ`, the one-site density.

* `IsFrame`, `IsPairFrame`: frames for one-site densities, and frames with different vectors for the bra and
  the ket.
* `Code.form_vec`: **matrix elements in the code.** For an operator on a set with few storage sites they are
  averages over free letters, and they vanish between different messages.
* `HidesOn`, `Code.hides`, `HidesOn.hides`: exact hiding on all good sets of sites, in particular `Hides k 0`.
* `Code.average`: the mean of the projectors over all phases and shifts is the product density, for every
  message.
* `Code.vec_add`: the vector is multilinear in the one-site vectors.
* `Code.cols`: the columns for one-site vectors that depend on the message through the labels `shortLabel`.
* `FewSites`, `exists_code`: **existence.** There are codes for which all sets with at most `ρ #U` storage
  sites and at most `k₁` other sites are good, if `k₁ log (N + 1) + #Y log q ≤ c₀ #U`. The constants depend
  only on `q` and `J`.
* `glueCode`, `vec_glueCode`: independent codes on several tiles form a code, and its vectors are the tensor
  products of the vectors on the tiles. A set is good if its part in every tile is good.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace ExactCodes
open QuantumCode

/-! ### Product vectors -/

section ProdVec
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem star_prodVec_dotProduct (φ ψ : V → Fin q → ℂ) :
    star (prodVec φ) ⬝ᵥ prodVec ψ = ∏ x, star (φ x) ⬝ᵥ ψ x := by
  simp only [dotProduct, Pi.star_apply, prodVec, star_prod, ← prod_mul_distrib]
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- The matrix elements of a product operator between product vectors. -/
theorem prodVec_sandwich (φ ψ : V → Fin q → ℂ) (P : V → Matrix (Fin q) (Fin q) ℂ) :
    star (prodVec φ) ⬝ᵥ (productOp P *ᵥ prodVec ψ) = ∏ x, star (φ x) ⬝ᵥ (P x *ᵥ ψ x) := by
  rw [productOp_mulVec_prodVec, star_prodVec_dotProduct]

/-- Products of one-site operators that are trivial off `T`, for the expansion of an operator on `T`. -/
def siteTest {T : Finset V} (w : T → Fin q × Fin q) (x : V) : Matrix (Fin q) (Fin q) ℂ :=
  if h : x ∈ T then siteWeyl (w ⟨x, h⟩) else 1

omit [Fintype V] in
theorem siteTest_of_notMem {T : Finset V} (w : T → Fin q × Fin q) {x : V} (h : x ∉ T) : siteTest w x = 1 :=
  dif_neg h

/-- The matrix elements of an operator on `T` between product vectors. -/
theorem sandwich_expand [NeZero q] {T : Finset V} {W : Op V q} (hW : SupportedOn T W) (φ ψ : V → Fin q → ℂ) :
    star (prodVec φ) ⬝ᵥ (W *ᵥ prodVec ψ) =
      ∑ w : T → Fin q × Fin q, weylCoeff W w * ∏ x, star (φ x) ⬝ᵥ (siteTest w x *ᵥ ψ x) := by
  conv_lhs => rw [← hW.sum_weyl]
  rw [sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, LocalStability.weyl_eq_productOp, prodVec_sandwich]
  rfl

/-- One pair of orthogonal vectors off `T` is enough for a vanishing matrix element. -/
theorem sandwich_eq_zero [NeZero q] {T : Finset V} {W : Op V q} (hW : SupportedOn T W) {φ ψ : V → Fin q → ℂ}
    {x : V} (hx : x ∉ T) (h : star (φ x) ⬝ᵥ ψ x = 0) : star (prodVec φ) ⬝ᵥ (W *ᵥ prodVec ψ) = 0 := by
  rw [sandwich_expand hW]
  refine sum_eq_zero fun w _ => ?_
  rw [prod_eq_zero (mem_univ x) (by rw [siteTest_of_notMem w hx, one_mulVec, h]), mul_zero]

/-- Product vectors are multilinear in the one-site vectors. -/
theorem prodVec_add (φ ψ : V → Fin q → ℂ) :
    prodVec (fun x => φ x + ψ x) = ∑ A : Finset V, prodVec fun x => if x ∈ A then ψ x else φ x := by
  funext w
  rw [Finset.sum_apply, prodVec_apply]
  have h2 : ∀ x, (φ x + ψ x) (w x) = ψ x (w x) + φ x (w x) := fun x => add_comm _ _
  simp only [h2]
  rw [Fintype.prod_add]
  refine sum_congr rfl fun A _ => ?_
  rw [prodVec_apply]
  refine (prod_mul_prod_compl A _).symm.trans ?_ |>.symm
  congr 1
  · exact prod_congr rfl fun x hx => by rw [if_pos hx]
  · exact prod_congr rfl fun x hx => by rw [if_neg (mem_compl.mp hx)]

theorem trace_mul_ket {n : Type*} [Fintype n] (P : Matrix n n ℂ) (v : n → ℂ) :
    trace (P * ket v) = star v ⬝ᵥ (P *ᵥ v) := by
  rw [ket, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

end ProdVec

/-! ### Frames -/

/-- **A frame for the one-site density `ρ`**: unit vectors indexed by the words of `J` letters, whose
projectors have the mean `ρ`. -/
structure IsFrame {J q : ℕ} (f : Word (Fin J) q → Fin q → ℂ) (ρ : Matrix (Fin q) (Fin q) ℂ) : Prop where
  unit : ∀ u, vnorm (f u) = 1
  mean : ∑ u, ket (f u) = ((q : ℂ) ^ J) • ρ

/-- The frame of a storage site: it writes the first letter in the computational basis. -/
def store {J q : ℕ} (u : Word (Fin (J + 1)) q) : Fin q → ℂ := Pi.single (u 0) 1

theorem store_dotProduct_ne {J q : ℕ} {u u' : Word (Fin (J + 1)) q} (h : u 0 ≠ u' 0) :
    star (store u) ⬝ᵥ store u' = 0 := by
  rw [store, store, Pi.star_single, star_one, single_one_dotProduct, Pi.single_apply, if_neg h]

theorem IsFrame.star_dotProduct {J q : ℕ} {f : Word (Fin J) q → Fin q → ℂ} {ρ : Matrix (Fin q) (Fin q) ℂ}
    (h : IsFrame f ρ) (u : Word (Fin J) q) : star (f u) ⬝ᵥ f u = 1 := by
  rw [star_dotProduct_self, h.unit, one_pow, Complex.ofReal_one]

/-- A frame with different vectors for the bra (`f'`) and the ket (`f`). -/
structure IsPairFrame {J q : ℕ} (f f' : Word (Fin J) q → Fin q → ℂ) (ρ : Matrix (Fin q) (Fin q) ℂ) : Prop
    where
  unit : ∀ u, star (f' u) ⬝ᵥ f u = 1
  mean : ∑ u, vecMulVec (f u) (star (f' u)) = ((q : ℂ) ^ J) • ρ

theorem IsFrame.pair {J q : ℕ} {f : Word (Fin J) q → Fin q → ℂ} {ρ : Matrix (Fin q) (Fin q) ℂ}
    (h : IsFrame f ρ) : IsPairFrame f f ρ := ⟨h.star_dotProduct, h.mean⟩

theorem IsPairFrame.sum_sandwich {J q : ℕ} {f f' : Word (Fin J) q → Fin q → ℂ} {ρ : Matrix (Fin q) (Fin q) ℂ}
    (h : IsPairFrame f f' ρ) (P : Matrix (Fin q) (Fin q) ℂ) :
    ∑ u, star (f' u) ⬝ᵥ (P *ᵥ f u) = (q : ℂ) ^ J * trace (ρ * P) := by
  have h1 : ∀ u, star (f' u) ⬝ᵥ (P *ᵥ f u) = trace (P * vecMulVec (f u) (star (f' u))) := fun u => by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  simp only [h1]
  rw [← trace_sum, ← Matrix.mul_sum, h.mean, Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_comm]

/-- The trace of a density with a frame. -/
theorem IsFrame.trace_eq {J q : ℕ} [NeZero q] {f : Word (Fin J) q → Fin q → ℂ} {ρ : Matrix (Fin q) (Fin q) ℂ}
    (h : IsFrame f ρ) : trace ρ = 1 := by
  have h1 := h.pair.sum_sandwich 1
  simp only [one_mulVec, h.star_dotProduct, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h1
  exact mul_left_cancel₀ (pow_ne_zero J (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℂ) ≠ 0))
    (h1.symm.trans (mul_one _).symm)

/-- A pure letter needs no letters of the string. -/
theorem isFrame_const (J : ℕ) {q : ℕ} (w : Fin q) :
    IsFrame (fun _ : Word (Fin J) q => Pi.single w (1 : ℂ)) (Matrix.single w w 1) where
  unit _ := by
    refine (pow_left_inj₀ (vnorm_nonneg _) zero_le_one two_ne_zero).mp ?_
    rw [vnorm_sq, one_pow, sum_eq_single w (fun i _ hi => by simp [hi]) (by simp)]
    simp
  mean := by
    have h1 : ket (Pi.single w (1 : ℂ)) = Matrix.single w w 1 := by
      ext i j
      rw [ket, vecMulVec_apply, Pi.star_apply, single_apply, Pi.single_apply, Pi.single_apply]
      by_cases hi : i = w <;> by_cases hj : j = w
      · simp [hi, hj]
      · simp [hj, Ne.symm hj]
      · simp [hi, Ne.symm hi]
      · simp [hi, Ne.symm hi]
    rw [h1, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ,
      Nat.cast_pow]

/-- The storage sites are maximally mixed. -/
theorem isFrame_store (J q : ℕ) [NeZero q] :
    IsFrame (store (J := J) (q := q)) ((q : ℂ)⁻¹ • 1) where
  unit u := by
    refine (pow_left_inj₀ (vnorm_nonneg _) zero_le_one two_ne_zero).mp ?_
    rw [vnorm_sq, one_pow, sum_eq_single (u 0) (fun i _ hi => by simp [store, hi]) (by simp)]
    simp [store]
  mean := by
    ext i j
    have h1 : ∀ u : Word (Fin (J + 1)) q, ket (store u) i j = if u 0 = i then (if i = j then 1 else 0) else
      0 :=
      fun u => by
        rw [ket, vecMulVec_apply, Pi.star_apply, store, Pi.single_apply, Pi.single_apply]
        by_cases h : i = u 0
        · subst h
          by_cases h' : u 0 = j
          · subst h'; simp
          · simp [h', Ne.symm h']
        · simp [h, Ne.symm h]
    rw [Matrix.sum_apply, sum_congr rfl fun u _ => h1 u, smul_smul, Matrix.smul_apply, one_apply, smul_eq_mul,
      ← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    have h2 : #{u : Word (Fin (J + 1)) q | u 0 = i} = q ^ J := by
      have := Fintype.card_piFinset fun j : Fin (J + 1) => if j = 0 then {i} else (univ : Finset (Fin q))
      rw [Fin.prod_univ_succ] at this
      simp only [if_true, card_singleton, one_mul, Fin.succ_ne_zero, if_false, card_univ, Fintype.card_fin,
        prod_const] at this
      rw [← this]
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h j
        by_cases hj : j = 0
        · subst hj; simpa using h
        · simp [hj]
      · intro h
        simpa using h 0
    rw [h2, pow_succ, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q)), mul_one]
    push_cast
    rfl

/-! ### Codes -/

/-- Few sites: at most `kU` of the storage sites `U`, and at most `k₁` other sites. -/
def FewSites {V : Type*} [DecidableEq V] (U : Finset V) (kU k₁ : ℕ) (T : Finset V) : Prop :=
  #(T ∩ U) ≤ kU ∧ #(T \ U) ≤ k₁

/-- **A linear code on the sites `V`.** The string of a seed `s` (digits `D`) and a message `y` (digits `Y`)
is `G *ᵥ (s, y)` over `ℤ/q`. It has `J + 1` letters at every site. At the storage sites `U` only the first
letter is used. The sets of sites with the property `good` are too small to see the message.
* `far`: a nonzero string has a nonzero first letter at a storage site off every good set.
* `indep`: for a random seed the letters on a good set are uniform and independent. -/
structure Code (q : ℕ) [NeZero q] (V D Y : Type*) [Fintype V] [DecidableEq V] [Fintype D] [Fintype Y]
    (J : ℕ) (U : Finset V) (good : Finset V → Prop) where
  G : Matrix (V × Fin (J + 1)) (D ⊕ Y) (ZMod q)
  good_empty : good ∅
  far : ∀ T, good T → ∀ v : D ⊕ Y → ZMod q, v ≠ 0 → ∃ x ∈ U, x ∉ T ∧ (G *ᵥ v) (x, 0) ≠ 0
  indep : ∀ T, good T → ∀ c : V × Fin (J + 1) → ZMod q, (∀ x j, x ∉ T → c (x, j) = 0) →
    (∀ x ∈ U, ∀ j, j ≠ 0 → c (x, j) = 0) → c ᵥ* G.submatrix id Sum.inl = 0 → c = 0

/-- The phase of the seed `s` in the member `p` of the ensemble. -/
def seedPhase {D : Type*} [Fintype D] {q : ℕ} (p s : Word D q) : ℂ := ∏ i, clockRoot q ^ (p i * s i : ℕ)

theorem star_seedPhase_mul_self {D : Type*} [Fintype D] {q : ℕ} (p s : Word D q) :
    star (seedPhase p s) * seedPhase p s = 1 := by
  rw [seedPhase, star_prod, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by rw [mul_comm]; exact clockRoot_pow_mul_star _

/-- The phases are orthogonal. -/
theorem sum_seedPhase {D : Type*} [Fintype D] [DecidableEq D] {q : ℕ} (s s' : Word D q) :
    ∑ p, seedPhase p s * star (seedPhase p s') = if s = s' then ((q ^ Fintype.card D : ℕ) : ℂ) else 0 := by
  simp only [seedPhase, star_prod, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => (univ : Finset (Fin q)))
    fun i (a : Fin q) => clockRoot q ^ (a * s i : ℕ) * star (clockRoot q ^ (a * s' i : ℕ))]
  simp only [sum_clockRoot, Fintype.prod_ite_zero, prod_const, card_univ, funext_iff]
  push_cast
  rfl

/-- **Exact hiding.** Every operator on a good set of sites has the diagonal matrix elements `Tr (ξ L) W` and
vanishing off-diagonal ones. -/
def HidesOn {V M : Type*} [Fintype V] [DecidableEq V] [DecidableEq M] {q : ℕ} (good : Finset V → Prop)
    (ξ : M → V → Matrix (Fin q) (Fin q) ℂ) (v : M → Word V q → ℂ) : Prop :=
  ∀ T : Finset V, good T → ∀ W : Op V q, SupportedOn T W → ∀ L L' : M,
    star (v L) ⬝ᵥ (W *ᵥ v L') = if L = L' then trace (productOp (ξ L) * W) else 0

theorem HidesOn.hides {V M : Type*} [Fintype V] [DecidableEq V] [DecidableEq M] {q k : ℕ} {good : Finset V →
    Prop}
    {ξ : M → V → Matrix (Fin q) (Fin q) ℂ} {v : M → Word V q → ℂ} (h : HidesOn good ξ v)
    (hk : ∀ T : Finset V, #T ≤ k → good T) : Hides k 0 ξ v := fun T hT W hW L L' => by
  rw [h T (hk T hT) W hW L L', sub_self, norm_zero, zero_mul]

/-- The vectors of the messages are orthonormal. -/
theorem HidesOn.inner {V M : Type*} [Fintype V] [DecidableEq V] [DecidableEq M] {q : ℕ} {good : Finset V →
    Prop}
    {ξ : M → V → Matrix (Fin q) (Fin q) ℂ} {v : M → Word V q → ℂ} (h : HidesOn good ξ v) (h0 : good ∅)
    (hξ : ∀ L x, trace (ξ L x) = 1) (L L' : M) : star (v L) ⬝ᵥ v L' = if L = L' then 1 else 0 := by
  have h1 := h ∅ h0 1 (SupportedOn.one ∅) L L'
  rwa [one_mulVec, Matrix.mul_one, QuantumCode.trace_productOp, prod_congr rfl fun x _ => hξ L x,
    prod_const_one] at h1

namespace Code
variable {q : ℕ} [NeZero q] {V D Y : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    [DecidableEq D] [Fintype Y]
  {J : ℕ} {U : Finset V} {good : Finset V → Prop} (c : Code q V D Y J U good)

/-- The letters at the site `x`, for the shifts `r`. -/
def letters (r : V × Fin (J + 1) → ZMod q) (s : Word D q) (y : Word Y q) (x : V) :
    Word (Fin (J + 1)) q :=
  digits.symm fun j => (c.G *ᵥ Sum.elim (digits s) (digits y) + r) (x, j)

/-- **The vector of the message `y`** in the member `(p, r)` of the ensemble: the superposition over the seeds
`s` of the product vectors with the one-site vectors `f y x (letters r s y x)`. -/
def vec (p : Word D q) (r : V × Fin (J + 1) → ZMod q)
    (f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ) (y : Word Y q) : Word V q → ℂ :=
  ((√((q ^ Fintype.card D : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ •
    ∑ s, seedPhase p s • prodVec fun x => f y x (c.letters r s y x)

/-- Matrix elements of an operator between two vectors of the code. -/
theorem vec_sandwich (p : Word D q) (r : V × Fin (J + 1) → ZMod q)
    (f f' : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ) (y y' : Word Y q) (W : Op V q) :
    star (c.vec p r f y) ⬝ᵥ (W *ᵥ c.vec p r f' y') =
      ((q ^ Fintype.card D : ℕ) : ℂ)⁻¹ * ∑ s, ∑ s', star (seedPhase p s) * seedPhase p s' *
        (star (prodVec fun x => f y x (c.letters r s y x)) ⬝ᵥ
          (W *ᵥ prodVec fun x => f' y' x (c.letters r s' y' x))) := by
  have h2 : star (((√((q ^ Fintype.card D : ℕ) : ℝ) : ℝ) : ℂ)⁻¹) =
      ((√((q ^ Fintype.card D : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [vec, vec, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, h2,
    HidingCode.inv_sqrt_mul_self, smul_eq_mul, star_sum, sum_dotProduct]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [mulVec_sum, dotProduct_sum]
  refine sum_congr rfl fun s' _ => ?_
  rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Different pairs of a seed and a message have different first letters at a storage site off a good set. -/
theorem exists_letter_ne {T : Finset V} (hT : good T) (r : V × Fin (J + 1) → ZMod q) {s s' : Word D q}
    {y y' : Word Y q} (h : ¬ (s = s' ∧ y = y')) : ∃ x ∈ U, x ∉ T ∧ c.letters r s y x 0 ≠ c.letters r
      s' y' x 0 := by
  have hne : Sum.elim (digits s) (digits y) - Sum.elim (digits s') (digits y') ≠ 0 := fun h0 => by
    have h1 := sub_eq_zero.mp h0
    exact h ⟨digits.injective (funext fun i => congrFun h1 (.inl i)),
      digits.injective (funext fun i => congrFun h1 (.inr i))⟩
  obtain ⟨x, hx, hxT, h1⟩ := c.far T hT _ hne
  refine ⟨x, hx, hxT, fun h2 => h1 ?_⟩
  have h3 := congrArg (ZMod.finEquiv q) h2
  change digits (c.letters r s y x) 0 = digits (c.letters r s' y' x) 0 at h3
  rw [letters, letters, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
  rw [mulVec_sub, Pi.sub_apply, sub_eq_zero]
  simpa using h3

/-- The average over the seeds of a function of the letters on a good set is the average over free letters. At
the storage sites the function may depend on the first letter only. -/
theorem average_letters {B : Finset V} (hB : good B) (r : V × Fin (J + 1) → ZMod q) (y : Word Y q)
    {F : (V → Word (Fin (J + 1)) q) → ℂ}
    (hF : ∀ u u', (∀ x ∈ B, u x = u' x) → F u = F u')
    (hF' : ∀ u u', (∀ x, x ∉ U → u x = u' x) → (∀ x ∈ U, u x 0 = u' x 0) → F u = F u') :
    ((q ^ Fintype.card D : ℕ) : ℂ)⁻¹ * ∑ s, F (c.letters r s y) =
      ((q ^ (Fintype.card V * (J + 1)) : ℕ) : ℂ)⁻¹ * ∑ u, F u := by
  classical
  -- the coordinates that can be seen
  let T : Finset (V × Fin (J + 1)) := (B ×ˢ univ).filter fun z => z.1 ∈ U → z.2 = 0
  let φ : (D → ZMod q) →+ V × Fin (J + 1) → ZMod q :=
    ⟨⟨fun s => c.G.submatrix id Sum.inl *ᵥ s, mulVec_zero _⟩, fun s s' => mulVec_add _ _ _⟩
  have hφ : ∀ y : V × Fin (J + 1) → ZMod q, ∃ s, ∀ z ∈ T, φ s z = y z := fun y => by
    refine ClassicalLabels.exists_mulVec_eq _ T (fun c' hc h0 => c.indep B hB c' (fun x j hx => hc _ ?_)
      (fun x hx j hj => hc _ ?_) h0) y
    · exact fun h => hx (mem_product.mp (mem_filter.mp h).1).1
    · exact fun h => hj ((mem_filter.mp h).2 hx)
  let e : (V × Fin (J + 1) → ZMod q) ≃ (V → Word (Fin (J + 1)) q) :=
    (Equiv.curry V (Fin (J + 1)) (ZMod q)).trans (Equiv.piCongrRight fun _ => digits.symm)
  have he : ∀ v x j, e v x j = (ZMod.finEquiv q).symm (v (x, j)) := fun v x j => rfl
  have h1 := QuantumCode.average_local φ T hφ (fun v => F (e v)) (fun v v' hv => by
      -- change the letters at the storage sites of `B` first
      let u : V → Word (Fin (J + 1)) q := fun x => if x ∈ B ∧ x ∈ U then e v' x else e v x
      have h2 : F (e v) = F u := hF' _ _ (fun x hx => by simp [u, hx]) fun x hx => by
        by_cases hxB : x ∈ B
        · simp only [u, hxB, hx, and_self, if_true, he]
          rw [hv (x, 0) (mem_filter.mpr ⟨mem_product.mpr ⟨hxB, mem_univ _⟩, fun _ => rfl⟩)]
        · simp [u, hxB]
      change F (e v) = F (e v')
      rw [h2]
      refine hF _ _ fun x hx => ?_
      by_cases hxU : x ∈ U
      · simp [u, hx, hxU]
      · simp only [u, hxU, and_false, if_false]
        funext j
        rw [he, he, hv (x, j) (mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_univ _⟩, fun h => absurd h hxU⟩)])
    (c.G *ᵥ Sum.elim (0 : D → ZMod q) (digits y) + r)
  rw [smul_eq_mul, smul_eq_mul, e.sum_comp fun u => F u] at h1
  have h3 : ((q ^ (Fintype.card V * (J + 1)) : ℕ) : ℂ) = (q : ℂ) ^ Fintype.card (V × Fin (J + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rfl
  have h4 : ((q ^ Fintype.card D : ℕ) : ℂ) = Fintype.card (D → ZMod q) := by rw [Fintype.card_fun, ZMod.card]
  rw [h3, h4, ← h1, ← digits.symm.sum_comp]
  congr 1
  refine sum_congr rfl fun s _ => congrArg F (funext fun x => ?_)
  have h5 : c.G *ᵥ Sum.elim s (digits y) = φ s + c.G *ᵥ Sum.elim (0 : D → ZMod q) (digits y) := by
    have h3 : Sum.elim s (digits y) = Sum.elim s 0 + Sum.elim (0 : D → ZMod q) (digits y) := by
      ext i
      rcases i with i | i <;> simp
    rw [h3, mulVec_add]
    congr 1
    ext x
    simp [φ, mulVec, dotProduct]
  rw [letters, Equiv.apply_symm_apply, h5, add_assoc]
  rfl

/-- **Matrix elements in the code.** The bra and the ket may have different one-site vectors. At the storage
sites they write the first letter. The operator `W` acts on a set `T` with few storage sites. If the matrix
element for free letters `u` depends only on the letters on a good set `B`, then the matrix element between
two messages is the average over free letters, and it vanishes for different messages. -/
theorem form_vec (p : Word D q) (r : V × Fin (J + 1) → ZMod q)
    {f f' : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ} (hU : ∀ y, ∀ x ∈ U, f y x = store)
    (hU' : ∀ y, ∀ x ∈ U, f' y x = store) {T B : Finset V} (hT : good (T ∩ U)) (hB : good B) {W : Op V q}
    (hW : SupportedOn T W) (y y' : Word Y q)
    (hdep : y = y' → ∀ u u' : V → Word (Fin (J + 1)) q, (∀ x ∈ B, u x = u' x) →
      star (prodVec fun x => f y x (u x)) ⬝ᵥ (W *ᵥ prodVec fun x => f' y x (u x)) =
        star (prodVec fun x => f y x (u' x)) ⬝ᵥ (W *ᵥ prodVec fun x => f' y x (u' x))) :
    star (c.vec p r f y) ⬝ᵥ (W *ᵥ c.vec p r f' y') = if y = y' then
      ((q ^ (Fintype.card V * (J + 1)) : ℕ) : ℂ)⁻¹ * ∑ u : V → Word (Fin (J + 1)) q,
        star (prodVec fun x => f y x (u x)) ⬝ᵥ (W *ᵥ prodVec fun x => f' y x (u x)) else 0 := by
  rw [c.vec_sandwich]
  have h0 : ∀ s s', ¬ (s = s' ∧ y = y') → star (prodVec fun x => f y x (c.letters r s y x)) ⬝ᵥ
      (W *ᵥ prodVec fun x => f' y' x (c.letters r s' y' x)) = 0 := fun s s' hne => by
    obtain ⟨x, hx, hxT, h1⟩ := c.exists_letter_ne hT r hne
    refine sandwich_eq_zero hW (x := x) (fun h => hxT (mem_inter.mpr ⟨h, hx⟩)) ?_
    rw [hU y x hx, hU' y' x hx]
    exact store_dotProduct_ne h1
  by_cases hy : y = y'
  · subst hy
    rw [if_pos rfl]
    have h2 : ∀ s, ∑ s', star (seedPhase p s) * seedPhase p s' *
        (star (prodVec fun x => f y x (c.letters r s y x)) ⬝ᵥ (W *ᵥ prodVec fun x =>
          f' y x (c.letters r s' y x))) =
          star (prodVec fun x => f y x (c.letters r s y x)) ⬝ᵥ (W *ᵥ prodVec fun x =>
            f' y x (c.letters r s y x)) :=
      fun s => by
        rw [sum_eq_single s (fun s' _ hs => by rw [h0 s s' fun h => hs h.1.symm, mul_zero]) (by simp),
          star_seedPhase_mul_self, one_mul]
    rw [sum_congr rfl fun s _ => h2 s]
    refine c.average_letters hB r y (F := fun u => star (prodVec fun x => f y x (u x)) ⬝ᵥ
      (W *ᵥ prodVec fun x => f' y x (u x))) (hdep rfl) fun u u' h h' => ?_
    have h3 : ∀ g : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ, (∀ y, ∀ x ∈ U, g y x = store) →
        (fun x => g y x (u x)) = fun x => g y x (u' x) := fun g hg => funext fun x => by
      by_cases hx : x ∈ U
      · rw [hg y x hx, store, store, h' x hx]
      · rw [h x hx]
    dsimp only
    rw [h3 f hU, h3 f' hU']
  · rw [if_neg hy, sum_eq_zero fun s _ => sum_eq_zero fun s' _ => ?_, mul_zero]
    rw [h0 s s' fun h => hy h.2, mul_zero]

/-- The sum over free letters for frames. -/
theorem sum_sandwich_frames {ξ : V → Matrix (Fin q) (Fin q) ℂ} {f f' : V → Word (Fin (J + 1)) q → Fin q → ℂ}
    (hf : ∀ x, IsPairFrame (f x) (f' x) (ξ x)) {T : Finset V} {W : Op V q} (hW : SupportedOn T W) :
    ∑ u : V → Word (Fin (J + 1)) q, star (prodVec fun x => f' x (u x)) ⬝ᵥ (W *ᵥ prodVec fun x => f x (u x)) =
      ((q ^ (Fintype.card V * (J + 1)) : ℕ) : ℂ) * trace (productOp ξ * W) := by
  have h1 : trace (productOp ξ * W) = ∑ w : T → Fin q × Fin q, weylCoeff W w * ∏ x,
      trace (ξ x * siteTest w x) := by
    conv_lhs => rw [← hW.sum_weyl]
    rw [Matrix.mul_sum, trace_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, LocalStability.weyl_eq_productOp, productOp_mul,
      QuantumCode.trace_productOp]
    rfl
  simp only [sandwich_expand hW]
  rw [sum_comm, h1, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum, ← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => (univ : Finset (Word (Fin (J + 1)) q)))
    fun x u => star (f' x u) ⬝ᵥ (siteTest w x *ᵥ f x u), prod_congr rfl fun x _ => (hf x).sum_sandwich _,
    prod_mul_distrib, prod_const, card_univ, ← pow_mul, mul_comm (J + 1)]
  push_cast
  ring

/-- **Exact hiding.** The vectors of the messages hide every family of densities with frames, if the storage
sites are maximally mixed and use the frame `store`. -/
theorem hides (p : Word D q) (r : V × Fin (J + 1) → ZMod q) {ξ : Word Y q → V → Matrix (Fin q) (Fin q) ℂ}
    {f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ} (hf : ∀ y x, IsFrame (f y x) (ξ y x))
    (hU : ∀ y, ∀ x ∈ U, f y x = store) (hgood : ∀ T, good T → good (T ∩ U)) :
    HidesOn good ξ (c.vec p r f) := by
  intro T hT W hW y y'
  have hq : ((q ^ (Fintype.card V * (J + 1)) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne q))
  rw [c.form_vec p r hU hU (hgood T hT) hT hW y y' fun _ u u' h => ?_]
  · split_ifs
    · rw [sum_sandwich_frames (fun x => (hf y x).pair) hW, inv_mul_cancel_left₀ hq]
    · rfl
  · rw [sandwich_expand hW, sandwich_expand hW]
    refine sum_congr rfl fun w _ => ?_
    congr 1
    refine prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ T
    · rw [h x hx]
    · rw [siteTest_of_notMem w hx, one_mulVec, one_mulVec, (hf y x).star_dotProduct, (hf y x).star_dotProduct]

/-- **The code is multilinear in the one-site vectors.** For vectors `a + b` it is the sum over the sets `A`
of sites that take the vectors `b`. -/
theorem vec_add (p : Word D q) (r : V × Fin (J + 1) → ZMod q)
    (a b : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ) (y : Word Y q) :
    c.vec p r (fun y x u => a y x u + b y x u) y =
      ∑ A : Finset V, c.vec p r (fun y x u => if x ∈ A then b y x u else a y x u) y := by
  simp only [vec, prodVec_add, smul_sum]
  rw [sum_comm]

/-- **The exact average.** The mean of the projectors over all phases and shifts is the product density. -/
theorem average {ξ : Word Y q → V → Matrix (Fin q) (Fin q) ℂ}
    {f : Word Y q → V → Word (Fin (J + 1)) q → Fin q → ℂ} (hf : ∀ y x, IsFrame (f y x) (ξ y x))
    (y : Word Y q) :
    ∑ p : Word D q, ∑ r : V × Fin (J + 1) → ZMod q, ket (c.vec p r f y) =
      ((q ^ (Fintype.card D + Fintype.card V * (J + 1)) : ℕ) : ℂ) • productOp (ξ y) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hD : ((q ^ Fintype.card D : ℕ) : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero _ hq
  -- one member
  have h1 : ∀ p r, ket (c.vec p r f y) = ((q ^ Fintype.card D : ℕ) : ℂ)⁻¹ • ∑ s, ∑ s',
      (seedPhase p s * star (seedPhase p s')) • vecMulVec (prodVec fun x => f y x (c.letters r s y x))
        (star (prodVec fun x => f y x (c.letters r s' y x))) := fun p r => by
    ext i j
    rw [ket, vecMulVec_apply, Pi.star_apply, vec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, mul_mul_mul_comm,
      HidingCode.inv_sqrt_mul_self, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply,
        Finset.sum_apply, map_sum,
      sum_mul_sum, Matrix.sum_apply]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [Matrix.sum_apply]
    refine sum_congr rfl fun s' _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, mul_mul_mul_comm]
    rfl
  -- the phases select `s = s'`
  have h2 : ∀ r, ∑ p, ket (c.vec p r f y) = ∑ s, productOp fun x => ket (f y x (c.letters r s y x)) :=
      fun r => by
    simp only [h1]
    rw [← smul_sum, sum_comm]
    have h3 : ∀ s, ∑ p, ∑ s', (seedPhase p s * star (seedPhase p s')) •
        vecMulVec (prodVec fun x => f y x (c.letters r s y x))
          (star (prodVec fun x => f y x (c.letters r s' y x))) =
        ((q ^ Fintype.card D : ℕ) : ℂ) • productOp fun x => ket (f y x (c.letters r s y x)) := fun s => by
      rw [sum_comm]
      simp only [← sum_smul, sum_seedPhase]
      rw [sum_eq_single s (fun s' _ hs => by rw [if_neg hs.symm, zero_smul]) (by simp), if_pos rfl,
        ← ket_prodVec]
      rfl
    rw [sum_congr rfl fun s _ => h3 s, ← smul_sum, smul_smul, inv_mul_cancel₀ hD, one_smul]
  -- the shifts make the letters uniform
  have h4 : ∀ s, ∑ r : V × Fin (J + 1) → ZMod q, productOp (fun x => ket (f y x (c.letters r s y x))) =
      ((q ^ (Fintype.card V * (J + 1)) : ℕ) : ℂ) • productOp (ξ y) := fun s => by
    have e1 : ∑ r : V × Fin (J + 1) → ZMod q, productOp (fun x => ket (f y x (c.letters r s y x))) =
        ∑ u : V → Word (Fin (J + 1)) q, productOp fun x => ket (f y x (u x)) := by
      let e : (V × Fin (J + 1) → ZMod q) ≃ (V → Word (Fin (J + 1)) q) :=
        ((Equiv.addLeft (c.G *ᵥ Sum.elim (digits s) (digits y))).trans
          (Equiv.curry V (Fin (J + 1)) (ZMod q))).trans (Equiv.piCongrRight fun _ => digits.symm)
      exact e.sum_comp fun u => productOp fun x => ket (f y x (u x))
    rw [e1, LocalStability.sum_productOp fun x u => ket (f y x u)]
    simp only [(hf y _).mean]
    rw [LocalStability.productOp_smul, prod_const, card_univ, ← pow_mul, mul_comm (J + 1)]
    push_cast
    rfl
  rw [sum_comm, sum_congr rfl fun r _ => h2 r, sum_comm, sum_congr rfl fun s _ => h4 s, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, pow_add, Nat.cast_mul]

end Code

/-- **The columns of a code whose one-site vectors depend on the message through the labels of Lemma 28.** The
matrices `M x` have zero columns for the digits that are not digits of the label seed. -/
def Code.cols {q : ℕ} [NeZero q] {V D Y : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype Y] {J m : ℕ} {U : Finset V} {good : Finset V → Prop} (c : Code q V D Y J U good) (p : Word D q)
    (r : V × Fin (J + 1) → ZMod q) (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q)
    (t : V → Fin (m + 2) → ZMod q) (F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ) :
    Matrix (Word V q) (Word Y q) ℂ :=
  of fun w y => c.vec p r (fun y x => F x (shortLabel M a (digits y) t x)) y w

/-! ### Existence of codes with a linear distance on the storage sites -/

namespace Existence
variable {q : ℕ} [NeZero q]

/-- The number of words with few nonzero letters, by the exponential method. -/
theorem card_low_mul_le {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (#{w : I → ZMod q | hammingNorm w ≤ k} : ℝ) * x ^ k ≤ (1 + q * x) ^ Fintype.card I := by
  have h1 : ∀ w : I → ZMod q, x ^ hammingNorm w = ∏ i, if w i = 0 then 1 else x := fun w => by
    rw [hammingNorm, ← prod_const, prod_filter]
    exact prod_congr rfl fun i _ => by by_cases h : w i = 0 <;> simp [h]
  calc (#{w : I → ZMod q | hammingNorm w ≤ k} : ℝ) * x ^ k
      = ∑ w : I → ZMod q with hammingNorm w ≤ k, x ^ k := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w : I → ZMod q with hammingNorm w ≤ k, x ^ hammingNorm w :=
        sum_le_sum fun w hw => pow_le_pow_of_le_one hx.le hx1 (mem_filter.mp hw).2
    _ ≤ ∑ w : I → ZMod q, x ^ hammingNorm w :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ∏ _i : I, ∑ a : ZMod q, if a = 0 then 1 else x := by
        simp only [h1]
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ ∏ _i : I, (1 + q * x) := by
        refine prod_le_prod (fun _ _ => sum_nonneg fun a _ => by split_ifs <;> positivity) fun _ _ => ?_
        calc ∑ a : ZMod q, (if a = 0 then 1 else x) ≤ ∑ a : ZMod q, ((if a = 0 then 1 else 0) + x) :=
              sum_le_sum fun a _ => by split_ifs <;> linarith
          _ = 1 + q * x := by
              rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_const, card_univ,
                ZMod.card, nsmul_eq_mul]
    _ = (1 + q * x) ^ Fintype.card I := by rw [prod_const, card_univ]

/-- For a small fraction of nonzero letters the number of words is `e ^ (ε n)`. -/
theorem exists_fraction (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ {I : Type*} [Fintype I] [DecidableEq I], (#{w : I → ZMod q | hammingNorm w ≤ ⌊ρ * Fintype.card I⌋₊} : ℝ)
      ≤
      Real.exp (ε * Fintype.card I) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  set x : ℝ := min (ε / (2 * q)) 1 with hx
  have hx0 : 0 < x := lt_min (by positivity) one_pos
  have hx1 : x ≤ 1 := min_le_right _ _
  have hl : 0 ≤ Real.log x⁻¹ := Real.log_nonneg (one_le_inv₀ hx0 |>.mpr hx1)
  set ρ : ℝ := min (ε / (2 * (Real.log x⁻¹ + 1))) 1 with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) one_pos
  refine ⟨ρ, hρ0, min_le_right _ _, fun {I} _ _ => ?_⟩
  set n := Fintype.card I
  set k := ⌊ρ * n⌋₊ with hk
  have h1 := card_low_mul_le (q := q) (I := I) k hx0 hx1
  have h2 : (1 + q * x) ^ n ≤ Real.exp (ε / 2 * n) := by
    calc (1 + q * x) ^ n ≤ Real.exp (q * x) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (q * x)]) n
      _ = Real.exp (n * (q * x)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (ε / 2 * n) := by
          refine Real.exp_le_exp.mpr ?_
          have h3 : q * x ≤ ε / 2 := by
            calc q * x ≤ q * (ε / (2 * q)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hq0.le
              _ = ε / 2 := by field_simp
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg n)
  have h4 : (x ^ k)⁻¹ ≤ Real.exp (ε / 2 * n) := by
    have h5 : (x ^ k)⁻¹ = Real.exp (k * Real.log x⁻¹) := by
      rw [Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hx0), inv_pow]
    rw [h5]
    refine Real.exp_le_exp.mpr ?_
    have h6 : (k : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
    have h7 : ρ * Real.log x⁻¹ ≤ ε / 2 := by
      have h8 : ρ * (Real.log x⁻¹ + 1) ≤ ε / 2 := by
        have h9 : 0 < Real.log x⁻¹ + 1 := by positivity
        calc ρ * (Real.log x⁻¹ + 1) ≤ ε / (2 * (Real.log x⁻¹ + 1)) * (Real.log x⁻¹ + 1) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) h9.le
          _ = ε / 2 := by
              generalize Real.log x⁻¹ + 1 = A at h9
              field_simp
      nlinarith
    calc (k : ℝ) * Real.log x⁻¹ ≤ ρ * n * Real.log x⁻¹ := mul_le_mul_of_nonneg_right h6 hl
      _ = ρ * Real.log x⁻¹ * n := by ring
      _ ≤ ε / 2 * n := mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg n)
  have hxk : 0 < x ^ k := pow_pos hx0 k
  calc (#{w : I → ZMod q | hammingNorm w ≤ k} : ℝ)
      = #{w : I → ZMod q | hammingNorm w ≤ k} * x ^ k * (x ^ k)⁻¹ := by field_simp
    _ ≤ Real.exp (ε / 2 * n) * Real.exp (ε / 2 * n) :=
        mul_le_mul (h1.trans h2) h4 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (ε * n) := by rw [← Real.exp_add]; ring_nf

variable {V D Y : Type*} [Fintype V] [DecidableEq V] [Fintype D] [Fintype Y] [DecidableEq D] [DecidableEq Y]
  {J : ℕ}

/-- The possible relations between the letters on a good set. -/
def relations (q : ℕ) [NeZero q] (J : ℕ) (U : Finset V) (kU k₁ : ℕ) : Finset (V × Fin (J + 1) → ZMod q) :=
  {c | (∀ x ∈ U, ∀ j, j ≠ 0 → c (x, j) = 0) ∧ #{x ∈ U | c (x, 0) ≠ 0} ≤ kU ∧
    #{x ∈ Uᶜ | ∃ j, c (x, j) ≠ 0} ≤ k₁}

theorem card_relations_le (U : Finset V) (kU k₁ : ℕ) : #(relations q J U kU k₁) ≤
    #{w : U → ZMod q | hammingNorm w ≤ kU} * ((Fintype.card V + 1) * q ^ (J + 1)) ^ k₁ := by
  have h1 := ClassicalLabels.card_hammingNorm_le (I := V) (D := Fin (J + 1) → ZMod q) k₁
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
  refine le_trans ?_ (Nat.mul_le_mul_left _ h1)
  rw [← card_product]
  let f : (V × Fin (J + 1) → ZMod q) → (U → ZMod q) × (V → Fin (J + 1) → ZMod q) := fun c =>
    (fun x => c (x, 0), fun x j => if x ∈ U then 0 else c (x, j))
  refine card_le_card_of_injOn f (fun c hc => ?_) fun c hc c' hc' h => ?_
  · obtain ⟨h2, h3, h4⟩ := (mem_filter.mp hc).2
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_trans (le_of_eq ?_) h3⟩,
      mem_filter.mpr ⟨mem_univ _, le_trans (card_le_card fun x hx => ?_) h4⟩⟩
    · rw [hammingNorm]
      refine card_bij (fun x _ => (x : V)) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h) fun x hx => ?_
      · exact mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩
      · exact ⟨⟨x, (mem_filter.mp hx).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp (mem_filter.mp hx).2
      by_cases hxU : x ∈ U
      · simp [f, hxU] at hj
      · exact mem_filter.mpr ⟨mem_compl.mpr hxU, j, by simpa [f, hxU] using hj⟩
  · have h2 := (mem_filter.mp hc).2.1
    have h3 := (mem_filter.mp hc').2.1
    funext ⟨x, j⟩
    by_cases hxU : x ∈ U
    · by_cases hj : j = 0
      · subst hj
        exact congrFun (congrArg Prod.fst h) ⟨x, hxU⟩
      · rw [h2 x hxU j hj, h3 x hxU j hj]
    · have h4 := congrFun (congrFun (congrArg Prod.snd h) x) j
      simpa [f, hxU] using h4

open ClassicalLabels in
/-- The union bound for a random generator matrix. -/
theorem exists_matrix (U : Finset V) (kU k₁ : ℕ) (h1 : 2 * #(relations q J U kU k₁) < 2 ^ Fintype.card D)
    (h2 : 2 * (q ^ (Fintype.card D + Fintype.card Y) * #{w : U → ZMod q | hammingNorm w ≤ kU}) < 2 ^ #U) :
    Nonempty (Code q V D Y J U (FewSites U kU k₁)) := by
  -- strings with few nonzero letters at the storage sites
  let S₁ : Finset ((D ⊕ Y → ZMod q) × (U → ZMod q)) :=
    ({y | y ≠ 0} : Finset (D ⊕ Y → ZMod q)) ×ˢ ({w | hammingNorm w ≤ kU} : Finset (U → ZMod q))
  let bad₁ : (D ⊕ Y → ZMod q) × (U → ZMod q) → Finset (Matrix (V × Fin (J + 1)) (D ⊕ Y) (ZMod q)) := fun p =>
    {G | ∀ i ∈ U ×ˢ {0}, (G *ᵥ p.1) i = if h : i.1 ∈ U then p.2 ⟨i.1, h⟩ else 0}
  have hb₁ := mul_card_biUnion_lt (S := S₁) (bad := bad₁) (K := 2 ^ #U) (a := 2)
    (fun p hp => by
      have := two_pow_mul_card_le (q := q) (mem_filter.mp (mem_product.mp hp).1).2
        (U ×ˢ ({0} : Finset (Fin (J + 1))))
        fun i => if h : i.1 ∈ U then p.2 ⟨i.1, h⟩ else 0
      rwa [card_product, card_singleton, mul_one] at this) (by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) h2
      rw [card_product]
      refine Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq ?_)
      rw [Fintype.card_fun, ZMod.card, Fintype.card_sum])
  -- relations between the letters on a good set
  let S₂ : Finset (V × Fin (J + 1) → ZMod q) := (relations q J U kU k₁).filter fun c => c ≠ 0
  let bad₂ : (V × Fin (J + 1) → ZMod q) → Finset (Matrix (V × Fin (J + 1)) (D ⊕ Y) (ZMod q)) := fun c =>
    {G | ∀ j ∈ univ.map Function.Embedding.inl, (Gᵀ *ᵥ c) j = (0 : D ⊕ Y → ZMod q) j}
  have hb₂ := mul_card_biUnion_lt (S := S₂) (bad := bad₂) (K := 2 ^ Fintype.card D) (a := 2)
    (fun c hc => by
      have h := two_pow_mul_card_le (mem_filter.mp hc).2
        ((univ : Finset D).map (Function.Embedding.inl : D ↪ D ⊕ Y)) (0 : D ⊕ Y → ZMod q)
      rw [card_map, card_univ] at h
      have e : Fintype.card (Matrix (D ⊕ Y) (V × Fin (J + 1)) (ZMod q)) =
          Fintype.card (Matrix (V × Fin (J + 1)) (D ⊕ Y) (ZMod q)) :=
        Fintype.card_congr ⟨transpose, transpose, fun _ => rfl, fun _ => rfl⟩
      rw [e] at h
      refine (Nat.mul_le_mul_left _ (card_le_card_of_injOn transpose (fun G hG => ?_)
        fun G _ G' _ hGG => transpose_injective hGG)).trans h
      simpa [bad₂] using hG)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (card_le_card (filter_subset _ _))) h1)
  obtain ⟨G, hG⟩ : ∃ G, G ∉ S₁.biUnion bad₁ ∪ S₂.biUnion bad₂ := by
    by_contra! hall
    have h := card_union_le (S₁.biUnion bad₁) (S₂.biUnion bad₂)
    rw [eq_univ_iff_forall.mpr hall, card_univ] at h
    omega
  rw [mem_union, not_or] at hG
  refine ⟨⟨G, ⟨by simp, by simp⟩, fun T hT v hv => ?_, fun T hT c hc hc' h0 => ?_⟩⟩
  · by_contra! hcon
    refine hG.1 (mem_biUnion.mpr ⟨(v, fun x => (G *ᵥ v) (x, 0)), ?_, ?_⟩)
    · refine mem_product.mpr ⟨by simpa using hv, mem_filter.mpr ⟨mem_univ _, le_trans ?_ hT.1⟩⟩
      rw [hammingNorm]
      refine card_le_card_of_injOn (fun x => (x : V)) (fun x hx => ?_) fun x _ y _ h => Subtype.ext h
      have h3 := (mem_filter.mp hx).2
      by_contra h4
      exact h3 (hcon x x.2 fun h5 => h4 (mem_inter.mpr ⟨h5, x.2⟩))
    · refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
      obtain ⟨x, j⟩ := i
      obtain ⟨hx, hj⟩ := mem_product.mp hi
      obtain rfl := mem_singleton.mp hj
      rw [dif_pos hx]
  · by_contra hne
    refine hG.2 (mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc', ?_, ?_⟩, hne⟩, ?_⟩)
    · refine (card_le_card fun x hx => ?_).trans hT.1
      obtain ⟨hxU, h3⟩ := mem_filter.mp hx
      refine mem_inter.mpr ⟨?_, hxU⟩
      by_contra h4
      exact h3 (hc x 0 h4)
    · refine (card_le_card fun x hx => ?_).trans hT.2
      obtain ⟨hxU, j, h3⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨?_, mem_compl.mp hxU⟩
      by_contra h4
      exact h3 (hc x j h4)
    · simp only [bad₂, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.inl_apply,
        forall_exists_index, forall_apply_eq_imp_iff, mulVec_transpose]
      exact fun j => congrFun h0 j

end Existence

/-- **Codes with a linear distance on the storage sites.** The constants `c₀`, `ρ` depend only on `q` and on
the number `J + 1` of letters per site. If `k₁ log (N + 1) + |Y| log q ≤ c₀ |U|` for a bound `N` of the number
of sites, there is a code that hides the message from all sets with at most `ρ |U|` storage sites and at most
`k₁` other sites. The number of seed digits is a function of `|U|`, `N` and `k₁`. -/
theorem exists_code (q : ℕ) [NeZero q] (hq : 2 ≤ q) (J : ℕ) : ∃ (c₀ ρ : ℝ) (dd : ℕ → ℕ → ℕ → ℕ), 0 < c₀ ∧
    0 < ρ ∧
    ρ ≤ 1 ∧ ∀ {V Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] (U : Finset V) (k₁ N : ℕ),
      Fintype.card V ≤ N → 1 ≤ N → 1 ≤ k₁ →
      k₁ * Real.log (N + 1) + Fintype.card Y * Real.log q ≤ c₀ * #U →
      dd #U N k₁ + Fintype.card Y ≤ #U ∧
        Nonempty (Code q V (Fin (dd #U N k₁)) Y J U (FewSites U ⌊ρ * #U⌋₊ k₁)) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hLq : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos hq'
  have hLq0 : 0 < Real.log q := hL2.trans_le hLq
  set B : ℝ := Real.log q / Real.log 2 with hB
  have hB1 : 1 ≤ B := by rwa [hB, le_div_iff₀ hL2, one_mul]
  have hBL : B * Real.log 2 = Real.log q := by rw [hB]; field_simp
  set A : ℝ := 1 + (J + 1) * B with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ ((J : ℝ) + 1) * B := by positivity
    linarith
  set ε : ℝ := Real.log 2 / (4 * (B + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεB : (B + 1) * ε = Real.log 2 / 4 := by rw [hε]; field_simp
  obtain ⟨ρ, hρ, hρ1, hfrac⟩ := Existence.exists_fraction q hε0
  set c₀ : ℝ := min (Real.log 2 / (4 * (B * A))) (Real.log 2 ^ 2 / (7 * Real.log q)) with hc₀
  have hc0 : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hcA : B * A * c₀ ≤ Real.log 2 / 4 := by
    calc B * A * c₀ ≤ B * A * (Real.log 2 / (4 * (B * A))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = Real.log 2 / 4 := by field_simp
  have hcq : c₀ * (7 * Real.log q) ≤ Real.log 2 ^ 2 := by
    calc c₀ * (7 * Real.log q) ≤ Real.log 2 ^ 2 / (7 * Real.log q) * (7 * Real.log q) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = Real.log 2 ^ 2 := by field_simp
  refine ⟨c₀, ρ, fun n N k₁ => ⌊(ε * n + A * (k₁ * Real.log (N + 1))) / Real.log 2⌋₊ + 2, hc0, hρ, hρ1, ?_⟩
  intro V Y _ _ _ _ U k₁ N hVN hN hk h
  set n := #U with hn
  set d := ⌊(ε * n + A * (k₁ * Real.log (N + 1))) / Real.log 2⌋₊ + 2 with hd
  set r := Fintype.card Y with hr
  set kU := ⌊ρ * n⌋₊ with hkU
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk1 : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk
  set x : ℝ := k₁ * Real.log (N + 1) with hx
  have hlogN : Real.log 2 ≤ Real.log (N + 1) := Real.log_le_log two_pos (by linarith)
  have hkx : k₁ * Real.log 2 ≤ x := mul_le_mul_of_nonneg_left hlogN (by linarith)
  have hx2 : Real.log 2 ≤ x := le_trans (le_mul_of_one_le_left hL2.le hk1) hkx
  have hx0 : 0 ≤ x := hL2.le.trans hx2
  have hy0 : 0 ≤ r * Real.log q := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the number of storage sites is large
  have hnl : 7 * Real.log q ≤ n * Real.log 2 := by
    have h1 : Real.log 2 ≤ c₀ * n := by linarith
    have h2 : Real.log 2 * (7 * Real.log q) ≤ Real.log 2 * (n * Real.log 2) := by
      calc Real.log 2 * (7 * Real.log q) ≤ c₀ * n * (7 * Real.log q) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = c₀ * (7 * Real.log q) * n := by ring
        _ ≤ Real.log 2 ^ 2 * n := mul_le_mul_of_nonneg_right hcq hn0
        _ = Real.log 2 * (n * Real.log 2) := by ring
    exact le_of_mul_le_mul_left h2 hL2
  -- the words with few letters at the storage sites
  have hlow : (#{w : U → ZMod q | hammingNorm w ≤ kU} : ℝ) ≤ Real.exp (ε * n) := by
    have := hfrac (I := U)
    rwa [Fintype.card_coe] at this
  have hrel : (#(Existence.relations q J U kU k₁) : ℝ) ≤ Real.exp (ε * n + A * x) := by
    have h1 : (#(Existence.relations q J U kU k₁) : ℝ) ≤ #{w : U → ZMod q | hammingNorm w ≤ kU} *
        ((Fintype.card V + 1 : ℝ) * q ^ (J + 1)) ^ k₁ := by
      exact_mod_cast Existence.card_relations_le (q := q) (J := J) U kU k₁
    refine h1.trans ?_
    rw [Real.exp_add]
    refine mul_le_mul hlow ?_ (by positivity) (Real.exp_pos _).le
    have h2 : ((Fintype.card V + 1 : ℝ) * q ^ (J + 1)) ^ k₁ ≤ ((N + 1 : ℝ) * q ^ (J + 1)) ^ k₁ := by
      have : (Fintype.card V : ℝ) ≤ N := by exact_mod_cast hVN
      gcongr
    refine h2.trans (le_of_eq_of_le (Real.exp_log (by positivity)).symm (Real.exp_le_exp.mpr ?_))
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have h3 : (k₁ : ℝ) * ((J + 1) * Real.log q) ≤ (J + 1) * B * x := by
      calc (k₁ : ℝ) * ((J + 1) * Real.log q) = (J + 1) * B * (k₁ * Real.log 2) := by rw [← hBL]; ring
        _ ≤ (J + 1) * B * x := mul_le_mul_of_nonneg_left hkx (by positivity)
    calc (k₁ : ℝ) * (Real.log (N + 1) + (J + 1) * Real.log q) = x + k₁ * ((J + 1) * Real.log q) := by
          rw [hx]; ring
      _ ≤ x + (J + 1) * B * x := by linarith
      _ = A * x := by rw [hA]; ring
  -- the number of seed digits
  have hd1 : ε * n + A * x < ((d : ℝ) - 1) * Real.log 2 := by
    have h1 := Nat.lt_floor_add_one ((ε * n + A * x) / Real.log 2)
    rw [div_lt_iff₀ hL2] at h1
    have h2 : (d : ℝ) - 1 = ⌊(ε * n + A * x) / Real.log 2⌋₊ + 1 := by rw [hd]; push_cast; ring
    rwa [h2]
  have hd2 : (d : ℝ) * Real.log 2 ≤ ε * n + A * x + 2 * Real.log 2 := by
    have h1 := Nat.floor_le (div_nonneg (by positivity : 0 ≤ ε * n + A * x) hL2.le)
    rw [le_div_iff₀ hL2] at h1
    have h2 : (d : ℝ) = ⌊(ε * n + A * x) / Real.log 2⌋₊ + 2 := by rw [hd]; push_cast; ring
    rw [h2, add_mul]
    linarith
  have c1 : 2 * #(Existence.relations q J U kU k₁) < 2 ^ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    have h1 : (2 * #(Existence.relations q J U kU k₁) : ℝ) < 2 ^ d := by
      calc (2 * #(Existence.relations q J U kU k₁) : ℝ) ≤ 2 * Real.exp (ε * n + A * x) := by linarith
        _ < 2 * Real.exp (((d : ℝ) - 1) * Real.log 2) :=
            mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hd1) two_pos
        _ = 2 ^ d := by
            rw [sub_mul, one_mul, Real.exp_sub, Real.exp_log two_pos, Real.exp_nat_mul, Real.exp_log two_pos]
            ring
    exact_mod_cast h1
  have hrate : Real.log 2 + (d + r) * Real.log q + ε * n < n * Real.log 2 := by
    have h1 : (d : ℝ) * Real.log q ≤ B * (ε * n + A * x + 2 * Real.log 2) := by
      calc (d : ℝ) * Real.log q = B * (d * Real.log 2) := by rw [← hBL]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd2 (by linarith)
    have h2 : B * (2 * Real.log 2) = 2 * Real.log q := by rw [← hBL]; ring
    have h3 : B * A * x + r * Real.log q ≤ Real.log 2 / 4 * n := by
      have h4 : (1 : ℝ) ≤ B * A := one_le_mul_of_one_le_of_one_le hB1 hA1
      have h5 : r * Real.log q ≤ B * A * (r * Real.log q) := le_mul_of_one_le_left hy0 h4
      calc B * A * x + r * Real.log q ≤ B * A * (x + r * Real.log q) := by rw [mul_add]; linarith
        _ ≤ B * A * (c₀ * n) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = B * A * c₀ * n := by ring
        _ ≤ Real.log 2 / 4 * n := mul_le_mul_of_nonneg_right hcA hn0
    have h6 : B * (ε * n) + ε * n = Real.log 2 / 4 * n := by rw [← hεB]; ring
    have h7 : B * (ε * n + A * x + 2 * Real.log 2) = B * (ε * n) + B * A * x + B * (2 * Real.log 2) := by ring
    rw [h7, h2] at h1
    have h8 : (d + r : ℝ) * Real.log q = d * Real.log q + r * Real.log q := by ring
    rw [h8]
    linarith only [h1, h3, h6, hnl, hLq, hLq0]
  have hpow : ∀ {z : ℝ}, z < n * Real.log 2 → Real.exp z < 2 ^ n := fun {z} hz => by
    calc Real.exp z < Real.exp (n * Real.log 2) := Real.exp_lt_exp.mpr hz
      _ = 2 ^ n := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have c2 : 2 * (q ^ (Fintype.card (Fin d) + Fintype.card Y) * #{w : U → ZMod q | hammingNorm w ≤ kU})
      < 2 ^ #U := by
    rw [Fintype.card_fin]
    have h1 : (2 * (q ^ (d + r) * #{w : U → ZMod q | hammingNorm w ≤ kU}) : ℝ) < 2 ^ n := by
      refine lt_of_le_of_lt ?_ (hpow hrate)
      rw [Real.exp_add, Real.exp_add, Real.exp_log two_pos, mul_assoc]
      have h2 : Real.exp ((d + r : ℝ) * Real.log q) = (q : ℝ) ^ (d + r) := by
        have : ((d + r : ℕ) : ℝ) = d + r := by push_cast; ring
        rw [← this, Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [h2]
      gcongr
    exact_mod_cast h1
  refine ⟨?_, Existence.exists_matrix U kU k₁ c1 c2⟩
  have h1 : 2 ^ (d + r) < 2 ^ n := by
    have h2 : (2 : ℝ) ^ (d + r) < 2 ^ n := by
      refine lt_of_le_of_lt ?_ (hpow (z := (d + r : ℕ) * Real.log 2) ?_)
      · rw [Real.exp_nat_mul, Real.exp_log two_pos]
      · push_cast
        have h3 : (d + r : ℝ) * Real.log 2 ≤ (d + r) * Real.log q :=
          mul_le_mul_of_nonneg_left hLq (by positivity)
        have h4 : 0 ≤ ε * n := by positivity
        linarith only [h3, h4, hrate, hL2]
    exact_mod_cast h2
  exact ((Nat.pow_lt_pow_iff_right one_lt_two).mp h1).le

/-! ### Codes of several tiles -/

section Glue
open HidingCode
variable {q : ℕ} [NeZero q] {𝓑 V D Y : Type*} [Fintype 𝓑] [DecidableEq 𝓑] {X : 𝓑 → Type*} [∀ b, Fintype (X b)]
  [∀ b, DecidableEq (X b)] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] [Fintype Y] {J : ℕ}
  (e : (Σ b, X b) ≃ V)

/-- The part of a set of sites in the tile `b`. -/
def tilePart (T : Finset V) (b : 𝓑) : Finset (X b) := {x | e ⟨b, x⟩ ∈ T}

theorem mem_tilePart {T : Finset V} {b : 𝓑} {x : X b} : x ∈ tilePart e T b ↔
    e ⟨b, x⟩ ∈ T := by simp [tilePart]

/-- The storage sites of all tiles. -/
def glueSites (U : ∀ b, Finset (X b)) : Finset V := {x | (e.symm x).2 ∈ U (e.symm x).1}

theorem mem_glueSites {U : ∀ b, Finset (X b)} {b : 𝓑} {x : X b} : e ⟨b, x⟩ ∈ glueSites e U ↔ x ∈ U b := by
  rw [glueSites, mem_filter_univ, e.symm_apply_apply]

theorem tilePart_glueSites (U : ∀ b, Finset (X b)) (b : 𝓑) : tilePart e (glueSites e U) b = U b := by
  ext x
  rw [mem_tilePart, mem_glueSites]

/-- The components of the seeds and of the messages for the tile `b`. -/
def tileInput (v : (𝓑 × D) ⊕ (𝓑 × Y) → ZMod q) (b : 𝓑) : D ⊕ Y → ZMod q :=
  Sum.elim (fun d => v (.inl (b, d))) fun i => v (.inr (b, i))

/-- The generator matrix of independent codes on the tiles. -/
def glueMatrix (G : ∀ b, Matrix (X b × Fin (J + 1)) (D ⊕ Y) (ZMod q)) :
    Matrix (V × Fin (J + 1)) ((𝓑 × D) ⊕ (𝓑 × Y)) (ZMod q) := of fun z i =>
  Sum.elim (fun p : 𝓑 × D => if p.1 = (e.symm z.1).1 then G _ ((e.symm z.1).2, z.2) (.inl p.2) else 0)
    (fun p : 𝓑 × Y => if p.1 = (e.symm z.1).1 then G _ ((e.symm z.1).2, z.2) (.inr p.2) else 0) i

theorem glueMatrix_mulVec (G : ∀ b, Matrix (X b × Fin (J + 1)) (D ⊕ Y) (ZMod q))
    (v : (𝓑 × D) ⊕ (𝓑 × Y) → ZMod q) (b : 𝓑) (x : X b) (j : Fin (J + 1)) :
    (glueMatrix e G *ᵥ v) (e ⟨b, x⟩, j) = (G b *ᵥ tileInput v b) (x, j) := by
  have h : ∀ p : Σ b, X b, p = ⟨b, x⟩ → ∑ i, (Sum.elim
      (fun p' : 𝓑 × D => if p'.1 = p.1 then G _ (p.2, j) (.inl p'.2) else 0)
      (fun p' : 𝓑 × Y => if p'.1 = p.1 then G _ (p.2, j) (.inr p'.2) else 0) i) * v i =
        ∑ i, G b (x, j) i * tileInput v b i := by
    rintro _ rfl
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, ite_mul,
      zero_mul, tileInput]
    congr 1
    · rw [sum_eq_single b (fun b' _ hb => by simp [hb]) (by simp)]
      simp
    · rw [sum_eq_single b (fun b' _ hb => by simp [hb]) (by simp)]
      simp
  exact h _ (e.symm_apply_apply ⟨b, x⟩)

/-- **Independent codes on several tiles form a code.** A set of sites is good if its part in every tile is
good for the code of this tile. -/
def glueCode {U : ∀ b, Finset (X b)} {good : ∀ b, Finset (X b) → Prop}
    (c : ∀ b, Code q (X b) D Y J (U b) (good b)) :
    Code q V (𝓑 × D) (𝓑 × Y) J (glueSites e U) fun T => ∀ b, good b (tilePart e T b) where
  G := glueMatrix e fun b => (c b).G
  good_empty b := by
    have : tilePart e ∅ b = ∅ := by ext x; simp [tilePart]
    rw [this]
    exact (c b).good_empty
  far T hT v hv := by
    -- one of the tiles has a nonzero input
    obtain ⟨b, hb⟩ : ∃ b, tileInput v b ≠ 0 := by
      by_contra! h
      refine hv (funext fun i => ?_)
      rcases i with ⟨b, d⟩ | ⟨b, i⟩
      · exact congrFun (h b) (.inl d)
      · exact congrFun (h b) (.inr i)
    obtain ⟨x, hx, hxT, h1⟩ := (c b).far _ (hT b) _ hb
    exact ⟨e ⟨b, x⟩, (mem_glueSites e).mpr hx, fun h => hxT ((mem_tilePart e).mpr h),
      by rwa [glueMatrix_mulVec]⟩
  indep T hT w hw hw' h0 := by
    -- the components on the tiles
    have h1 : ∀ b, (fun z : X b × Fin (J + 1) => w (e ⟨b, z.1⟩, z.2)) = 0 := fun b => by
      refine (c b).indep _ (hT b) _ (fun x j hx => hw _ j fun h => hx ((mem_tilePart e).mpr h))
        (fun x hx j hj => hw' _ ((mem_glueSites e).mpr hx) j hj) (funext fun d => ?_)
      have h2 := congrFun h0 (b, d)
      simp only [vecMul, dotProduct, submatrix_apply, id] at h2 ⊢
      refine Eq.trans ?_ h2
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← e.sum_comp, Fintype.sum_sigma,
        sum_eq_single b (fun b' _ hb => ?_) (by simp)]
      · refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
        congr 1
        have h3 : ∀ p : Σ b, X b, p = ⟨b, x⟩ →
            (if b = p.1 then (c p.1).G (p.2, j) (.inl d) else 0) = (c b).G (x, j) (.inl d) := by
          rintro _ rfl; exact if_pos rfl
        exact (h3 _ (e.symm_apply_apply ⟨b, x⟩)).symm
      · refine sum_eq_zero fun x _ => sum_eq_zero fun j _ => ?_
        have h3 : ∀ p : Σ b, X b, p = ⟨b', x⟩ → (if b = p.1 then (c p.1).G (p.2, j) (.inl d) else 0) = 0 := by
          rintro _ rfl; exact if_neg (Ne.symm hb)
        have h4 : (glueMatrix e fun b => (c b).G) (e ⟨b', x⟩, j) (.inl (b, d)) = 0 :=
          h3 _ (e.symm_apply_apply ⟨b', x⟩)
        rw [h4, mul_zero]
    funext ⟨x, j⟩
    have h2 := congrFun (h1 (e.symm x).1) ((e.symm x).2, j)
    dsimp only at h2
    rwa [show (⟨(e.symm x).1, (e.symm x).2⟩ : Σ b, X b) = e.symm x from rfl, e.apply_symm_apply] at h2

/-- The components of a word on seeds or messages of all tiles. -/
def tileWord {Z : Type*} (y : Word (𝓑 × Z) q) (b : 𝓑) : Word Z q := fun i => y (b, i)

/-- The shifts for the tile `b`. -/
def tileShift (r : V × Fin (J + 1) → ZMod q) (b : 𝓑) (z : X b × Fin (J + 1)) : ZMod q := r (e ⟨b, z.1⟩, z.2)

theorem letters_glueCode {U : ∀ b, Finset (X b)} {good : ∀ b, Finset (X b) → Prop}
    (c : ∀ b, Code q (X b) D Y J (U b) (good b)) (r : V × Fin (J + 1) → ZMod q) (s : Word (𝓑 × D) q)
    (y : Word (𝓑 × Y) q) (b : 𝓑) (x : X b) :
    (glueCode e c).letters r s y (e ⟨b, x⟩) = (c b).letters (tileShift e r b) (tileWord s b) (tileWord y b)
      x := by
  rw [Code.letters, Code.letters]
  congr 1
  funext j
  rw [Pi.add_apply, Pi.add_apply]
  congr 1
  refine (glueMatrix_mulVec e (fun b => (c b).G) _ b x j).trans ?_
  congr 1

/-- **The vectors of independent codes** are the tensor products of the vectors on the tiles. -/
theorem vec_glueCode {U : ∀ b, Finset (X b)} {good : ∀ b, Finset (X b) → Prop}
    (c : ∀ b, Code q (X b) D Y J (U b) (good b)) (p : Word (𝓑 × D) q) (r : V × Fin (J + 1) → ZMod q)
    {f : Word (𝓑 × Y) q → V → Word (Fin (J + 1)) q → Fin q → ℂ}
    {f' : ∀ b, Word Y q → X b → Word (Fin (J + 1)) q → Fin q → ℂ} (y : Word (𝓑 × Y) q)
    (hf : ∀ b x, f y (e ⟨b, x⟩) = f' b (tileWord y b) x) :
    (glueCode e c).vec p r f y =
      glueVec e fun b => (c b).vec (tileWord p b) (tileShift e r b) (f' b) (tileWord y b) := by
  funext w
  have h1 : ∀ s : Word (𝓑 × D) q, prodVec (fun x => f y x ((glueCode e c).letters r s y x)) w =
      ∏ b, prodVec (fun x => f' b (tileWord y b) x ((c b).letters (tileShift e r b) (tileWord s b)
        (tileWord y b) x))
        (parts e w b) := fun s => by
    rw [prodVec_apply, ← e.prod_comp, Fintype.prod_sigma]
    refine prod_congr rfl fun b _ => prod_congr rfl fun x _ => ?_
    rw [letters_glueCode, hf]
    rfl
  have h2 : ∀ s : Word (𝓑 × D) q, seedPhase p s = ∏ b, seedPhase (tileWord p b) (tileWord s b) := fun s => by
    rw [seedPhase, Fintype.prod_prod_type]
    rfl
  have h3 : ((√((q ^ Fintype.card (𝓑 × D) : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ =
      ∏ _b : 𝓑, ((√((q ^ Fintype.card D : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [prod_const, card_univ, inv_pow, ← Complex.ofReal_pow]
    congr 2
    rw [Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg _) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Fintype.card_prod]
    push_cast
    rw [← pow_mul, mul_comm]
  rw [glueVec_apply, Code.vec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h3]
  simp only [Code.vec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [prod_mul_distrib, Fintype.prod_sum, ← (Equiv.curry 𝓑 D (Fin q)).sum_comp]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [h1, h2, ← prod_mul_distrib]
  rfl

end Glue

end ExactCodes
end GibbsDepth
