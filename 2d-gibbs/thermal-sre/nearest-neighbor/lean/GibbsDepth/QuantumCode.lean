import GibbsDepth.ClassicalLabels
import GibbsDepth.Spectral
import GibbsDepth.Twirl

/-!
# Quantum compression

Lemma 29. A tile `B` carries a product `τ` of one-site densities which are maximally mixed on the
sites `U`. The lemma encodes message digits into the tile, such that every test of at most `k` sites
compresses to its expectation in `τ`, and a random choice of the encoding has the exact average `τ`.

* `TileCode` is the code over the ring `ℤ/q`: a generator matrix for the nested spaces `D ⊂ C` of
  Eq. (453) on the sites `U`, and the parity checks of the syndrome on the other sites.
* `TileCode.isometry` is the explicit encoding of Eq. (455). With the one-site densities
  `τ i = V i diag(p i) (V i)†` it maps `|l⟩` to
  `(⨂ V i) ∑_a √p_a |a⟩ ⊗ q^(-d/2) ∑_u |gen (u, l, s(a))⟩`, where `s(a) = check a`.
* `Compresses k τ J` is Eq. (451), `J† W J = Tr(τ W)` for every test `W` of at most `k` sites.
* `tileUnitary` are the random one-site unitaries of the ensemble of encodings.
* `TileCode.compresses`, `TileCode.average_isometry` and `Compresses.wrong_letter` are the claims of
  Lemma 29 for a given code. `exists_tileCode` gives the code, by a union bound.
* `quantum_compression` is Lemma 29.

For later circuits, `TileCode.exists_left_inverse` inverts the linear encoding, and
`TileCode.wrong_letter_isometry` writes the component with a wrong letter as a small multiple of an
encoding of the same form.

The proof of Eq. (451) compares words directly. Two words of the code that differ on at most `k` sites
are equal, thus only the diagonal elements of `W` contribute. They depend on at most `k` letters in
`U`, which are uniform on every coset of `D`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace QuantumCode

/-! ### Averages of functions of few digits -/

section Average
variable {A X E : Type*} [AddCommGroup A] [Fintype A] [Fintype X] [DecidableEq X] {q : ℕ} [NeZero q]
  [AddCommGroup E] [Module ℂ E]

/-- If a homomorphism attains all values on the coordinates in `T`, then it sends the uniform law
to a law that is uniform for every function of the coordinates in `T`, also after a translation. -/
theorem average_local (φ : A →+ X → ZMod q) (T : Finset X)
    (h : ∀ y : X → ZMod q, ∃ a, ∀ i ∈ T, φ a i = y i) (F : (X → ZMod q) → E)
    (hF : ∀ v v' : X → ZMod q, (∀ i ∈ T, v i = v' i) → F v = F v') (s : X → ZMod q) :
    (Fintype.card A : ℂ)⁻¹ • ∑ a, F (φ a + s) =
      ((q : ℂ) ^ Fintype.card X)⁻¹ • ∑ v, F v := by
  have h1 : ∀ y : X → ZMod q, ∑ a, F (φ a + s) = ∑ a, F (y + (φ a + s)) := fun y => by
    obtain ⟨b, hb⟩ := h y
    rw [← Equiv.sum_comp (Equiv.addLeft b)]
    refine sum_congr rfl fun a _ => hF _ _ fun i hi => ?_
    simp [hb i hi, add_assoc]
  have h2 : ((q : ℂ) ^ Fintype.card X) • ∑ a, F (φ a + s) = (Fintype.card A : ℂ) • ∑ v, F v :=
    calc ((q : ℂ) ^ Fintype.card X) • ∑ a, F (φ a + s)
        = ∑ _y : X → ZMod q, ∑ a, F (φ a + s) := by
          rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ,
            Nat.cast_pow]
      _ = ∑ y : X → ZMod q, ∑ a, F (y + (φ a + s)) := sum_congr rfl fun y _ => h1 y
      _ = ∑ a, ∑ y : X → ZMod q, F (y + (φ a + s)) := sum_comm
      _ = ∑ _a : A, ∑ y, F y :=
          sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.addRight (φ a + s)) F
      _ = (Fintype.card A : ℂ) • ∑ v, F v := by
          rw [sum_const, card_univ, Nat.cast_smul_eq_nsmul]
  have hq : (q : ℂ) ^ Fintype.card X ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_smul_eq_iff₀ hA, smul_comm, ← h2, inv_smul_smul₀ hq]

end Average

/-! ### Letters and digits -/

/-- Words of letters in `Fin q` as vectors over `ℤ/q`. -/
def digits {q : ℕ} [NeZero q] {X : Type*} : (X → Fin q) ≃ (X → ZMod q) :=
  Equiv.piCongrRight fun _ => (ZMod.finEquiv q).toEquiv

theorem digits_apply {q : ℕ} [NeZero q] {X : Type*} (x : X → Fin q) (i : X) :
    digits x i = ZMod.finEquiv q (x i) := rfl

theorem hammingDist_digits {q : ℕ} [NeZero q] {X : Type*} [Fintype X] (x y : X → Fin q) :
    hammingDist (digits x) (digits y) = hammingDist x y :=
  hammingDist_comp (fun _ => ZMod.finEquiv q) fun _ => (ZMod.finEquiv q).injective

theorem hammingDist_eq_sub {X : Type*} [Fintype X] {q : ℕ} (x y : X → ZMod q) :
    hammingDist x y = hammingNorm (x - y) := by
  simp [hammingDist, hammingNorm, sub_ne_zero]

theorem hammingDist_restrict_le {B : Type*} [DecidableEq B] {q : ℕ} {Z : Finset B} {x y : Word B q}
    (h : AgreeOff Z x y) (U : Finset B) : hammingDist (U.restrict x) (U.restrict y) ≤ #Z := by
  refine card_le_card_of_injOn (fun i : U => (i : B)) (fun i hi => ?_)
    fun i _ j _ hij => Subtype.ext hij
  by_contra hiZ
  exact (mem_filter.mp hi).2 (h i hiZ)

/-! ### Superpositions of words -/

/-- The matrix elements of a test between superpositions of basis words. -/
theorem sandwich_apply {X L ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] (φ : L → ι → X)
    (c : ι → ℂ) (W : Matrix X X ℂ) (l l' : L) :
    ((of fun x l => ∑ i, if φ l i = x then c i else 0)ᴴ * W *
      (of fun x l => ∑ i, if φ l i = x then c i else 0)) l l' =
      ∑ i, ∑ i', star (c i) * c i' * W (φ l i) (φ l' i') := by
  have h1 : ∀ x', ((of fun x l => ∑ i, if φ l i = x then c i else 0)ᴴ * W) l x' =
      ∑ i, star (c i) * W (φ l i) x' := fun x' => by
    simp only [mul_apply, conjTranspose_apply, of_apply, star_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (φ l i) (fun x _ hx => by rw [if_neg hx.symm, star_zero, zero_mul]) (by simp),
      if_pos rfl]
  rw [mul_apply]
  simp only [h1, of_apply, mul_sum]
  rw [sum_comm, sum_congr rfl fun i' _ => sum_eq_single (φ l' i')
    (fun x _ hx => by rw [if_neg hx.symm, mul_zero]) (by simp)]
  simp only [if_true, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring

/-! ### Product operators -/

section Product
variable {B : Type*} [Fintype B] {q : ℕ}

theorem productOp_diagonal (d : B → Fin q → ℂ) :
    productOp (fun i => diagonal (d i)) = diagonal fun x : Word B q => ∏ i, d i (x i) := by
  ext x y
  simp only [productOp_apply, diagonal_apply, Fintype.prod_ite_zero, funext_iff]

theorem supportedOn_productOp {Z : Finset B} {M : B → Matrix (Fin q) (Fin q) ℂ}
    (h : ∀ i ∉ Z, M i = 1) : SupportedOn Z (productOp M) where
  zero x y hxy := by
    obtain ⟨i, hi⟩ := not_forall.mp hxy
    obtain ⟨hiZ, hne⟩ := Classical.not_imp.mp hi
    exact prod_eq_zero (mem_univ i) (by rw [h i hiZ, one_apply_ne hne])
  same x y x' y' hxy hxy' hx hy := prod_congr rfl fun i _ => by
    by_cases hi : i ∈ Z
    · rw [hx i hi, hy i hi]
    · rw [h i hi, hxy i hi, hxy' i hi, one_apply_eq, one_apply_eq]

variable [DecidableEq B]

theorem trace_productOp (M : B → Matrix (Fin q) (Fin q) ℂ) :
    trace (productOp M) = ∏ i, trace (M i) := by
  simp only [trace, diag_apply, productOp_apply]
  exact (Fintype.prod_sum fun i z => M i z z).symm

theorem trace_productOp_diagonal_mul (d : B → Fin q → ℂ) (W : Op B q) :
    trace (productOp (fun i => diagonal (d i)) * W) = ∑ x, (∏ i, d i (x i)) * W x x := by
  rw [productOp_diagonal, trace]
  exact sum_congr rfl fun x _ => by rw [diag_apply, diagonal_mul]

theorem prod_split {M : Type*} [CommMonoid M] (U : Finset B) (f : B → Fin q → M) (v : U → Fin q)
    (a : (Uᶜ : Finset B) → Fin q) : ∏ i, f i (split U (v, a) i) =
      (∏ i : U, f i (v i)) * ∏ i : (Uᶜ : Finset B), f i (a i) := by
  rw [← prod_mul_prod_compl U]
  congr 1
  · rw [← prod_coe_sort]
    exact prod_congr rfl fun i _ => by rw [split_apply_mem i.2]
  · rw [← prod_coe_sort]
    exact prod_congr rfl fun i _ => by rw [split_apply_notMem (mem_compl.mp i.2)]

/-- Conjugation with a tensor product of one-site unitaries preserves supports. -/
theorem supportedOn_conj {Z : Finset B} {W : Op B q} (hW : SupportedOn Z W)
    {V : B → Matrix (Fin q) (Fin q) ℂ} (hV : ∀ i, V i ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) :
    SupportedOn Z ((productOp V)ᴴ * W * productOp V) := by
  -- the factors off `Z` cancel
  let V₁ : B → Matrix (Fin q) (Fin q) ℂ := fun i => if i ∈ Z then V i else 1
  let V₂ : B → Matrix (Fin q) (Fin q) ℂ := fun i => if i ∈ Z then 1 else V i
  have h1 : productOp V = productOp V₂ * productOp V₁ := by
    rw [productOp_mul]
    refine congrArg productOp (funext fun i => ?_)
    by_cases hi : i ∈ Z <;> simp [V₁, V₂, hi]
  have h2 : SupportedOn Z (productOp V₁) := supportedOn_productOp fun i hi => if_neg hi
  have h3 : SupportedOn Zᶜ (productOp V₂) :=
    supportedOn_productOp fun i hi => if_pos (by simpa using hi)
  have h4 : productOp V₂ ∈ unitary (Op B q) := productOp_mem_unitary fun i => by
    by_cases hi : i ∈ Z
    · simp only [V₂, hi, if_true]; exact one_mem _
    · simp only [V₂, hi, if_false]; exact hV i
  have h5 : (productOp V)ᴴ * W * productOp V = (productOp V₁)ᴴ * W * productOp V₁ := by
    rw [h1, conjTranspose_mul]
    calc (productOp V₁)ᴴ * (productOp V₂)ᴴ * W * (productOp V₂ * productOp V₁)
        = (productOp V₁)ᴴ * ((productOp V₂)ᴴ * (W * productOp V₂)) * productOp V₁ := by
          simp only [Matrix.mul_assoc]
      _ = (productOp V₁)ᴴ * W * productOp V₁ := by
          rw [hW.mul_comm h3 disjoint_compl_right, ← Matrix.mul_assoc (productOp V₂)ᴴ,
            ← star_eq_conjTranspose (productOp V₂), Unitary.star_mul_self_of_mem h4, Matrix.one_mul]
  rw [h5]
  exact (h2.conjTranspose.mul hW).mul h2

end Product

/-! ### Random codes -/

section Random
variable {X D Y S : Type*} [Fintype X] [Fintype D] [Fintype Y] [Fintype S] [DecidableEq X]
  [DecidableEq D] [DecidableEq Y] [DecidableEq S] {q k : ℕ} [NeZero q]

open ClassicalLabels in
/-- A random syndrome separates the words at distance at most `k`. -/
theorem exists_check (h : ((Fintype.card X + 1) * q) ^ k < 2 ^ Fintype.card S) :
    ∃ H : Matrix S X (ZMod q), ∀ a : X → ZMod q, a ≠ 0 → hammingNorm a ≤ k → H *ᵥ a ≠ 0 := by
  let bad : (X → ZMod q) → Finset (Matrix S X (ZMod q)) := fun a =>
    {H | ∀ i ∈ univ, (H *ᵥ a) i = (0 : S → ZMod q) i}
  have h1 := mul_card_biUnion_lt (S := ({a | a ≠ 0 ∧ hammingNorm a ≤ k} : Finset (X → ZMod q)))
    (bad := bad) (K := 2 ^ Fintype.card S) (a := 1)
    (fun a ha => two_pow_mul_card_le (mem_filter.mp ha).2.1 univ 0) (by
      rw [one_mul]
      refine lt_of_le_of_lt ((card_le_card fun a ha => ?_).trans
        (card_hammingNorm_le (I := X) (D := ZMod q) k)) (by simpa using h)
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.2⟩)
  obtain ⟨H, hH⟩ : ∃ H, H ∉ ({a | a ≠ 0 ∧ hammingNorm a ≤ k} : Finset (X → ZMod q)).biUnion bad := by
    by_contra! hall
    rw [one_mul, eq_univ_iff_forall.mpr hall, card_univ] at h1
    exact h1.false
  refine ⟨H, fun a ha hk h0 => hH (mem_biUnion.mpr ⟨a, ?_, ?_⟩)⟩
  · simp [ha, hk]
  · simp [bad, h0]

open ClassicalLabels in
/-- Eq. (454): random nested codes. The first condition says that few digits `D` are enough for the
dual code, and the second that the larger code has a small rate. -/
theorem exists_gen (h1 : 2 * ((Fintype.card X + 1) * q) ^ k < 2 ^ Fintype.card D)
    (h2 : 2 * (q ^ (Fintype.card D + Fintype.card Y) * ((Fintype.card X + 1) * q) ^ k) <
      2 ^ Fintype.card X) :
    ∃ G : Matrix X (D ⊕ Y) (ZMod q), (∀ y, y ≠ 0 → k < hammingNorm (G *ᵥ y)) ∧
      ∀ c, c ≠ 0 → hammingNorm c ≤ k → c ᵥ* G.submatrix id Sum.inl ≠ 0 := by
  have hlow := card_hammingNorm_le (I := X) (D := ZMod q) k
  rw [ZMod.card] at hlow
  -- low words of the larger code
  let S₁ : Finset ((D ⊕ Y → ZMod q) × (X → ZMod q)) :=
    ({y | y ≠ 0} : Finset (D ⊕ Y → ZMod q)) ×ˢ ({w | hammingNorm w ≤ k} : Finset (X → ZMod q))
  let bad₁ : (D ⊕ Y → ZMod q) × (X → ZMod q) → Finset (Matrix X (D ⊕ Y) (ZMod q)) := fun p =>
    {G | ∀ i ∈ univ, (G *ᵥ p.1) i = p.2 i}
  have hb₁ := mul_card_biUnion_lt (S := S₁) (bad := bad₁) (K := 2 ^ Fintype.card X) (a := 2)
    (fun p hp => two_pow_mul_card_le (mem_filter.mp (mem_product.mp hp).1).2 univ p.2) (by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) h2
      rw [card_product]
      refine Nat.mul_le_mul ((card_le_univ _).trans_eq ?_) hlow
      rw [Fintype.card_fun, ZMod.card, Fintype.card_sum])
  -- low words of the dual of the smaller code
  let S₂ : Finset (X → ZMod q) := {c | c ≠ 0 ∧ hammingNorm c ≤ k}
  let bad₂ : (X → ZMod q) → Finset (Matrix X (D ⊕ Y) (ZMod q)) := fun c =>
    {G | ∀ j ∈ univ.map Function.Embedding.inl, (Gᵀ *ᵥ c) j = (0 : D ⊕ Y → ZMod q) j}
  have hb₂ := mul_card_biUnion_lt (S := S₂) (bad := bad₂) (K := 2 ^ Fintype.card D) (a := 2)
    (fun c hc => by
      have h := two_pow_mul_card_le (mem_filter.mp hc).2.1
        ((univ : Finset D).map (Function.Embedding.inl : D ↪ D ⊕ Y)) (0 : D ⊕ Y → ZMod q)
      rw [card_map, card_univ] at h
      have e : Fintype.card (Matrix (D ⊕ Y) X (ZMod q)) = Fintype.card (Matrix X (D ⊕ Y) (ZMod q)) :=
        Fintype.card_congr ⟨transpose, transpose, fun _ => rfl, fun _ => rfl⟩
      rw [e] at h
      refine (Nat.mul_le_mul_left _ (card_le_card_of_injOn transpose (fun G hG => ?_)
        fun G _ G' _ hGG => transpose_injective hGG)).trans h
      simpa [bad₂] using hG) (by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((card_le_card fun a ha => ?_).trans hlow)) h1
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.2⟩)
  obtain ⟨G, hG⟩ : ∃ G, G ∉ S₁.biUnion bad₁ ∪ S₂.biUnion bad₂ := by
    by_contra! hall
    have h := card_union_le (S₁.biUnion bad₁) (S₂.biUnion bad₂)
    rw [eq_univ_iff_forall.mpr hall, card_univ] at h
    omega
  rw [mem_union, not_or] at hG
  refine ⟨G, fun y hy => ?_, fun c hc hk h0 => hG.2 (mem_biUnion.mpr ⟨c, ?_, ?_⟩)⟩
  · by_contra hk
    exact hG.1 (mem_biUnion.mpr ⟨(y, G *ᵥ y), by simpa [S₁, hy] using hk, by simp [bad₁]⟩)
  · simp [S₂, hc, hk]
  · simp only [bad₂, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.inl_apply,
      forall_exists_index, forall_apply_eq_imp_iff, mulVec_transpose]
    exact fun j => congrFun h0 j

end Random
end QuantumCode

/-! ### The random unitaries -/

section Twirl
variable {B : Type*} [DecidableEq B] {q : ℕ}

/-- The random one-site unitaries of Lemma 29 in the eigenbases of the densities. They are Weyl
matrices on the uniform sites `U`, and diagonal phases on the other sites. -/
def tileWeyl (U : Finset B) (w : B → Fin q × Fin q) (i : B) : Matrix (Fin q) (Fin q) ℂ :=
  if i ∈ U then siteWeyl (w i) else siteClock (w i).2

theorem tileWeyl_mem_unitary (U : Finset B) (w : B → Fin q × Fin q) (i : B) :
    tileWeyl U w i ∈ unitary (Matrix (Fin q) (Fin q) ℂ) := by
  rw [tileWeyl]
  split_ifs
  exacts [siteWeyl_mem_unitary _, siteClock_mem_unitary _]

/-- The one-site unitaries commute with a matrix that is diagonal, and scalar on `U`. -/
theorem commute_tileWeyl {U : Finset B} (w : B → Fin q × Fin q) (i : B) {d : Fin q → ℂ} {c : ℂ}
    (h : i ∈ U → ∀ z, d z = c) : Commute (tileWeyl U w i) (diagonal d) := by
  rw [tileWeyl]
  split_ifs with hi
  · rw [show diagonal d = c • (1 : Matrix (Fin q) (Fin q) ℂ) by
      rw [smul_one_eq_diagonal]; exact congrArg diagonal (funext (h hi))]
    exact (Commute.one_right _).smul_right c
  · rw [siteClock]
    exact commute_diagonal _ _

namespace QuantumCode

theorem sum_siteClock (x y x' y' : Fin q) :
    ∑ z : Fin q × Fin q, siteClock z.2 x y * star (siteClock z.2 x' y') =
      if x = x' ∧ y = y' ∧ x = y then (q : ℂ) ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [siteClock, diagonal_apply]
  by_cases h : x = y ∧ x' = y'
  · obtain ⟨rfl, rfl⟩ := h
    simp only [if_true, sum_clockRoot]
    by_cases h : x = x'
    · simp [h, sq]
    · simp [h]
  · rw [if_neg fun h' => h ⟨h'.2.2, by rw [← h'.1, h'.2.2, h'.2.1]⟩]
    refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ?_
    rcases not_and_or.mp h with h | h <;> simp [h]

variable [Fintype B]

/-- Averaging over the random unitaries removes the off-diagonal elements, and makes the letters
on `U` uniform. -/
theorem average_tileWeyl [NeZero q] (U : Finset B) (A : Op B q) :
    ((q : ℂ) ^ (2 * Fintype.card B))⁻¹ • ∑ w : B → Fin q × Fin q,
        productOp (tileWeyl U w) * A * (productOp (tileWeyl U w))ᴴ =
      diagonal fun x => ((q : ℂ) ^ #U)⁻¹ * ∑ v : U → Fin q,
        A (split U (v, Uᶜ.restrict x)) (split U (v, Uᶜ.restrict x)) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  -- the average of the product of two matrix elements
  have h1 : ∀ x y x' y' : Word B q, ∑ w : B → Fin q × Fin q,
      productOp (tileWeyl U w) x y * star (productOp (tileWeyl U w) x' y') =
        if x = x' ∧ y = y' ∧ AgreeOff U x y then (q : ℂ) ^ (2 * Fintype.card B) * ((q : ℂ) ^ #U)⁻¹
        else 0 := fun x y x' y' => by
    simp only [productOp_apply, star_prod, ← prod_mul_distrib]
    have h2 := Fintype.prod_sum fun i (z : Fin q × Fin q) =>
      (if i ∈ U then siteWeyl z else siteClock z.2) (x i) (y i) *
        star ((if i ∈ U then siteWeyl z else siteClock z.2) (x' i) (y' i))
    have h3 : ∀ i, ∑ z : Fin q × Fin q, (if i ∈ U then siteWeyl z else siteClock z.2) (x i) (y i) *
        star ((if i ∈ U then siteWeyl z else siteClock z.2) (x' i) (y' i)) =
        if x i = x' i ∧ y i = y' i ∧ (i ∉ U → x i = y i) then
          (q : ℂ) ^ 2 * (if i ∈ U then (q : ℂ)⁻¹ else 1) else 0 := fun i => by
      by_cases hi : i ∈ U
      · simp only [hi, if_true, not_true, false_imp_iff, and_true, sum_siteWeyl]
        rw [sq, mul_inv_cancel_right₀ hq]
      · simp only [hi, if_false, not_false_iff, true_imp_iff, sum_siteClock, mul_one]
    refine h2.symm.trans ?_
    rw [prod_congr rfl fun i _ => h3 i, Fintype.prod_ite_zero]
    refine if_congr ?_ ?_ rfl
    · simp only [forall_and, funext_iff, AgreeOff]
    · rw [prod_mul_distrib, prod_const, card_univ, ← pow_mul]
      simp
  have hq' : (q : ℂ) ^ (2 * Fintype.card B) ≠ 0 := pow_ne_zero _ hq
  rw [inv_smul_eq_iff₀ hq']
  ext x x'
  have h4 : ∀ w : B → Fin q × Fin q,
      (productOp (tileWeyl U w) * A * (productOp (tileWeyl U w))ᴴ) x x' = ∑ y', ∑ y,
        productOp (tileWeyl U w) x y * star (productOp (tileWeyl U w) x' y') * A y y' := fun w => by
    rw [mul_apply]
    refine sum_congr rfl fun y' _ => ?_
    rw [mul_apply, sum_mul]
    exact sum_congr rfl fun y _ => by rw [conjTranspose_apply]; ring
  rw [Matrix.sum_apply, sum_congr rfl fun w _ => h4 w, sum_comm, sum_congr rfl fun y' _ => sum_comm]
  simp only [← sum_mul, h1, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hx : x = x'
  · subst hx
    have h5 : ∀ y' : Word B q, ∑ y, (if x = x ∧ y = y' ∧ AgreeOff U x y then
        (q : ℂ) ^ (2 * Fintype.card B) * ((q : ℂ) ^ #U)⁻¹ else 0) * A y y' =
        if AgreeOff U x y' then (q : ℂ) ^ (2 * Fintype.card B) * ((q : ℂ) ^ #U)⁻¹ * A y' y' else 0 :=
      fun y' => by
        rw [sum_eq_single y' (fun y _ hy => by simp [hy]) (by simp)]
        simp only [true_and, ite_mul, zero_mul]
    rw [if_pos rfl, sum_congr rfl fun y' _ => h5 y', ← (split U).sum_comp,
      Fintype.sum_prod_type_right, sum_eq_single (Uᶜ.restrict x) (fun a _ ha => ?_) (by simp),
      ← mul_assoc, mul_sum]
    · refine sum_congr rfl fun v _ => if_pos ?_
      rw [← agreeOn_compl, agreeOn_iff_restrict, restrict_compl_split]
    · refine sum_eq_zero fun v _ => if_neg fun h => ha ?_
      rw [← agreeOn_compl, agreeOn_iff_restrict, restrict_compl_split] at h
      exact h.symm
  · simp [hx]

end QuantumCode
end Twirl

/-! ### Isometries that compress small tests to scalars -/

section Compresses
variable {B L : Type*} [Fintype B] [DecidableEq B] [DecidableEq L] {q k : ℕ}

/-- The operator `Q` on the site `i`, and the identity on the other sites. -/
def atSite (i : B) (Q : Matrix (Fin q) (Fin q) ℂ) : Op B q :=
  productOp (Function.update (fun _ => 1) i Q)

theorem supportedOn_atSite (i : B) (Q : Matrix (Fin q) (Fin q) ℂ) : SupportedOn {i} (atSite i Q) :=
  QuantumCode.supportedOn_productOp fun j hj => Function.update_of_ne (by simpa using hj) _ _

/-- The projection onto the wrong letters at `i`, for a letter `z` of the computational basis. -/
theorem atSite_one_sub_ket (i : B) (z : Fin q) : atSite i (1 - ket (Pi.single z (1 : ℂ))) =
    diagonal fun x : Word B q => if x i = z then (0 : ℂ) else 1 := by
  have h0 : ket (Pi.single z (1 : ℂ)) = diagonal fun y => if y = z then 1 else 0 := by
    ext a b
    rw [ket, vecMulVec_apply, diagonal_apply, Pi.star_apply]
    by_cases ha : a = z
    · subst ha
      by_cases hb : a = b
      · subst hb; simp
      · simp [hb]
    · simp [ha]
  have h1 : (Function.update (fun _ => 1) i (1 - ket (Pi.single z (1 : ℂ))) :
      B → Matrix (Fin q) (Fin q) ℂ) =
      fun j => diagonal (if j = i then fun y => if y = z then 0 else 1 else fun _ => 1) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, if_pos rfl, h0, ← diagonal_one, diagonal_sub]
      refine congrArg diagonal (funext fun y => ?_)
      by_cases hy : y = z <;> simp [hy]
    · rw [Function.update_of_ne hj, if_neg hj, diagonal_one]
  rw [atSite, h1, QuantumCode.productOp_diagonal]
  refine congrArg diagonal (funext fun x => ?_)
  rw [prod_eq_single i (fun j _ hj => by rw [if_neg hj]) (by simp), if_pos rfl]

/-- Eq. (451): `J† W J` is the scalar `Tr (τ W)` for every test `W` of at most `k` sites, where `τ`
is the product of the one-site densities `τ i`. -/
def Compresses (k : ℕ) (τ : B → Matrix (Fin q) (Fin q) ℂ) (J : Matrix (Word B q) L ℂ) : Prop :=
  ∀ Z : Finset B, #Z ≤ k → ∀ W : Op B q, SupportedOn Z W →
    Jᴴ * W * J = trace (productOp τ * W) • (1 : Matrix L L ℂ)

namespace Compresses
open QuantumCode
variable {τ : B → Matrix (Fin q) (Fin q) ℂ} {J : Matrix (Word B q) L ℂ}

/-- One-site unitaries change the reference state, and preserve the compression identity. -/
theorem unitary_mul (h : Compresses k τ J) {V : B → Matrix (Fin q) (Fin q) ℂ}
    (hV : ∀ i, V i ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) :
    Compresses k (fun i => V i * τ i * (V i)ᴴ) (productOp V * J) := by
  intro Z hZ W hW
  have h1 := h Z hZ _ (supportedOn_conj hW hV)
  calc (productOp V * J)ᴴ * W * (productOp V * J)
      = Jᴴ * ((productOp V)ᴴ * W * productOp V) * J := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h1]
        congr 1
        rw [← productOp_mul, ← productOp_mul, ← productOp_conjTranspose, Matrix.mul_assoc,
          Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm (productOp V)]
        simp only [Matrix.mul_assoc]

/-- One-site unitaries that commute with the densities preserve the compression identity. -/
theorem commute_mul (h : Compresses k τ J) {T : B → Matrix (Fin q) (Fin q) ℂ}
    (hT : ∀ i, T i ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) (hc : ∀ i, Commute (T i) (τ i)) :
    Compresses k τ (productOp T * J) := by
  have h1 := h.unitary_mul hT
  have h2 : (fun i => T i * τ i * (T i)ᴴ) = τ := funext fun i => by
    rw [(hc i).eq, Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem (hT i),
      Matrix.mul_one]
  rwa [h2] at h1

/-- The compression identity for `W = 1` says that `J` is an isometry. -/
theorem isometry (h : Compresses k τ J) (htr : ∀ i, trace (τ i) = 1) : Jᴴ * J = 1 := by
  have h1 := h ∅ (by simp) 1 (SupportedOn.one ∅)
  rwa [Matrix.mul_one, Matrix.mul_one, trace_productOp, prod_congr rfl fun i _ => htr i,
    prod_const_one, one_smul] at h1

variable [Fintype L]

/-- The weight of a one-site operator applied to an encoded message. -/
theorem vnorm_atSite_sq (h : Compresses k τ J) (hk : 1 ≤ k) (htr : ∀ i, trace (τ i) = 1) (i : B)
    (Q : Matrix (Fin q) (Fin q) ℂ) (v : L → ℂ) :
    vnorm (atSite i Q *ᵥ (J *ᵥ v)) ^ 2 = (trace (τ i * (Qᴴ * Q))).re * vnorm v ^ 2 := by
  have h1 : (atSite i Q)ᴴ * atSite i Q = atSite i (Qᴴ * Q) := by
    rw [atSite, atSite, productOp_conjTranspose, productOp_mul]
    refine congrArg productOp (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have h2 : trace (productOp τ * atSite i (Qᴴ * Q)) = trace (τ i * (Qᴴ * Q)) := by
    rw [atSite, productOp_mul, trace_productOp, prod_eq_single i (fun j _ hj => ?_) (by simp),
      Function.update_self]
    rw [Function.update_of_ne hj, Matrix.mul_one, htr]
  rw [← quad_gram, h1, ← quad_conj, h {i} (by simpa using hk) _ (supportedOn_atSite i _), h2,
    quad, smul_mulVec, one_mulVec, dotProduct_smul, star_dotProduct_self, smul_eq_mul,
    Complex.re_mul_ofReal]

/-- **Wrong letters.** The component of an encoded message orthogonal to a letter `e` at the site
`i` has weight `1 - ⟨e|τ i|e⟩`. -/
theorem wrong_letter (h : Compresses k τ J) (hk : 1 ≤ k) (htr : ∀ i, trace (τ i) = 1) (i : B)
    {e : Fin q → ℂ} (he : vnorm e = 1) (v : L → ℂ) :
    vnorm (atSite i (1 - ket e) *ᵥ (J *ᵥ v)) ^ 2 = (1 - quad (τ i) e) * vnorm v ^ 2 := by
  have h1 : (ket e)ᴴ = ket e := (ket_posSemidef e).isHermitian.eq
  have h2 : ket e * ket e = ket e := by
    rw [ket, vecMulVec_mul_vecMulVec, star_dotProduct_self, he]
    simp
  have h3 : (1 - ket e)ᴴ * (1 - ket e) = 1 - ket e := by
    rw [conjTranspose_sub, conjTranspose_one, h1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, h2, sub_self, sub_zero]
  rw [h.vnorm_atSite_sq hk htr, h3, Matrix.mul_sub, Matrix.mul_one, trace_sub, htr, Complex.sub_re,
    Complex.one_re]
  congr 2
  rw [quad, ket, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- **Wrong letters**, as a bound on the operator norm. -/
theorem norm_wrong_letter_le (h : Compresses k τ J) (hk : 1 ≤ k) (htr : ∀ i, trace (τ i) = 1) (i : B)
    {e : Fin q → ℂ} (he : vnorm e = 1) {η : ℝ} (hη : 1 - η ≤ quad (τ i) e) :
    ‖atSite i (1 - ket e) * J‖ ≤ √η := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg η) fun v => ?_
  change vnorm ((atSite i (1 - ket e) * J) *ᵥ v.ofLp) ≤ √η * vnorm v.ofLp
  rw [← mulVec_mulVec, ← Real.sqrt_sq (vnorm_nonneg v.ofLp), ← Real.sqrt_mul' η (sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ((h.wrong_letter hk htr i he v.ofLp).trans_le ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- **Wrong letters** for a letter `z` of the computational basis. -/
theorem wrong_letter_computational (h : Compresses k τ J) (hk : 1 ≤ k)
    (htr : ∀ i, trace (τ i) = 1) (i : B) (z : Fin q) (v : L → ℂ) :
    ∑ x with x i ≠ z, ‖(J *ᵥ v) x‖ ^ 2 = (1 - (τ i z z).re) * vnorm v ^ 2 := by
  have he : vnorm (Pi.single z (1 : ℂ) : Fin q → ℂ) = 1 := by
    have h2 := vnorm_sq (Pi.single z (1 : ℂ) : Fin q → ℂ)
    rw [sum_eq_single z (fun y _ hy => by simp [Pi.single_eq_of_ne hy]) (by simp),
      Pi.single_eq_same, norm_one] at h2
    exact (sq_eq_sq₀ (vnorm_nonneg _) zero_le_one).mp h2
  have h3 := h.wrong_letter hk htr i he v
  rw [atSite_one_sub_ket, vnorm_sq] at h3
  have h4 : quad (τ i) (Pi.single z (1 : ℂ)) = (τ i z z).re := by
    simp [quad]
  rw [← h4, ← h3, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [mulVec_diagonal]
  by_cases hx : x i = z <;> simp [hx]

end Compresses
end Compresses

/-! ### The code -/

/-- The code of Lemma 29 for a tile `B` with uniform sites `U`, over the ring `ℤ/q`.

`gen` is the generator matrix. Its columns are indexed by the free digits `D` of a coset, the message
digits `R` and the syndrome digits `S`. The columns in `D` span the space `D` of Eq. (453), and all
columns span the space `C`. `check` computes the syndrome of the letters off `U`. -/
structure TileCode {B : Type*} [Fintype B] [DecidableEq B] (U : Finset B) (D R S : Type*)
    [Fintype D] [Fintype R] [Fintype S] (q k : ℕ) where
  /-- the generator matrix of the nested codes -/
  gen : Matrix U (D ⊕ R ⊕ S) (ZMod q)
  /-- the parity checks of the syndrome -/
  check : Matrix S (Uᶜ : Finset B) (ZMod q)
  /-- `C` has no nonzero word of weight at most `k` -/
  far : ∀ y : D ⊕ R ⊕ S → ZMod q, y ≠ 0 → k < hammingNorm (gen *ᵥ y)
  /-- `D^⊥` has no nonzero word of weight at most `k` -/
  dual : ∀ c : U → ZMod q, c ≠ 0 → hammingNorm c ≤ k → c ᵥ* gen.submatrix id Sum.inl ≠ 0
  /-- the syndrome separates words at distance between one and `k` -/
  separates : ∀ a : (Uᶜ : Finset B) → ZMod q, a ≠ 0 → hammingNorm a ≤ k → check *ᵥ a ≠ 0

namespace TileCode
open QuantumCode
variable {B D R S : Type*} [Fintype B] [DecidableEq B] [Fintype D] [Fintype R] [Fintype S]
  {U : Finset B} {q k : ℕ} (K : TileCode U D R S q k)

/-- The amplitude `√p_a q^(-d/2)` of a word in Eq. (455). -/
def amp (_ : TileCode U D R S q k) (p : B → Fin q → ℝ) (a : (Uᶜ : Finset B) → Fin q) : ℝ :=
  (∏ i : (Uᶜ : Finset B), √(p i (a i))) * (√((q : ℝ) ^ Fintype.card D))⁻¹

theorem amp_sq {p : B → Fin q → ℝ} (hp : ∀ i z, 0 ≤ p i z) (a : (Uᶜ : Finset B) → Fin q) :
    K.amp p a ^ 2 = (∏ i : (Uᶜ : Finset B), p i (a i)) * ((q : ℝ) ^ Fintype.card D)⁻¹ := by
  rw [amp, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← prod_pow]
  exact congrArg (· * _) (prod_congr rfl fun i _ => Real.sq_sqrt (hp _ _))

variable [NeZero q]

/-- The coordinates `(u, l, s(a))` of a code word. -/
def coords (l : R → Fin q) (a : (Uᶜ : Finset B) → Fin q) (u : D → ZMod q) : D ⊕ R ⊕ S → ZMod q :=
  Sum.elim u (Sum.elim (digits l) (K.check *ᵥ digits a))

/-- The basis word of the tile with the letters `a` off `U` and the code word `gen (u, l, s(a))`
on `U`. -/
def word (l : R → Fin q) (a : (Uᶜ : Finset B) → Fin q) (u : D → ZMod q) : Word B q :=
  split U (digits.symm (K.gen *ᵥ K.coords l a u), a)

/-- Two words of the code that differ on at most `k` sites are equal, with equal messages. -/
theorem word_unique {Z : Finset B} (hZ : #Z ≤ k) {l l' : R → Fin q}
    {a a' : (Uᶜ : Finset B) → Fin q} {u u' : D → ZMod q}
    (h : AgreeOff Z (K.word l a u) (K.word l' a' u')) : l = l' ∧ a = a' ∧ u = u' := by
  have h1 := (hammingDist_restrict_le h U).trans hZ
  have h2 := (hammingDist_restrict_le h Uᶜ).trans hZ
  rw [word, word, restrict_split, restrict_split, ← hammingDist_digits, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, hammingDist_eq_sub, ← mulVec_sub] at h1
  rw [word, word, restrict_compl_split, restrict_compl_split, ← hammingDist_digits,
    hammingDist_eq_sub] at h2
  have h3 : K.coords l a u = K.coords l' a' u' := by
    by_contra hne
    exact (K.far _ (sub_ne_zero.mpr hne)).not_ge h1
  have h4 : digits l = digits l' := funext fun i => congrFun h3 (Sum.inr (Sum.inl i))
  have h5 : K.check *ᵥ digits a = K.check *ᵥ digits a' :=
    funext fun i => congrFun h3 (Sum.inr (Sum.inr i))
  have h6 : digits a = digits a' := by
    by_contra hne
    exact K.separates _ (sub_ne_zero.mpr hne) h2 (by rw [mulVec_sub, h5, sub_self])
  exact ⟨digits.injective h4, digits.injective h6, funext fun i => congrFun h3 (Sum.inl i)⟩

theorem word_injective (l : R → Fin q) : Function.Injective
    fun au : ((Uᶜ : Finset B) → Fin q) × (D → ZMod q) => K.word l au.1 au.2 := fun au au' h => by
  have h1 := K.word_unique (Z := ∅) (Nat.zero_le _) (l := l) (l' := l) (a := au.1) (a' := au'.1)
    (u := au.2) (u' := au'.2) fun x _ => congrFun h x
  exact Prod.ext h1.2.1 h1.2.2

variable [DecidableEq D]

/-- The map of Eq. (455) in the product basis,
`|l⟩ ↦ ∑_a √p_a |a⟩ ⊗ q^(-d/2) ∑_u |gen (u, l, s(a))⟩`. -/
def encode (p : B → Fin q → ℝ) : Matrix (Word B q) (Word R q) ℂ :=
  of fun x l => ∑ au : ((Uᶜ : Finset B) → Fin q) × (D → ZMod q),
    if K.word l au.1 au.2 = x then (K.amp p au.1 : ℂ) else 0

/-- The average of a test of at most `k` sites over one coset of `D` is its average over all
letters on the uniform sites. -/
theorem average_word {Z : Finset B} (hZ : #Z ≤ k) {W : Op B q} (hW : SupportedOn Z W)
    (l : R → Fin q) (a : (Uᶜ : Finset B) → Fin q) :
    ((q : ℂ) ^ Fintype.card D)⁻¹ • ∑ u : D → ZMod q, W (K.word l a u) (K.word l a u) =
      ((q : ℂ) ^ #U)⁻¹ • ∑ v : U → Fin q, W (split U (v, a)) (split U (v, a)) := by
  let T : Finset U := {i | (i : B) ∈ Z}
  have hT : #T ≤ k := (card_le_card_of_injOn (fun i : U => (i : B))
    (fun i hi => (mem_filter.mp hi).2) fun i _ j _ hij => Subtype.ext hij).trans hZ
  let φ : (D → ZMod q) →+ U → ZMod q :=
    ⟨⟨fun u => K.gen.submatrix id Sum.inl *ᵥ u, mulVec_zero _⟩, fun u u' => mulVec_add _ _ _⟩
  have hφ : ∀ y : U → ZMod q, ∃ u, ∀ i ∈ T, φ u i = y i := fun y => by
    refine ClassicalLabels.exists_mulVec_eq _ T (fun c hc h0 => ?_) y
    by_contra hne
    refine K.dual c hne ((card_le_card fun i hi => ?_).trans hT) h0
    by_contra hiT
    exact (mem_filter.mp hi).2 (hc i hiT)
  have hg : ∀ u, K.gen *ᵥ K.coords l a u = φ u + K.gen *ᵥ K.coords l a 0 := fun u => by
    have h1 : K.coords l a u = Sum.elim u 0 + K.coords l a 0 := by
      ext i
      rcases i with i | i | i <;> simp [coords]
    rw [h1, mulVec_add]
    congr 1
    ext i
    simp [φ, mulVec, dotProduct]
  have h := average_local φ T hφ
    (fun v => W (split U (digits.symm v, a)) (split U (digits.symm v, a))) (fun v v' hv => ?_)
    (K.gen *ᵥ K.coords l a 0)
  · simp only [← hg] at h
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Fintype.card_coe] at h
    rw [← Equiv.sum_comp digits.symm]
    exact h
  · have hon : AgreeOn Z (split U (digits.symm v, a)) (split U (digits.symm v', a)) := by
      intro x hx
      by_cases hxU : x ∈ U
      · rw [split_apply_mem hxU, split_apply_mem hxU]
        exact congrArg (ZMod.finEquiv q).symm (hv ⟨x, hxU⟩ (by simpa [T] using hx))
      · rw [split_apply_notMem hxU, split_apply_notMem hxU]
    exact hW.same _ _ _ _ (AgreeOff.refl _ _) (AgreeOff.refl _ _) hon hon

/-- Eq. (451) in the product basis. -/
theorem encode_test {p : B → Fin q → ℝ} (hp : ∀ i z, 0 ≤ p i z)
    (hU : ∀ i ∈ U, ∀ z, p i z = (q : ℝ)⁻¹) {Z : Finset B} (hZ : #Z ≤ k) {W : Op B q}
    (hW : SupportedOn Z W) : (K.encode p)ᴴ * W * K.encode p =
      trace (productOp (fun i => diagonal fun z => (p i z : ℂ)) * W) • 1 := by
  ext l l'
  rw [encode, sandwich_apply, Matrix.smul_apply, one_apply]
  by_cases hl : l = l'
  · subst hl
    rw [if_pos rfl, smul_eq_mul, mul_one]
    -- only equal words contribute
    have h1 : ∀ au : ((Uᶜ : Finset B) → Fin q) × (D → ZMod q),
        ∑ au' : ((Uᶜ : Finset B) → Fin q) × (D → ZMod q), star (K.amp p au.1 : ℂ) * (K.amp p au'.1) *
          W (K.word l au.1 au.2) (K.word l au'.1 au'.2) =
        ((K.amp p au.1 ^ 2 : ℝ) : ℂ) * W (K.word l au.1 au.2) (K.word l au.1 au.2) := fun au => by
      rw [sum_eq_single au (fun au' _ hne => ?_) (by simp)]
      · rw [Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      · rw [hW.zero, mul_zero]
        intro h
        have h2 := K.word_unique hZ h
        exact hne (Prod.ext h2.2.1.symm h2.2.2.symm)
    rw [sum_congr rfl fun au _ => h1 au, Fintype.sum_prod_type, trace_productOp_diagonal_mul,
      ← (split U).sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun a _ => ?_
    have h3 := K.average_word hZ hW l a
    simp only [smul_eq_mul] at h3
    have h4 : ∀ v : U → Fin q, ∏ i, ((p i (split U (v, a) i) : ℝ) : ℂ) =
        ((q : ℂ) ^ #U)⁻¹ * ∏ i : (Uᶜ : Finset B), (p i (a i) : ℂ) := fun v => by
      rw [prod_split U (fun i z => ((p i z : ℝ) : ℂ))]
      congr 1
      rw [prod_congr rfl fun i _ => by rw [hU i i.2]]
      simp
    simp only [h4, K.amp_sq hp, mul_assoc, ← mul_sum]
    push_cast
    rw [mul_assoc, h3, mul_left_comm]
  · rw [if_neg hl, smul_zero]
    refine sum_eq_zero fun au _ => sum_eq_zero fun au' _ => ?_
    rw [hW.zero _ _ fun h => hl (K.word_unique hZ h).1, mul_zero]

/-- The probability of the letters `a` off `U` in an encoded message. -/
theorem sum_encode_sq {p : B → Fin q → ℝ} (hp : ∀ i z, 0 ≤ p i z) (l : R → Fin q)
    (a : (Uᶜ : Finset B) → Fin q) :
    ∑ v : U → Fin q, K.encode p (split U (v, a)) l * star (K.encode p (split U (v, a)) l) =
      ∏ i : (Uᶜ : Finset B), (p i (a i) : ℂ) := by
  -- the left side is the expectation of a diagonal projection
  let P : Op B q := diagonal fun x => if Uᶜ.restrict x = a then 1 else 0
  have hP : ∀ x, P x x = if Uᶜ.restrict x = a then 1 else 0 := fun x => diagonal_apply_eq _ x
  have hP' : ∀ x y, x ≠ y → P x y = 0 := fun x y h => diagonal_apply_ne _ h
  have h1 : ((K.encode p)ᴴ * P * K.encode p) l l =
      ∑ v : U → Fin q, K.encode p (split U (v, a)) l * star (K.encode p (split U (v, a)) l) := by
    rw [mul_apply, ← (split U).sum_comp, Fintype.sum_prod_type_right,
      sum_eq_single a (fun b _ hb => ?_) (by simp)]
    · refine sum_congr rfl fun v _ => ?_
      rw [mul_diagonal, restrict_compl_split, if_pos rfl, conjTranspose_apply]
      ring
    · refine sum_eq_zero fun v _ => ?_
      rw [mul_diagonal, restrict_compl_split, if_neg hb, mul_zero, zero_mul]
  rw [← h1, encode, sandwich_apply]
  have h2 : ∀ au : ((Uᶜ : Finset B) → Fin q) × (D → ZMod q),
      ∑ au' : ((Uᶜ : Finset B) → Fin q) × (D → ZMod q), star (K.amp p au.1 : ℂ) * (K.amp p au'.1) *
        P (K.word l au.1 au.2) (K.word l au'.1 au'.2) =
      if au.1 = a then ((K.amp p a ^ 2 : ℝ) : ℂ) else 0 := fun au => by
    rw [sum_eq_single au (fun au' _ hne => ?_) (by simp)]
    · rw [Complex.star_def, Complex.conj_ofReal, hP, word, restrict_compl_split]
      by_cases h : au.1 = a
      · rw [if_pos h, if_pos h, h]
        push_cast
        ring
      · rw [if_neg h, if_neg h, mul_zero]
    · rw [hP' _ _ fun h => hne (K.word_injective l h).symm, mul_zero]
  rw [sum_congr rfl fun au _ => h2 au, Fintype.sum_prod_type_right]
  simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fun, ZMod.card,
    nsmul_eq_mul]
  have hq : ((q : ℂ) ^ Fintype.card D) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [K.amp_sq hp]
  push_cast
  rw [mul_comm, inv_mul_cancel_right₀ hq]

/-- The component with a wrong letter at a site off `U`, in the product basis. It is `√η` times the
encoding for the conditional law of the wrong letters, where `η` is their probability. -/
theorem wrong_letter_encode {p : B → Fin q → ℝ} (hp : ∀ i z, 0 ≤ p i z) {i : B} (hi : i ∉ U)
    (z : Fin q) {η : ℝ} (hη : ∑ y with y ≠ z, p i y = η) :
    atSite i (1 - ket (Pi.single z (1 : ℂ))) * K.encode p = ((√η : ℝ) : ℂ) •
      K.encode (Function.update p i fun y => if y = z then 0 else p i y / η) := by
  have hη0 : 0 ≤ η := hη ▸ sum_nonneg fun y _ => hp i y
  have h1 : ∀ y, y ≠ z → √(p i y) = √η * √(p i y / η) := fun y hy => by
    rcases hη0.eq_or_lt with h0 | h0
    · have h2 : p i y = 0 := by
        rw [← h0] at hη
        exact (sum_eq_zero_iff_of_nonneg fun y _ => hp i y).mp hη y (by simpa using hy)
      simp [h2]
    · rw [← Real.sqrt_mul hη0, mul_div_cancel₀ _ h0.ne']
  -- the amplitudes
  have h2 : ∀ a : (Uᶜ : Finset B) → Fin q,
      (if a ⟨i, mem_compl.mpr hi⟩ = z then 0 else K.amp p a) = √η *
        K.amp (Function.update p i fun y => if y = z then 0 else p i y / η) a := fun a => by
    rw [amp, amp, ← mul_prod_erase univ _ (mem_univ (⟨i, mem_compl.mpr hi⟩ : (Uᶜ : Finset B))),
      ← mul_prod_erase univ (fun j : (Uᶜ : Finset B) => √(Function.update p i _ j (a j)))
        (mem_univ (⟨i, mem_compl.mpr hi⟩ : (Uᶜ : Finset B)))]
    have h3 : ∀ j ∈ univ.erase (⟨i, mem_compl.mpr hi⟩ : (Uᶜ : Finset B)),
        √(Function.update p i (fun y => if y = z then 0 else p i y / η) j (a j)) =
          √(p j (a j)) := fun j hj => by
      rw [Function.update_of_ne fun h => (mem_erase.mp hj).1 (Subtype.ext h)]
    rw [prod_congr rfl h3, Function.update_self]
    split_ifs with h
    · simp
    · rw [h1 _ h]
      ring
  rw [atSite_one_sub_ket]
  ext x l
  rw [diagonal_mul, Matrix.smul_apply, encode, encode, of_apply, of_apply, mul_sum, smul_eq_mul,
    mul_sum]
  refine sum_congr rfl fun au _ => ?_
  by_cases hx : K.word l au.1 au.2 = x
  · have h3 : x i = au.1 ⟨i, mem_compl.mpr hi⟩ := by
      rw [← hx, word, split_apply_notMem hi]
    rw [if_pos hx, if_pos hx, h3, ← Complex.ofReal_mul, ← h2]
    split_ifs <;> simp
  · rw [if_neg hx, if_neg hx, mul_zero, mul_zero]

variable [DecidableEq R]

/-- The image of a message, Eq. (455). -/
theorem encode_mulVec_single (p : B → Fin q → ℝ) (l : R → Fin q) :
    K.encode p *ᵥ Pi.single l 1 = ∑ a : (Uᶜ : Finset B) → Fin q, ∑ u : D → ZMod q,
      (K.amp p a : ℂ) • Pi.single (K.word l a u) 1 := by
  funext x
  rw [mulVec_single_one, col_apply, encode, of_apply, Fintype.sum_prod_type, Finset.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact if_congr eq_comm rfl rfl

/-- Eq. (452) in the product basis. -/
theorem encode_average {p : B → Fin q → ℝ} (hp : ∀ i z, 0 ≤ p i z)
    (hU : ∀ i ∈ U, ∀ z, p i z = (q : ℝ)⁻¹) (l : Word R q) :
    ((q : ℂ) ^ (2 * Fintype.card B))⁻¹ • ∑ w : B → Fin q × Fin q,
        productOp (tileWeyl U w) * (K.encode p * wordState l * (K.encode p)ᴴ) *
          (productOp (tileWeyl U w))ᴴ =
      productOp fun i => diagonal fun z => (p i z : ℂ) := by
  have h1 : ∀ x : Word B q, (K.encode p * wordState l * (K.encode p)ᴴ) x x =
      K.encode p x l * star (K.encode p x l) := fun x => by
    rw [mul_apply, sum_eq_single l (fun l' _ hl => ?_) (by simp), conjTranspose_apply, wordState,
      mul_single_apply_same, mul_one]
    rw [wordState, mul_single_apply_of_ne _ _ _ _ _ hl, zero_mul]
  rw [average_tileWeyl, productOp_diagonal]
  congr 1
  funext x
  obtain ⟨⟨v, a⟩, rfl⟩ := (split U).surjective x
  simp only [h1, restrict_compl_split]
  rw [K.sum_encode_sq hp, prod_split U (fun i z => ((p i z : ℝ) : ℂ))]
  congr 1
  rw [prod_congr rfl fun i _ => by rw [hU i i.2]]
  simp

variable [DecidableEq S]

/-- The coordinates `(u, l, s)` of a code word are linear functions of the code word. Hence the
encoding `(u, l, s) ↦ gen (u, l, s)` can be computed reversibly with two linear maps. -/
theorem exists_left_inverse : ∃ L : Matrix (D ⊕ R ⊕ S) U (ZMod q), L * K.gen = 1 := by
  have h : ∀ c : D ⊕ R ⊕ S → ZMod q, (∀ i ∉ univ, c i = 0) → c ᵥ* K.genᵀ = 0 → c = 0 :=
    fun c _ h0 => by
      by_contra hc
      have h1 := K.far c hc
      rw [vecMul_transpose] at h0
      rw [h0, hammingNorm_zero] at h1
      exact Nat.not_lt_zero _ h1
  choose L hL using fun j => ClassicalLabels.exists_mulVec_eq K.genᵀ univ h (Pi.single j 1)
  refine ⟨of L, ?_⟩
  ext j i
  have h1 := hL j i (mem_univ i)
  rw [mulVec_transpose, Pi.single_apply] at h1
  rw [one_apply, if_congr eq_comm rfl rfl, ← h1]
  rfl

/-- The free digits, the message and the syndrome fit in the uniform sites. -/
theorem card_le (K : TileCode U D R S q k) (hq : 2 ≤ q) :
    Fintype.card D + (Fintype.card R + Fintype.card S) ≤ #U := by
  have h1 : Function.Injective fun y : D ⊕ R ⊕ S → ZMod q => K.gen *ᵥ y := fun y y' h => by
    by_contra hne
    have h1 := K.far _ (sub_ne_zero.mpr hne)
    rw [mulVec_sub, sub_eq_zero.mpr h, hammingNorm_zero] at h1
    exact Nat.not_lt_zero _ h1
  have h2 := Fintype.card_le_of_injective _ h1
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_sum, Fintype.card_coe] at h2
  exact (Nat.pow_le_pow_iff_right hq).mp h2

/-- The counting conditions for a random code. -/
theorem nonempty_of_card
    (h1 : ((Fintype.card (Uᶜ : Finset B) + 1) * q) ^ k < 2 ^ Fintype.card S)
    (h2 : 2 * ((#U + 1) * q) ^ k < 2 ^ Fintype.card D)
    (h3 : 2 * (q ^ (Fintype.card D + (Fintype.card R + Fintype.card S)) * ((#U + 1) * q) ^ k) <
      2 ^ #U) : Nonempty (TileCode U D R S q k) := by
  obtain ⟨H, hH⟩ := exists_check (X := (Uᶜ : Finset B)) (S := S) h1
  obtain ⟨G, hG, hG'⟩ := exists_gen (X := U) (D := D) (Y := R ⊕ S) (q := q) (k := k)
    (by simpa using h2) (by simpa using h3)
  exact ⟨⟨G, H, hG, hG', hH⟩⟩

end TileCode

/-- Codes for Lemma 29 exist if `k log (N + 1)` and the number of message digits are at most `c` times
the number of uniform sites. The proof gives `c = (log 2)³ / (12 (log q)²)`. -/
theorem exists_tileCode (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ c : ℝ, 0 < c ∧
    ∀ {B R : Type*} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] (U : Finset B) (k : ℕ),
      1 ≤ k → k * Real.log (Fintype.card B + 1) ≤ c * #U → (Fintype.card R : ℝ) ≤ c * #U →
      ∃ d s : ℕ, Nonempty (TileCode U (Fin d) R (Fin s) q k) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hLq : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos hq'
  have hLq0 : 0 < Real.log q := hL2.trans_le hLq
  refine ⟨Real.log 2 ^ 3 / (12 * Real.log q ^ 2), by positivity, ?_⟩
  intro B R _ _ _ _ U k hk h1 h2
  set c := Real.log 2 ^ 3 / (12 * Real.log q ^ 2) with hc
  have hc0 : 0 < c := by positivity
  rcases isEmpty_or_nonempty B with hB | hB
  · -- there is nothing to encode
    have hU : U = ∅ := eq_empty_of_isEmpty U
    have hR : IsEmpty R := by
      rw [hU, card_empty, Nat.cast_zero, mul_zero] at h2
      exact Fintype.card_eq_zero_iff.mp (by exact_mod_cast le_antisymm h2 (Nat.cast_nonneg _))
    subst hU
    exact ⟨0, 0, ⟨⟨0, 0, fun y hy => absurd (Subsingleton.elim y 0) hy,
      fun y hy => absurd (Subsingleton.elim y 0) hy, fun y hy => absurd (Subsingleton.elim y 0) hy⟩⟩⟩
  set N := Fintype.card B with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  set X : ℕ := ((N + 1) * q) ^ k with hX
  have hX0 : X ≠ 0 := by positivity
  set s : ℕ := Nat.log 2 X + 1 with hs
  have hXs : X < 2 ^ s := Nat.lt_pow_succ_log_self one_lt_two X
  have hUX : ((#U + 1) * q) ^ k ≤ X := by
    rw [hX]
    gcongr
    exact card_le_univ U
  have hUX' : ((Fintype.card (Uᶜ : Finset B) + 1) * q) ^ k ≤ X := by
    rw [hX, Fintype.card_coe]
    gcongr
    exact card_le_univ _
  -- `s` syndrome digits and `s + 1` free digits are enough
  refine ⟨s + 1, s, TileCode.nonempty_of_card ?_ ?_ ?_⟩
  · simpa using hUX'.trans_lt hXs
  · rw [Fintype.card_fin, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (hUX.trans_lt hXs) two_pos
  rw [Fintype.card_fin, Fintype.card_fin]
  set r := Fintype.card R with hr
  -- the rate of the larger code
  have hrate : q ^ (3 * s + 2 + r) ≤ 2 ^ #U := by
    have hx : Real.log 2 ≤ k * Real.log (N + 1) := by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : Real.log 2 ≤ Real.log (N + 1) := Real.log_le_log two_pos (by linarith)
      nlinarith
    have hkx : k * Real.log 2 ≤ k * Real.log (N + 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) (Nat.cast_nonneg k)
    set x := k * Real.log (N + 1) with hxdef
    have hsl : (Nat.log 2 X : ℝ) * Real.log 2 ≤ x + k * Real.log q := by
      have h3 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hX0)
      refine h3.trans_eq ?_
      rw [hX]
      push_cast
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)]
      ring
    have hs' : (s : ℝ) = Nat.log 2 X + 1 := by rw [hs]; push_cast; rfl
    have hkey : ((3 * s + 2 + r : ℕ) : ℝ) * Real.log q ≤ #U * Real.log 2 := by
      push_cast
      rw [hs']
      have hx0 : 0 ≤ x := hL2.le.trans hx
      have a1 : (Nat.log 2 X : ℝ) * Real.log 2 * Real.log 2 ≤ 2 * (c * #U) * Real.log q := by
        have b1 := mul_le_mul_of_nonneg_right hsl hL2.le
        have b2 := mul_le_mul_of_nonneg_right hkx hLq0.le
        have b3 := mul_le_mul_of_nonneg_left hLq hx0
        have b4 := mul_le_mul_of_nonneg_right h1 hLq0.le
        linarith
      have a2 : Real.log 2 * Real.log 2 ≤ c * #U * Real.log q :=
        mul_le_mul (hx.trans h1) hLq hL2.le (hx0.trans h1)
      have a3 : (r : ℝ) * (Real.log 2 * Real.log 2) ≤ c * #U * Real.log q :=
        mul_le_mul h2 ((mul_le_of_le_one_left hL2.le hL2').trans hLq) (by positivity)
          (hx0.trans h1)
      have e : c * (12 * Real.log q ^ 2) = Real.log 2 ^ 3 := by rw [hc]; field_simp
      refine le_of_mul_le_mul_right (a := Real.log 2 * Real.log 2) ?_ (by positivity)
      calc (3 * ((Nat.log 2 X : ℝ) + 1) + 2 + r) * Real.log q * (Real.log 2 * Real.log 2)
          = (3 * ((Nat.log 2 X : ℝ) * Real.log 2 * Real.log 2) + 5 * (Real.log 2 * Real.log 2) +
              r * (Real.log 2 * Real.log 2)) * Real.log q := by ring
        _ ≤ (12 * (c * #U) * Real.log q) * Real.log q := by
            refine mul_le_mul_of_nonneg_right ?_ hLq0.le
            linarith
        _ = c * (12 * Real.log q ^ 2) * #U := by ring
        _ = #U * Real.log 2 * (Real.log 2 * Real.log 2) := by rw [e]; ring
    by_contra hlt
    rw [not_le] at hlt
    have h3 : ((2 : ℝ) ^ #U) < (q : ℝ) ^ (3 * s + 2 + r) := by exact_mod_cast hlt
    have h4 := Real.log_lt_log (by positivity) h3
    rw [Real.log_pow, Real.log_pow] at h4
    exact h4.not_ge hkey
  calc 2 * (q ^ (s + 1 + (r + s)) * ((#U + 1) * q) ^ k)
      < 2 * (q ^ (s + 1 + (r + s)) * 2 ^ s) := by
        have := hUX.trans_lt hXs
        gcongr
    _ = q ^ (s + 1 + (r + s)) * 2 ^ (s + 1) := by ring
    _ ≤ q ^ (s + 1 + (r + s)) * q ^ (s + 1) := by gcongr
    _ = q ^ (3 * s + 2 + r) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ #U := hrate

/-! ### General one-site densities -/

section General
variable {B D R S : Type*} {U : Finset B} {q k : ℕ} {τ V : B → Matrix (Fin q) (Fin q) ℂ}
  {p : B → Fin q → ℝ}

/-- The one-site densities `τ i = V i diag(p i) (V i)†`, with probabilities `p i` that are uniform
on `U`. -/
structure SiteBasis (U : Finset B) (τ V : B → Matrix (Fin q) (Fin q) ℂ) (p : B → Fin q → ℝ) :
    Prop where
  mem_unitary : ∀ i, V i ∈ unitary (Matrix (Fin q) (Fin q) ℂ)
  nonneg : ∀ i z, 0 ≤ p i z
  sum_eq_one : ∀ i, ∑ z, p i z = 1
  uniform : ∀ i ∈ U, ∀ z, p i z = (q : ℝ)⁻¹
  eq : ∀ i, τ i = V i * diagonal (fun z => (p i z : ℂ)) * (V i)ᴴ

theorem exists_siteBasis (hpos : ∀ i, (τ i).PosSemidef) (htr : ∀ i, trace (τ i) = 1)
    (hU : ∀ i ∈ U, τ i = (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ)) :
    ∃ V p, SiteBasis U τ V p := by
  have hspec : ∀ i, τ i = (hpos i).isHermitian.eigenvectorUnitary *
      diagonal (fun z => ((hpos i).isHermitian.eigenvalues z : ℂ)) *
      ((hpos i).isHermitian.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)ᴴ := fun i => by
    have h := (hpos i).isHermitian.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h
  refine ⟨fun i => (hpos i).isHermitian.eigenvectorUnitary,
    fun i => (hpos i).isHermitian.eigenvalues, ⟨fun i => Subtype.prop _,
      fun i z => (hpos i).eigenvalues_nonneg z, fun i => ?_, fun i hi z => ?_, hspec⟩⟩
  · have h := congrArg Complex.re (hpos i).isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at h
    simpa using h.symm
  · -- the eigenvalues of a multiple of the identity
    have h : ∀ v : Fin q → ℂ, vnorm v = 1 → quad (τ i) v = (q : ℝ)⁻¹ := fun v hv => by
      rw [hU i hi, show (q : ℂ)⁻¹ = (((q : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, quad_real_smul,
        quad_one, hv, one_pow, mul_one]
    rw [← quad_eigvec (hpos i).isHermitian z, h _ (vnorm_eigvec _ z)]

theorem SiteBasis.trace_eq_one (h : SiteBasis U τ V p) (i : B) : trace (τ i) = 1 := by
  rw [h.eq, trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem (h.mem_unitary i), Matrix.one_mul, trace_diagonal]
  exact_mod_cast h.sum_eq_one i

variable [DecidableEq B]

/-- The one-site densities for the conditional law of the wrong letters at a site `i` off `U`. -/
theorem SiteBasis.condition (h : SiteBasis U τ V p) {i : B} (hi : i ∉ U) (z : Fin q) {η : ℝ}
    (hη : ∑ y with y ≠ z, p i y = η) (hη0 : 0 < η) {p' : B → Fin q → ℝ}
    (hp' : p' = Function.update p i fun y => if y = z then 0 else p i y / η) :
    SiteBasis U (fun j => V j * diagonal (fun y => (p' j y : ℂ)) * (V j)ᴴ) V p' where
  mem_unitary := h.mem_unitary
  nonneg j y := by
    by_cases hj : j = i
    · subst hj
      rw [hp', Function.update_self]
      split_ifs
      exacts [le_rfl, div_nonneg (h.nonneg j y) hη0.le]
    · rw [hp', Function.update_of_ne hj]
      exact h.nonneg j y
  sum_eq_one j := by
    by_cases hj : j = i
    · subst hj
      rw [hp', Function.update_self, ← div_self hη0.ne']
      nth_rw 2 [← hη]
      rw [sum_filter, sum_div]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y = z <;> simp [hy]
    · rw [hp', Function.update_of_ne hj]
      exact h.sum_eq_one j
  uniform j hj y := by
    rw [hp', Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    exact h.uniform j hj y
  eq _ := rfl

/-- The one-site unitaries of the random encodings. They are the Weyl matrices on `U` and the
phases off `U`, in the eigenbases `V i` of the one-site densities. -/
def tileUnitary (U : Finset B) (V : B → Matrix (Fin q) (Fin q) ℂ) (w : B → Fin q × Fin q) (i : B) :
    Matrix (Fin q) (Fin q) ℂ := V i * tileWeyl U w i * (V i)ᴴ

theorem SiteBasis.tileUnitary_mem (h : SiteBasis U τ V p) (w : B → Fin q × Fin q) (i : B) :
    tileUnitary U V w i ∈ unitary (Matrix (Fin q) (Fin q) ℂ) :=
  mul_mem (mul_mem (h.mem_unitary i) (tileWeyl_mem_unitary U w i))
    (Unitary.star_mem (h.mem_unitary i))

theorem SiteBasis.tileUnitary_mul (h : SiteBasis U τ V p) (w : B → Fin q × Fin q) (i : B) :
    tileUnitary U V w i * V i = V i * tileWeyl U w i := by
  rw [tileUnitary, Matrix.mul_assoc, ← star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem (h.mem_unitary i), Matrix.mul_one]

theorem SiteBasis.commute_tileUnitary (h : SiteBasis U τ V p) (w : B → Fin q × Fin q) (i : B) :
    Commute (tileUnitary U V w i) (τ i) := by
  have h1 := (commute_tileWeyl (U := U) w i (d := fun z => (p i z : ℂ)) (c := (q : ℂ)⁻¹)
    fun hi z => by simp [h.uniform i hi]).eq
  have h2 : (V i)ᴴ * V i = 1 := Unitary.star_mul_self_of_mem (h.mem_unitary i)
  calc tileUnitary U V w i * τ i
      = tileUnitary U V w i * V i * diagonal (fun z => (p i z : ℂ)) * (V i)ᴴ := by
        rw [h.eq i]; simp only [Matrix.mul_assoc]
    _ = V i * diagonal (fun z => (p i z : ℂ)) * ((V i)ᴴ * V i) * tileWeyl U w i * (V i)ᴴ := by
        rw [h.tileUnitary_mul, h2, Matrix.mul_one, Matrix.mul_assoc (V i), h1]
        simp only [Matrix.mul_assoc]
    _ = τ i * tileUnitary U V w i := by
        rw [h.eq i, tileUnitary]; simp only [Matrix.mul_assoc]

namespace TileCode
open QuantumCode
variable [Fintype B] [Fintype D] [Fintype R] [Fintype S] [DecidableEq D] [NeZero q]
  (K : TileCode U D R S q k)

/-- The isometry of Lemma 29: the map of Eq. (455) in the eigenbases of the one-site densities. -/
def isometry (V : B → Matrix (Fin q) (Fin q) ℂ) (p : B → Fin q → ℝ) :
    Matrix (Word B q) (Word R q) ℂ := productOp V * K.encode p

/-- Eq. (451) for general one-site densities. -/
theorem compresses (h : SiteBasis U τ V p) : Compresses k τ (K.isometry V p) := by
  have h1 : Compresses k (fun i => diagonal fun z => (p i z : ℂ)) (K.encode p) :=
    fun Z hZ W hW => K.encode_test h.nonneg h.uniform hZ hW
  rw [show τ = fun i => V i * diagonal (fun z => (p i z : ℂ)) * (V i)ᴴ from funext h.eq]
  exact h1.unitary_mul h.mem_unitary

/-- Eq. (451) for every encoding in the ensemble. -/
theorem compresses_tileUnitary (h : SiteBasis U τ V p) (w : B → Fin q × Fin q) :
    Compresses k τ (productOp (tileUnitary U V w) * K.isometry V p) :=
  (K.compresses h).commute_mul (h.tileUnitary_mem w) (h.commute_tileUnitary w)

theorem tileUnitary_mul_isometry (h : SiteBasis U τ V p) (w : B → Fin q × Fin q)
    (p' : B → Fin q → ℝ) : productOp (tileUnitary U V w) * K.isometry V p' =
      productOp V * (productOp (tileWeyl U w) * K.encode p') := by
  rw [isometry, ← Matrix.mul_assoc, ← Matrix.mul_assoc, productOp_mul, productOp_mul]
  exact congrArg (· * _) (congrArg productOp (funext fun i => h.tileUnitary_mul w i))

/-- The projection of an encoding onto the wrong letters at a site off `U`. The right letter is the
eigenvector `z` of the density at `i`, and `η` is the probability of the other eigenvectors. The
result is `√η` times an encoding of the same form, for the conditional law of the wrong letters. By
`SiteBasis.condition` this encoding is an isometry if `η > 0`. -/
theorem wrong_letter_isometry (h : SiteBasis U τ V p) (w : B → Fin q × Fin q) {i : B} (hi : i ∉ U)
    (z : Fin q) {η : ℝ} (hη : ∑ y with y ≠ z, p i y = η) :
    atSite i (1 - ket (V i *ᵥ Pi.single z 1)) * (productOp (tileUnitary U V w) * K.isometry V p) =
      ((√η : ℝ) : ℂ) • (productOp (tileUnitary U V w) *
        K.isometry V (Function.update p i fun y => if y = z then 0 else p i y / η)) := by
  have h1 : (V i)ᴴ * V i = 1 := Unitary.star_mul_self_of_mem (h.mem_unitary i)
  -- the phases commute with the projection
  have h2 : (1 - ket (V i *ᵥ Pi.single z 1)) * (V i * tileWeyl U w i) =
      V i * tileWeyl U w i * (1 - ket (Pi.single z (1 : ℂ))) := by
    have h3 : ket (Pi.single z (1 : ℂ)) * siteClock (w i).2 =
        siteClock (w i).2 * ket (Pi.single z (1 : ℂ)) := by
      ext a b
      rw [siteClock, mul_diagonal, diagonal_mul, ket, vecMulVec_apply, Pi.star_apply]
      by_cases hab : a = b
      · subst hab; ring
      · by_cases ha : a = z
        · subst ha; simp [Pi.single_eq_of_ne (Ne.symm hab)]
        · simp [Pi.single_eq_of_ne ha]
    rw [← mul_ket_mul, tileWeyl, if_neg hi, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one]
    congr 1
    calc V i * ket (Pi.single z 1) * (V i)ᴴ * (V i * siteClock (w i).2)
        = V i * (ket (Pi.single z 1) * ((V i)ᴴ * V i) * siteClock (w i).2) := by
          simp only [Matrix.mul_assoc]
      _ = V i * siteClock (w i).2 * ket (Pi.single z 1) := by
          rw [h1, Matrix.mul_one, h3, Matrix.mul_assoc]
  have h4 : atSite i (1 - ket (V i *ᵥ Pi.single z 1)) * productOp (fun j => V j * tileWeyl U w j) =
      productOp (fun j => V j * tileWeyl U w j) * atSite i (1 - ket (Pi.single z (1 : ℂ))) := by
    rw [atSite, atSite, productOp_mul, productOp_mul]
    refine congrArg productOp (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self, h2]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, Matrix.one_mul, Matrix.mul_one]
  rw [K.tileUnitary_mul_isometry h, K.tileUnitary_mul_isometry h, ← Matrix.mul_assoc (productOp V),
    ← Matrix.mul_assoc (productOp V), productOp_mul, ← Matrix.mul_assoc, h4, Matrix.mul_assoc,
    K.wrong_letter_encode h.nonneg hi z hη, Matrix.mul_smul]

variable [DecidableEq R]

/-- Eq. (452) for general one-site densities: the average over the encodings of a message `l`. -/
theorem average_isometry (h : SiteBasis U τ V p) (l : Word R q) :
    ((q : ℂ) ^ (2 * Fintype.card B))⁻¹ • ∑ w : B → Fin q × Fin q,
        (productOp (tileUnitary U V w) * K.isometry V p) * wordState l *
          (productOp (tileUnitary U V w) * K.isometry V p)ᴴ = productOp τ := by
  have h2 : ∀ w, (productOp (tileUnitary U V w) * K.isometry V p) * wordState l *
      (productOp (tileUnitary U V w) * K.isometry V p)ᴴ =
      productOp V * (productOp (tileWeyl U w) * (K.encode p * wordState l * (K.encode p)ᴴ) *
        (productOp (tileWeyl U w))ᴴ) * (productOp V)ᴴ := fun w => by
    rw [K.tileUnitary_mul_isometry h, conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [h2]
  rw [← sum_mul, ← mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul,
    K.encode_average h.nonneg h.uniform l, productOp_conjTranspose, productOp_mul, productOp_mul]
  exact congrArg productOp (funext fun i => (h.eq i).symm)

end TileCode
end General

/-! ### Lemma 29 -/

/-- **Lemma 29 (quantum compression).** There is `c > 0` that depends only on `q` with the following
property. Let `τ i` be one-site densities on a tile `B` that are maximally mixed on the sites `U`. If
`k ≥ 1`, `k log (|B| + 1) ≤ c |U|` and `r ≤ c |U|`, there are an isometry `J` of `r` message digits
into the tile and a finite law `w` of unitaries `T j`, such that
* each `T j` is a tensor product of one-site unitaries that commute with the densities,
* Eq. (451): `J_j† W J_j = Tr(τ W)` for `J_j = J` and for `J_j = T_j J`, if `W` is a test of at most
  `k` sites,
* Eq. (452): the average of `J_j |l⟩⟨l| J_j†` is `τ` for every computational message `l`,
* wrong letters: if `⟨e|τ i|e⟩ ≥ 1 - η` for a letter `e` at a site `i`, the component of `J_j v`
  with a wrong letter at `i` has weight at most `η`, for every unit message vector `v`.

The first clause of the conclusion records the explicit form of `J` and `T`. The isometry is
`TileCode.isometry`, the map of Eq. (455) for a code over `ℤ/q`. -/
theorem quantum_compression (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ c : ℝ, 0 < c ∧
    ∀ {B : Type*} [Fintype B] [DecidableEq B] (U : Finset B) (τ : B → Matrix (Fin q) (Fin q) ℂ),
      (∀ i, (τ i).PosSemidef) → (∀ i, trace (τ i) = 1) →
      (∀ i ∈ U, τ i = (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ)) →
      ∀ k r : ℕ, 1 ≤ k → k * Real.log (Fintype.card B + 1) ≤ c * #U → (r : ℝ) ≤ c * #U →
      ∃ (J : Matrix (Word B q) (Word (Fin r) q) ℂ) (w : (B → Fin q × Fin q) → ℝ)
        (T : (B → Fin q × Fin q) → B → Matrix (Fin q) (Fin q) ℂ),
        (∃ (d s : ℕ) (K : TileCode U (Fin d) (Fin r) (Fin s) q k)
          (V : B → Matrix (Fin q) (Fin q) ℂ) (p : B → Fin q → ℝ), SiteBasis U τ V p ∧
          J = K.isometry V p ∧ T = tileUnitary U V) ∧
        Jᴴ * J = 1 ∧ Compresses k τ J ∧
        (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
        (∀ j i, T j i ∈ unitary (Matrix (Fin q) (Fin q) ℂ) ∧ Commute (T j i) (τ i)) ∧
        (∀ j, Compresses k τ (productOp (T j) * J)) ∧
        (∀ l : Word (Fin r) q, ∑ j, (w j : ℂ) • ((productOp (T j) * J) * wordState l *
          (productOp (T j) * J)ᴴ) = productOp τ) ∧
        ∀ j (i : B) (e : Fin q → ℂ) (η : ℝ), vnorm e = 1 → 1 - η ≤ quad (τ i) e →
          ∀ v : Word (Fin r) q → ℂ, vnorm v = 1 →
            vnorm (atSite i (1 - ket e) *ᵥ ((productOp (T j) * J) *ᵥ v)) ^ 2 ≤ η := by
  obtain ⟨c, hc, h⟩ := exists_tileCode q hq
  refine ⟨c, hc, fun {B} _ _ U τ hpos htr hU k r hk h1 h2 => ?_⟩
  obtain ⟨d, s, ⟨K⟩⟩ := h (R := Fin r) U k hk h1 (by simpa using h2)
  obtain ⟨V, p, hb⟩ := exists_siteBasis hpos htr hU
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  refine ⟨K.isometry V p, fun _ => ((q : ℝ) ^ (2 * Fintype.card B))⁻¹, tileUnitary U V,
    ⟨d, s, K, V, p, hb, rfl, rfl⟩, (K.compresses hb).isometry htr, K.compresses hb,
    fun _ => by positivity, ?_, fun j i => ⟨hb.tileUnitary_mem j i, hb.commute_tileUnitary j i⟩,
    K.compresses_tileUnitary hb, fun l => ?_, fun j i e η he hη v hv => ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card (B → Fin q × Fin q) : ℝ) = (q : ℝ) ^ (2 * Fintype.card B) := by
      simp [pow_mul, sq]
    rw [this, mul_inv_cancel₀ (pow_ne_zero _ hq0)]
  · rw [← smul_sum]
    push_cast
    exact K.average_isometry hb l
  · rw [(K.compresses_tileUnitary hb j).wrong_letter hk htr i he v, hv]
    linarith

end GibbsDepth
