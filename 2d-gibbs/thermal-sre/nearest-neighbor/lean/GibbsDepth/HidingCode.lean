import GibbsDepth.LocalStability
import GibbsDepth.QuantumCode
import GibbsDepth.ScaleForm

/-!
# Hiding codes, and tensor products over tiles

This file replaces Lemma 29 and the columns (461)-(464) of the paper by a simpler code. A tile stores a
message `L` in a vector that looks like a prescribed product density `ξ L` to every operator on at most
`k` sites. This is the predicate `Hides` of `ScaleForm.lean`.

**Hiding codes.** `exists_hiding_code`: if `ξ L x` is within `ε` of `1 / q` on the storage sites `U`, and
if `k log (|Λ| + 1) + log |M| ≤ c₀ |U|`, there is a finite ensemble of codes with error
`(C₀ |U| ε) ^ (k + 1)`. The average of the projector on the vector of `L` is exactly `⨂ ξ L x`.

* `HidingCode.Strings`: strings `g s L` over `ℤ/q` for a seed `s` and a message `L`. Any `K` coordinates
  are uniform and independent for a random seed, and different pairs `(s, L)` give strings that differ on
  more than `K` sites of `U`. `HidingCode.exists_strings` takes a random linear code.
* `HidingCode.hides_code`: the superposition of the words `g s L + r` over the seeds, with a one-site
  matrix at every site off `U`, is an exact code for densities that are maximally mixed on `U`. The
  matrices have unit columns, see `HidingCode.exists_unit_columns`.
* `HidingCode.hides_perturb`: the factors `√(q ξ L x)` on `U` give the density `ξ L`. A test is expanded
  in the differences of `(√(q ξ L x))† √(q ξ L' x)` from the identity. All terms with at most `2k` sites
  are exact, and the others have at least `k + 1` small factors.
* `HidingCode.sum_ket_superpose`: the average over phases and shifts.

**Tiles.** Let `π : Λ → 𝓑` assign a tile to every site.

* `fiberVec π v` and `fiberOp π ρ` are the tensor products of vectors and of operators on the tiles
  `{x // π x = b}`. `hides_fiberVec` glues codes on the tiles, and `exists_hiding_code_tiles` is the
  existence theorem for several tiles.
* `fiberOpOn π A ρ` is the product over the tiles in `A` only. `fiberOp_eq_mul` splits off these tiles.
  `fiberVecOn` and `fiberOpSub` are the products over the tiles in `A` on the sites `tileSites π A`.
* `blockGen` and `blockGenOn` glue the generators of the labels of Lemma 28.

The calculus is proved once in `HidingCode.glueVec`, `HidingCode.glueOp` for an arbitrary partition
`(Σ b, X b) ≃ V` of the sites.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Elementary properties of `Hides` -/

section HidesBasic
variable {V M : Type*} [Fintype V] [DecidableEq V] [DecidableEq M] {q k : ℕ} {δ δ' : ℝ}
  {ξ : M → V → Matrix (Fin q) (Fin q) ℂ} {v : M → Word V q → ℂ}

theorem Hides.mono (h : Hides k δ ξ v) (hδ : δ ≤ δ') : Hides k δ' ξ v := fun T hT W hW L L' =>
  (h T hT W hW L L').trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))

theorem Hides.mono_sites {k' : ℕ} (h : Hides k δ ξ v) (hk : k' ≤ k) : Hides k' δ ξ v :=
  fun T hT W hW L L' => h T (hT.trans hk) W hW L L'

/-- Some of the messages, with new names. -/
theorem Hides.comp_injective {M' : Type*} [DecidableEq M'] (h : Hides k δ ξ v) {f : M' → M}
    (hf : Function.Injective f) : Hides k δ (fun L => ξ (f L)) fun L => v (f L) :=
  fun T hT W hW L L' => by
    have h1 := h T hT W hW (f L) (f L')
    rwa [if_congr hf.eq_iff rfl rfl] at h1

/-- The vectors are almost normalized. -/
theorem Hides.abs_vnorm_sq_sub_one_le [NeZero q] (h : Hides k δ ξ v) (hξ : ∀ L x, trace (ξ L x) = 1)
    (L : M) : |vnorm (v L) ^ 2 - 1| ≤ δ := by
  have h1 := h ∅ (by simp) 1 (SupportedOn.one ∅) L L
  rw [if_pos rfl, one_mulVec, Matrix.mul_one, star_dotProduct_self, QuantumCode.trace_productOp,
    prod_congr rfl fun x _ => hξ L x, prod_const_one, CStarRing.norm_one, mul_one] at h1
  rwa [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_one]

end HidesBasic

namespace HidingCode

/-! ### Product densities -/

section Density

/-- The expectation of an operator in a density is bounded by its norm. -/
theorem norm_trace_density_mul_le {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (h : ρ.PosSemidef) (htr : trace ρ = 1) (W : Matrix n n ℂ) : ‖trace (ρ * W)‖ ≤ ‖W‖ := by
  have h1 := CkgGap.norm_trace_mul_le_opNorm_mul_trNorm W ρ
  rwa [CkgGap.trNorm_of_posSemidef h, htr, Complex.one_re, mul_one, trace_mul_comm] at h1

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem productOp_posSemidef {ξ : V → Matrix (Fin q) (Fin q) ℂ} (h : ∀ x, (ξ x).PosSemidef) :
    (productOp ξ).PosSemidef := by
  have h1 : productOp ξ = (productOp fun x => CkgGap.hermFn (h x).1 Real.sqrt)ᴴ *
      productOp fun x => CkgGap.hermFn (h x).1 Real.sqrt := by
    rw [productOp_conjTranspose, productOp_mul]
    refine congrArg productOp (funext fun x => ?_)
    rw [(CkgGap.hermFn_isHermitian (h x).1 _).eq, CkgGap.hermFn_sqrt_sq (h x)]
  rw [h1]
  exact posSemidef_conjTranspose_mul_self _

theorem norm_trace_productOp_mul_le {ξ : V → Matrix (Fin q) (Fin q) ℂ}
    (h : ∀ x, (ξ x).PosSemidef ∧ trace (ξ x) = 1) (W : Op V q) :
    ‖trace (productOp ξ * W)‖ ≤ ‖W‖ :=
  norm_trace_density_mul_le (productOp_posSemidef fun x => (h x).1)
    (by rw [QuantumCode.trace_productOp, prod_congr rfl fun x _ => (h x).2, prod_const_one]) W

end Density

/-! ### Strings -/

/-- Strings `g s L` over `ℤ/q` for a seed `s` and a message `L`, in place of the nested codes (453).
* `uniform`: for every message, every shift `r` and a uniform seed, the coordinates of `g s L + r` on any
  `K` sites are uniform and independent.
* `far`: two different pairs of a seed and a message give strings that differ on more than `K` sites of
  the storage set `U`. -/
structure Strings {Λ S M : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype S] {q : ℕ} [NeZero q]
    (U : Finset Λ) (K : ℕ) (g : S → M → Λ → ZMod q) : Prop where
  uniform : ∀ (L : M) (T : Finset Λ), #T ≤ K → ∀ F : (Λ → ZMod q) → ℂ,
    (∀ v v' : Λ → ZMod q, (∀ x ∈ T, v x = v' x) → F v = F v') → ∀ r : Λ → ZMod q,
      (Fintype.card S : ℂ)⁻¹ * ∑ s, F (g s L + r) = ((q : ℂ) ^ Fintype.card Λ)⁻¹ * ∑ v, F v
  far : ∀ (s s' : S) (L L' : M) (T : Finset Λ), #T ≤ K →
    (∀ x ∈ U, x ∉ T → g s L x = g s' L' x) → s = s' ∧ L = L'

section Strings
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q K : ℕ} [NeZero q]

open ClassicalLabels in
/-- The union bound (454), for a random generator matrix with seed digits `D` and message digits `Y`. All
its nonzero words have weight more than `K` on `U`, and any `K` rows of its seed part are independent. -/
theorem exists_gen {D Y : Type*} [Fintype D] [Fintype Y] [DecidableEq D] [DecidableEq Y] (U : Finset Λ)
    (h1 : 2 * ((Fintype.card Λ + 1) * q) ^ K < 2 ^ Fintype.card D)
    (h2 : 2 * (q ^ (Fintype.card D + Fintype.card Y) * ((Fintype.card Λ + 1) * q) ^ K) < 2 ^ #U) :
    ∃ G : Matrix Λ (D ⊕ Y) (ZMod q), (∀ y, y ≠ 0 → K < #{x ∈ U | (G *ᵥ y) x ≠ 0}) ∧
      ∀ c, c ≠ 0 → hammingNorm c ≤ K → c ᵥ* G.submatrix id Sum.inl ≠ 0 := by
  have hlow := card_hammingNorm_le (I := Λ) (D := ZMod q) K
  rw [ZMod.card] at hlow
  -- low words of the larger code
  let S₁ : Finset ((D ⊕ Y → ZMod q) × (Λ → ZMod q)) :=
    ({y | y ≠ 0} : Finset (D ⊕ Y → ZMod q)) ×ˢ ({w | hammingNorm w ≤ K} : Finset (Λ → ZMod q))
  let bad₁ : (D ⊕ Y → ZMod q) × (Λ → ZMod q) → Finset (Matrix Λ (D ⊕ Y) (ZMod q)) := fun p =>
    {G | ∀ i ∈ U, (G *ᵥ p.1) i = p.2 i}
  have hb₁ := mul_card_biUnion_lt (S := S₁) (bad := bad₁) (K := 2 ^ #U) (a := 2)
    (fun p hp => two_pow_mul_card_le (mem_filter.mp (mem_product.mp hp).1).2 U p.2) (by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) h2
      rw [card_product]
      refine Nat.mul_le_mul ((card_le_univ _).trans_eq ?_) hlow
      rw [Fintype.card_fun, ZMod.card, Fintype.card_sum])
  -- low words of the dual of the smaller code
  let S₂ : Finset (Λ → ZMod q) := {c | c ≠ 0 ∧ hammingNorm c ≤ K}
  let bad₂ : (Λ → ZMod q) → Finset (Matrix Λ (D ⊕ Y) (ZMod q)) := fun c =>
    {G | ∀ j ∈ univ.map Function.Embedding.inl, (Gᵀ *ᵥ c) j = (0 : D ⊕ Y → ZMod q) j}
  have hb₂ := mul_card_biUnion_lt (S := S₂) (bad := bad₂) (K := 2 ^ Fintype.card D) (a := 2)
    (fun c hc => by
      have h := two_pow_mul_card_le (mem_filter.mp hc).2.1
        ((univ : Finset D).map (Function.Embedding.inl : D ↪ D ⊕ Y)) (0 : D ⊕ Y → ZMod q)
      rw [card_map, card_univ] at h
      have e : Fintype.card (Matrix (D ⊕ Y) Λ (ZMod q)) = Fintype.card (Matrix Λ (D ⊕ Y) (ZMod q)) :=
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
    refine hG.1 (mem_biUnion.mpr ⟨(y, fun x => if x ∈ U then (G *ᵥ y) x else 0), ?_, ?_⟩)
    · have h3 : hammingNorm (fun x => if x ∈ U then (G *ᵥ y) x else 0) =
          #{x ∈ U | (G *ᵥ y) x ≠ 0} := by
        refine congrArg card (Finset.ext fun x => ?_)
        by_cases hx : x ∈ U <;> simp [hx]
      simp only [S₁, mem_product, mem_filter, mem_univ, true_and, h3]
      exact ⟨hy, not_lt.mp hk⟩
    · simp only [bad₁, mem_filter, mem_univ, true_and]
      exact fun i hi => (if_pos hi).symm
  · simp [S₂, hc, hk]
  · simp only [bad₂, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.inl_apply,
      forall_exists_index, forall_apply_eq_imp_iff, mulVec_transpose]
    exact fun j => congrFun h0 j

/-- The words of a good generator matrix are good strings. -/
theorem strings_of_gen {D Y M : Type*} [Fintype D] [Fintype Y] [DecidableEq D] [DecidableEq Y]
    {U : Finset Λ} {G : Matrix Λ (D ⊕ Y) (ZMod q)}
    (h1 : ∀ y, y ≠ 0 → K < #{x ∈ U | (G *ᵥ y) x ≠ 0})
    (h2 : ∀ c, c ≠ 0 → hammingNorm c ≤ K → c ᵥ* G.submatrix id Sum.inl ≠ 0)
    {enc : M → Y → ZMod q} (henc : Function.Injective enc) :
    Strings U K fun (s : D → ZMod q) L => G *ᵥ Sum.elim s (enc L) where
  uniform L T hT F hF r := by
    let φ : (D → ZMod q) →+ Λ → ZMod q :=
      ⟨⟨fun s => G.submatrix id Sum.inl *ᵥ s, mulVec_zero _⟩, fun s s' => mulVec_add _ _ _⟩
    have hφ : ∀ y : Λ → ZMod q, ∃ s, ∀ x ∈ T, φ s x = y x := fun y => by
      refine ClassicalLabels.exists_mulVec_eq _ T (fun c hc h0 => ?_) y
      by_contra hne
      refine h2 c hne ((card_le_card fun x hx => ?_).trans hT) h0
      by_contra hxT
      exact (mem_filter.mp hx).2 (hc x hxT)
    have hg : ∀ s : D → ZMod q, G *ᵥ Sum.elim s (enc L) + r =
        φ s + (G *ᵥ Sum.elim (0 : D → ZMod q) (enc L) + r) := fun s => by
        have h3 : Sum.elim s (enc L) = Sum.elim s 0 + Sum.elim (0 : D → ZMod q) (enc L) := by
          ext i
          rcases i with i | i <;> simp
        rw [h3, mulVec_add, add_assoc]
        congr 1
        ext x
        simp [φ, mulVec, dotProduct]
    have h3 := QuantumCode.average_local φ T hφ F hF (G *ᵥ Sum.elim (0 : D → ZMod q) (enc L) + r)
    rw [smul_eq_mul, smul_eq_mul] at h3
    rw [sum_congr rfl fun s _ => congrArg F (hg s)]
    exact h3
  far s s' L L' T hT h := by
    have h3 : Sum.elim s (enc L) = Sum.elim s' (enc L') := by
      by_contra hne
      refine (h1 _ (sub_ne_zero.mpr hne)).not_ge ((card_le_card fun x hx => ?_).trans hT)
      obtain ⟨hxU, hx0⟩ := mem_filter.mp hx
      by_contra hxT
      exact hx0 (by rw [mulVec_sub, Pi.sub_apply, h x hxU hxT, sub_self])
    exact ⟨funext fun i => congrFun h3 (Sum.inl i), henc (funext fun i => congrFun h3 (Sum.inr i))⟩

/-- No seed is needed if the tests are scalars. -/
theorem exists_strings_of_trivial {M : Type*} [Fintype M] {U : Finset Λ}
    (hK : ∀ T : Finset Λ, #T ≤ K → T = ∅) (hM : Fintype.card M ≤ q ^ #U) :
    ∃ g : Unit → M → Λ → ZMod q, Strings U K g := by
  obtain ⟨f⟩ : Nonempty (M ↪ (U → ZMod q)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hM)
  refine ⟨fun _ L x => if h : x ∈ U then f L ⟨x, h⟩ else 0, fun L T hT F hF r => ?_,
    fun s s' L L' T hT h => ⟨rfl, f.injective (funext fun x => ?_)⟩⟩
  · obtain rfl := hK T hT
    have h1 : ∀ v, F v = F 0 := fun v => hF v 0 fun x hx => absurd hx (notMem_empty x)
    have h2 : ((q : ℂ) ^ Fintype.card Λ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
    simp only [h1, sum_const, card_univ, Fintype.card_unit, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_one, inv_one, one_mul]
    rw [inv_mul_cancel_left₀ h2]
  · obtain rfl := hK T hT
    simpa using h x x.2 (notMem_empty _)

end Strings

/-- Strings exist if `k log (|Λ| + 1) + log |M|` is at most `c` times the number of sites in `U`. The
proof gives `c = (log 2)³ / (13 (log q)²)`. -/
theorem exists_strings (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ c : ℝ, 0 < c ∧
    ∀ {Λ M : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype M] (U : Finset Λ) (k : ℕ),
      k * Real.log (Fintype.card Λ + 1) + Real.log (Fintype.card M) ≤ c * #U →
      ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (g : S → M → Λ → ZMod q), Strings U (2 * k) g := by
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hLq : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos hq'
  have hLq0 : 0 < Real.log q := hL2.trans_le hLq
  refine ⟨Real.log 2 ^ 3 / (13 * Real.log q ^ 2), by positivity, ?_⟩
  intro Λ M _ _ _ U k h
  set c := Real.log 2 ^ 3 / (13 * Real.log q ^ 2) with hc
  have e : c * (13 * Real.log q ^ 2) = Real.log 2 ^ 3 := by rw [hc]; field_simp
  have hy0 : 0 ≤ Real.log (Fintype.card M) := Real.log_natCast_nonneg _
  have hx0 : 0 ≤ k * Real.log (Fintype.card Λ + 1) :=
    mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Λ)]))
  have hc0 : 0 < c := by positivity
  have hU0 : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
  by_cases htriv : k = 0 ∨ IsEmpty Λ
  · -- the tests are scalars
    have hK : ∀ T : Finset Λ, #T ≤ 2 * k → T = ∅ := fun T hT => by
      rcases htriv with rfl | hΛ
      · exact card_eq_zero.mp (Nat.le_zero.mp hT)
      · exact eq_empty_of_isEmpty T
    have hM : Fintype.card M ≤ q ^ #U := by
      rcases Nat.eq_zero_or_pos (Fintype.card M) with h0 | h0
      · rw [h0]; exact Nat.zero_le _
      have h1 : c ≤ Real.log q := by
        refine le_of_mul_le_mul_right (a := 13 * Real.log q ^ 2) ?_ (by positivity)
        rw [e]
        calc Real.log 2 ^ 3 ≤ Real.log q ^ 3 := pow_le_pow_left₀ hL2.le hLq 3
          _ ≤ Real.log q * (13 * Real.log q ^ 2) := by nlinarith [pow_pos hLq0 3]
      have h2 : Real.log (Fintype.card M) ≤ Real.log ((q : ℝ) ^ #U) := by
        rw [Real.log_pow]
        nlinarith [mul_le_mul_of_nonneg_right h1 hU0]
      have h3 := (Real.log_le_log_iff (by exact_mod_cast h0) (by positivity)).mp h2
      exact_mod_cast h3
    obtain ⟨g, hg⟩ := exists_strings_of_trivial hK hM
    exact ⟨Unit, inferInstance, inferInstance, g, hg⟩
  · rw [not_or, not_isEmpty_iff] at htriv
    obtain ⟨hk0, hΛ⟩ := htriv
    set N := Fintype.card Λ with hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    set X : ℕ := ((N + 1) * q) ^ (2 * k) with hX
    have hX0 : X ≠ 0 := by positivity
    set s : ℕ := Nat.log 2 X + 1 with hs
    have hXs : X < 2 ^ s := Nat.lt_pow_succ_log_self one_lt_two X
    set r : ℕ := Nat.log q (Fintype.card M) + 1 with hr
    have hMr : Fintype.card M ≤ q ^ r := (Nat.lt_pow_succ_log_self hq _).le
    -- the rate of the code
    have hrate : q ^ (2 * s + 2 + r) ≤ 2 ^ #U := by
      set x := k * Real.log (N + 1) with hxdef
      set y := Real.log (Fintype.card M) with hydef
      have hlogN : Real.log 2 ≤ Real.log (N + 1) := Real.log_le_log two_pos (by linarith)
      have hkx : k * Real.log 2 ≤ x := mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg k)
      have hx : Real.log 2 ≤ x := le_trans (by nlinarith) hkx
      have hsl : (Nat.log 2 X : ℝ) * Real.log 2 ≤ 2 * x + 2 * k * Real.log q := by
        have h3 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hX0)
        refine h3.trans_eq ?_
        rw [hX]
        push_cast
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)]
        push_cast
        ring
      have hrl : (Nat.log q (Fintype.card M) : ℝ) * Real.log q ≤ y := by
        rcases Nat.eq_zero_or_pos (Fintype.card M) with h0 | h0
        · rw [h0, Nat.log_zero_right, Nat.cast_zero, zero_mul]; exact hy0
        · rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self q h0.ne')
      have hs' : (s : ℝ) = Nat.log 2 X + 1 := by rw [hs]; push_cast; rfl
      have hr' : (r : ℝ) = Nat.log q (Fintype.card M) + 1 := by rw [hr]; push_cast; rfl
      have hkey : ((2 * s + 2 + r : ℕ) : ℝ) * Real.log q ≤ #U * Real.log 2 := by
        push_cast
        rw [hs', hr']
        have a1 : (Nat.log 2 X : ℝ) * Real.log 2 * Real.log 2 ≤ 4 * x * Real.log q := by
          have b1 := mul_le_mul_of_nonneg_right hsl hL2.le
          have b2 := mul_le_mul_of_nonneg_right hkx hLq0.le
          have b3 := mul_le_mul_of_nonneg_left hLq hx0
          linarith
        have a2 : Real.log 2 * Real.log 2 ≤ x * Real.log q := mul_le_mul hx hLq hL2.le hx0
        have a3 : (Nat.log q (Fintype.card M) : ℝ) * Real.log q * (Real.log 2 * Real.log 2) ≤
            y * (Real.log q * Real.log q) :=
          mul_le_mul hrl (mul_le_mul hLq hLq hL2.le hLq0.le) (by positivity) hy0
        have a4 := mul_le_mul_of_nonneg_right a1 hLq0.le
        have a5 := mul_le_mul_of_nonneg_right a2 hLq0.le
        have a6 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 13 * Real.log q ^ 2)
        refine le_of_mul_le_mul_right (a := Real.log 2 * Real.log 2) ?_ (by positivity)
        have a7 : #U * Real.log 2 * (Real.log 2 * Real.log 2) = c * #U * (13 * Real.log q ^ 2) :=
          calc _ = #U * Real.log 2 ^ 3 := by ring
            _ = c * #U * (13 * Real.log q ^ 2) := by rw [← e]; ring
        have a8 : 0 ≤ y * (Real.log q * Real.log q) := by positivity
        rw [a7]
        linarith
      by_contra hlt
      rw [not_le] at hlt
      have h3 : ((2 : ℝ) ^ #U) < (q : ℝ) ^ (2 * s + 2 + r) := by exact_mod_cast hlt
      have h4 := Real.log_lt_log (by positivity) h3
      rw [Real.log_pow, Real.log_pow] at h4
      exact h4.not_ge hkey
    obtain ⟨G, hG, hG'⟩ := exists_gen (K := 2 * k) (D := Fin (s + 1)) (Y := Fin r) (q := q) U
      (by
        rw [Fintype.card_fin, pow_succ']
        exact Nat.mul_lt_mul_of_pos_left hXs two_pos)
      (by
        rw [Fintype.card_fin, Fintype.card_fin]
        calc 2 * (q ^ (s + 1 + r) * X) < 2 * (q ^ (s + 1 + r) * 2 ^ s) := by gcongr
          _ = q ^ (s + 1 + r) * 2 ^ (s + 1) := by ring
          _ ≤ q ^ (s + 1 + r) * q ^ (s + 1) := by gcongr
          _ = q ^ (2 * s + 2 + r) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ #U := hrate)
    obtain ⟨f⟩ : Nonempty (M ↪ (Fin r → ZMod q)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hMr)
    exact ⟨Fin (s + 1) → ZMod q, inferInstance, inferInstance, _, strings_of_gen hG hG' f.injective⟩

open Transport QuantumCode

/-! ### The exact code -/

section Exact
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- A test on `T` between two product operators: the factors off `T` separate. -/
theorem conj_split {T : Finset V} {W : Op V q} (hW : SupportedOn T W)
    (A B : V → Matrix (Fin q) (Fin q) ℂ) : (productOp A)ᴴ * W * productOp B =
      ((prodDens T A)ᴴ * W * prodDens T B) * prodDens Tᶜ fun x => (A x)ᴴ * B x := by
  have hA : productOp A = prodDens Tᶜ A * prodDens T A := by
    rw [prodDens_mul_prodDens disjoint_compl_left, union_comm, union_compl]
    simp [prodDens]
  have hB : productOp B = prodDens T B * prodDens Tᶜ B := by
    rw [prodDens_mul_prodDens disjoint_compl_right, union_compl]
    simp [prodDens]
  have hc : (prodDens Tᶜ A)ᴴ * (W * prodDens T B) = W * prodDens T B * (prodDens Tᶜ A)ᴴ :=
    (supportedOn_prodDens Tᶜ A).conjTranspose.mul_comm (hW.mul (supportedOn_prodDens T B))
      disjoint_compl_left
  calc (productOp A)ᴴ * W * productOp B
      = (prodDens T A)ᴴ * ((prodDens Tᶜ A)ᴴ * (W * prodDens T B)) * prodDens Tᶜ B := by
        rw [hA, hB, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = ((prodDens T A)ᴴ * W * prodDens T B) * ((prodDens Tᶜ A)ᴴ * prodDens Tᶜ B) := by
        rw [hc]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [prodDens_conjTranspose Tᶜ, prodDens_mul]

variable {S : Type*} [Fintype S]

/-- The normalized superposition of the basis words `a s` with phases `c s`. -/
def superpose (c : S → ℂ) (a : S → Word V q) : Word V q → ℂ :=
  ((√(Fintype.card S : ℝ) : ℝ) : ℂ)⁻¹ • ∑ s, c s • Pi.single (a s) 1

theorem inv_sqrt_mul_self (n : ℕ) : ((√(n : ℝ) : ℝ) : ℂ)⁻¹ * ((√(n : ℝ) : ℝ) : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- The matrix elements of an operator between two superpositions. -/
theorem superpose_sandwich (c : S → ℂ) (a b : S → Word V q) (Y : Op V q) :
    star (superpose c a) ⬝ᵥ (Y *ᵥ superpose c b) =
      (Fintype.card S : ℂ)⁻¹ * ∑ s, ∑ s', star (c s) * c s' * Y (a s) (b s') := by
  have h1 : ∀ s s', star (Pi.single (a s) (1 : ℂ)) ⬝ᵥ (Y *ᵥ Pi.single (b s') 1) = Y (a s) (b s') :=
    fun s s' => by
      rw [Pi.star_single, star_one, single_one_dotProduct, mulVec_single_one, col_apply]
  have h2 : star (((√(Fintype.card S : ℝ) : ℝ) : ℂ)⁻¹) = ((√(Fintype.card S : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [superpose, superpose, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, h2,
    inv_sqrt_mul_self, smul_eq_mul, star_sum, sum_dotProduct]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [mulVec_sum, dotProduct_sum]
  refine sum_congr rfl fun s' _ => ?_
  rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul, mul_assoc]

variable [NeZero q] {M : Type*} [DecidableEq M]

/-- The code with phases `c` and shifts `r` hides the messages exactly. On the storage sites `U` it
uses the computational basis, and the densities are maximally mixed there. -/
theorem hides_code {U : Finset V} {K : ℕ} {g : S → M → V → ZMod q} (hg : Strings U K g)
    (r : V → ZMod q) {c : S → ℂ} (hc : ∀ s, star (c s) * c s = 1)
    {Φ : M → V → Matrix (Fin q) (Fin q) ℂ} (hU : ∀ L, ∀ x ∈ U, Φ L x = 1)
    (hΦ : ∀ L x u, ((Φ L x)ᴴ * Φ L x) u u = 1) :
    Hides K 0 (fun L x => (q : ℂ)⁻¹ • (Φ L x * (Φ L x)ᴴ))
      fun L => productOp (Φ L) *ᵥ superpose c fun s => digits.symm (g s L + r) := by
  intro T hT W hW L L'
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero]
  set a : S → Word V q := fun s => digits.symm (g s L + r) with ha
  set b : S → Word V q := fun s => digits.symm (g s L' + r) with hb
  set Y : Op V q := (productOp (Φ L))ᴴ * W * productOp (Φ L') with hY
  have h1 : star (productOp (Φ L) *ᵥ superpose c a) ⬝ᵥ (W *ᵥ (productOp (Φ L') *ᵥ superpose c b)) =
      star (superpose c a) ⬝ᵥ (Y *ᵥ superpose c b) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hY]
  have hsupp : ∀ L, SupportedOn (T ∪ Uᶜ) (productOp (Φ L)) := fun L =>
    supportedOn_productOp fun x hx => hU L x (by
      by_contra hxU
      exact hx (mem_union_right _ (mem_compl.mpr hxU)))
  have hYs : SupportedOn (T ∪ Uᶜ) Y :=
    ((hsupp L).conjTranspose.mul (hW.mono subset_union_left)).mul (hsupp L')
  -- different strings give orthogonal words
  have h0 : ∀ s s', ¬ (s = s' ∧ L = L') → Y (a s) (b s') = 0 := fun s s' hne => by
    refine hYs.zero _ _ fun h => hne (hg.far s s' L L' T hT fun x hxU hxT => ?_)
    have h2 := h x (by simp [hxU, hxT])
    have h3 := congrArg (ZMod.finEquiv q) h2
    change digits (a s) x = digits (b s') x at h3
    simpa [ha, hb] using h3
  rw [h1, superpose_sandwich]
  by_cases hL : L = L'
  · subst hL
    rw [if_pos rfl]
    have h2 : ∀ s, ∑ s', star (c s) * c s' * Y (a s) (b s') = Y (a s) (a s) := fun s => by
      rw [sum_eq_single s (fun s' _ hs => by rw [h0 s s' fun h => hs h.1.symm, mul_zero]) (by simp),
        hc, one_mul]
    rw [sum_congr rfl fun s _ => h2 s]
    -- the diagonal elements depend on the letters in `T` only
    set P : Op V q := (prodDens T (Φ L))ᴴ * W * prodDens T (Φ L) with hP
    have hPs : SupportedOn T P :=
      ((supportedOn_prodDens T (Φ L)).conjTranspose.mul hW).mul (supportedOn_prodDens T (Φ L))
    have hdiag : ∀ w, Y w w = P w w := fun w => by
      rw [hY, conj_split hW, ← hP, mul_apply, sum_eq_single w (fun j _ hj => ?_) (by simp), prodDens_apply,
        if_pos (AgreeOff.refl _ _), prod_congr rfl fun x _ => hΦ L x (w x), prod_const_one, mul_one]
      by_cases h3 : AgreeOff T w j
      · rw [(supportedOn_prodDens Tᶜ _).zero j w fun h4 =>
          hj (h3.eq_of_agreeOn (agreeOff_compl.mp h4).symm).symm, mul_zero]
      · rw [hPs.zero w j h3, zero_mul]
    have h3 := hg.uniform L T hT (fun v => Y (digits.symm v) (digits.symm v)) (fun v v' hv => by
      have hon : AgreeOn T (digits.symm v) (digits.symm v') := fun x hx =>
        congrArg (ZMod.finEquiv q).symm (hv x hx)
      change Y _ _ = Y _ _
      rw [hdiag, hdiag]
      exact hPs.same _ _ _ _ (AgreeOff.refl _ _) (AgreeOff.refl _ _) hon hon) r
    have h4 : ∑ v : V → ZMod q, Y (digits.symm v) (digits.symm v) = trace Y :=
      digits.symm.sum_comp fun w => Y w w
    change (Fintype.card S : ℂ)⁻¹ * ∑ s, Y (digits.symm (g s L + r)) (digits.symm (g s L + r)) = _
    rw [h3, h4, LocalStability.productOp_smul, prod_const, card_univ, inv_pow, Matrix.smul_mul,
      trace_smul, smul_eq_mul, hY, Matrix.mul_assoc, trace_mul_comm, ← productOp_mul,
      ← productOp_conjTranspose, Matrix.mul_assoc, trace_mul_comm W]
  · rw [if_neg hL, sum_eq_zero fun s _ => sum_eq_zero fun s' _ => ?_, mul_zero]
    rw [h0 s s' fun h => hL h.2, mul_zero]

end Exact

/-! ### Perturbations of an exact code -/

section Perturb
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem prodDens_singleton_one_add (x : V) (E : V → Matrix (Fin q) (Fin q) ℂ) :
    prodDens {x} (fun x => 1 + E x) = 1 + prodDens {x} E := by
  ext i j
  have h1 : (1 : Op V q) i j = if AgreeOff {x} i j then (1 : Matrix (Fin q) (Fin q) ℂ) (i x) (j x)
      else 0 := by
    rw [← prodDens_empty (fun _ => 0), prodDens_apply, prod_empty, one_apply]
    by_cases h : AgreeOff {x} i j
    · rw [if_pos h]
      refine if_congr ⟨fun h' => h' x (notMem_empty x), fun h' y _ => ?_⟩ rfl rfl
      by_cases hy : y = x
      · rw [hy, h']
      · exact h y (by simpa using hy)
    · rw [if_neg h, if_neg fun h' => h (h'.mono (empty_subset _))]
  rw [Matrix.add_apply, h1, prodDens_apply, prodDens_apply, prod_singleton, prod_singleton]
  split_ifs <;> simp

/-- The expansion of a product of the factors `1 + E x`. -/
theorem prodDens_one_add (Z : Finset V) (E : V → Matrix (Fin q) (Fin q) ℂ) :
    prodDens Z (fun x => 1 + E x) = ∑ A ∈ Z.powerset, prodDens A E := by
  induction Z using Finset.induction_on with
  | empty => simp [prodDens_empty]
  | insert x Z hx ih =>
    rw [insert_eq, ← prodDens_mul_prodDens (disjoint_singleton_left.mpr hx), ← insert_eq,
      sum_powerset_insert hx, ih, prodDens_singleton_one_add, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_sum]
    congr 1
    refine sum_congr rfl fun A hA => ?_
    rw [prodDens_mul_prodDens (disjoint_singleton_left.mpr fun h => hx (mem_powerset.mp hA h)),
      ← insert_eq]

theorem norm_prodDens_le_prod (Z : Finset V) (E : V → Matrix (Fin q) (Fin q) ℂ) :
    ‖prodDens Z E‖ ≤ ∏ x ∈ Z, ‖E x‖ := by
  induction Z using Finset.induction_on with
  | empty =>
    rw [prodDens_empty, prod_empty]
    exact norm_one_submatrix_le Function.injective_id
  | insert x Z hx ih =>
    have h1 : ‖prodDens {x} E‖ ≤ ‖E x‖ := by
      have e : prodDens {x} E = embed {x} ((E x).submatrix (fun w : ({x} : Finset V) → Fin q =>
          w ⟨x, mem_singleton_self x⟩) fun w => w ⟨x, mem_singleton_self x⟩) := by
        ext i j
        rw [prodDens_apply, embed_apply, prod_singleton]
        rfl
      have hinj : Function.Injective fun w : ({x} : Finset V) → Fin q =>
          w ⟨x, mem_singleton_self x⟩ := fun w w' hw => funext fun y => by
        obtain ⟨y, hy⟩ := y
        obtain rfl := mem_singleton.mp hy
        exact hw
      rw [e]
      exact (norm_embed_le _).trans (norm_submatrix_le _ hinj hinj)
    rw [insert_eq, ← prodDens_mul_prodDens (disjoint_singleton_left.mpr hx), ← insert_eq,
      prod_insert hx]
    exact (norm_mul_le _ _).trans (mul_le_mul h1 ih (norm_nonneg _) (norm_nonneg _))

/-- The weight of the large subsets. -/
theorem sum_powerset_pow_le {ι : Type*} [DecidableEq ι] (Z : Finset ι) {η y : ℝ} (hη : 0 ≤ η)
    (hy : #Z * η ≤ y) (hy1 : y ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    ∑ A ∈ Z.powerset with m ≤ #A, η ^ #A ≤ Real.exp 1 * y ^ m := by
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  rcases hy0.eq_or_lt with h0 | h0
  · -- there are no large subsets, or their weight vanishes
    subst h0
    have h1 : (#Z : ℝ) * η = 0 := le_antisymm hy (by positivity)
    rw [sum_eq_zero fun A hA => ?_]
    · positivity
    obtain ⟨hA1, hA2⟩ := mem_filter.mp hA
    rcases mul_eq_zero.mp h1 with h2 | h2
    · have h3 := card_le_card (mem_powerset.mp hA1)
      have h4 : #Z = 0 := by exact_mod_cast h2
      omega
    · rw [h2, zero_pow (by omega)]
  · have h1 : ∀ A ∈ Z.powerset.filter (m ≤ #·), η ^ #A ≤ y ^ m * (η / y) ^ #A := fun A hA => by
      have h2 : y ^ #A ≤ y ^ m := pow_le_pow_of_le_one hy0 hy1 (mem_filter.mp hA).2
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos h0 _), mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hη _)
    calc ∑ A ∈ Z.powerset with m ≤ #A, η ^ #A
        ≤ ∑ A ∈ Z.powerset with m ≤ #A, y ^ m * (η / y) ^ #A := sum_le_sum h1
      _ ≤ ∑ A ∈ Z.powerset, y ^ m * (η / y) ^ #A :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => by positivity
      _ = y ^ m * (η / y + 1) ^ #Z := by
          rw [← mul_sum, ← sum_pow_mul_eq_add_pow]
          simp
      _ ≤ y ^ m * Real.exp 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (η / y + 1) ^ #Z ≤ Real.exp (η / y) ^ #Z :=
                pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
            _ = Real.exp (#Z * (η / y)) := (Real.exp_nat_mul _ _).symm
            _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
                rw [mul_div_assoc', div_le_one h0]
                exact hy)
      _ = Real.exp 1 * y ^ m := mul_comm _ _

/-- The expansion of a test between two product operators that are trivial off `U`. -/
theorem conj_expand {T U : Finset V} {W : Op V q} (hW : SupportedOn T W)
    {A B : V → Matrix (Fin q) (Fin q) ℂ} (hA : ∀ x ∉ U, A x = 1) (hB : ∀ x ∉ U, B x = 1) :
    (productOp A)ᴴ * W * productOp B = ∑ D ∈ (U \ T).powerset,
      ((prodDens T A)ᴴ * W * prodDens T B) * prodDens D fun x => (A x)ᴴ * B x - 1 := by
  rw [conj_split hW, ← Matrix.mul_sum, ← prodDens_one_add]
  congr 1
  refine congrArg productOp (funext fun x => ?_)
  by_cases hxT : x ∈ T
  · simp [hxT]
  · by_cases hxU : x ∈ U
    · simp [hxT, hxU]
    · simp [hxT, hxU, hA x hxU, hB x hxU]

theorem norm_prodDens_le_exp {T U : Finset V} {η : ℝ} (hη : 0 ≤ η) (hy : #U * η ≤ 1)
    {A : V → Matrix (Fin q) (Fin q) ℂ} (hA : ∀ x ∉ U, A x = 1)
    (hA' : ∀ x ∈ U, ‖(A x)ᴴ * A x - 1‖ ≤ η) : ‖prodDens T A‖ ≤ Real.exp 1 := by
  have hone : ‖(1 : Matrix (Fin q) (Fin q) ℂ)‖ ≤ 1 := norm_one_submatrix_le Function.injective_id
  have h4 : ∀ x ∈ T, ‖A x‖ ≤ if x ∈ U then 1 + η else 1 := fun x _ => by
    split_ifs with hxU
    · have h5 := l2_opNorm_conjTranspose_mul_self (A x)
      have h6 := norm_add_le ((A x)ᴴ * A x - 1) 1
      rw [sub_add_cancel, h5] at h6
      have h7 := hA' x hxU
      nlinarith [norm_nonneg (A x)]
    · rw [hA x hxU]
      exact hone
  calc ‖prodDens T A‖ ≤ ∏ x ∈ T, ‖A x‖ := norm_prodDens_le_prod _ _
    _ ≤ ∏ x ∈ T, if x ∈ U then 1 + η else 1 := prod_le_prod (fun _ _ => norm_nonneg _) h4
    _ = (1 + η) ^ #(T ∩ U) := by rw [prod_ite_mem, prod_const]
    _ ≤ (1 + η) ^ #U := pow_le_pow_right₀ (by linarith) (card_le_card inter_subset_right)
    _ ≤ Real.exp η ^ #U := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp η]) _
    _ = Real.exp (#U * η) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hy

variable {M : Type*} [DecidableEq M]

/-- The defect of a code on an operator `Y`: the matrix element between two messages, minus its
prescribed value. -/
def defect (ξ : M → V → Matrix (Fin q) (Fin q) ℂ) (ψ : M → Word V q → ℂ) (L L' : M) (Y : Op V q) : ℂ :=
  star (ψ L) ⬝ᵥ (Y *ᵥ ψ L') - if L = L' then trace (productOp (ξ L) * Y) else 0

theorem defect_sum {ι : Type*} (ξ : M → V → Matrix (Fin q) (Fin q) ℂ) (ψ : M → Word V q → ℂ)
    (L L' : M) (s : Finset ι) (A : ι → Op V q) :
    defect ξ ψ L L' (∑ i ∈ s, A i) = ∑ i ∈ s, defect ξ ψ L L' (A i) := by
  simp only [defect, sum_mulVec, dotProduct_sum, Matrix.mul_sum, trace_sum, sum_sub_distrib]
  congr 1
  split_ifs <;> simp

theorem defect_smul (ξ : M → V → Matrix (Fin q) (Fin q) ℂ) (ψ : M → Word V q → ℂ) (L L' : M) (c : ℂ)
    (Y : Op V q) : defect ξ ψ L L' (c • Y) = c * defect ξ ψ L L' Y := by
  rw [defect, defect, smul_mulVec, dotProduct_smul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    smul_eq_mul, mul_sub]
  congr 1
  split_ifs <;> simp

theorem norm_defect_le [NeZero q] {K : ℕ} {ξ : M → V → Matrix (Fin q) (Fin q) ℂ} {ψ : M → Word V q → ℂ}
    (h : Hides K 0 ξ ψ) (hξ : ∀ L x, (ξ L x).PosSemidef ∧ trace (ξ L x) = 1) (L L' : M) (Y : Op V q) :
    ‖defect ξ ψ L L' Y‖ ≤ 2 * ‖Y‖ := by
  have h0 : ∀ L, vnorm (ψ L) = 1 := fun L => by
    have h3 := h.abs_vnorm_sq_sub_one_le (fun L x => (hξ L x).2) L
    rw [abs_nonpos_iff, sub_eq_zero] at h3
    exact (pow_eq_one_iff_of_nonneg (vnorm_nonneg _) two_ne_zero).mp h3
  have h1 : ‖star (ψ L) ⬝ᵥ (Y *ᵥ ψ L')‖ ≤ ‖Y‖ := by
    refine (abs_inner_le _ _).trans ?_
    have h2 := vnorm_mulVec_le Y (ψ L')
    rw [h0, mul_one] at h2
    rwa [h0, one_mul]
  have h2 : ‖(if L = L' then trace (productOp (ξ L) * Y) else 0 : ℂ)‖ ≤ ‖Y‖ := by
    split_ifs
    · exact norm_trace_productOp_mul_le (hξ L) Y
    · simp
  exact (norm_sub_le _ _).trans (by linarith)

/-- A change of the code by product operators moves to the test. -/
theorem defect_productOp (ξ R : M → V → Matrix (Fin q) (Fin q) ℂ) (ψ : M → Word V q → ℂ) (L L' : M)
    (W : Op V q) : defect (fun L x => R L x * ξ L x * (R L x)ᴴ) (fun L => productOp (R L) *ᵥ ψ L) L L' W =
      defect ξ ψ L L' ((productOp (R L))ᴴ * W * productOp (R L')) := by
  rw [defect, defect]
  congr 1
  · rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  · by_cases hL : L = L'
    · subst hL
      rw [if_pos rfl, if_pos rfl, ← productOp_mul, ← productOp_mul, ← productOp_conjTranspose,
        Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    · rw [if_neg hL, if_neg hL]

/-- One-site matrices close to the identity change an exact code for tests of `2k` sites into a code
for tests of `k` sites. The tests of the error terms have at least `k + 1` factors `R† R' - 1`. -/
theorem hides_perturb [NeZero q] {k K : ℕ} (hK : 2 * k ≤ K) {ξ : M → V → Matrix (Fin q) (Fin q) ℂ}
    {ψ : M → Word V q → ℂ} (h : Hides K 0 ξ ψ)
    (hξ : ∀ L x, (ξ L x).PosSemidef ∧ trace (ξ L x) = 1) (U : Finset V) {η y : ℝ} (hη : 0 ≤ η)
    (hy : #U * η ≤ y) (hy1 : y ≤ 1) {R : M → V → Matrix (Fin q) (Fin q) ℂ}
    (hR1 : ∀ L, ∀ x ∉ U, R L x = 1) (hR : ∀ L L', ∀ x ∈ U, ‖(R L x)ᴴ * R L' x - 1‖ ≤ η) :
    Hides k (2 * Real.exp 1 ^ 3 * y ^ (k + 1)) (fun L x => R L x * ξ L x * (R L x)ᴴ)
      fun L => productOp (R L) *ᵥ ψ L := by
  intro T hT W hW L L'
  change ‖defect (fun L x => R L x * ξ L x * (R L x)ᴴ) (fun L => productOp (R L) *ᵥ ψ L) L L' W‖ ≤ _
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  rw [defect_productOp, conj_expand hW (hR1 L) (hR1 L'), defect_sum]
  set P : Op V q := (prodDens T (R L))ᴴ * W * prodDens T (R L') with hP
  set E : V → Matrix (Fin q) (Fin q) ℂ := fun x => (R L x)ᴴ * R L' x - 1 with hE
  have hPs : SupportedOn T P :=
    ((supportedOn_prodDens T (R L)).conjTranspose.mul hW).mul (supportedOn_prodDens T (R L'))
  have h3 : ∀ A ∈ (U \ T).powerset, ¬ k + 1 ≤ #A → defect ξ ψ L L' (P * prodDens A E) = 0 :=
    fun A _ hA => by
      have h5 := h (T ∪ A) (by have := card_union_le T A; omega) _
        ((hPs.mono subset_union_left).mul ((supportedOn_prodDens A E).mono subset_union_right)) L L'
      rwa [zero_mul, norm_le_zero_iff] at h5
  have hPn : ‖P‖ ≤ Real.exp 1 ^ 2 * ‖W‖ := by
    have h4 := norm_prodDens_le_exp (T := T) hη (hy.trans hy1) (hR1 L) (hR L L)
    rw [← l2_opNorm_conjTranspose] at h4
    calc ‖P‖ ≤ ‖(prodDens T (R L))ᴴ‖ * ‖W‖ * ‖prodDens T (R L')‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp 1 * ‖W‖ * Real.exp 1 := by
          gcongr
          exact norm_prodDens_le_exp hη (hy.trans hy1) (hR1 L') (hR L' L')
      _ = Real.exp 1 ^ 2 * ‖W‖ := by ring
  have hEn : ∀ A ∈ (U \ T).powerset, ‖prodDens A E‖ ≤ η ^ #A := fun A hA => by
    refine (norm_prodDens_le_prod A E).trans ?_
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun x hx =>
      hR L L' x (mem_sdiff.mp (mem_powerset.mp hA hx)).1
  rw [← sum_filter_add_sum_filter_not _ (fun A => k + 1 ≤ #A),
    sum_eq_zero fun A hA => h3 A (mem_filter.mp hA).1 (mem_filter.mp hA).2, add_zero]
  calc ‖∑ A ∈ (U \ T).powerset with k + 1 ≤ #A, defect ξ ψ L L' (P * prodDens A E)‖
      ≤ ∑ A ∈ (U \ T).powerset with k + 1 ≤ #A, 2 * (Real.exp 1 ^ 2 * ‖W‖) * η ^ #A := by
        refine norm_sum_le_of_le _ fun A hA => (norm_defect_le h hξ L L' _).trans ?_
        have h6 : ‖P * prodDens A E‖ ≤ Real.exp 1 ^ 2 * ‖W‖ * η ^ #A :=
          (norm_mul_le _ _).trans
            (mul_le_mul hPn (hEn A (mem_filter.mp hA).1) (norm_nonneg _) (by positivity))
        linarith
    _ = 2 * (Real.exp 1 ^ 2 * ‖W‖) * ∑ A ∈ (U \ T).powerset with k + 1 ≤ #A, η ^ #A :=
        (mul_sum _ _ _).symm
    _ ≤ 2 * (Real.exp 1 ^ 2 * ‖W‖) * (Real.exp 1 * y ^ (k + 1)) := by
        refine mul_le_mul_of_nonneg_left (sum_powerset_pow_le _ hη (le_trans ?_ hy) hy1 _ (by omega))
          (by positivity)
        gcongr
        exact sdiff_subset
    _ = 2 * Real.exp 1 ^ 3 * y ^ (k + 1) * ‖W‖ := by ring

end Perturb

/-! ### The ensemble of codes -/

section Average
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {q : ℕ} [NeZero q]

/-- Averages over phases and shifts turn the superpositions into the identity. -/
theorem sum_ket_superpose {n : ℕ} (e : S ≃ Fin n) (h : S → V → ZMod q) :
    ∑ p : Fin n × (V → ZMod q), ket (superpose (fun s => clockRoot n ^ (p.1 * e s : ℕ))
      fun s => digits.symm (h s + p.2)) = (n : ℂ) • (1 : Op V q) := by
  classical
  have hcard : Fintype.card S = n := by rw [Fintype.card_congr e, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
  ext w w'
  -- the matrix elements of one term
  have h1 : ∀ p : Fin n × (V → ZMod q), ket (superpose (fun s => clockRoot n ^ (p.1 * e s : ℕ))
      fun s => digits.symm (h s + p.2)) w w' = (n : ℂ)⁻¹ * ∑ s, ∑ s',
        (clockRoot n ^ (p.1 * e s : ℕ) * star (clockRoot n ^ (p.1 * e s' : ℕ))) *
          ((if w = digits.symm (h s + p.2) then 1 else 0) *
            if w' = digits.symm (h s' + p.2) then 1 else 0) := fun p => by
    rw [ket, vecMulVec_apply, Pi.star_apply, superpose, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, mul_mul_mul_comm,
      inv_sqrt_mul_self, hcard, Finset.sum_apply, Finset.sum_apply, map_sum, sum_mul_sum]
    congr 1
    refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul, smul_eq_mul,
      map_mul, mul_mul_mul_comm]
    congr 2
    split_ifs <;> simp
  rw [Matrix.sum_apply, sum_congr rfl fun p _ => h1 p, ← mul_sum, Fintype.sum_prod_type_right]
  -- the phases select `s = s'`
  have h2 : ∀ r : V → ZMod q, ∑ j : Fin n, ∑ s, ∑ s',
      (clockRoot n ^ (j * e s : ℕ) * star (clockRoot n ^ (j * e s' : ℕ))) *
        ((if w = digits.symm (h s + r) then 1 else 0) *
          if w' = digits.symm (h s' + r) then 1 else 0) =
      ∑ s, (n : ℂ) * if digits w - h s = r then (if w = w' then 1 else 0) else 0 := fun r => by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm, sum_eq_single s (fun s' _ hs => ?_) (by simp)]
    · rw [← sum_mul, sum_clockRoot, if_pos rfl]
      congr 1
      have h3 : w = digits.symm (h s + r) ↔ digits w - h s = r := by
        rw [Equiv.eq_symm_apply, sub_eq_iff_eq_add, add_comm]
      by_cases h4 : digits w - h s = r
      · rw [if_pos h4, if_pos (h3.mpr h4), one_mul, ← h3.mpr h4]
        exact if_congr eq_comm rfl rfl
      · rw [if_neg h4, if_neg fun h' => h4 (h3.mp h'), zero_mul]
    · rw [← sum_mul, sum_clockRoot, if_neg fun h' => hs (e.injective h').symm, zero_mul]
  rw [sum_congr rfl fun r _ => h2 r, sum_comm]
  simp only [← mul_sum, sum_ite_eq, mem_univ, if_true]
  rw [sum_const, card_univ, hcard, Matrix.smul_apply, one_apply, nsmul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ hn]

end Average

section Site
variable {q : ℕ}

/-- The columns of `Φ = V diag(√p) F`, for a density `ρ = V diag(p) V†` and the Fourier matrix `F`, are
unit vectors, and their average projector is `ρ`. -/
theorem exists_unit_columns {ρ : Matrix (Fin q) (Fin q) ℂ} (h : ρ.PosSemidef) (htr : trace ρ = 1) :
    ∃ Φ : Matrix (Fin q) (Fin q) ℂ, Φ * Φᴴ = (q : ℂ) • ρ ∧ ∀ u, (Φᴴ * Φ) u u = 1 := by
  obtain ⟨V, p, hb⟩ := exists_siteBasis (U := (∅ : Finset Unit)) (τ := fun _ => ρ) (fun _ => h)
    (fun _ => htr) (by simp)
  set D : Matrix (Fin q) (Fin q) ℂ := diagonal fun z => ((√(p () z) : ℝ) : ℂ) with hD
  set F : Matrix (Fin q) (Fin q) ℂ := of fun a u => clockRoot q ^ (u * a : ℕ) with hF
  have hDD : D * D = diagonal fun z => (p () z : ℂ) := by
    rw [hD, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun z => ?_)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hb.nonneg () z)]
  have hDs : Dᴴ = D := by
    rw [hD, diagonal_conjTranspose]
    exact congrArg diagonal (funext fun z => Complex.conj_ofReal _)
  have hFF : F * Fᴴ = (q : ℂ) • 1 := by
    ext a a'
    rw [mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ← sum_clockRoot]
    rfl
  have hV : (V ())ᴴ * V () = 1 := Unitary.star_mul_self_of_mem (hb.mem_unitary ())
  refine ⟨V () * D * F, ?_, fun u => ?_⟩
  · calc V () * D * F * (V () * D * F)ᴴ = V () * D * (F * Fᴴ) * Dᴴ * (V ())ᴴ := by
          rw [conjTranspose_mul, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = (q : ℂ) • (V () * (D * D) * (V ())ᴴ) := by
          rw [hFF, hDs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = (q : ℂ) • ρ := by rw [hDD, ← hb.eq ()]
  · have h1 : (V () * D * F)ᴴ * (V () * D * F) = Fᴴ * (diagonal fun z => (p () z : ℂ)) * F := by
      calc (V () * D * F)ᴴ * (V () * D * F) = Fᴴ * (Dᴴ * ((V ())ᴴ * V ()) * D) * F := by
            rw [conjTranspose_mul, conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV, Matrix.mul_one, hDs, hDD]
    have h2 : ∀ a, (Fᴴ * diagonal fun z => (p () z : ℂ)) u a * F a u = (p () a : ℂ) := fun a => by
      rw [mul_diagonal, conjTranspose_apply, mul_right_comm, mul_comm (star _)]
      change clockRoot q ^ (u * a : ℕ) * star (clockRoot q ^ (u * a : ℕ)) * _ = _
      rw [clockRoot_pow_mul_star, one_mul]
    rw [h1, mul_apply, sum_congr rfl fun a _ => h2 a, ← Complex.ofReal_sum, hb.sum_eq_one,
      Complex.ofReal_one]

/-- The square root of `q ρ` for a density `ρ` near `1 / q`. -/
theorem exists_near_root {ρ : Matrix (Fin q) (Fin q) ℂ} (h : ρ.PosSemidef) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hρ : ‖(q : ℂ) • ρ - 1‖ ≤ ε) :
    ∃ S : Matrix (Fin q) (Fin q) ℂ, Sᴴ = S ∧ S * S = (q : ℂ) • ρ ∧ ‖S - 1‖ ≤ ε := by
  have hQ : ((q : ℂ) • ρ).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, h.1.eq, Complex.star_def, Complex.conj_natCast]
  obtain ⟨S, -, h1, -, -, -, h2, h3, -⟩ := sqrt_pair hQ fun i => by
    have h4 := abs_le.mp ((abs_eigenvalue_sub_one_le hQ i).trans (hρ.trans hε))
    constructor <;> linarith [h4.1, h4.2]
  exact ⟨S, h1, h2, h3.trans hρ⟩

theorem norm_mul_sub_one_le {S S' : Matrix (Fin q) (Fin q) ℂ} {ε : ℝ} (hε : ε ≤ 1) (h : ‖S - 1‖ ≤ ε)
    (h' : ‖S' - 1‖ ≤ ε) : ‖S * S' - 1‖ ≤ 3 * ε := by
  have e : S * S' - 1 = (S - 1) * (S' - 1) + (S - 1) + (S' - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]
    abel
  have h1 : ‖(S - 1) * (S' - 1)‖ ≤ 1 * ε :=
    (norm_mul_le _ _).trans (mul_le_mul (h.trans hε) h' (norm_nonneg _) zero_le_one)
  rw [e]
  linarith [norm_add_le ((S - 1) * (S' - 1) + (S - 1)) (S' - 1),
    norm_add_le ((S - 1) * (S' - 1)) (S - 1)]

variable [NeZero q]

/-- The one-site matrices of the code at a site which is in the storage set (if `p` holds) or not. -/
theorem exists_site_matrices {ρ : Matrix (Fin q) (Fin q) ℂ} (h : ρ.PosSemidef) (htr : trace ρ = 1)
    {ε : ℝ} (p : Prop) (hε : p → ε ≤ 1 / 2) (hρ : p → ‖(q : ℂ) • ρ - 1‖ ≤ ε) :
    ∃ R Φ : Matrix (Fin q) (Fin q) ℂ, (p → Φ = 1) ∧ (p → Rᴴ = R) ∧ (p → ‖R - 1‖ ≤ ε) ∧ (¬ p → R = 1) ∧
      (∀ u, (Φᴴ * Φ) u u = 1) ∧ R * ((q : ℂ)⁻¹ • (Φ * Φᴴ)) * Rᴴ = ρ := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  by_cases hp : p
  · obtain ⟨S, h1, h2, h3⟩ := exists_near_root h (hε hp) (hρ hp)
    refine ⟨S, 1, fun _ => rfl, fun _ => h1, fun _ => h3, fun hn => absurd hp hn, fun u => by simp, ?_⟩
    rw [conjTranspose_one, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h2,
      inv_smul_smul₀ hq]
  · obtain ⟨Φ, h1, h2⟩ := exists_unit_columns h htr
    refine ⟨1, Φ, fun h => absurd h hp, fun h => absurd h hp, fun h => absurd h hp, fun _ => rfl, h2, ?_⟩
    rw [h1, inv_smul_smul₀ hq, conjTranspose_one, Matrix.mul_one, Matrix.one_mul]

end Site

end HidingCode

/-- **Hiding codes**, in place of Lemma 29 and Eq. (464). Let `ξ L x` be one-site densities for every
message `L`, within `ε` of the maximally mixed state on the storage sites `U`. If
`k log (|Λ| + 1) + log |M| ≤ c₀ |U|`, there is a finite ensemble of codes `v e` with weights `p e`.
* Every operator on at most `k` sites sees the product density `ξ L` in the vector `v e L`, and it has
  no matrix elements between two messages, up to an error `(C₀ |U| ε) ^ (k + 1)`. For `ε = 0` this is
  exact.
* The average of the projectors on `v e L` is exactly the product density, as in Eq. (452).

The proof gives `c₀ = (log 2)³ / (13 (log q)²)` and `C₀ = 6 e³ q`. -/
theorem exists_hiding_code (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ {Λ M : Type} [Fintype Λ] [DecidableEq Λ] [Fintype M] [DecidableEq M] [Nonempty M]
      (U : Finset Λ) (k : ℕ) (ε : ℝ) (ξ : M → Λ → Matrix (Fin q) (Fin q) ℂ),
      (∀ L x, (ξ L x).PosSemidef ∧ trace (ξ L x) = 1) → 0 ≤ ε →
      (∀ L, ∀ x ∈ U, ‖ξ L x - (q : ℂ)⁻¹ • 1‖ ≤ ε) → C₀ * #U * ε ≤ 1 / 2 →
      k * Real.log (Fintype.card Λ + 1) + Real.log (Fintype.card M) ≤ c₀ * #U →
      ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (p : E → ℝ) (v : E → M → Word Λ q → ℂ),
        (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧ (∀ e, Hides k ((C₀ * #U * ε) ^ (k + 1)) ξ (v e)) ∧
        ∀ L, ∑ e, (p e : ℂ) • vecMulVec (v e L) (star (v e L)) = productOp (ξ L) := by
  obtain ⟨c₀, hc₀, hstr⟩ := HidingCode.exists_strings q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hA : 1 ≤ 2 * Real.exp 1 ^ 3 := by
    have h1 := one_le_pow₀ (Real.one_le_exp zero_le_one) (n := 3)
    linarith
  refine ⟨c₀, 2 * Real.exp 1 ^ 3 * (3 * q), hc₀, by positivity, ?_⟩
  intro Λ M _ _ _ _ _ U k ε ξ hξ hε hU hsmall hrate
  obtain ⟨S, _, _, g, hg⟩ := hstr U k hrate
  -- the small parameter
  set y : ℝ := #U * (3 * (q * ε)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : 2 * Real.exp 1 ^ 3 * (3 * q) * #U * ε = 2 * Real.exp 1 ^ 3 * y := by rw [hy]; ring
  rw [hy2] at hsmall
  have hy1 : y ≤ 1 / 2 := (le_mul_of_one_le_left hy0 hA).trans hsmall
  have hε' : ∀ x ∈ U, q * ε ≤ 1 / 2 := fun x hx => by
    have h1 : (1 : ℝ) ≤ #U := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
    have h2 : 0 ≤ q * ε := by positivity
    nlinarith
  -- the one-site matrices
  have hsite := fun L x => HidingCode.exists_site_matrices (hξ L x).1 (hξ L x).2 (ε := q * ε) (x ∈ U)
    (hε' x) fun hx => by
      have h1 : (q : ℂ) • ξ L x - 1 = (q : ℂ) • (ξ L x - (q : ℂ)⁻¹ • 1) := by
        rw [smul_sub, smul_inv_smul₀ hqC]
      rw [h1, norm_smul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hU L x hx) hq0.le
  choose R Φ h1 h2 h3 h4 h5 h6 using hsite
  -- the ensemble
  let n := Fintype.card S
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let e : S ≃ Fin n := Fintype.equivFin S
  haveI : Nonempty (Fin n) := ⟨e (Classical.arbitrary S)⟩
  have hNC : ((q : ℂ) ^ Fintype.card Λ) ≠ 0 := pow_ne_zero _ hqC
  refine ⟨Fin n × (Λ → ZMod q), inferInstance, inferInstance, fun _ => ((n : ℝ) * q ^ Fintype.card Λ)⁻¹,
    fun e' L => productOp (R L) *ᵥ (productOp (Φ L) *ᵥ
      HidingCode.superpose (fun s => clockRoot n ^ (e'.1 * e s : ℕ))
        fun s => QuantumCode.digits.symm (g s L + e'.2)), fun _ => by positivity, ?_, fun e' => ?_,
    fun L => ?_⟩
  · have h7 : (n : ℝ) * q ^ Fintype.card Λ ≠ 0 := by
      have h8 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      positivity
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ h7
  · have h7 := HidingCode.hides_code hg e'.2 (c := fun s => clockRoot n ^ (e'.1 * e s : ℕ))
      (fun s => by rw [mul_comm]; exact clockRoot_pow_mul_star _) h1 h5
    have h8 : ∀ L x, ((q : ℂ)⁻¹ • (Φ L x * (Φ L x)ᴴ)).PosSemidef ∧
        trace ((q : ℂ)⁻¹ • (Φ L x * (Φ L x)ᴴ)) = 1 := fun L x => by
      refine ⟨(posSemidef_self_mul_conjTranspose _).smul
        (inv_nonneg.mpr (Nat.cast_nonneg q)), ?_⟩
      rw [trace_smul, trace_mul_comm, trace, sum_congr rfl fun u _ => (diag_apply _ u).trans (h5 L x u),
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ hqC]
    have h9 := HidingCode.hides_perturb le_rfl h7 h8 U (η := 3 * (q * ε)) (by positivity) hy.ge
      (hy1.trans (by norm_num)) (fun L x hx => h4 L x hx) fun L L' x hx => by
        rw [h2 L x hx]
        exact HidingCode.norm_mul_sub_one_le ((hε' x hx).trans (by norm_num)) (h3 L x hx) (h3 L' x hx)
    have h10 : (fun L x => R L x * ((q : ℂ)⁻¹ • (Φ L x * (Φ L x)ᴴ)) * (R L x)ᴴ) = ξ :=
      funext fun L => funext fun x => h6 L x
    rw [h10] at h9
    refine h9.mono ?_
    rw [hy2, mul_pow (2 * Real.exp 1 ^ 3) y]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hA (Nat.succ_ne_zero k)) (pow_nonneg hy0 _)
  · have h7 : ∀ ψ : Word Λ q → ℂ, vecMulVec (productOp (R L) *ᵥ (productOp (Φ L) *ᵥ ψ))
        (star (productOp (R L) *ᵥ (productOp (Φ L) *ᵥ ψ))) =
        productOp (fun x => R L x * Φ L x) * ket ψ * (productOp fun x => R L x * Φ L x)ᴴ := fun ψ => by
      rw [mul_ket_mul, ← productOp_mul, ← mulVec_mulVec]
      rfl
    simp only [h7]
    rw [← smul_sum, ← sum_mul, ← mul_sum, HidingCode.sum_ket_superpose e fun s => g s L,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, productOp_conjTranspose, productOp_mul]
    have h8 : (fun x => R L x * Φ L x * (R L x * Φ L x)ᴴ) = fun x => (q : ℂ) • ξ L x := funext fun x => by
      rw [← h6 L x, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_inv_smul₀ hqC]
      simp only [Matrix.mul_assoc]
    rw [h8, LocalStability.productOp_smul, prod_const, card_univ, smul_smul]
    push_cast
    rw [mul_inv, mul_right_comm (n : ℂ)⁻¹, inv_mul_cancel₀ hn, one_mul, inv_mul_cancel₀ hNC, one_smul]

namespace HidingCode

/-! ### Tensor products over a partition of the sites -/

section Glue
variable {𝓑 : Type*} [Fintype 𝓑] {X : 𝓑 → Type*} {V : Type*} {q : ℕ}

/-- The tensor product of the vectors `v b`, for a partition `e` of the sites `V` into the parts `X b`. -/
def glueVec (e : (Σ b, X b) ≃ V) (v : ∀ b, Word (X b) q → ℂ) : Word V q → ℂ :=
  fun w => ∏ b, v b fun x => w (e ⟨b, x⟩)

/-- The tensor product of the operators `ρ b`, for a partition `e` of the sites `V` into the parts `X b`. -/
def glueOp (e : (Σ b, X b) ≃ V) (ρ : ∀ b, Op (X b) q) : Op V q :=
  of fun i j => ∏ b, ρ b (fun x => i (e ⟨b, x⟩)) fun x => j (e ⟨b, x⟩)

/-- Words on `V` as families of words on the parts `X b`. -/
def parts (e : (Σ b, X b) ≃ V) : Word V q ≃ ∀ b, Word (X b) q where
  toFun w b x := w (e ⟨b, x⟩)
  invFun f x := f (e.symm x).1 (e.symm x).2
  left_inv w := funext fun x => congrArg w (e.apply_symm_apply x)
  right_inv f := funext fun b => funext fun x => by
    have h : ∀ p : Σ b, X b, p = ⟨b, x⟩ → f p.1 p.2 = f b x := by rintro _ rfl; rfl
    exact h _ (e.symm_apply_apply ⟨b, x⟩)

variable (e : (Σ b, X b) ≃ V)

theorem glueVec_apply (v : ∀ b, Word (X b) q → ℂ) (w : Word V q) :
    glueVec e v w = ∏ b, v b (parts e w b) := rfl

theorem glueOp_apply (ρ : ∀ b, Op (X b) q) (i j : Word V q) :
    glueOp e ρ i j = ∏ b, ρ b (parts e i b) (parts e j b) := rfl

theorem glueOp_conjTranspose (ρ : ∀ b, Op (X b) q) : (glueOp e ρ)ᴴ = glueOp e fun b => (ρ b)ᴴ := by
  ext i j
  simp [glueOp_apply]

theorem vecMulVec_glueVec (v v' : ∀ b, Word (X b) q → ℂ) :
    vecMulVec (glueVec e v) (star (glueVec e v')) = glueOp e fun b => vecMulVec (v b) (star (v' b)) := by
  ext i j
  simp [glueOp_apply, glueVec_apply, vecMulVec_apply, prod_mul_distrib]

theorem glueOp_smul (c : 𝓑 → ℂ) (ρ : ∀ b, Op (X b) q) :
    glueOp e (fun b => c b • ρ b) = (∏ b, c b) • glueOp e ρ := by
  ext i j
  simp [glueOp_apply, prod_mul_distrib]

theorem glueVec_smul (c : 𝓑 → ℂ) (v : ∀ b, Word (X b) q → ℂ) :
    glueVec e (fun b => c b • v b) = (∏ b, c b) • glueVec e v := by
  ext i
  simp [glueVec_apply, prod_mul_distrib]

variable [DecidableEq 𝓑]

theorem glueOp_sum {κ : 𝓑 → Type*} [∀ b, Fintype (κ b)] (ρ : ∀ b, κ b → Op (X b) q) :
    glueOp e (fun b => ∑ a, ρ b a) = ∑ a : ∀ b, κ b, glueOp e fun b => ρ b (a b) := by
  ext i j
  simp only [glueOp_apply, Matrix.sum_apply, Fintype.prod_sum]

/-- The average of the glued vectors over independent choices on the parts. -/
theorem average_glueVec {κ : 𝓑 → Type*} [∀ b, Fintype (κ b)] (p : ∀ b, κ b → ℂ)
    (v : ∀ b, κ b → Word (X b) q → ℂ) :
    ∑ a : ∀ b, κ b, (∏ b, p b (a b)) • vecMulVec (glueVec e fun b => v b (a b))
        (star (glueVec e fun b => v b (a b))) =
      glueOp e fun b => ∑ a, p b a • vecMulVec (v b a) (star (v b a)) := by
  rw [glueOp_sum]
  exact sum_congr rfl fun a _ => by rw [glueOp_smul, vecMulVec_glueVec]

theorem codeDensity_glueVec {M : 𝓑 → Type*} [∀ b, Fintype (M b)] (v : ∀ b, M b → Word (X b) q → ℂ) :
    codeDensity (fun L : ∀ b, M b => glueVec e fun b => v b (L b)) =
      glueOp e fun b => codeDensity (v b) := by
  simp only [codeDensity, glueOp_smul, glueOp_sum, vecMulVec_glueVec, Fintype.card_pi, Nat.cast_prod,
    prod_inv_distrib]

variable [Fintype V] [DecidableEq V] [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]

theorem glueOp_mul (ρ ρ' : ∀ b, Op (X b) q) :
    glueOp e ρ * glueOp e ρ' = glueOp e fun b => ρ b * ρ' b := by
  ext i j
  simp only [mul_apply, glueOp_apply, ← prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact (parts e).sum_comp fun f => ∏ b, ρ b (parts e i b) (f b) * ρ' b (f b) (parts e j b)

theorem glueOp_mulVec (ρ : ∀ b, Op (X b) q) (v : ∀ b, Word (X b) q → ℂ) :
    glueOp e ρ *ᵥ glueVec e v = glueVec e fun b => ρ b *ᵥ v b := by
  ext i
  simp only [mulVec, dotProduct, glueOp_apply, glueVec_apply, ← prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact (parts e).sum_comp fun f => ∏ b, ρ b (parts e i b) (f b) * v b (f b)

theorem star_glueVec_dotProduct (v v' : ∀ b, Word (X b) q → ℂ) :
    star (glueVec e v) ⬝ᵥ glueVec e v' = ∏ b, star (v b) ⬝ᵥ v' b := by
  simp only [dotProduct, Pi.star_apply, glueVec_apply, star_prod, ← prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact (parts e).sum_comp fun f => ∏ b, star (v b (f b)) * v' b (f b)

theorem trace_glueOp (ρ : ∀ b, Op (X b) q) : trace (glueOp e ρ) = ∏ b, trace (ρ b) := by
  simp only [trace, diag_apply, glueOp_apply]
  rw [Fintype.prod_sum]
  exact (parts e).sum_comp fun f => ∏ b, ρ b (f b) (f b)

omit [DecidableEq 𝓑] [DecidableEq V] [∀ b, DecidableEq (X b)] in
theorem productOp_eq_glueOp (ξ : V → Matrix (Fin q) (Fin q) ℂ) :
    productOp ξ = glueOp e fun b => productOp fun x => ξ (e ⟨b, x⟩) := by
  ext i j
  rw [productOp_apply, glueOp_apply, ← e.prod_comp, Fintype.prod_sigma]
  rfl

omit [DecidableEq 𝓑] [DecidableEq V] [∀ b, DecidableEq (X b)] in
/-- One-site matrices that are given on the parts. -/
theorem glueOp_productOp (η : ∀ b, X b → Matrix (Fin q) (Fin q) ℂ) :
    glueOp e (fun b => productOp (η b)) = productOp fun x => η (e.symm x).1 (e.symm x).2 := by
  rw [productOp_eq_glueOp e]
  refine congrArg (glueOp e) (funext fun b => congrArg productOp (funext fun x => ?_))
  have h1 : ∀ p : Σ b, X b, p = ⟨b, x⟩ → η b x = η p.1 p.2 := by rintro _ rfl; rfl
  exact h1 _ (e.symm_apply_apply ⟨b, x⟩)

theorem glueOp_posSemidef {ρ : ∀ b, Op (X b) q} (h : ∀ b, (ρ b).PosSemidef) :
    (glueOp e ρ).PosSemidef := by
  have h1 : glueOp e ρ = (glueOp e fun b => CkgGap.hermFn (h b).1 Real.sqrt)ᴴ *
      glueOp e fun b => CkgGap.hermFn (h b).1 Real.sqrt := by
    rw [glueOp_conjTranspose, glueOp_mul]
    refine congrArg (glueOp e) (funext fun b => ?_)
    rw [(CkgGap.hermFn_isHermitian (h b).1 _).eq, CkgGap.hermFn_sqrt_sq (h b)]
  rw [h1]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq 𝓑] [DecidableEq V] [∀ b, DecidableEq (X b)] in
theorem glueOp_one : glueOp e (fun b => (1 : Op (X b) q)) = 1 := by
  ext i j
  simp only [glueOp_apply, one_apply, Fintype.prod_ite_zero, prod_const_one]
  exact if_congr (funext_iff.symm.trans (parts e).injective.eq_iff) rfl rfl

theorem vnorm_glueVec (v : ∀ b, Word (X b) q → ℂ) :
    vnorm (glueVec e v) = ∏ b, vnorm (v b) := by
  have h : ((vnorm (glueVec e v) ^ 2 : ℝ) : ℂ) = ((∏ b, vnorm (v b)) ^ 2 : ℝ) := by
    rw [← star_dotProduct_self, star_glueVec_dotProduct, ← prod_pow, Complex.ofReal_prod]
    exact prod_congr rfl fun b _ => star_dotProduct_self (v b)
  exact (pow_left_inj₀ (vnorm_nonneg _) (prod_nonneg fun b _ => vnorm_nonneg _) two_ne_zero).mp
    (Complex.ofReal_injective h)

/-! ### Some of the factors -/

/-- The sites in the parts with labels in `A`. -/
def region (e : (Σ b, X b) ≃ V) (A : Finset 𝓑) : Finset V := {x | (e.symm x).1 ∈ A}

omit [Fintype 𝓑] [DecidableEq V] [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] in
theorem mem_region {A : Finset 𝓑} {x : V} : x ∈ region e A ↔ (e.symm x).1 ∈ A := by simp [region]

omit [Fintype 𝓑] [DecidableEq V] [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] in
theorem mem_region_apply {A : Finset 𝓑} (p : Σ b, X b) : e p ∈ region e A ↔ p.1 ∈ A := by
  rw [mem_region, e.symm_apply_apply]

/-- The partition of `region e A` into the parts with labels in `A`. -/
def subParts (e : (Σ b, X b) ≃ V) (A : Finset 𝓑) : (Σ b : A, X b) ≃ region e A where
  toFun p := ⟨e ⟨p.1, p.2⟩, (mem_region_apply e _).mpr p.1.2⟩
  invFun x := ⟨⟨(e.symm x).1, (mem_region e).mp x.2⟩, (e.symm x).2⟩
  left_inv := by
    rintro ⟨⟨b, hb⟩, x⟩
    have h : ∀ (p : Σ b, X b) (hp : p.1 ∈ A), p = ⟨b, x⟩ →
        (⟨⟨p.1, hp⟩, p.2⟩ : Σ b : A, X b) = ⟨⟨b, hb⟩, x⟩ := by rintro _ _ rfl; rfl
    exact h _ _ (e.symm_apply_apply ⟨b, x⟩)
  right_inv x := Subtype.ext (e.apply_symm_apply x)

/-- The tensor product of the operators `ρ b` for `b ∈ A`, with the identity on the other sites. -/
def glueOn (e : (Σ b, X b) ≃ V) (A : Finset 𝓑) (ρ : ∀ b, Op (X b) q) : Op V q :=
  glueOp e fun b => if b ∈ A then ρ b else 1

omit [∀ b, DecidableEq (X b)] in
theorem glueOn_eq_embed (A : Finset 𝓑) (ρ : ∀ b, Op (X b) q) :
    glueOn e A ρ = embed (region e A) (glueOp (subParts e A) fun b => ρ b) := by
  ext i j
  have h1 : ∀ b ∈ Aᶜ, (if b ∈ A then ρ b else 1) (parts e i b) (parts e j b) =
      if parts e i b = parts e j b then 1 else 0 := fun b hb => by
    rw [if_neg (mem_compl.mp hb), one_apply]
  have h2 : AgreeOff (region e A) i j ↔ ∀ b ∈ Aᶜ, parts e i b = parts e j b := by
    refine ⟨fun h b hb => funext fun x => h _ ?_, fun h x hx => ?_⟩
    · rw [mem_region_apply]
      exact mem_compl.mp hb
    · have h3 := congrFun (h (e.symm x).1 (mem_compl.mpr fun h' => hx ((mem_region e).mpr h')))
        (e.symm x).2
      change i (e (e.symm x)) = j (e (e.symm x)) at h3
      rwa [e.apply_symm_apply] at h3
  rw [glueOn, glueOp_apply, ← prod_mul_prod_compl A, prod_congr rfl h1, prod_ite_zero, prod_const_one,
    embed_apply, if_congr h2 rfl rfl]
  by_cases h : ∀ b ∈ Aᶜ, parts e i b = parts e j b
  · rw [if_pos h, if_pos h, mul_one, glueOp_apply, ← prod_coe_sort A]
    exact prod_congr rfl fun b _ => by rw [if_pos b.2]; rfl
  · rw [if_neg h, if_neg h, mul_zero]

omit [∀ b, DecidableEq (X b)] in
theorem supportedOn_glueOn (A : Finset 𝓑) (ρ : ∀ b, Op (X b) q) :
    SupportedOn (region e A) (glueOn e A ρ) := by
  rw [glueOn_eq_embed]
  exact supportedOn_embed _ _

theorem glueOn_mul (A : Finset 𝓑) (ρ ρ' : ∀ b, Op (X b) q) :
    glueOn e A ρ * glueOn e A ρ' = glueOn e A fun b => ρ b * ρ' b := by
  rw [glueOn, glueOn, glueOp_mul]
  refine congrArg (glueOp e) (funext fun b => ?_)
  split_ifs
  exacts [rfl, Matrix.one_mul 1]

theorem glueOn_mul_glueOn {A B : Finset 𝓑} (h : Disjoint A B) (ρ : ∀ b, Op (X b) q) :
    glueOn e A ρ * glueOn e B ρ = glueOn e (A ∪ B) ρ := by
  rw [glueOn, glueOn, glueOp_mul]
  refine congrArg (glueOp e) (funext fun b => ?_)
  by_cases hA : b ∈ A
  · simp [hA, disjoint_left.mp h hA]
  · by_cases hB : b ∈ B <;> simp [hA, hB]

omit [DecidableEq V] [∀ b, DecidableEq (X b)] in
theorem glueOn_empty (ρ : ∀ b, Op (X b) q) : glueOn e ∅ ρ = 1 := by
  simp [glueOn, glueOp_one]

omit [Fintype V] [DecidableEq V] [∀ b, DecidableEq (X b)] in
theorem glueOn_univ (ρ : ∀ b, Op (X b) q) : glueOn e univ ρ = glueOp e ρ := by
  simp [glueOn]

theorem norm_glueOn_singleton_le (b : 𝓑) (ρ : ∀ b, Op (X b) q) : ‖glueOn e {b} ρ‖ ≤ ‖ρ b‖ := by
  rw [glueOn_eq_embed]
  refine (norm_embed_le _).trans ?_
  have h : (glueOp (subParts e {b}) fun b' => ρ b') = (ρ b).submatrix
      (fun w => parts (subParts e {b}) w ⟨b, mem_singleton_self b⟩)
      fun w => parts (subParts e {b}) w ⟨b, mem_singleton_self b⟩ := by
    ext i j
    rw [glueOp_apply, Fintype.prod_eq_single ⟨b, mem_singleton_self b⟩ fun b' hb' =>
      absurd (Subsingleton.elim b' _) hb']
    rfl
  have hinj : Function.Injective fun w : region e {b} → Fin q =>
      parts (subParts e {b}) w ⟨b, mem_singleton_self b⟩ := fun w w' hw => by
    refine (parts (subParts e {b})).injective (funext fun b' => ?_)
    rw [Subsingleton.elim b' ⟨b, mem_singleton_self b⟩]
    exact hw
  rw [h]
  exact norm_submatrix_le _ hinj hinj

theorem norm_glueOn_le (A : Finset 𝓑) (ρ : ∀ b, Op (X b) q) : ‖glueOn e A ρ‖ ≤ ∏ b ∈ A, ‖ρ b‖ := by
  induction A using Finset.induction_on with
  | empty =>
    rw [glueOn_empty, prod_empty]
    exact norm_one_submatrix_le Function.injective_id
  | insert b A hb ih =>
    rw [insert_eq, ← glueOn_mul_glueOn e (disjoint_singleton_left.mpr hb), ← insert_eq,
      prod_insert hb]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_glueOn_singleton_le e b ρ) ih (norm_nonneg _)
      (norm_nonneg _))

theorem norm_glueOp_le (ρ : ∀ b, Op (X b) q) : ‖glueOp e ρ‖ ≤ ∏ b, ‖ρ b‖ := by
  rw [← glueOn_univ]
  exact norm_glueOn_le e univ ρ

end Glue

/-! ### Gluing hidden messages -/

/-- A product of factors that are within `δ` of numbers of size at most one. -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a m : ι → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ i ∈ s, ‖m i‖ ≤ 1) (ha : ∀ i ∈ s, ‖a i - m i‖ ≤ δ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, m i‖ ≤ (1 + δ) ^ #s - 1 ∧ ‖∏ i ∈ s, m i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hm j (mem_insert_of_mem hj))
      fun j hj => ha j (mem_insert_of_mem hj)
    have h3 := ha i (mem_insert_self i s)
    have h4 := hm i (mem_insert_self i s)
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    refine ⟨?_, (norm_mul_le _ _).trans (mul_le_one₀ h4 (norm_nonneg _) h2)⟩
    have e : a i * ∏ j ∈ s, a j - m i * ∏ j ∈ s, m j =
        (a i - m i) * (∏ j ∈ s, a j - ∏ j ∈ s, m j) + (a i - m i) * ∏ j ∈ s, m j +
          m i * (∏ j ∈ s, a j - ∏ j ∈ s, m j) := by ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    calc _ ≤ δ * ((1 + δ) ^ #s - 1) + δ * 1 + 1 * ((1 + δ) ^ #s - 1) := by
          refine add_le_add (add_le_add ?_ ?_) ?_ <;> refine (norm_mul_le _ _).trans ?_
          · exact mul_le_mul h3 h1 (norm_nonneg _) hδ
          · exact mul_le_mul h3 h2 (norm_nonneg _) hδ
          · exact mul_le_mul h4 h1 (norm_nonneg _) zero_le_one
      _ = (1 + δ) ^ (#s + 1) - 1 := by ring

theorem one_add_pow_sub_one_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    (1 + δ) ^ n - 1 ≤ 2 ^ n * δ := by
  have h : (1 + δ) ^ n - 1 ≤ (2 ^ n - 1) * δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 0 ≤ (1 + δ) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
      calc (1 + δ) ^ (n + 1) - 1 = ((1 + δ) ^ n - 1) * (1 + δ) + δ := by ring
        _ ≤ ((1 + δ) ^ n - 1) * 2 + δ := by gcongr; linarith
        _ ≤ (2 ^ n - 1) * δ * 2 + δ := by gcongr
        _ = (2 ^ (n + 1) - 1) * δ := by ring
  linarith

section GlueHides
variable {𝓑 : Type*} [Fintype 𝓑] [DecidableEq 𝓑] {X : 𝓑 → Type*} {V : Type*} {q : ℕ} [NeZero q]
  [Fintype V] [DecidableEq V] [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]
  {M : 𝓑 → Type*} [∀ b, DecidableEq (M b)]

/-- The defect of a glued code for a product of one-site unitaries. -/
theorem norm_defect_weyl_le (e : (Σ b, X b) ≃ V) {k : ℕ} {δ : ℝ}
    {ξ : ∀ b, M b → X b → Matrix (Fin q) (Fin q) ℂ} {v : ∀ b, M b → Word (X b) q → ℂ}
    (hξ : ∀ b L x, (ξ b L x).PosSemidef ∧ trace (ξ b L x) = 1) (hδ : 0 ≤ δ)
    (h : ∀ b, Hides k δ (ξ b) (v b)) {T : Finset V} (hT : #T ≤ k) (w : T → Fin q × Fin q)
    (L L' : ∀ b, M b) :
    ‖defect (fun (L : ∀ b, M b) x => ξ (e.symm x).1 (L (e.symm x).1) (e.symm x).2)
      (fun L => glueVec e fun b => v b (L b)) L L' (weyl w)‖ ≤ (1 + δ) ^ Fintype.card 𝓑 - 1 := by
  set N : V → Matrix (Fin q) (Fin q) ℂ := fun x => if h : x ∈ T then siteWeyl (w ⟨x, h⟩) else 1
    with hN
  have h1 : weyl w = glueOp e fun b => productOp fun x => N (e ⟨b, x⟩) := by
    rw [LocalStability.weyl_eq_productOp, productOp_eq_glueOp e]
  have h2 : ∀ b, ‖(productOp fun x => N (e ⟨b, x⟩) : Op (X b) q)‖ ≤ 1 := fun b => by
    have h3 : (productOp fun x => N (e ⟨b, x⟩) : Op (X b) q) ∈ unitary (Op (X b) q) :=
      productOp_mem_unitary fun x => by
        simp only [hN]
        split_ifs
        exacts [siteWeyl_mem_unitary _, one_mem _]
    exact (CStarRing.norm_of_mem_unitary h3).le
  have h3 : ∀ b, SupportedOn {x : X b | e ⟨b, x⟩ ∈ T}
      (productOp fun x => N (e ⟨b, x⟩) : Op (X b) q) := fun b =>
    QuantumCode.supportedOn_productOp fun x hx => dif_neg (by simpa using hx)
  have h4 : ∀ b, #{x : X b | e ⟨b, x⟩ ∈ T} ≤ k := fun b =>
    (card_le_card_of_injOn (fun x => e ⟨b, x⟩) (fun x hx => (mem_filter.mp hx).2)
      fun x _ y _ hxy => by simpa using e.injective hxy).trans hT
  rw [defect, ← glueOp_productOp e fun b => ξ b (L b), h1, glueOp_mulVec, star_glueVec_dotProduct,
    glueOp_mul, trace_glueOp, if_congr funext_iff rfl rfl, ← Fintype.prod_ite_zero]
  refine (norm_prod_sub_prod_le univ hδ (fun b _ => ?_) fun b _ => ?_).1
  · split_ifs
    · exact (norm_trace_productOp_mul_le (hξ b (L b)) _).trans (h2 b)
    · simp
  · exact (h b _ (h4 b) _ (h3 b) (L b) (L' b)).trans (mul_le_of_le_one_right hδ (h2 b))

/-- **Gluing hidden messages.** A test is a combination of products of one-site unitaries. For each
of them the matrix element is a product over the parts. -/
theorem hides_glueVec (e : (Σ b, X b) ≃ V) {k : ℕ} {δ : ℝ}
    {ξ : ∀ b, M b → X b → Matrix (Fin q) (Fin q) ℂ} {v : ∀ b, M b → Word (X b) q → ℂ}
    (hξ : ∀ b L x, (ξ b L x).PosSemidef ∧ trace (ξ b L x) = 1) (hδ : 0 ≤ δ)
    (h : ∀ b, Hides k δ (ξ b) (v b)) :
    Hides k ((q : ℝ) ^ (2 * k) * ((1 + δ) ^ Fintype.card 𝓑 - 1))
      (fun (L : ∀ b, M b) x => ξ (e.symm x).1 (L (e.symm x).1) (e.symm x).2)
      fun L => glueVec e fun b => v b (L b) := by
  intro T hT W hW L L'
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h0 : 0 ≤ (1 + δ) ^ Fintype.card 𝓑 - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  change ‖defect (fun (L : ∀ b, M b) x => ξ (e.symm x).1 (L (e.symm x).1) (e.symm x).2)
    (fun L => glueVec e fun b => v b (L b)) L L' W‖ ≤ _
  conv_lhs => rw [← hW.sum_weyl]
  rw [defect_sum]
  simp only [defect_smul]
  calc _ ≤ ∑ w : T → Fin q × Fin q, ‖weylCoeff W w‖ * ((1 + δ) ^ Fintype.card 𝓑 - 1) :=
        norm_sum_le_of_le _ fun w _ => (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_defect_weyl_le e hξ hδ h hT w L L') (norm_nonneg _))
    _ = (∑ w : T → Fin q × Fin q, ‖weylCoeff W w‖) * ((1 + δ) ^ Fintype.card 𝓑 - 1) :=
        (sum_mul _ _ _).symm
    _ ≤ ((q : ℝ) ^ (2 * k) * ‖W‖) * ((1 + δ) ^ Fintype.card 𝓑 - 1) := by
        refine mul_le_mul_of_nonneg_right ((sum_norm_weylCoeff_le T W).trans ?_) h0
        gcongr
        exact hq
    _ = (q : ℝ) ^ (2 * k) * ((1 + δ) ^ Fintype.card 𝓑 - 1) * ‖W‖ := by ring

end GlueHides

/-! ### Gluing label generators -/

section Generators
variable {𝓑 : Type*} [Fintype 𝓑] [DecidableEq 𝓑] {X : 𝓑 → Type*} {V S : Type*} [Fintype S]
  {q m k : ℕ}

/-- The block generator: every part `X b` has its own seed. -/
def glueGen (e : (Σ b, X b) ≃ V) (Mgen : ∀ b, X b → Matrix (Fin (m + 2)) S (ZMod q)) (x : V) :
    Matrix (Fin (m + 2)) (𝓑 × S) (ZMod q) :=
  of fun i p => if p.1 = (e.symm x).1 then Mgen (e.symm x).1 (e.symm x).2 i p.2 else 0

theorem glueGen_mulVec (e : (Σ b, X b) ≃ V) (Mgen : ∀ b, X b → Matrix (Fin (m + 2)) S (ZMod q))
    (x : V) (l : 𝓑 × S → ZMod q) :
    glueGen e Mgen x *ᵥ l = Mgen (e.symm x).1 (e.symm x).2 *ᵥ fun s => l ((e.symm x).1, s) := by
  ext i
  simp only [mulVec, dotProduct, glueGen, of_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (e.symm x).1 fun b hb => sum_eq_zero fun s _ => by rw [if_neg hb, zero_mul]]
  exact sum_congr rfl fun s _ => by rw [if_pos rfl]

theorem smallUniform_glueGen (e : (Σ b, X b) ≃ V)
    {Mgen : ∀ b, X b → Matrix (Fin (m + 2)) S (ZMod q)} (h : ∀ b, SmallUniform k (Mgen b)) :
    SmallUniform k (glueGen e Mgen) := by
  intro T hT y
  have hinj : ∀ b, Function.Injective fun z : X b => e ⟨b, z⟩ := fun b z z' hz => by
    simpa using e.injective hz
  have h1 : ∀ b, #(T.preimage (fun z : X b => e ⟨b, z⟩) (hinj b).injOn) ≤ k := fun b =>
    (card_le_card_of_injOn (fun z => e ⟨b, z⟩) (fun z hz => by simpa using hz) (hinj b).injOn).trans hT
  choose l hl using fun b => h b _ (h1 b) fun z => y (e ⟨b, z⟩)
  refine ⟨fun p => l p.1 p.2, fun x hx => ?_⟩
  have h2 : e ⟨(e.symm x).1, (e.symm x).2⟩ = x := e.apply_symm_apply x
  rw [glueGen_mulVec]
  exact (hl _ _ (mem_preimage.mpr (by rwa [h2]))).trans (by rw [h2])

theorem shortLabel_glueGen [NeZero q] (e : (Σ b, X b) ≃ V)
    (Mgen : ∀ b, X b → Matrix (Fin (m + 2)) S (ZMod q)) (a : V → Fin q × Fin q) (l : 𝓑 × S → ZMod q)
    (s : V → Fin (m + 2) → ZMod q) (x : V) :
    shortLabel (glueGen e Mgen) a l s x = shortLabel (Mgen (e.symm x).1)
      (fun z => a (e ⟨(e.symm x).1, z⟩)) (fun j => l ((e.symm x).1, j))
      (fun z => s (e ⟨(e.symm x).1, z⟩)) (e.symm x).2 := by
  have h2 : e ⟨(e.symm x).1, (e.symm x).2⟩ = x := e.apply_symm_apply x
  rw [shortLabel, shortLabel, glueGen_mulVec, h2]

end Generators

end HidingCode

/-! ### Tiles -/

section Tiles
open HidingCode
variable {Λ 𝓑 : Type*} {q : ℕ}

/-- The tensor product of vectors on the tiles `{x // π x = b}`. -/
def fiberVec [Fintype 𝓑] (π : Λ → 𝓑) (v : ∀ b, Word {x // π x = b} q → ℂ) : Word Λ q → ℂ :=
  fun w => ∏ b, v b fun x => w x

/-- The tensor product of operators on the tiles `{x // π x = b}`. -/
def fiberOp [Fintype 𝓑] (π : Λ → 𝓑) (ρ : ∀ b, Op {x // π x = b} q) : Op Λ q :=
  of fun i j => ∏ b, ρ b (fun x => i x) fun x => j x

section All
variable [Fintype 𝓑] (π : Λ → 𝓑)

theorem fiberVec_apply (v : ∀ b, Word {x // π x = b} q → ℂ) (w : Word Λ q) :
    fiberVec π v w = ∏ b, v b fun x => w x := rfl

theorem fiberOp_apply (ρ : ∀ b, Op {x // π x = b} q) (i j : Word Λ q) :
    fiberOp π ρ i j = ∏ b, ρ b (fun x => i x) fun x => j x := rfl

theorem fiberOp_conjTranspose (ρ : ∀ b, Op {x // π x = b} q) :
    (fiberOp π ρ)ᴴ = fiberOp π fun b => (ρ b)ᴴ := glueOp_conjTranspose (Equiv.sigmaFiberEquiv π) ρ

theorem vecMulVec_fiberVec (v v' : ∀ b, Word {x // π x = b} q → ℂ) :
    vecMulVec (fiberVec π v) (star (fiberVec π v')) =
      fiberOp π fun b => vecMulVec (v b) (star (v' b)) :=
  vecMulVec_glueVec (Equiv.sigmaFiberEquiv π) v v'

theorem fiberVec_smul (c : 𝓑 → ℂ) (v : ∀ b, Word {x // π x = b} q → ℂ) :
    fiberVec π (fun b => c b • v b) = (∏ b, c b) • fiberVec π v :=
  glueVec_smul (Equiv.sigmaFiberEquiv π) c v

theorem fiberOp_smul (c : 𝓑 → ℂ) (ρ : ∀ b, Op {x // π x = b} q) :
    fiberOp π (fun b => c b • ρ b) = (∏ b, c b) • fiberOp π ρ :=
  glueOp_smul (Equiv.sigmaFiberEquiv π) c ρ

variable [DecidableEq 𝓑]

/-- The tensor product is linear in every factor. -/
theorem fiberOp_sum {κ : 𝓑 → Type*} [∀ b, Fintype (κ b)] (ρ : ∀ b, κ b → Op {x // π x = b} q) :
    fiberOp π (fun b => ∑ a, ρ b a) = ∑ a : ∀ b, κ b, fiberOp π fun b => ρ b (a b) :=
  glueOp_sum (Equiv.sigmaFiberEquiv π) ρ

/-- The average of the glued vectors over independent choices on the tiles. -/
theorem average_fiberVec {κ : 𝓑 → Type*} [∀ b, Fintype (κ b)] (p : ∀ b, κ b → ℂ)
    (v : ∀ b, κ b → Word {x // π x = b} q → ℂ) :
    ∑ a : ∀ b, κ b, (∏ b, p b (a b)) • vecMulVec (fiberVec π fun b => v b (a b))
        (star (fiberVec π fun b => v b (a b))) =
      fiberOp π fun b => ∑ a, p b a • vecMulVec (v b a) (star (v b a)) :=
  average_glueVec (Equiv.sigmaFiberEquiv π) p v

theorem codeDensity_fiberVec {M : 𝓑 → Type*} [∀ b, Fintype (M b)]
    (v : ∀ b, M b → Word {x // π x = b} q → ℂ) :
    codeDensity (fun L : ∀ b, M b => fiberVec π fun b => v b (L b)) =
      fiberOp π fun b => codeDensity (v b) := codeDensity_glueVec (Equiv.sigmaFiberEquiv π) v

variable [Fintype Λ]

theorem productOp_eq_fiberOp (ξ : Λ → Matrix (Fin q) (Fin q) ℂ) :
    productOp ξ = fiberOp π fun b => productOp fun x : {x // π x = b} => ξ x :=
  productOp_eq_glueOp (Equiv.sigmaFiberEquiv π) ξ

/-- One-site matrices that are given on the tiles. -/
theorem fiberOp_productOp (η : ∀ b, {x // π x = b} → Matrix (Fin q) (Fin q) ℂ) :
    fiberOp π (fun b => productOp (η b)) = productOp fun x => η (π x) ⟨x, rfl⟩ :=
  glueOp_productOp (Equiv.sigmaFiberEquiv π) η

theorem fiberOp_one : fiberOp π (fun b => (1 : Op {x // π x = b} q)) = 1 :=
  glueOp_one (Equiv.sigmaFiberEquiv π)

variable [DecidableEq Λ]

theorem fiberOp_mul (ρ ρ' : ∀ b, Op {x // π x = b} q) :
    fiberOp π ρ * fiberOp π ρ' = fiberOp π fun b => ρ b * ρ' b :=
  glueOp_mul (Equiv.sigmaFiberEquiv π) ρ ρ'

theorem fiberOp_mulVec (ρ : ∀ b, Op {x // π x = b} q) (v : ∀ b, Word {x // π x = b} q → ℂ) :
    fiberOp π ρ *ᵥ fiberVec π v = fiberVec π fun b => ρ b *ᵥ v b :=
  glueOp_mulVec (Equiv.sigmaFiberEquiv π) ρ v

theorem star_fiberVec_dotProduct (v v' : ∀ b, Word {x // π x = b} q → ℂ) :
    star (fiberVec π v) ⬝ᵥ fiberVec π v' = ∏ b, star (v b) ⬝ᵥ v' b :=
  star_glueVec_dotProduct (Equiv.sigmaFiberEquiv π) v v'

theorem vnorm_fiberVec (v : ∀ b, Word {x // π x = b} q → ℂ) :
    vnorm (fiberVec π v) = ∏ b, vnorm (v b) := vnorm_glueVec (Equiv.sigmaFiberEquiv π) v

theorem trace_fiberOp (ρ : ∀ b, Op {x // π x = b} q) : trace (fiberOp π ρ) = ∏ b, trace (ρ b) :=
  trace_glueOp (Equiv.sigmaFiberEquiv π) ρ

theorem fiberOp_posSemidef {ρ : ∀ b, Op {x // π x = b} q} (h : ∀ b, (ρ b).PosSemidef) :
    (fiberOp π ρ).PosSemidef := glueOp_posSemidef (Equiv.sigmaFiberEquiv π) h

theorem norm_fiberOp_le (ρ : ∀ b, Op {x // π x = b} q) : ‖fiberOp π ρ‖ ≤ ∏ b, ‖ρ b‖ :=
  norm_glueOp_le (Equiv.sigmaFiberEquiv π) ρ

section Hidden
variable [NeZero q] {M : 𝓑 → Type*} [∀ b, DecidableEq (M b)] {k : ℕ} {δ : ℝ} {δ' : 𝓑 → ℝ}
  {ξ : ∀ b, M b → {x // π x = b} → Matrix (Fin q) (Fin q) ℂ}
  {v : ∀ b, M b → Word {x // π x = b} q → ℂ}

/-- **Gluing hidden messages**, with an error that is linear in the number of tiles as long as this
number is at most `1 / δ`. -/
theorem hides_fiberVec_pow (hξ : ∀ b L x, (ξ b L x).PosSemidef ∧ trace (ξ b L x) = 1) (hδ : 0 ≤ δ)
    (hδ' : ∀ b, δ' b ≤ δ) (h : ∀ b, Hides k (δ' b) (ξ b) (v b)) :
    Hides k ((q : ℝ) ^ (2 * k) * ((1 + δ) ^ Fintype.card 𝓑 - 1))
      (fun (L : ∀ b, M b) x => ξ (π x) (L (π x)) ⟨x, rfl⟩) fun L => fiberVec π fun b => v b (L b) :=
  hides_glueVec (Equiv.sigmaFiberEquiv π) hξ hδ fun b => (h b).mono (hδ' b)

/-- **Gluing hidden messages.** If the vectors `v b` hide the densities `ξ b` on the tiles, then their
tensor products hide the products of these densities. -/
theorem hides_fiberVec (hξ : ∀ b L x, (ξ b L x).PosSemidef ∧ trace (ξ b L x) = 1) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hδ' : ∀ b, δ' b ≤ δ) (h : ∀ b, Hides k (δ' b) (ξ b) (v b)) :
    Hides k ((q : ℝ) ^ (2 * k) * 2 ^ Fintype.card 𝓑 * δ)
      (fun (L : ∀ b, M b) x => ξ (π x) (L (π x)) ⟨x, rfl⟩) fun L => fiberVec π fun b => v b (L b) :=
  (hides_fiberVec_pow π hξ hδ hδ' h).mono (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (one_add_pow_sub_one_le hδ hδ1 _) (by positivity))

end Hidden
end All

/-! ### Some of the tiles -/

section Some
variable [Fintype Λ] [DecidableEq 𝓑] (π : Λ → 𝓑) {A B : Finset 𝓑}

/-- The sites in the tiles with labels in `A`. -/
def tileSites (A : Finset 𝓑) : Finset Λ := {x | π x ∈ A}

theorem mem_tileSites {x : Λ} : x ∈ tileSites π A ↔ π x ∈ A := by simp [tileSites]

theorem mem_tileSites_of_fiber (b : A) (x : {x // π x = b}) : (x : Λ) ∈ tileSites π A := by
  rw [mem_tileSites, x.2]
  exact b.2

/-- The tensor product of the operators `ρ b` over the tiles with labels in `A`, with the identity on
the other sites. -/
def fiberOpOn [Fintype 𝓑] (A : Finset 𝓑) (ρ : ∀ b, Op {x // π x = b} q) : Op Λ q :=
  fiberOp π fun b => if b ∈ A then ρ b else 1

/-- The tensor product of vectors over the tiles with labels in `A`, as a vector on the sites of these
tiles. -/
def fiberVecOn (A : Finset 𝓑) (v : ∀ b : A, Word {x // π x = b} q → ℂ) : Word (tileSites π A) q → ℂ :=
  fun w => ∏ b : A, v b fun x => w ⟨x, mem_tileSites_of_fiber π b x⟩

/-- The tensor product of operators over the tiles with labels in `A`, as an operator on the sites of
these tiles. -/
def fiberOpSub (A : Finset 𝓑) (ρ : ∀ b : A, Op {x // π x = b} q) : Op (tileSites π A) q :=
  of fun i j => ∏ b : A, ρ b (fun x => i ⟨x, mem_tileSites_of_fiber π b x⟩)
    fun x => j ⟨x, mem_tileSites_of_fiber π b x⟩

/-- The calculus of `HidingCode.glueVec` applies to `fiberVecOn`. -/
theorem fiberVecOn_eq_glueVec (v : ∀ b : A, Word {x // π x = b} q → ℂ) :
    fiberVecOn π A v = glueVec (X := fun b : A => {x // π x = b})
      (subParts (Equiv.sigmaFiberEquiv π) A) v := rfl

/-- The calculus of `HidingCode.glueOp` applies to `fiberOpSub`. -/
theorem fiberOpSub_eq_glueOp (ρ : ∀ b : A, Op {x // π x = b} q) :
    fiberOpSub π A ρ = glueOp (X := fun b : A => {x // π x = b})
      (subParts (Equiv.sigmaFiberEquiv π) A) ρ := rfl

theorem codeDensity_fiberVecOn {M : A → Type*} [∀ b, Fintype (M b)]
    (v : ∀ b : A, M b → Word {x // π x = b} q → ℂ) :
    codeDensity (fun L : ∀ b, M b => fiberVecOn π A fun b => v b (L b)) =
      fiberOpSub π A fun b => codeDensity (v b) :=
  codeDensity_glueVec (subParts (Equiv.sigmaFiberEquiv π) A) v

/-- A product of one-site matrices on the tiles in `A`. -/
theorem fiberOpSub_productOp (η : ∀ b : A, {x // π x = b} → Matrix (Fin q) (Fin q) ℂ) :
    fiberOpSub π A (fun b => productOp (η b)) =
      productOp fun x : tileSites π A => η ⟨π x, (mem_tileSites π).mp x.2⟩ ⟨x, rfl⟩ :=
  glueOp_productOp (subParts (Equiv.sigmaFiberEquiv π) A) η

/-- The average of the glued vectors over independent choices on the tiles in `A`. -/
theorem average_fiberVecOn {κ : A → Type*} [∀ b, Fintype (κ b)] (p : ∀ b, κ b → ℂ)
    (v : ∀ b : A, κ b → Word {x // π x = b} q → ℂ) :
    ∑ a : ∀ b, κ b, (∏ b, p b (a b)) • vecMulVec (fiberVecOn π A fun b => v b (a b))
        (star (fiberVecOn π A fun b => v b (a b))) =
      fiberOpSub π A fun b => ∑ a, p b a • vecMulVec (v b a) (star (v b a)) :=
  average_glueVec (subParts (Equiv.sigmaFiberEquiv π) A) p v

variable [DecidableEq Λ]

section Hidden
variable [NeZero q] {M : A → Type*} [∀ b, DecidableEq (M b)] {k : ℕ} {δ : ℝ} {δ' : A → ℝ}
  {ξ : ∀ b : A, M b → {x // π x = b} → Matrix (Fin q) (Fin q) ℂ}
  {v : ∀ b : A, M b → Word {x // π x = b} q → ℂ}

/-- `hides_fiberVec_pow` for the tiles with labels in `A`. -/
theorem hides_fiberVecOn_pow (hξ : ∀ b L x, (ξ b L x).PosSemidef ∧ trace (ξ b L x) = 1) (hδ : 0 ≤ δ)
    (hδ' : ∀ b, δ' b ≤ δ) (h : ∀ b, Hides k (δ' b) (ξ b) (v b)) :
    Hides k ((q : ℝ) ^ (2 * k) * ((1 + δ) ^ #A - 1))
      (fun (L : ∀ b, M b) (x : tileSites π A) => ξ ⟨π x, (mem_tileSites π).mp x.2⟩
        (L ⟨π x, (mem_tileSites π).mp x.2⟩) ⟨x, rfl⟩)
      fun L => fiberVecOn π A fun b => v b (L b) := by
  have h1 := hides_glueVec (subParts (Equiv.sigmaFiberEquiv π) A) hξ hδ fun b => (h b).mono (hδ' b)
  rwa [Fintype.card_coe] at h1

/-- `hides_fiberVec` for the tiles with labels in `A`. -/
theorem hides_fiberVecOn (hξ : ∀ b L x, (ξ b L x).PosSemidef ∧ trace (ξ b L x) = 1) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hδ' : ∀ b, δ' b ≤ δ) (h : ∀ b, Hides k (δ' b) (ξ b) (v b)) :
    Hides k ((q : ℝ) ^ (2 * k) * 2 ^ #A * δ)
      (fun (L : ∀ b, M b) (x : tileSites π A) => ξ ⟨π x, (mem_tileSites π).mp x.2⟩
        (L ⟨π x, (mem_tileSites π).mp x.2⟩) ⟨x, rfl⟩)
      fun L => fiberVecOn π A fun b => v b (L b) :=
  (hides_fiberVecOn_pow π hξ hδ hδ' h).mono (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (one_add_pow_sub_one_le hδ hδ1 _) (by positivity))

end Hidden

variable [Fintype 𝓑] {ρ ρ' : ∀ b, Op {x // π x = b} q}

theorem tileSites_compl : tileSites π Aᶜ = (tileSites π A)ᶜ := by ext x; simp [tileSites]

theorem fiberOpOn_eq_embed (A : Finset 𝓑) (ρ : ∀ b, Op {x // π x = b} q) :
    fiberOpOn π A ρ = embed (tileSites π A) (fiberOpSub π A fun b => ρ b) :=
  glueOn_eq_embed (Equiv.sigmaFiberEquiv π) A ρ

/-- The input on the tiles in `A` is a uniform mixture of glued vectors. -/
theorem fiberOpOn_codeDensity (A : Finset 𝓑) {M : 𝓑 → Type*} [∀ b, Fintype (M b)]
    (v : ∀ b, M b → Word {x // π x = b} q → ℂ) :
    fiberOpOn π A (fun b => codeDensity (v b)) = embed (tileSites π A)
      (codeDensity fun L : ∀ b : A, M b => fiberVecOn π A fun b => v b (L b)) := by
  rw [fiberOpOn_eq_embed, codeDensity_fiberVecOn π fun b : A => v b]

/-- A product of one-site matrices on the tiles in `A`, as an operator on all sites. -/
theorem fiberOpOn_productOp (A : Finset 𝓑) (η : ∀ b, {x // π x = b} → Matrix (Fin q) (Fin q) ℂ) :
    fiberOpOn π A (fun b => productOp (η b)) =
      Transport.prodDens (tileSites π A) fun x => η (π x) ⟨x, rfl⟩ := by
  have h : (fun x => if x ∈ tileSites π A then η (π x) ⟨x, rfl⟩ else 1) =
      fun x => if π x ∈ A then η (π x) ⟨x, rfl⟩ else 1 :=
    funext fun x => if_congr (mem_tileSites π) rfl rfl
  rw [Transport.prodDens, h, fiberOpOn, ← fiberOp_productOp π fun b x => if b ∈ A then η b x else 1]
  refine congrArg (fiberOp π) (funext fun b => ?_)
  split_ifs
  exacts [rfl, productOp_one.symm]

theorem supportedOn_fiberOpOn (A : Finset 𝓑) (ρ : ∀ b, Op {x // π x = b} q) :
    SupportedOn (tileSites π A) (fiberOpOn π A ρ) := supportedOn_glueOn (Equiv.sigmaFiberEquiv π) A ρ

theorem supportedOn_fiberOpOn_compl (A : Finset 𝓑) (ρ : ∀ b, Op {x // π x = b} q) :
    SupportedOn (tileSites π A)ᶜ (fiberOpOn π Aᶜ ρ) := by
  rw [← tileSites_compl]
  exact supportedOn_fiberOpOn π Aᶜ ρ

omit [DecidableEq Λ] in
/-- The product over the tiles in `A` depends only on the factors on these tiles. -/
theorem fiberOpOn_congr (h : ∀ b ∈ A, ρ b = ρ' b) : fiberOpOn π A ρ = fiberOpOn π A ρ' :=
  congrArg (fiberOp π) (funext fun b => by
    by_cases hb : b ∈ A
    · rw [if_pos hb, if_pos hb, h b hb]
    · rw [if_neg hb, if_neg hb])

omit [DecidableEq Λ] in
theorem fiberOpOn_one (A : Finset 𝓑) : fiberOpOn π A (fun b => (1 : Op {x // π x = b} q)) = 1 := by
  rw [fiberOpOn, ← fiberOp_one π]
  exact congrArg (fiberOp π) (funext fun b => ite_self _)

omit [DecidableEq Λ] in
theorem fiberOpOn_conjTranspose (A : Finset 𝓑) (ρ : ∀ b, Op {x // π x = b} q) :
    (fiberOpOn π A ρ)ᴴ = fiberOpOn π A fun b => (ρ b)ᴴ := by
  rw [fiberOpOn, fiberOp_conjTranspose]
  refine congrArg (fiberOp π) (funext fun b => ?_)
  split_ifs
  exacts [rfl, conjTranspose_one]

omit [DecidableEq Λ] in
theorem fiberOpOn_univ (ρ : ∀ b, Op {x // π x = b} q) : fiberOpOn π univ ρ = fiberOp π ρ := by
  simp [fiberOpOn]

omit [DecidableEq Λ] in
theorem fiberOpOn_empty (ρ : ∀ b, Op {x // π x = b} q) : fiberOpOn π ∅ ρ = 1 := by
  simp [fiberOpOn, fiberOp_one]

theorem fiberOpOn_mul (A : Finset 𝓑) (ρ ρ' : ∀ b, Op {x // π x = b} q) :
    fiberOpOn π A ρ * fiberOpOn π A ρ' = fiberOpOn π A fun b => ρ b * ρ' b :=
  glueOn_mul (Equiv.sigmaFiberEquiv π) A ρ ρ'

theorem fiberOpOn_mul_fiberOpOn (h : Disjoint A B) (ρ : ∀ b, Op {x // π x = b} q) :
    fiberOpOn π A ρ * fiberOpOn π B ρ = fiberOpOn π (A ∪ B) ρ :=
  glueOn_mul_glueOn (Equiv.sigmaFiberEquiv π) h ρ

theorem fiberOpOn_commute (h : Disjoint A B) (ρ ρ' : ∀ b, Op {x // π x = b} q) :
    Commute (fiberOpOn π A ρ) (fiberOpOn π B ρ') :=
  (supportedOn_fiberOpOn π A ρ).commute (supportedOn_fiberOpOn π B ρ')
    (disjoint_left.mpr fun _ hx hx' =>
      disjoint_left.mp h ((mem_tileSites π).mp hx) ((mem_tileSites π).mp hx'))

theorem fiberOpOn_posSemidef (h : ∀ b ∈ A, (ρ b).PosSemidef) : (fiberOpOn π A ρ).PosSemidef :=
  fiberOp_posSemidef π fun b => by
    split_ifs with hb
    exacts [h b hb, .one]

theorem norm_fiberOpOn_le (A : Finset 𝓑) (ρ : ∀ b, Op {x // π x = b} q) :
    ‖fiberOpOn π A ρ‖ ≤ ∏ b ∈ A, ‖ρ b‖ := norm_glueOn_le (Equiv.sigmaFiberEquiv π) A ρ

/-- **Splitting off some tiles.** -/
theorem fiberOp_eq_mul (A : Finset 𝓑) (ρ : ∀ b, Op {x // π x = b} q) :
    fiberOp π ρ = fiberOpOn π A ρ * fiberOpOn π Aᶜ ρ := by
  rw [fiberOpOn_mul_fiberOpOn π disjoint_compl_right, union_compl, fiberOpOn_univ]

/-- New factors on the tiles in `A`, with the old factors on the other tiles. -/
theorem fiberOp_replace (A : Finset 𝓑) (ρ ρ' : ∀ b, Op {x // π x = b} q) :
    fiberOp π (fun b => if b ∈ A then ρ' b else ρ b) = fiberOpOn π A ρ' * fiberOpOn π Aᶜ ρ := by
  rw [fiberOp_eq_mul π A]
  congr 1
  · exact fiberOpOn_congr π fun b hb => if_pos hb
  · exact fiberOpOn_congr π fun b hb => if_neg (mem_compl.mp hb)

end Some

/-! ### The labels of Lemma 28 on tiles -/

section Labels
variable [DecidableEq 𝓑] {S : Type*} [Fintype S] {m k : ℕ} (π : Λ → 𝓑)

/-- The block generator of the labels. Every tile has its own seed. -/
def blockGen (Mgen : ∀ b, {x // π x = b} → Matrix (Fin (m + 2)) S (ZMod q)) (x : Λ) :
    Matrix (Fin (m + 2)) (𝓑 × S) (ZMod q) :=
  of fun i p => if p.1 = π x then Mgen (π x) ⟨x, rfl⟩ i p.2 else 0

/-- The block generator on the sites of the tiles with labels in `A`. -/
def blockGenOn [Fintype Λ] (A : Finset 𝓑)
    (Mgen : ∀ b : A, {x // π x = b} → Matrix (Fin (m + 2)) S (ZMod q)) (x : tileSites π A) :
    Matrix (Fin (m + 2)) (A × S) (ZMod q) :=
  of fun i p => if p.1 = ⟨π x, (mem_tileSites π).mp x.2⟩ then
    Mgen ⟨π x, (mem_tileSites π).mp x.2⟩ ⟨x, rfl⟩ i p.2 else 0

section All
variable [Fintype 𝓑]

theorem blockGen_mulVec (Mgen : ∀ b, {x // π x = b} → Matrix (Fin (m + 2)) S (ZMod q)) (x : Λ)
    (l : 𝓑 × S → ZMod q) :
    blockGen π Mgen x *ᵥ l = Mgen (π x) ⟨x, rfl⟩ *ᵥ fun s => l (π x, s) :=
  glueGen_mulVec (Equiv.sigmaFiberEquiv π) Mgen x l

theorem smallUniform_blockGen {Mgen : ∀ b, {x // π x = b} → Matrix (Fin (m + 2)) S (ZMod q)}
    (h : ∀ b, SmallUniform k (Mgen b)) : SmallUniform k (blockGen π Mgen) :=
  smallUniform_glueGen (Equiv.sigmaFiberEquiv π) h

variable [NeZero q]

theorem shortLabel_blockGen (Mgen : ∀ b, {x // π x = b} → Matrix (Fin (m + 2)) S (ZMod q))
    (a : Λ → Fin q × Fin q) (l : 𝓑 × S → ZMod q) (s : Λ → Fin (m + 2) → ZMod q) (x : Λ) :
    shortLabel (blockGen π Mgen) a l s x =
      shortLabel (Mgen (π x)) (fun y => a y) (fun j => l (π x, j)) (fun y => s y) ⟨x, rfl⟩ :=
  shortLabel_glueGen (Equiv.sigmaFiberEquiv π) Mgen a l s x

/-- The labelled densities on the tiles are the labelled densities of the block generator. -/
theorem labelled_blockGen (c : Λ → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ)
    (Mgen : ∀ b, {x // π x = b} → Matrix (Fin (m + 2)) S (ZMod q))
    (a : Λ → Fin q × Fin q) (l : 𝓑 × S → ZMod q) (s : Λ → Fin (m + 2) → ZMod q) (x : Λ) :
    labelled c σ (shortLabel (blockGen π Mgen) a l s) x =
      labelled (fun y : {y // π y = π x} => c y) σ
        (shortLabel (Mgen (π x)) (fun y => a y) (fun j => l (π x, j)) fun y => s y) ⟨x, rfl⟩ := by
  rw [labelled, labelled, shortLabel_blockGen]

end All

section Some
variable [Fintype Λ] {A : Finset 𝓑}

theorem smallUniform_blockGenOn
    {Mgen : ∀ b : A, {x // π x = b} → Matrix (Fin (m + 2)) S (ZMod q)}
    (h : ∀ b, SmallUniform k (Mgen b)) : SmallUniform k (blockGenOn π A Mgen) :=
  smallUniform_glueGen (subParts (Equiv.sigmaFiberEquiv π) A) h

theorem shortLabel_blockGenOn [NeZero q]
    (Mgen : ∀ b : A, {x // π x = b} → Matrix (Fin (m + 2)) S (ZMod q))
    (a : tileSites π A → Fin q × Fin q) (l : A × S → ZMod q)
    (s : tileSites π A → Fin (m + 2) → ZMod q) (x : tileSites π A) :
    shortLabel (blockGenOn π A Mgen) a l s x = shortLabel (Mgen ⟨π x, (mem_tileSites π).mp x.2⟩)
      (fun y => a ⟨y, mem_tileSites_of_fiber π ⟨π x, (mem_tileSites π).mp x.2⟩ y⟩)
      (fun j => l (⟨π x, (mem_tileSites π).mp x.2⟩, j))
      (fun y => s ⟨y, mem_tileSites_of_fiber π ⟨π x, (mem_tileSites π).mp x.2⟩ y⟩) ⟨x, rfl⟩ :=
  shortLabel_glueGen (subParts (Equiv.sigmaFiberEquiv π) A) Mgen a l s x

end Some
end Labels
end Tiles

/-- **Hiding codes on several tiles.** Independent codes of `exists_hiding_code` on the tiles with labels
in `A` hide the messages of all these tiles, and their average is the product density. -/
theorem exists_hiding_code_tiles (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ {Λ 𝓑 : Type} [Fintype Λ] [DecidableEq Λ] [DecidableEq 𝓑] (π : Λ → 𝓑) (A : Finset 𝓑)
      {M : A → Type} [∀ b, Fintype (M b)] [∀ b, DecidableEq (M b)] [∀ b, Nonempty (M b)]
      (U : ∀ b : A, Finset {x // π x = b}) (k n : ℕ) (ε : ℝ)
      (ξ : ∀ b : A, M b → {x // π x = b} → Matrix (Fin q) (Fin q) ℂ),
      (∀ b L x, (ξ b L x).PosSemidef ∧ trace (ξ b L x) = 1) → 0 ≤ ε →
      (∀ b L, ∀ x ∈ U b, ‖ξ b L x - (q : ℂ)⁻¹ • 1‖ ≤ ε) → (∀ b, #(U b) ≤ n) → C₀ * n * ε ≤ 1 / 2 →
      (∀ b : A, k * Real.log (Fintype.card {x // π x = b} + 1) + Real.log (Fintype.card (M b)) ≤
        c₀ * #(U b)) →
      ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (p : E → ℝ)
        (v : E → (∀ b, M b) → Word (tileSites π A) q → ℂ),
        (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
        (∀ e, Hides k ((q : ℝ) ^ (2 * k) * 2 ^ #A * (C₀ * n * ε) ^ (k + 1))
          (fun (L : ∀ b, M b) (x : tileSites π A) => ξ ⟨π x, (mem_tileSites π).mp x.2⟩
            (L ⟨π x, (mem_tileSites π).mp x.2⟩) ⟨x, rfl⟩) (v e)) ∧
        ∀ L : ∀ b, M b, ∑ e, (p e : ℂ) • vecMulVec (v e L) (star (v e L)) =
          productOp fun x : tileSites π A => ξ ⟨π x, (mem_tileSites π).mp x.2⟩
            (L ⟨π x, (mem_tileSites π).mp x.2⟩) ⟨x, rfl⟩ := by
  obtain ⟨c₀, C₀, hc, hC, h⟩ := exists_hiding_code q hq
  refine ⟨c₀, C₀, hc, hC, ?_⟩
  intro Λ 𝓑 _ _ _ π A M _ _ _ U k n ε ξ hξ hε hU hn hsmall hrate
  have h1 : ∀ b, C₀ * #(U b) * ε ≤ C₀ * n * ε := fun b => by
    have := hn b
    gcongr
  choose E _ _ p v hp0 hp1 hv hav using fun b : A =>
    h (U b) k ε (ξ b) (hξ b) hε (hU b) ((h1 b).trans hsmall) (hrate b)
  have h0 : 0 ≤ C₀ * n * ε := by positivity
  refine ⟨∀ b, E b, inferInstance, inferInstance, fun e => ∏ b, p b (e b),
    fun e L => fiberVecOn π A fun b => v b (e b) (L b), fun e => prod_nonneg fun b _ => hp0 b (e b), ?_,
    fun e => ?_, fun L => ?_⟩
  · rw [← Fintype.prod_sum fun b e => p b e, prod_congr rfl fun b _ => hp1 b, prod_const_one]
  · have h2 := hides_fiberVecOn π hξ (pow_nonneg h0 (k + 1))
      (pow_le_one₀ h0 (hsmall.trans (by norm_num)))
      (fun b => pow_le_pow_left₀ (by positivity) (h1 b) _) fun b => hv b (e b)
    exact h2
  · push_cast
    rw [average_fiberVecOn π (fun b a => (p b a : ℂ)) fun b a => v b a (L b)]
    simp only [hav]
    exact fiberOpSub_productOp π fun b => ξ b (L b)

end GibbsDepth
