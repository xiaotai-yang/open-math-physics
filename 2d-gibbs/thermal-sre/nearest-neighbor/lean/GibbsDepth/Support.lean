import GibbsDepth.Model
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Finset.Update

/-!
# Operators supported on a region, and the normalized partial trace

* `split Z` identifies words on `V` with pairs of words on `Z` and on `Zᶜ`.
* `embed Z M` acts as `M` on the spins in `Z` and as the identity elsewhere. It is an isometric
  star homomorphism onto the operators supported on `Z`. Its inverse there is `restrict Z`, the
  normalized partial trace over the spins outside `Z`.
* `SupportedOn` is closed under the algebraic operations, inverses and the exponential. Operators
  with disjoint supports commute, and two supports of an operator may be intersected.
* `expect Z A` traces out the spins in `Z` and puts the normalized identity back there. It is the
  conditional expectation onto the operators supported on `Zᶜ`.

`Function.updateFinset i Z w` is the word `i` with its letters in `Z` replaced by `w : Z → Fin q`,
and `Z.restrict i : Z → Fin q` is the word `i` read on `Z`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Norm bounds for matrices -/

section Norm
variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
  [DecidableEq m] [DecidableEq n] [DecidableEq m'] [DecidableEq n']

theorem norm_one_submatrix_le {f : m' → m} (hf : f.Injective) :
    ‖(1 : Matrix m m ℂ).submatrix id f‖ ≤ 1 := by
  have h : ((1 : Matrix m m ℂ).submatrix id f)ᴴ * (1 : Matrix m m ℂ).submatrix id f = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one,
      ← submatrix_mul _ _ f id f Function.bijective_id, Matrix.one_mul, submatrix_one _ hf]
  have h1 : ‖(1 : Matrix m' m' ℂ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  have h2 := l2_opNorm_conjTranspose_mul_self ((1 : Matrix m m ℂ).submatrix id f)
  rw [h] at h2
  nlinarith [norm_nonneg ((1 : Matrix m m ℂ).submatrix id f)]

/-- Deleting rows and columns does not increase the operator norm. -/
theorem norm_submatrix_le (A : Matrix m n ℂ) {f : m' → m} {g : n' → n} (hf : f.Injective)
    (hg : g.Injective) : ‖A.submatrix f g‖ ≤ ‖A‖ := by
  have e : A.submatrix f g =
      ((1 : Matrix m m ℂ).submatrix id f)ᴴ * A * (1 : Matrix n n ℂ).submatrix id g := by
    rw [conjTranspose_submatrix, conjTranspose_one]
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h1 := norm_one_submatrix_le (m := m) hf
  rw [← l2_opNorm_conjTranspose] at h1
  rw [e]
  calc _ ≤ ‖((1 : Matrix m m ℂ).submatrix id f)ᴴ * A‖ * ‖(1 : Matrix n n ℂ).submatrix id g‖ :=
        l2_opNorm_mul _ _
    _ ≤ ‖((1 : Matrix m m ℂ).submatrix id f)ᴴ * A‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (norm_one_submatrix_le hg)
    _ ≤ ‖((1 : Matrix m m ℂ).submatrix id f)ᴴ‖ * ‖A‖ := l2_opNorm_mul _ _
    _ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg _) h1

/-- Star homomorphisms between matrix algebras do not increase the operator norm. -/
theorem norm_starAlgHom_le (φ : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ) (M : Matrix m m ℂ) :
    ‖φ M‖ ≤ ‖M‖ := by
  letI : CStarAlgebra (Matrix m m ℂ) := {}
  letI : CStarAlgebra (Matrix n n ℂ) := {}
  exact NonUnitalStarAlgHom.norm_apply_le φ M

end Norm

variable {V : Type*} {q : ℕ} {Z Z' X : Finset V}

/-! ### Words that agree on or off a region -/

section Agree
variable {i j k : Word V q}

protected theorem AgreeOff.refl (Z : Finset V) (i : Word V q) : AgreeOff Z i i := fun _ _ => rfl

protected theorem AgreeOff.symm (h : AgreeOff Z i j) : AgreeOff Z j i := fun x hx => (h x hx).symm

protected theorem AgreeOff.trans (h : AgreeOff Z i j) (h' : AgreeOff Z j k) : AgreeOff Z i k :=
  fun x hx => (h x hx).trans (h' x hx)

protected theorem AgreeOff.mono (h : AgreeOff Z i j) (hZ : Z ⊆ Z') : AgreeOff Z' i j :=
  fun x hx => h x fun hx' => hx (hZ hx')

protected theorem AgreeOn.refl (Z : Finset V) (i : Word V q) : AgreeOn Z i i := fun _ _ => rfl

protected theorem AgreeOn.symm (h : AgreeOn Z i j) : AgreeOn Z j i := fun x hx => (h x hx).symm

protected theorem AgreeOn.trans (h : AgreeOn Z i j) (h' : AgreeOn Z j k) : AgreeOn Z i k :=
  fun x hx => (h x hx).trans (h' x hx)

protected theorem AgreeOn.mono (h : AgreeOn Z' i j) (hZ : Z ⊆ Z') : AgreeOn Z i j :=
  fun x hx => h x (hZ hx)

theorem agreeOn_iff_restrict : AgreeOn Z i j ↔ Z.restrict i = Z.restrict j :=
  ⟨fun h => funext fun x => h x x.2, fun h x hx => congrFun h ⟨x, hx⟩⟩

theorem AgreeOff.eq_of_agreeOn (h : AgreeOff Z i j) (h' : AgreeOn Z i j) : i = j := by
  classical
  funext x
  by_cases hx : x ∈ Z
  exacts [h' x hx, h x hx]

variable [DecidableEq V]

theorem agreeOff_updateFinset (i : Word V q) (w : Z → Fin q) :
    AgreeOff Z i (Function.updateFinset i Z w) :=
  fun x hx => by simp [Function.updateFinset, hx]

theorem agreeOn_updateFinset (i j : Word V q) (w : Z → Fin q) :
    AgreeOn Z (Function.updateFinset i Z w) (Function.updateFinset j Z w) :=
  fun x hx => by simp [Function.updateFinset, hx]

theorem AgreeOff.updateFinset_eq (h : AgreeOff Z i j) (w : Z → Fin q) :
    Function.updateFinset i Z w = Function.updateFinset j Z w :=
  ((agreeOff_updateFinset i w).symm.trans (h.trans (agreeOff_updateFinset j w))).eq_of_agreeOn
    (agreeOn_updateFinset i j w)

theorem AgreeOff.updateFinset_restrict (h : AgreeOff Z i j) :
    Function.updateFinset i Z (Z.restrict j) = j := by
  rw [h.updateFinset_eq, Function.updateFinset_restrict]

theorem card_letters (Z : Finset V) : (Fintype.card (Z → Fin q) : ℂ) = (q : ℂ) ^ #Z := by simp

/-- A word on `V` witnesses that `q ≠ 0` or `V` is empty. -/
theorem pow_card_ne_zero (Z : Finset V) (i : Word V q) : (q : ℂ) ^ #Z ≠ 0 := by
  haveI : Nonempty (Z → Fin q) := ⟨Z.restrict i⟩
  rw [← card_letters]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- The average of a constant over the letters in `Z`. -/
theorem average_const (Z : Finset V) (i : Word V q) (c : ℂ) :
    ((q : ℂ) ^ #Z)⁻¹ * ∑ _w : Z → Fin q, c = c := by
  rw [sum_const, card_univ, nsmul_eq_mul, card_letters, inv_mul_cancel_left₀ (pow_card_ne_zero Z i)]

variable [Fintype V]

instance : Decidable (AgreeOff Z i j) := by unfold AgreeOff; infer_instance

instance : Decidable (AgreeOn Z i j) := by unfold AgreeOn; infer_instance

theorem agreeOff_compl : AgreeOff Zᶜ i j ↔ AgreeOn Z i j := by simp [AgreeOff, AgreeOn]

theorem agreeOn_compl : AgreeOn Zᶜ i j ↔ AgreeOff Z i j := by simp [AgreeOff, AgreeOn]

/-- If the nonzero terms of a sum over words agree with `i` off `Z`, it is a sum over the letters
in `Z`. -/
theorem sum_agreeOff {M : Type*} [AddCommMonoid M] (i : Word V q) (f : Word V q → M)
    (h : ∀ k, ¬ AgreeOff Z i k → f k = 0) :
    ∑ k, f k = ∑ w : Z → Fin q, f (Function.updateFinset i Z w) := by
  symm
  refine Fintype.sum_of_injective (fun w : Z → Fin q => Function.updateFinset i Z w)
    (fun w w' hw => ?_) _ _
    (fun k hk => h k fun hik => hk ⟨Z.restrict k, hik.updateFinset_restrict⟩) fun _ => rfl
  simpa only [Function.restrict_updateFinset] using congrArg Z.restrict hw

/-- The tensor-product identification, oriented from words on `Z` and on `Zᶜ` to words on `V`. -/
def split (Z : Finset V) : (Z → Fin q) × ((Zᶜ : Finset V) → Fin q) ≃ Word V q where
  toFun ac x := if h : x ∈ Z then ac.1 ⟨x, h⟩ else ac.2 ⟨x, mem_compl.mpr h⟩
  invFun i := (Z.restrict i, Zᶜ.restrict i)
  left_inv ac := by
    refine Prod.ext ?_ ?_
    · funext x; exact dif_pos x.2
    · funext x; exact dif_neg (mem_compl.mp x.2)
  right_inv i := by funext x; simp

section Split
variable {a b : Z → Fin q} {c d : (Zᶜ : Finset V) → Fin q}

theorem split_apply_mem {x : V} (h : x ∈ Z) : split Z (a, c) x = a ⟨x, h⟩ := dif_pos h

theorem split_apply_notMem {x : V} (h : x ∉ Z) : split Z (a, c) x = c ⟨x, mem_compl.mpr h⟩ :=
  dif_neg h

@[simp] theorem restrict_split : Z.restrict (split Z (a, c)) = a :=
  congrArg Prod.fst ((split Z).symm_apply_apply (a, c))

@[simp] theorem restrict_compl_split : Zᶜ.restrict (split Z (a, c)) = c :=
  congrArg Prod.snd ((split Z).symm_apply_apply (a, c))

@[simp] theorem split_restrict (i : Word V q) : split Z (Z.restrict i, Zᶜ.restrict i) = i :=
  (split Z).apply_symm_apply i

@[simp] theorem agreeOn_split : AgreeOn Z (split Z (a, c)) (split Z (b, d)) ↔ a = b := by
  rw [agreeOn_iff_restrict, restrict_split, restrict_split]

@[simp] theorem agreeOff_split : AgreeOff Z (split Z (a, c)) (split Z (b, d)) ↔ c = d := by
  rw [← agreeOn_compl, agreeOn_iff_restrict, restrict_compl_split, restrict_compl_split]

theorem updateFinset_split : Function.updateFinset (split Z (a, c)) Z b = split Z (b, c) := by
  funext x
  by_cases hx : x ∈ Z
  · simp [Function.updateFinset, hx, split_apply_mem hx]
  · simp [Function.updateFinset, hx, split_apply_notMem hx]

theorem split_eq_updateFinset (i : Word V q) :
    split Z (Z.restrict i, c) = Function.updateFinset i Zᶜ c := by
  funext x
  by_cases hx : x ∈ Z
  · simp [Function.updateFinset, hx, split_apply_mem hx]
  · simp [Function.updateFinset, hx, split_apply_notMem hx]

end Split
end Agree

variable [Fintype V] [DecidableEq V] {A B C : Op V q} {M : Matrix (Z → Fin q) (Z → Fin q) ℂ}

/-! ### The operators on a region -/

theorem ite_agreeOff_restrict (Z : Finset V) (i j : Word V q) (c : ℂ) :
    (if AgreeOff Z i j then if Z.restrict i = Z.restrict j then c else 0 else 0) =
      if i = j then c else 0 := by
  by_cases h : i = j
  · subst h; simp [AgreeOff.refl]
  · rw [if_neg h]
    split_ifs with h1 h2
    exacts [absurd (h1.eq_of_agreeOn (agreeOn_iff_restrict.mpr h2)) h, rfl, rfl]

/-- The operator that acts as `M` on the spins in `Z` and as the identity elsewhere. -/
def embed (Z : Finset V) : Matrix (Z → Fin q) (Z → Fin q) ℂ →⋆ₐ[ℂ] Op V q where
  toFun M := of fun i j => if AgreeOff Z i j then M (Z.restrict i) (Z.restrict j) else 0
  map_one' := by
    ext i j
    exact ite_agreeOff_restrict Z i j 1
  map_mul' M N := by
    ext i j
    rw [of_apply, mul_apply, mul_apply, sum_agreeOff (Z := Z) i _ fun k hk => by
      rw [of_apply, if_neg hk, zero_mul]]
    simp only [of_apply, Function.restrict_updateFinset]
    split_ifs with h
    · refine sum_congr rfl fun w _ => ?_
      rw [if_pos (agreeOff_updateFinset i w), if_pos ((agreeOff_updateFinset i w).symm.trans h)]
    · refine (sum_eq_zero fun w _ => ?_).symm
      rw [if_neg fun h' => h ((agreeOff_updateFinset i w).trans h'), mul_zero]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp only [of_apply, Matrix.add_apply]; split_ifs <;> simp
  commutes' c := by
    ext i j
    exact ite_agreeOff_restrict Z i j c
  map_star' M := by
    ext i j
    simp only [of_apply, star_apply]
    by_cases h : AgreeOff Z i j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm, star_zero]

theorem embed_apply (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) (i j : Word V q) :
    embed Z M i j = if AgreeOff Z i j then M (Z.restrict i) (Z.restrict j) else 0 := rfl

theorem embed_split (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) (a b : Z → Fin q)
    (c d : (Zᶜ : Finset V) → Fin q) :
    embed Z M (split Z (a, c)) (split Z (b, d)) = if c = d then M a b else 0 := by
  simp only [embed_apply, agreeOff_split, restrict_split]

open scoped Kronecker in
/-- `embed Z M` is the Kronecker product `M ⊗ 1` for the splitting of words over `Z` and `Zᶜ`. -/
theorem embed_eq_kronecker (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) :
    embed Z M = reindex (split Z) (split Z) (M ⊗ₖ 1) := by
  ext i j
  obtain ⟨⟨a, c⟩, rfl⟩ := (split Z).surjective i
  obtain ⟨⟨b, d⟩, rfl⟩ := (split Z).surjective j
  simp [embed_split, one_apply]

@[simp] theorem embed_conjTranspose (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) :
    embed Z Mᴴ = (embed Z M)ᴴ := map_star (embed Z) M

theorem embed_mul_apply (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) (A : Op V q) (i j : Word V q) :
    (embed Z M * A) i j =
      ∑ w : Z → Fin q, M (Z.restrict i) w * A (Function.updateFinset i Z w) j := by
  rw [mul_apply, sum_agreeOff (Z := Z) i _ fun k hk => by rw [embed_apply, if_neg hk, zero_mul]]
  refine sum_congr rfl fun w _ => ?_
  rw [embed_apply, if_pos (agreeOff_updateFinset i w), Function.restrict_updateFinset]

theorem mul_embed_apply (A : Op V q) (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) (i j : Word V q) :
    (A * embed Z M) i j =
      ∑ w : Z → Fin q, A i (Function.updateFinset j Z w) * M w (Z.restrict j) := by
  rw [mul_apply, sum_agreeOff (Z := Z) j _ fun k hk => by
    rw [embed_apply, if_neg fun h => hk h.symm, mul_zero]]
  refine sum_congr rfl fun w _ => ?_
  rw [embed_apply, if_pos (agreeOff_updateFinset j w).symm, Function.restrict_updateFinset]

theorem supportedOn_embed (Z : Finset V) (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) :
    SupportedOn Z (embed Z M) where
  zero i j h := by rw [embed_apply, if_neg h]
  same i j i' j' h h' hi hj := by
    rw [embed_apply, embed_apply, if_pos h, if_pos h', agreeOn_iff_restrict.mp hi,
      agreeOn_iff_restrict.mp hj]

/-- The normalized partial trace over the spins outside `Z`, as an operator on the spins in `Z`.
It is a left inverse of `embed Z`, and its inverse on the operators supported on `Z`. -/
def restrict (Z : Finset V) : Op V q →ₗ[ℂ] Matrix (Z → Fin q) (Z → Fin q) ℂ where
  toFun A := of fun a b =>
    ((q : ℂ) ^ #Zᶜ)⁻¹ * ∑ c : (Zᶜ : Finset V) → Fin q, A (split Z (a, c)) (split Z (b, c))
  map_add' A B := by ext a b; simp [sum_add_distrib, mul_add]
  map_smul' r A := by ext a b; simp [← mul_sum, mul_left_comm]

theorem restrict_apply (A : Op V q) (a b : Z → Fin q) :
    restrict Z A a b =
      ((q : ℂ) ^ #Zᶜ)⁻¹ * ∑ c : (Zᶜ : Finset V) → Fin q, A (split Z (a, c)) (split Z (b, c)) :=
  rfl

theorem restrict_eq_sum (Z : Finset V) (A : Op V q) :
    restrict Z A = ((q : ℂ) ^ #Zᶜ)⁻¹ • ∑ c : (Zᶜ : Finset V) → Fin q,
      A.submatrix (fun a => split Z (a, c)) fun a => split Z (a, c) := by
  ext a b
  simp [restrict_apply, Matrix.sum_apply]

theorem embed_restrict (h : SupportedOn Z A) : embed Z (restrict Z A) = A := by
  ext i j
  rw [embed_apply]
  split_ifs with hij
  · rw [restrict_apply, sum_congr rfl fun c _ => h.same _ _ i j (agreeOff_split.mpr rfl) hij
      (agreeOn_iff_restrict.mpr restrict_split) (agreeOn_iff_restrict.mpr restrict_split),
      average_const Zᶜ i]
  · rw [h.zero i j hij]

@[simp] theorem restrict_embed [NeZero q] (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) :
    restrict Z (embed Z M) = M := by
  ext a b
  simp only [restrict_apply, embed_split, if_true]
  exact average_const Zᶜ (split Z (a, 0)) _

theorem embed_injective [NeZero q] (Z : Finset V) : Function.Injective (embed (q := q) Z) :=
  Function.LeftInverse.injective restrict_embed

theorem SupportedOn.exists_embed (h : SupportedOn Z A) : ∃ M, embed Z M = A :=
  ⟨restrict Z A, embed_restrict h⟩

/-- An operator supported on `Z` comes from exactly one operator on the spins in `Z`. -/
theorem SupportedOn.existsUnique_embed [NeZero q] (h : SupportedOn Z A) : ∃! M, embed Z M = A :=
  ⟨restrict Z A, embed_restrict h, fun M hM => by rw [← hM, restrict_embed]⟩

theorem supportedOn_iff_mem_range : SupportedOn Z A ↔ A ∈ (embed Z).range :=
  ⟨fun h => h.exists_embed, by rintro ⟨M, rfl⟩; exact supportedOn_embed Z M⟩

@[simp] theorem restrict_one [NeZero q] (Z : Finset V) : restrict Z (1 : Op V q) = 1 := by
  rw [← map_one (embed Z), restrict_embed]

@[simp] theorem restrict_conjTranspose (Z : Finset V) (A : Op V q) :
    restrict Z Aᴴ = (restrict Z A)ᴴ := by
  ext a b
  simp [restrict_apply, star_sum]

theorem restrict_embed_mul (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) (A : Op V q) :
    restrict Z (embed Z M * A) = M * restrict Z A := by
  ext a b
  rw [restrict_apply, mul_apply]
  simp only [embed_mul_apply, restrict_split, updateFinset_split]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum, mul_left_comm, restrict_apply]

theorem restrict_mul_embed (A : Op V q) (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) :
    restrict Z (A * embed Z M) = restrict Z A * M := by
  ext a b
  rw [restrict_apply, mul_apply]
  simp only [mul_embed_apply, restrict_split, updateFinset_split]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_mul, ← mul_assoc, restrict_apply]

theorem trace_embed (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) :
    trace (embed Z M) = (q : ℂ) ^ #Zᶜ * trace M := by
  rw [trace, trace, ← (split Z).sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [diag_apply, embed_split, if_true, sum_const, card_univ, nsmul_eq_mul, card_letters]

theorem trace_restrict (Z : Finset V) (A : Op V q) :
    trace (restrict Z A) = ((q : ℂ) ^ #Zᶜ)⁻¹ * trace A := by
  rw [trace, trace, ← (split Z).sum_comp, Fintype.sum_prod_type, mul_sum]
  rfl

theorem norm_embed_le (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) : ‖embed Z M‖ ≤ ‖M‖ :=
  norm_starAlgHom_le _ _

theorem norm_restrict_le (Z : Finset V) (A : Op V q) : ‖restrict Z A‖ ≤ ‖A‖ := by
  rw [restrict_eq_sum, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun c _ => norm_submatrix_le A
    (fun a b h => (Prod.mk.inj ((split Z).injective h)).1)
    fun a b h => (Prod.mk.inj ((split Z).injective h)).1) (norm_nonneg _)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, norm_inv, norm_pow,
    Complex.norm_natCast, Nat.cast_pow]
  exact inv_mul_le_one

/-- `embed Z` preserves the operator norm. -/
theorem norm_embed [NeZero q] (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) : ‖embed Z M‖ = ‖M‖ :=
  (norm_embed_le M).antisymm (by simpa using norm_restrict_le Z (embed Z M))

theorem embed_posSemidef (hM : M.PosSemidef) : (embed Z M).PosSemidef := by
  rw [embed_eq_kronecker]
  exact (hM.kronecker .one).submatrix _

theorem restrict_posSemidef (Z : Finset V) (hA : A.PosSemidef) : (restrict Z A).PosSemidef := by
  rw [restrict_eq_sum]
  exact (posSemidef_sum _ fun c _ => hA.submatrix _).smul
    (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg q) _))

theorem embed_posSemidef_iff [NeZero q] : (embed Z M).PosSemidef ↔ M.PosSemidef :=
  ⟨fun h => by simpa using restrict_posSemidef Z h, embed_posSemidef⟩

theorem embed_mem_unitary_iff [NeZero q] :
    embed Z M ∈ unitary (Op V q) ↔ M ∈ unitary (Matrix (Z → Fin q) (Z → Fin q) ℂ) := by
  simp only [Unitary.mem_iff, ← map_star, ← map_mul, ← map_one (embed (q := q) Z),
    (embed_injective Z).eq_iff]

theorem embed_exp (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) :
    embed Z (NormedSpace.exp M) = NormedSpace.exp (embed Z M) := by
  letI : NormedAlgebra ℚ (Matrix (Z → Fin q) (Z → Fin q) ℂ) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (embed Z)
    (LinearMap.continuous_of_finiteDimensional (embed Z).toAlgHom.toLinearMap) M

/-! ### Closure properties of `SupportedOn` -/

omit [Fintype V] [DecidableEq V] in
protected theorem SupportedOn.mono (h : SupportedOn Z A) (hZ : Z ⊆ Z') : SupportedOn Z' A where
  zero i j hij := h.zero i j fun h' => hij (h'.mono hZ)
  same i j i' j' hij hij' hi hj := by
    have hiff : AgreeOff Z i j ↔ AgreeOff Z i' j' := forall₂_congr fun x _ => by
      by_cases hx : x ∈ Z'
      · rw [hi x hx, hj x hx]
      · exact iff_of_true (hij x hx) (hij' x hx)
    by_cases h1 : AgreeOff Z i j
    · exact h.same i j i' j' h1 (hiff.mp h1) (hi.mono hZ) (hj.mono hZ)
    · rw [h.zero i j h1, h.zero i' j' fun h2 => h1 (hiff.mpr h2)]

theorem SupportedOn.compl_of_disjoint (h : SupportedOn X A) (hd : Disjoint X Z) :
    SupportedOn Zᶜ A := h.mono (subset_compl_iff_disjoint_right.mpr hd)

omit [Fintype V] [DecidableEq V] in
/-- The zero operator is supported on every region. (`SupportedOn.zero` is a field.) -/
theorem supportedOn_zero (Z : Finset V) : SupportedOn Z (0 : Op V q) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

protected theorem SupportedOn.one (Z : Finset V) : SupportedOn Z (1 : Op V q) :=
  supportedOn_iff_mem_range.mpr (one_mem _)

omit [DecidableEq V] in
/-- Every operator is supported on the set of all sites. -/
protected theorem SupportedOn.univ (A : Op V q) : SupportedOn Finset.univ A where
  zero i j h := absurd (fun x hx => absurd (mem_univ x) hx) h
  same i j i' j' _ _ hi hj := by
    rw [funext fun x => hi x (mem_univ x), funext fun x => hj x (mem_univ x)]

protected theorem SupportedOn.add (hA : SupportedOn Z A) (hB : SupportedOn Z B) :
    SupportedOn Z (A + B) := by
  rw [supportedOn_iff_mem_range] at *
  exact add_mem hA hB

protected theorem SupportedOn.sub (hA : SupportedOn Z A) (hB : SupportedOn Z B) :
    SupportedOn Z (A - B) := by
  rw [supportedOn_iff_mem_range] at *
  exact sub_mem hA hB

protected theorem SupportedOn.neg (hA : SupportedOn Z A) : SupportedOn Z (-A) := by
  rw [supportedOn_iff_mem_range] at *
  exact neg_mem hA

omit [Fintype V] [DecidableEq V] in
protected theorem SupportedOn.smul {R : Type*} [SMulZeroClass R ℂ] (r : R)
    (hA : SupportedOn Z A) : SupportedOn Z (r • A) where
  zero i j h := by rw [smul_apply, hA.zero i j h, smul_zero]
  same i j i' j' h h' hi hj := by rw [smul_apply, smul_apply, hA.same i j i' j' h h' hi hj]

protected theorem SupportedOn.sum {ι : Type*} {s : Finset ι} {f : ι → Op V q}
    (h : ∀ a ∈ s, SupportedOn Z (f a)) : SupportedOn Z (∑ a ∈ s, f a) := by
  simp only [supportedOn_iff_mem_range] at *
  exact sum_mem h

protected theorem SupportedOn.mul (hA : SupportedOn Z A) (hB : SupportedOn Z B) :
    SupportedOn Z (A * B) := by
  rw [supportedOn_iff_mem_range] at *
  exact mul_mem hA hB

protected theorem SupportedOn.conjTranspose (hA : SupportedOn Z A) : SupportedOn Z Aᴴ := by
  rw [supportedOn_iff_mem_range] at *
  exact star_mem hA

protected theorem SupportedOn.pow (hA : SupportedOn Z A) (n : ℕ) : SupportedOn Z (A ^ n) := by
  rw [supportedOn_iff_mem_range] at *
  exact pow_mem hA n

protected theorem SupportedOn.list_prod {l : List (Op V q)} (h : ∀ A ∈ l, SupportedOn Z A) :
    SupportedOn Z l.prod := by
  simp only [supportedOn_iff_mem_range] at *
  exact list_prod_mem h

protected theorem SupportedOn.exp (hA : SupportedOn Z A) : SupportedOn Z (NormedSpace.exp A) := by
  obtain ⟨M, rfl⟩ := hA.exists_embed
  rw [← embed_exp]
  exact supportedOn_embed _ _

omit [Fintype V] in
/-- An operator supported on two regions is supported on their intersection. -/
protected theorem SupportedOn.inter (h : SupportedOn Z A) (h' : SupportedOn Z' A) :
    SupportedOn (Z ∩ Z') A where
  zero i j hij := by
    by_cases h1 : AgreeOff Z i j
    · refine h'.zero i j fun h2 => hij fun x hx => ?_
      by_cases hxZ : x ∈ Z
      exacts [h2 x fun hx' => hx (mem_inter.mpr ⟨hxZ, hx'⟩), h1 x hxZ]
    · exact h.zero i j h1
  same i j i' j' hij hij' hi hj := by
    -- first change the letters off `Z`, and then those in `Z`
    have on : ∀ k k' : Word V q, AgreeOn Z k (Function.updateFinset k' Z (Z.restrict k)) :=
      fun k k' x hx => by simp [Function.updateFinset, hx]
    have off : ∀ k k' : Word V q, AgreeOn (Z ∩ Z') k k' →
        AgreeOn Z' (Function.updateFinset k' Z (Z.restrict k)) k' := fun k k' hk x hx => by
      by_cases hxZ : x ∈ Z
      · simpa [Function.updateFinset, hxZ] using hk x (mem_inter.mpr ⟨hxZ, hx⟩)
      · simp [Function.updateFinset, hxZ]
    refine (h.same i j _ _ (hij.mono inter_subset_left) ((agreeOff_updateFinset i' _).symm.trans
      ((hij'.mono inter_subset_left).trans (agreeOff_updateFinset j' _))) (on i i') (on j j')).trans
      (h'.same _ _ i' j' (fun x hx => ?_) (hij'.mono inter_subset_right) (off i i' hi)
        (off j j' hj))
    have hx' : x ∉ Z ∩ Z' := fun hx' => hx (mem_inter.mp hx').2
    by_cases hxZ : x ∈ Z
    · simpa [Function.updateFinset, hxZ] using hij x hx'
    · simpa [Function.updateFinset, hxZ] using hij' x hx'

/-- Operators with disjoint supports commute. -/
protected theorem SupportedOn.commute (hA : SupportedOn Z A) (hB : SupportedOn Z' B)
    (h : Disjoint Z Z') : Commute A B := by
  obtain ⟨M, rfl⟩ := hA.exists_embed
  ext i j
  -- one intermediate word contributes to each product
  have h1 : ∀ w : Z → Fin q, w ≠ Z.restrict j → B (Function.updateFinset i Z w) j = 0 :=
    fun w hw => hB.zero _ _ fun h' => hw <| funext fun x => by
      simpa [Function.updateFinset] using h' x (disjoint_left.mp h x.2)
  have h2 : ∀ w : Z → Fin q, w ≠ Z.restrict i → B i (Function.updateFinset j Z w) = 0 :=
    fun w hw => hB.zero _ _ fun h' => hw <| funext fun x => by
      simpa [Function.updateFinset] using (h' x (disjoint_left.mp h x.2)).symm
  rw [embed_mul_apply, mul_embed_apply,
    sum_eq_single (Z.restrict j) (fun w _ hw => by rw [h1 w hw, mul_zero]) (by simp),
    sum_eq_single (Z.restrict i) (fun w _ hw => by rw [h2 w hw, zero_mul]) (by simp), mul_comm]
  congr 1
  have hiff : AgreeOff Z' (Function.updateFinset i Z (Z.restrict j)) j ↔
      AgreeOff Z' i (Function.updateFinset j Z (Z.restrict i)) :=
    forall₂_congr fun x _ => by by_cases hx : x ∈ Z <;> simp [Function.updateFinset, hx]
  by_cases h3 : AgreeOff Z' (Function.updateFinset i Z (Z.restrict j)) j
  · exact hB.same _ _ _ _ h3 (hiff.mp h3)
      (fun x hx => by simp [Function.updateFinset, disjoint_right.mp h hx])
      (fun x hx => by simp [Function.updateFinset, disjoint_right.mp h hx])
  · rw [hB.zero _ _ h3, hB.zero _ _ fun h4 => h3 (hiff.mpr h4)]

protected theorem SupportedOn.mul_comm (hA : SupportedOn Z A) (hB : SupportedOn Z' B)
    (h : Disjoint Z Z') : A * B = B * A := (hA.commute hB h).eq

/-! ### The normalized partial trace -/

/-- The normalized partial trace over the spins in `Z`, with the identity put back there. -/
def expect (Z : Finset V) : Op V q →ₗ[ℂ] Op V q where
  toFun A := of fun i j => if AgreeOn Z i j then
    ((q : ℂ) ^ #Z)⁻¹ * ∑ w : Z → Fin q,
      A (Function.updateFinset i Z w) (Function.updateFinset j Z w) else 0
  map_add' A B := by
    ext i j
    simp only [of_apply, Matrix.add_apply, sum_add_distrib, mul_add]
    split_ifs <;> simp
  map_smul' r A := by
    ext i j
    simp only [of_apply, Matrix.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
    split_ifs
    · ring
    · simp

theorem expect_apply (Z : Finset V) (A : Op V q) (i j : Word V q) :
    expect Z A i j = if AgreeOn Z i j then ((q : ℂ) ^ #Z)⁻¹ * ∑ w : Z → Fin q,
      A (Function.updateFinset i Z w) (Function.updateFinset j Z w) else 0 := rfl

theorem expect_compl (Z : Finset V) (A : Op V q) : expect Zᶜ A = embed Z (restrict Z A) := by
  ext i j
  simp only [expect_apply, embed_apply, restrict_apply, agreeOn_compl, split_eq_updateFinset]

theorem expect_eq_embed (Z : Finset V) (A : Op V q) : expect Z A = embed Zᶜ (restrict Zᶜ A) := by
  simpa only [compl_compl] using expect_compl Zᶜ A

theorem supportedOn_expect (Z : Finset V) (A : Op V q) : SupportedOn Zᶜ (expect Z A) := by
  rw [expect_eq_embed]
  exact supportedOn_embed _ _

theorem supportedOn_expect_compl (Z : Finset V) (A : Op V q) : SupportedOn Z (expect Zᶜ A) := by
  rw [expect_compl]
  exact supportedOn_embed _ _

/-- Tracing out the spins in `Z` removes `Z` from the support. -/
protected theorem SupportedOn.expect (h : SupportedOn X A) (Z : Finset V) :
    SupportedOn (X \ Z) (expect Z A) := by
  rw [sdiff_eq_inter_compl]
  refine SupportedOn.inter ⟨fun i j hij => ?_, fun i j i' j' hij hij' hi hj => ?_⟩
    (supportedOn_expect Z A)
  · rw [expect_apply]
    split_ifs with hZ
    · rw [sum_eq_zero fun w _ => h.zero _ _ fun h' => hij fun x hx => ?_, mul_zero]
      by_cases hxZ : x ∈ Z
      · exact hZ x hxZ
      · simpa [Function.updateFinset, hxZ] using h' x hx
    · rfl
  · have hiff : AgreeOn Z i j ↔ AgreeOn Z i' j' := forall₂_congr fun x _ => by
      by_cases hx : x ∈ X
      · rw [hi x hx, hj x hx]
      · exact iff_of_true (hij x hx) (hij' x hx)
    rw [expect_apply, expect_apply, if_congr hiff _ rfl]
    congr 1
    refine sum_congr rfl fun w _ => h.same _ _ _ _ ?_ ?_ ?_ ?_
    all_goals
      intro x hx
      by_cases hxZ : x ∈ Z
      · simp [Function.updateFinset, hxZ]
      · simp only [Function.updateFinset, hxZ, dif_neg, not_false_iff]
        first | exact hij x hx | exact hij' x hx | exact hi x hx | exact hj x hx

/-- `expect Z` fixes the operators supported on `Zᶜ`. -/
theorem expect_eq_self (h : SupportedOn Zᶜ A) : expect Z A = A := by
  rw [expect_eq_embed, embed_restrict h]

theorem expect_compl_eq_self (h : SupportedOn Z A) : expect Zᶜ A = A := by
  rw [expect_compl, embed_restrict h]

theorem expect_eq_self_iff : expect Z A = A ↔ SupportedOn Zᶜ A :=
  ⟨fun h => h ▸ supportedOn_expect Z A, expect_eq_self⟩

/-- `expect Z` is a bimodule map over the operators supported on `Zᶜ`. -/
theorem expect_mul_mul (hB : SupportedOn Zᶜ B) (hC : SupportedOn Zᶜ C) (A : Op V q) :
    expect Z (B * A * C) = B * expect Z A * C := by
  obtain ⟨M, rfl⟩ := hB.exists_embed
  obtain ⟨N, rfl⟩ := hC.exists_embed
  rw [expect_eq_embed, expect_eq_embed, restrict_mul_embed, restrict_embed_mul, map_mul, map_mul]

theorem expect_mul_left (hB : SupportedOn Zᶜ B) (A : Op V q) :
    expect Z (B * A) = B * expect Z A := by
  simpa using expect_mul_mul hB (SupportedOn.one _) A

theorem expect_mul_right (A : Op V q) (hC : SupportedOn Zᶜ C) :
    expect Z (A * C) = expect Z A * C := by
  simpa using expect_mul_mul (SupportedOn.one _) hC A

@[simp] theorem expect_one (Z : Finset V) : expect Z (1 : Op V q) = 1 :=
  expect_eq_self (SupportedOn.one _)

@[simp] theorem expect_conjTranspose (Z : Finset V) (A : Op V q) :
    expect Z Aᴴ = (expect Z A)ᴴ := by
  rw [expect_eq_embed, expect_eq_embed, restrict_conjTranspose, embed_conjTranspose]

@[simp] theorem trace_expect (Z : Finset V) (A : Op V q) : trace (expect Z A) = trace A := by
  rw [expect_eq_embed, trace_embed, trace_restrict]
  rcases isEmpty_or_nonempty (Word V q) with h | ⟨⟨i⟩⟩
  · simp [trace]
  · rw [mul_inv_cancel_left₀ (pow_card_ne_zero _ i)]

theorem expect_posSemidef (Z : Finset V) (hA : A.PosSemidef) : (expect Z A).PosSemidef := by
  rw [expect_eq_embed]
  exact embed_posSemidef (restrict_posSemidef _ hA)

theorem expect_isHermitian (Z : Finset V) (hA : A.IsHermitian) : (expect Z A).IsHermitian := by
  rw [IsHermitian, ← expect_conjTranspose, hA.eq]

theorem norm_expect_le (Z : Finset V) (A : Op V q) : ‖expect Z A‖ ≤ ‖A‖ := by
  rw [expect_eq_embed]
  exact (norm_embed_le _).trans (norm_restrict_le _ _)

/-- `expect Z` is self-adjoint for the trace pairing. -/
theorem trace_expect_mul (Z : Finset V) (A B : Op V q) :
    trace (expect Z A * B) = trace (A * expect Z B) := by
  rw [← trace_expect Z, expect_mul_left (supportedOn_expect Z A),
    ← expect_mul_right A (supportedOn_expect Z B), trace_expect]

/-- Successive partial traces combine. -/
theorem expect_expect (Z Z' : Finset V) (A : Op V q) :
    expect Z (expect Z' A) = expect (Z ∪ Z') A := by
  have h : SupportedOn (Z ∪ Z')ᶜ (expect Z (expect Z' A)) := by
    rw [show (Z ∪ Z')ᶜ = Z'ᶜ \ Z by ext; simp [and_comm]]
    exact (supportedOn_expect Z' A).expect Z
  -- the difference is orthogonal to itself
  have hD := (h.sub (supportedOn_expect (Z ∪ Z') A)).conjTranspose
  refine sub_eq_zero.mp (trace_mul_conjTranspose_self_eq_zero_iff.mp ?_)
  rw [Matrix.sub_mul, trace_sub, trace_expect_mul, trace_expect_mul, trace_expect_mul,
    expect_eq_self hD, expect_eq_self (hD.mono (compl_subset_compl.mpr subset_union_left)),
    expect_eq_self (hD.mono (compl_subset_compl.mpr subset_union_right)), sub_self]

theorem expect_comm (Z Z' : Finset V) (A : Op V q) :
    expect Z (expect Z' A) = expect Z' (expect Z A) := by
  rw [expect_expect, expect_expect, union_comm]

/-- Tracing out all spins leaves the normalized trace. -/
theorem expect_univ (A : Op V q) :
    expect univ A = (((q : ℂ) ^ Fintype.card V)⁻¹ * trace A) • 1 := by
  ext i j
  rw [expect_apply, smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, card_univ]
  refine if_ctx_congr ⟨fun h => funext fun x => h x (mem_univ x), fun h => h ▸ AgreeOn.refl _ _⟩
    (fun h => ?_) fun _ => rfl
  rw [trace, sum_agreeOff (Z := univ) i _
    fun k hk => absurd (fun x hx => absurd (mem_univ x) hx) hk]
  simp only [h, diag_apply]

/-- An operator supported on no site is a multiple of the identity. -/
theorem SupportedOn.eq_smul_one (h : SupportedOn ∅ A) :
    A = (((q : ℂ) ^ Fintype.card V)⁻¹ * trace A) • 1 := by
  rw [← expect_univ, expect_eq_self (by rwa [compl_univ])]

/-- `expect Z` is also a contraction in trace norm. -/
theorem trNorm_expect_le (Z : Finset V) (A : Op V q) :
    CkgGap.trNorm (expect Z A) ≤ CkgGap.trNorm A := by
  refine CkgGap.trNorm_le_of_forall_unitary fun U hU => ?_
  have h1 : ‖U‖ ≤ 1 := by
    rw [← Matrix.one_mul U, CStarRing.norm_mul_mem_unitary (1 : Op V q) hU]
    exact norm_one_submatrix_le Function.injective_id
  rw [← trace_expect_mul]
  exact (CkgGap.norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
    (mul_le_of_le_one_left (CkgGap.trNorm_nonneg _) ((norm_expect_le Z U).trans h1))

/-! ### Inverses -/

/-- The inverse of an operator supported on `Z` is supported on `Z`. -/
theorem SupportedOn.of_mul_eq_one (hA : SupportedOn Z A) (h : A * B = 1) : SupportedOn Z B := by
  have h1 : A * expect Zᶜ B = 1 := by
    rw [← expect_mul_left (by rwa [compl_compl]), h, expect_one]
  have h2 : expect Zᶜ B = B := by
    rw [← Matrix.one_mul (expect Zᶜ B), ← mul_eq_one_comm.mp h, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  exact h2 ▸ supportedOn_expect_compl Z B

/-- The matrix inverse of an operator supported on `Z` is supported on `Z`. (It is zero if the
operator is not invertible.) -/
protected theorem SupportedOn.inv (hA : SupportedOn Z A) : SupportedOn Z A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact hA.of_mul_eq_one (mul_nonsing_inv A h)
  · rw [nonsing_inv_apply_not_isUnit A h]
    exact supportedOn_zero Z

end GibbsDepth
