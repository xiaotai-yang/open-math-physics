import GibbsDepth.GradedTransportDual
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Graded transport: the coordinates in the graded old basis are polynomials

Parts (c), (c'), (c''), (e) of `GradedTransport.GradedTransportStatement`, for corrections that are given as a
finite sum of terms `tⁿ W α n` on small sets `S α ⊆ I \ U` with `W α n = 0` for `n ≤ 2 #(S α)`.

* `lam`: the functional `M ↦ Tr_I(T_w(t) M)` of the old labels `w`. `sum_lam_gdens`: it gives the coordinates
  in the graded old basis for operators on `I \ U` (`t ≠ 0`).
* `Junta J k`: the span of the functions of at most `k` labels at sites of `J`. `Filt J k p`: the
  coefficient `n` of the polynomial `p` is in `Junta J (n + k)`. This is multiplicative.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace GradedTransport
open Transport ProductLaws LocalReplacement

/-! ### Reconstruction in the graded old basis -/

section Reconstruction
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {U I : Finset V} {v : V → Fin q}
  {c₀ : V → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ} {m : ℕ} {a₀ w : I → Fin q × Fin q} {t : ℂ}

/-- **The functional of the old labels** `w`: `M ↦ Tr_I(T_w(t) M)` for operators `M` on `I`. -/
def lam (U I : Finset V) (m : ℕ) (v : V → Fin q) (c₀ : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ)
    (a₀ w : I → Fin q × Fin q) (t : ℂ) (M : Op V q) : ℂ :=
  ((q : ℂ) ^ #Iᶜ)⁻¹ * trace (productOp (testT U I m v c₀ σ a₀ w t) * M)

theorem lam_add (M M' : Op V q) : lam U I m v c₀ σ a₀ w t (M + M') =
    lam U I m v c₀ σ a₀ w t M + lam U I m v c₀ σ a₀ w t M' := by
  rw [lam, lam, lam, Matrix.mul_add, trace_add, mul_add]

theorem lam_smul (a : ℂ) (M : Op V q) :
    lam U I m v c₀ σ a₀ w t (a • M) = a * lam U I m v c₀ σ a₀ w t M := by
  rw [lam, lam, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_left_comm]

theorem lam_zero : lam U I m v c₀ σ a₀ w t 0 = 0 := by rw [lam, Matrix.mul_zero, trace_zero, mul_zero]

theorem lam_sum {ι : Type*} (s : Finset ι) (M : ι → Op V q) :
    lam U I m v c₀ σ a₀ w t (∑ i ∈ s, M i) = ∑ i ∈ s, lam U I m v c₀ σ a₀ w t (M i) := by
  rw [lam, Matrix.mul_sum, trace_sum, mul_sum]
  rfl

/-- The functional on a product over the region. -/
theorem lam_prodDens (N : V → Matrix (Fin q) (Fin q) ℂ) : lam U I m v c₀ σ a₀ w t (prodDens I N) =
    ∏ x : I, trace (testT U I m v c₀ σ a₀ w t x * N x) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [lam, trace_productOp_mul_prodDens, ← prod_mul_prod_compl I]
  have h1 : ∏ x ∈ Iᶜ, (if x ∈ I then trace (testT U I m v c₀ σ a₀ w t x * N x) else
      trace (testT U I m v c₀ σ a₀ w t x)) = (q : ℂ) ^ #Iᶜ := by
    rw [← prod_const]
    refine prod_congr rfl fun x hx => ?_
    rw [if_neg (mem_compl.mp hx), testT_of_notMem (mem_compl.mp hx), trace_one, Fintype.card_fin]
  have h2 : ∏ x ∈ I, (if x ∈ I then trace (testT U I m v c₀ σ a₀ w t x * N x) else
      trace (testT U I m v c₀ σ a₀ w t x)) = ∏ x : I, trace (testT U I m v c₀ σ a₀ w t x * N x) := by
    rw [← prod_coe_sort I]
    exact prod_congr rfl fun x _ => if_pos x.2
  rw [h1, h2]
  field_simp

/-- The functional is conjugate to the one at the conjugate parameter. -/
theorem star_lam (hc : ∀ x ∈ I, (c₀ x).IsHermitian) (M : Op V q) :
    star (lam U I m v c₀ σ a₀ w (star t) M) = lam U I m v c₀ σ a₀ w t Mᴴ := by
  have h1 : (productOp (testT U I m v c₀ σ a₀ w (star t)))ᴴ = productOp (testT U I m v c₀ σ a₀ w t) := by
    rw [productOp_conjTranspose]
    exact congrArg productOp (funext fun x => conjTranspose_testT hc x)
  rw [lam, lam, star_mul', ← trace_conjTranspose, conjTranspose_mul, h1, trace_mul_comm Mᴴ, star_inv₀,
    star_pow]
  simp

/-- The expansion of a one-site matrix in the graded old basis. -/
theorem sum_dualT_smul_oldOne {x : I} (hc : trace (c₀ x) = 1) (hσ : σ ≠ 0) (ht : t ≠ 0)
    (N : Matrix (Fin q) (Fin q) ℂ) : ∑ b, ((labelLaw q m (a₀ x) b : ℂ) *
      trace (dualT m v c₀ σ a₀ x b t * N)) • oldOne v c₀ σ x b t = N := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  -- the coordinates of `N` at the label `b`
  have h1 : ∀ b, (labelLaw q m (a₀ x) b : ℂ) * trace (dualT m v c₀ σ a₀ x b t * N) =
      coord (c₀ x) σ b ((1 - (t ^ 2)⁻¹) • trace N • pureP v x + (t ^ 2)⁻¹ • N) := fun b => by
    have hl : ((labelLaw q m (a₀ x) b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (labelLaw_pos _ _).ne'
    rw [dualT, trace_gradedDual_mul, ← mul_assoc, mul_inv_cancel₀ hl, one_mul, map_add, map_smul, map_smul,
      map_smul]
    simp only [smul_eq_mul]
    ring
  set N' := (1 - (t ^ 2)⁻¹) • trace N • pureP v x + (t ^ 2)⁻¹ • N with hN'
  have h2 : trace N' = trace N := by
    rw [hN', trace_add, trace_smul, trace_smul, trace_smul, trace_pureP]
    simp only [smul_eq_mul]
    ring
  have h3 : ∀ b, oldOne v c₀ σ x b t = (1 - t ^ 2) • pureP v x + t ^ 2 • (c₀ x + (σ : ℂ) • simplex b) :=
    fun b => by rw [oldOne]; module
  simp only [h1, h3, smul_add (coord _ _ _ _), sum_add_distrib]
  rw [← sum_smul, sum_coord, h2]
  have h4 : ∑ b, coord (c₀ x) σ b N' • t ^ 2 • (c₀ x + (σ : ℂ) • simplex b) = t ^ 2 • N' := by
    conv_rhs => rw [← sum_coord_smul hc hσ N', smul_sum]
    exact sum_congr rfl fun b _ => smul_comm _ _ _
  rw [h4, hN']
  match_scalars <;> field_simp
  ring

/-- **Reconstruction for products.** -/
theorem sum_lam_gdens_prodDens (hc : ∀ x ∈ I, trace (c₀ x) = 1) (hσ : σ ≠ 0) (ht : t ≠ 0)
    (N : V → Matrix (Fin q) (Fin q) ℂ) :
    ∑ w, ((plaw q m a₀ w : ℂ) * lam U I m v c₀ σ a₀ w t (prodDens (I \ U) N)) •
      gdens U I (oldOne v c₀ σ) w t = prodDens (I \ U) N := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  -- as a product over the region
  have e0 : prodDens (I \ U) N = prodDens I fun x => if x ∈ U then 1 else N x := by
    refine congrArg productOp (funext fun x => ?_)
    by_cases hx : x ∈ I <;> by_cases hU : x ∈ U <;> simp [hx, hU]
  rw [e0]
  ext i j
  let F (x : I) (b : Fin q × Fin q) : ℂ :=
    (labelLaw q m (a₀ x) b : ℂ) * (if (x : V) ∈ U then (q : ℂ) * ((q : ℂ)⁻¹ • (1 : Matrix _ _ ℂ)) (i x) (j x)
      else trace (dualT m v c₀ σ a₀ x b t * N x) * oldOne v c₀ σ x b t (i x) (j x))
  have h1 (w : I → Fin q × Fin q) : (((plaw q m a₀ w : ℂ) * lam U I m v c₀ σ a₀ w t
      (prodDens I fun x => if x ∈ U then 1 else N x)) • gdens U I (oldOne v c₀ σ) w t) i j =
      if AgreeOff I i j then ∏ x : I, F x (w x) else 0 := by
    rw [Matrix.smul_apply, gdens, prodDens_apply, smul_eq_mul, mul_ite, mul_zero, lam_prodDens,
      ← prod_coe_sort I, plaw, Complex.ofReal_prod, ← prod_mul_distrib, ← prod_mul_distrib]
    refine if_congr Iff.rfl (prod_congr rfl fun x _ => ?_) rfl
    by_cases hx : (x : V) ∈ U
    · simp only [F, gsite, if_pos hx, testT_of_storage hx, Matrix.one_mul, trace_one, Fintype.card_fin]
      ring
    · simp only [F, gsite, if_neg hx, testT_of_mem x.2 hx, dif_pos x.2]
      ring
  rw [Matrix.sum_apply, sum_congr rfl fun w _ => h1 w, prodDens_apply]
  split_ifs with h
  · rw [← Fintype.prod_sum fun (x : I) b => F x b, ← prod_coe_sort I]
    refine prod_congr rfl fun x _ => ?_
    by_cases hx : (x : V) ∈ U
    · have h2 : ∑ b, (labelLaw q m (a₀ x) b : ℂ) = 1 := by exact_mod_cast sum_labelLaw (m := m) (a₀ x)
      simp only [F, if_pos hx]
      rw [← sum_mul, h2, one_mul, Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hq]
    · simp only [F, if_neg hx]
      conv_rhs => rw [← sum_dualT_smul_oldOne (v := v) (m := m) (a₀ := a₀) (hc x x.2) hσ ht (N x)]
      rw [Matrix.sum_apply]
      exact sum_congr rfl fun b _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  · exact sum_const_zero

/-- **Reconstruction.** An operator on `I \ U` is the combination of the graded old basis with the
coordinates `plaw w * lam w`. -/
theorem sum_lam_gdens (hc : ∀ x ∈ I, trace (c₀ x) = 1) (hσ : σ ≠ 0) (ht : t ≠ 0) {M : Op V q}
    (hM : SupportedOn (I \ U) M) :
    ∑ w, ((plaw q m a₀ w : ℂ) * lam U I m v c₀ σ a₀ w t M) • gdens U I (oldOne v c₀ σ) w t = M := by
  have hτ : ∀ x ∈ I \ U, trace (((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) = 1 ∧
      ‖(q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ)‖ ≤ 1 := fun x _ => by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    refine ⟨by rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q))], ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_one₀ (inv_le_one_of_one_le₀ hq) (norm_nonneg _)
      (norm_one_submatrix_le Function.injective_id)
  obtain ⟨a, -, h⟩ := exists_expansion hM (τ := fun _ => (q : ℂ)⁻¹ • 1) hτ one_pos le_rfl
  have h1 : ∀ w, ((plaw q m a₀ w : ℂ) * lam U I m v c₀ σ a₀ w t M) • gdens U I (oldOne v c₀ σ) w t =
      ∑ u, a u • ((plaw q m a₀ w : ℂ) * lam U I m v c₀ σ a₀ w t
        (prodDens (I \ U) (siteInput (fun _ => (q : ℂ)⁻¹ • 1) 1 (I \ U) u))) •
          gdens U I (oldOne v c₀ σ) w t := fun w => by
    conv_lhs => rw [h, lam_sum, mul_sum, sum_smul]
    refine sum_congr rfl fun u _ => ?_
    rw [lam_smul, smul_smul, mul_left_comm]
  rw [sum_congr rfl fun w _ => h1 w, sum_comm]
  conv_rhs => rw [h]
  refine sum_congr rfl fun u _ => ?_
  rw [← smul_sum, sum_lam_gdens_prodDens hc hσ ht]

end Reconstruction

/-! ### Functions of few labels -/

section Juntas
variable {ι L : Type*} [DecidableEq ι] {J : Finset ι} {k l : ℕ}

/-- The function depends only on the labels at the sites of `T`. -/
def OnLabels (T : Finset ι) (f : (ι → L) → ℂ) : Prop := ∀ w w', (∀ x ∈ T, w x = w' x) → f w = f w'

/-- **The span of the functions of at most `k` labels** at sites of `J`. -/
def Junta (J : Finset ι) (k : ℕ) : Submodule ℂ ((ι → L) → ℂ) :=
  Submodule.span ℂ {f | ∃ T ⊆ J, #T ≤ k ∧ OnLabels T f}

theorem junta_mono (h : k ≤ l) : (Junta J k : Submodule ℂ ((ι → L) → ℂ)) ≤ Junta J l :=
  Submodule.span_mono fun _ ⟨T, h1, h2, h3⟩ => ⟨T, h1, h2.trans h, h3⟩

theorem mul_mem_junta {f g : (ι → L) → ℂ} (hf : f ∈ Junta J k) (hg : g ∈ Junta J l) :
    f * g ∈ Junta J (k + l) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Junta, Junta, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨f, ⟨T, hT, hk, hf⟩, g, ⟨T', hT', hl, hg⟩, rfl⟩
  refine ⟨T ∪ T', union_subset hT hT', (card_union_le _ _).trans (add_le_add hk hl), fun w w' h => ?_⟩
  simp only [Pi.mul_apply]
  rw [hf w w' fun x hx => h x (mem_union_left _ hx), hg w w' fun x hx => h x (mem_union_right _ hx)]

theorem const_mem_junta (a : ℂ) : (fun _ => a : (ι → L) → ℂ) ∈ Junta J k :=
  Submodule.subset_span ⟨∅, empty_subset _, by simp, fun _ _ _ => rfl⟩

theorem site_mem_junta {x : ι} (hx : x ∈ J) (g : L → ℂ) (hk : 1 ≤ k) :
    (fun w => g (w x) : (ι → L) → ℂ) ∈ Junta J k :=
  Submodule.subset_span ⟨{x}, singleton_subset_iff.mpr hx, by simpa using hk, fun w w' h => by
    simp only [h x (mem_singleton_self x)]⟩

theorem star_mem_junta {f : (ι → L) → ℂ} (hf : f ∈ Junta J k) : star f ∈ Junta J k := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨T, h1, h2, h3⟩ := h
    exact Submodule.subset_span ⟨T, h1, h2, fun w w' h => by simp only [Pi.star_apply, h3 w w' h]⟩
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [star_add]; exact Submodule.add_mem _ hf hg
  | smul a f _ hf => rw [star_smul]; exact Submodule.smul_mem _ _ hf

/-- An element of the span as a finite sum of functions of at most `k` labels. -/
theorem exists_sum_of_mem_junta {f : (ι → L) → ℂ} (hf : f ∈ Junta J k) :
    ∃ (κ : Type) (_ : Fintype κ) (T : κ → Finset ι) (g : κ → (ι → L) → ℂ),
      (∀ i, T i ⊆ J ∧ #(T i) ≤ k ∧ OnLabels (T i) (g i)) ∧ ∀ w, f w = ∑ i, g i w := by
  obtain ⟨n, a, g, h⟩ := Submodule.mem_span_set'.mp hf
  choose T hT using fun i => (g i).2
  refine ⟨Fin n, inferInstance, T, fun i => a i • (g i : (ι → L) → ℂ), fun i => ⟨(hT i).1, (hT i).2.1,
    fun w w' h => ?_⟩, fun w => ?_⟩
  · simp only [Pi.smul_apply]
    rw [(hT i).2.2 w w' h]
  · rw [← h, Finset.sum_apply]

/-! ### Polynomials with juntas as coefficients -/

open Polynomial in
/-- **The filtration**: the coefficient `n` depends on at most `n + k` labels. -/
def Filt (J : Finset ι) (k : ℕ) (p : ((ι → L) → ℂ)[X]) : Prop := ∀ n, p.coeff n ∈ Junta J (n + k)

namespace Filt
open Polynomial
variable {p p' : ((ι → L) → ℂ)[X]}

theorem mono (h : Filt J k p) (hk : k ≤ l) : Filt J l p := fun n => junta_mono (by omega) (h n)

theorem add (h : Filt J k p) (h' : Filt J k p') : Filt J k (p + p') := fun n => by
  rw [coeff_add]
  exact Submodule.add_mem _ (h n) (h' n)

theorem sum {κ : Type*} (s : Finset κ) {p : κ → ((ι → L) → ℂ)[X]} (h : ∀ i ∈ s, Filt J k (p i)) :
    Filt J k (∑ i ∈ s, p i) := fun n => by
  rw [finset_sum_coeff]
  exact Submodule.sum_mem _ fun i hi => h i hi n

theorem mul (h : Filt J k p) (h' : Filt J l p') : Filt J (k + l) (p * p') := fun n => by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun ij hij => ?_
  have := mem_antidiagonal.mp hij
  exact junta_mono (by omega) (mul_mem_junta (h ij.1) (h' ij.2))

theorem one : Filt J 0 (1 : ((ι → L) → ℂ)[X]) := fun n => by
  rw [coeff_one]
  split_ifs
  · exact const_mem_junta 1
  · exact Submodule.zero_mem _

theorem X_pow (d : ℕ) : Filt J 0 (X ^ d : ((ι → L) → ℂ)[X]) := fun n => by
  rw [coeff_X_pow]
  split_ifs
  · exact const_mem_junta 1
  · exact Submodule.zero_mem _

theorem const_mul (h : Filt J k p) (a : ℂ) : Filt J k (C (fun _ => a) * p) := fun n => by
  rw [coeff_C_mul]
  exact Submodule.smul_mem _ a (h n)

theorem prod {κ : Type*} (s : Finset κ) {p : κ → ((ι → L) → ℂ)[X]} {k : κ → ℕ}
    (h : ∀ i ∈ s, Filt J (k i) (p i)) : Filt J (∑ i ∈ s, k i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem star_map (h : Filt J k p) : Filt J k (p.map (starRingEnd ((ι → L) → ℂ))) := fun n => by
  rw [coeff_map]
  exact star_mem_junta (h n)

end Filt

open Polynomial in
/-- The polynomial with the coefficients `g n (w x)`, `n < d`. -/
def sitePoly (x : ι) (d : ℕ) (g : ℕ → L → ℂ) : ((ι → L) → ℂ)[X] :=
  ∑ n ∈ range d, C (fun w => g n (w x)) * X ^ n

open Polynomial in
theorem filt_sitePoly {x : ι} (hx : x ∈ J) (d : ℕ) (g : ℕ → L → ℂ) : Filt J 1 (sitePoly x d g) :=
  Filt.sum _ fun n _ k => by
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs
    · rw [mul_one]
      exact site_mem_junta hx (g n) (Nat.le_add_left 1 k)
    · rw [mul_zero]
      exact Submodule.zero_mem _

open Polynomial in
theorem natDegree_sitePoly_le (x : ι) (d : ℕ) (g : ℕ → L → ℂ) : (sitePoly x d g).natDegree ≤ d - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun n hn => (natDegree_C_mul_X_pow_le _ _).trans (by
    have := mem_range.mp hn
    omega)

open Polynomial in
theorem eval₂_sitePoly (x : ι) (d : ℕ) (g : ℕ → L → ℂ) (w : ι → L) (t : ℂ) :
    (sitePoly x d g).eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t = ∑ n ∈ range d, g n (w x) * t ^ n := by
  rw [sitePoly, eval₂_finset_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_X_pow, Pi.evalRingHom_apply]

open Polynomial in
/-- The factor `1 + t f(w x)` of a product density. -/
def corrPoly (x : ι) (f : L → ℂ) : ((ι → L) → ℂ)[X] := 1 + C (fun w => f (w x)) * X

open Polynomial in
theorem filt_corrPoly {x : ι} (hx : x ∈ J) (f : L → ℂ) : Filt J 0 (corrPoly x f) :=
  Filt.one.add fun n => by
    rw [coeff_C_mul, coeff_X]
    split_ifs with h
    · rw [mul_one]
      exact site_mem_junta hx f (by omega)
    · rw [mul_zero]
      exact Submodule.zero_mem _

open Polynomial in
theorem natDegree_corrPoly_le (x : ι) (f : L → ℂ) : (corrPoly x f : ((ι → L) → ℂ)[X]).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)

open Polynomial in
theorem eval₂_corrPoly (x : ι) (f : L → ℂ) (w : ι → L) (t : ℂ) :
    (corrPoly x f).eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t = 1 + f (w x) * t := by
  rw [corrPoly, eval₂_add, eval₂_one, eval₂_mul, eval₂_C, eval₂_X, Pi.evalRingHom_apply]

open Polynomial in
theorem coeff_zero_corrPoly (x : ι) (f : L → ℂ) : (corrPoly x f : ((ι → L) → ℂ)[X]).coeff 0 = 1 := by
  rw [corrPoly, coeff_add, coeff_one, if_pos rfl, coeff_C_mul, coeff_X_zero, mul_zero, add_zero]

end Juntas

/-! ### The coordinates of one term -/

section Terms
open Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {U I : Finset V} {v : V → Fin q}
  {c₀ τ' : V → Matrix (Fin q) (Fin q) ℂ} {σ σ' : ℝ} {m : ℕ} {a₀ z : I → Fin q × Fin q}

/-- The sites of the region that are not storage sites. -/
def freeSites (U I : Finset V) : Finset I := univ.filter fun x => (x : V) ∉ U

theorem mem_freeSites {x : I} : x ∈ freeSites U I ↔ (x : V) ∉ U := by simp [freeSites]

/-- **The pole at one site has the order two**: `t²` times the test of `N` times the new density is a
polynomial of degree five, with coefficients that depend on the label at this site. -/
theorem exists_site_coeffs (x : I) (N : Matrix (Fin q) (Fin q) ℂ) :
    ∃ g : ℕ → Fin q × Fin q → ℂ, ∀ b, ∀ t : ℂ, t ≠ 0 →
      t ^ 2 * trace (dualT m v c₀ σ a₀ x b t * (N * newOne v τ' σ' x (z x) t)) =
        ∑ n ∈ range 6, g n b * t ^ n := by
  let ℓ (b : Fin q × Fin q) : ℂ := ((labelLaw q m (a₀ x) b : ℝ) : ℂ)⁻¹
  let κ (b : Fin q × Fin q) : ℂ := coord (c₀ x) σ b (pureP v x)
  let γ₀ (b : Fin q × Fin q) : ℂ := coord (c₀ x) σ b (N * pureP v x)
  let γ₂ (b : Fin q × Fin q) : ℂ := coord (c₀ x) σ b (N * (τ' x - pureP v x))
  let γ₃ (b : Fin q × Fin q) : ℂ := coord (c₀ x) σ b (N * ((σ' : ℂ) • simplex (z x)))
  let s₀ : ℂ := trace (N * pureP v x)
  let s₂ : ℂ := trace (N * (τ' x - pureP v x))
  let s₃ : ℂ := trace (N * ((σ' : ℂ) • simplex (z x)))
  refine ⟨fun n b => if n = 0 then ℓ b * (γ₀ b - κ b * s₀) else
    if n = 2 then ℓ b * (γ₂ b + κ b * s₀ - κ b * s₂) else if n = 3 then ℓ b * (γ₃ b - κ b * s₃) else
      if n = 4 then ℓ b * κ b * s₂ else if n = 5 then ℓ b * κ b * s₃ else 0, fun b t ht => ?_⟩
  have e : N * newOne v τ' σ' x (z x) t = N * pureP v x + t ^ 2 • (N * (τ' x - pureP v x)) +
      t ^ 3 • (N * ((σ' : ℂ) • simplex (z x))) := by
    rw [newOne, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
  have h : trace (dualT m v c₀ σ a₀ x b t * (N * newOne v τ' σ' x (z x) t)) =
      ℓ b * ((1 - (t ^ 2)⁻¹) * κ b * (s₀ + t ^ 2 * s₂ + t ^ 3 * s₃) +
        (t ^ 2)⁻¹ * (γ₀ b + t ^ 2 * γ₂ b + t ^ 3 * γ₃ b)) := by
    rw [e, dualT, trace_gradedDual_mul, trace_add, trace_add, trace_smul, trace_smul, map_add, map_add,
      map_smul, map_smul]
    simp only [smul_eq_mul, ℓ, κ, γ₀, γ₂, γ₃, s₀, s₂, s₃]
  rw [h]
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  field_simp
  ring

theorem prodDens_mul_of_subset {S : Finset V} (hS : S ⊆ I) (N ξ : V → Matrix (Fin q) (Fin q) ℂ) :
    prodDens S N * prodDens I ξ = prodDens I fun x => if x ∈ S then N x * ξ x else ξ x := by
  rw [prodDens, prodDens, productOp_mul, prodDens]
  refine congrArg productOp (funext fun x => ?_)
  by_cases hx : x ∈ S
  · simp [hx, hS hx]
  · simp [hx]

/-- **The coordinates of a product term** `tⁿ (⊗ N) Ξ_t` on a set `S` of free sites, for `n ≥ 2 #S`. -/
theorem exists_product_poly (hc : ∀ x ∈ I, trace (c₀ x) = 1) (hσ : σ ≠ 0)
    (hτ' : ∀ x : I, τ' x = nextCenter m (fun y : I => c₀ y) σ a₀ x) {S : Finset V} (hS : S ⊆ I)
    (hSU : Disjoint S U) (N : V → Matrix (Fin q) (Fin q) ℂ) {n : ℕ} (hn : 2 * #S ≤ n) :
    ∃ p : ((I → Fin q × Fin q) → ℂ)[X], Filt (freeSites U I) #S p ∧ p.natDegree ≤ n + 3 * #I ∧
      (2 * #S < n → p.coeff 0 = 0) ∧ (S = ∅ → n = 0 → p.coeff 0 = 1) ∧
      ∀ t : ℂ, t ≠ 0 → ∀ w, p.eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t =
        t ^ n * lam U I m v c₀ σ a₀ w t (prodDens S N * gdens U I (newOne v τ' σ') z t) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  choose g hg using fun x : I => exists_site_coeffs (m := m) (v := v) (c₀ := c₀) (τ' := τ') (σ := σ)
    (σ' := σ') (a₀ := a₀) (z := z) x (N x)
  let sp (x : I) : ((I → Fin q × Fin q) → ℂ)[X] := if (x : V) ∈ S then sitePoly x 6 (g x) else
    if (x : V) ∈ U then 1 else corrPoly x (corr m (fun y : I => c₀ y) σ σ' a₀ z x)
  have hcard : ∑ x : I, (if (x : V) ∈ S then 1 else 0) = #S := by
    rw [sum_coe_sort I fun x => if x ∈ S then 1 else 0, sum_ite_mem, inter_eq_right.mpr hS, sum_const,
      smul_eq_mul, mul_one]
  have hSI : #S ≤ #I := card_le_card hS
  refine ⟨X ^ (n - 2 * #S) * ∏ x, sp x, ?_, ?_, fun h => ?_, fun h h' => ?_, fun t ht w => ?_⟩
  · -- the filtration
    have h := (Filt.X_pow (ι := I) (L := Fin q × Fin q) (J := freeSites U I) (n - 2 * #S)).mul
      (Filt.prod univ (p := sp) (k := fun x => if (x : V) ∈ S then 1 else 0) (J := freeSites U I)
        fun x _ => ?_)
    · rwa [hcard, zero_add] at h
    · simp only [sp]
      split_ifs with h1 h2
      · exact filt_sitePoly (mem_freeSites.mpr (disjoint_left.mp hSU h1)) _ _
      · exact Filt.one
      · exact filt_corrPoly (mem_freeSites.mpr h2) _
  · -- the degree
    have h1 : ∀ x : I, (sp x).natDegree ≤ 1 + 4 * if (x : V) ∈ S then 1 else 0 := fun x => by
      simp only [sp]
      split_ifs
      · exact natDegree_sitePoly_le _ _ _
      · rw [natDegree_one]
        exact Nat.zero_le _
      · exact natDegree_corrPoly_le _ _
    have h2 : (∏ x, sp x).natDegree ≤ #I + 4 * #S := by
      refine (natDegree_prod_le _ _).trans ((sum_le_sum fun x _ => h1 x).trans_eq ?_)
      rw [sum_add_distrib, ← mul_sum, hcard, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
    refine (natDegree_mul_le_of_le (natDegree_X_pow_le _) h2).trans ?_
    omega
  · rw [coeff_X_pow_mul', if_neg (by omega)]
  · subst h
    rw [h', card_empty, mul_zero, Nat.sub_zero, pow_zero, one_mul, coeff_zero_prod]
    refine prod_eq_one fun x _ => ?_
    simp only [sp, notMem_empty, if_false]
    split_ifs
    · rw [coeff_one, if_pos rfl]
    · exact coeff_zero_corrPoly _ _
  · -- the values
    rw [gdens, prodDens_mul_of_subset hS, lam_prodDens, eval₂_mul, eval₂_X_pow, eval₂_finset_prod]
    have h1 : ∀ x : I, (sp x).eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t = (if (x : V) ∈ S then t ^ 2 else 1) *
        trace (testT U I m v c₀ σ a₀ w t x * if (x : V) ∈ S then N x * gsite U I (newOne v τ' σ') z t x else
          gsite U I (newOne v τ' σ') z t x) := fun x => by
      simp only [sp]
      by_cases hx : (x : V) ∈ S
      · have hxU := disjoint_left.mp hSU hx
        rw [if_pos hx, if_pos hx, if_pos hx, eval₂_sitePoly, testT_of_mem x.2 hxU, gsite, if_neg hxU,
          dif_pos x.2, hg x (w x) t ht]
      · rw [if_neg hx, if_neg hx, if_neg hx, one_mul]
        by_cases hxU : (x : V) ∈ U
        · rw [if_pos hxU, eval₂_one, testT_of_storage hxU, gsite, if_pos hxU, Matrix.one_mul, trace_smul,
            trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hq]
        · rw [if_neg hxU, eval₂_corrPoly, testT_of_mem x.2 hxU, gsite, if_neg hxU, dif_pos x.2,
            trace_mul_comm]
          have h2 := trace_newOne_dualT (m := m) (v := v) (σ' := σ') (z := z) (hc x x.2) hσ ht (hτ' x) (w x)
          rw [mul_comm (corr _ _ _ _ _ _ _ _) t]
          exact h2.symm
    have h2 : ∏ x : I, (if (x : V) ∈ S then t ^ 2 else 1) = t ^ (2 * #S) := by
      rw [prod_coe_sort I fun x => if x ∈ S then t ^ 2 else 1, prod_ite_mem, inter_eq_right.mpr hS,
        prod_const, pow_mul]
    rw [prod_congr rfl fun x _ => h1 x, prod_mul_distrib, h2, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

/-- **The coordinates of a term** `tⁿ W Ξ_t` with `W` on a set `S` of free sites, for `n ≥ 2 #S`. -/
theorem exists_term_poly (hc : ∀ x ∈ I, trace (c₀ x) = 1) (hσ : σ ≠ 0)
    (hτ' : ∀ x : I, τ' x = nextCenter m (fun y : I => c₀ y) σ a₀ x) {S : Finset V} (hS : S ⊆ I)
    (hSU : Disjoint S U) {W : Op V q} (hW : SupportedOn S W) {n : ℕ} (hn : 2 * #S ≤ n) :
    ∃ p : ((I → Fin q × Fin q) → ℂ)[X], Filt (freeSites U I) #S p ∧ p.natDegree ≤ n + 3 * #I ∧
      (2 * #S < n → p.coeff 0 = 0) ∧
      ∀ t : ℂ, t ≠ 0 → ∀ w, p.eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t =
        t ^ n * lam U I m v c₀ σ a₀ w t (W * gdens U I (newOne v τ' σ') z t) := by
  have hτ : ∀ x ∈ S, trace (((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) = 1 ∧
      ‖(q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ)‖ ≤ 1 := fun x _ => by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    refine ⟨by rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q))], ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_one₀ (inv_le_one_of_one_le₀ hq) (norm_nonneg _)
      (norm_one_submatrix_le Function.injective_id)
  obtain ⟨a, -, h⟩ := exists_expansion hW (τ := fun _ => (q : ℂ)⁻¹ • 1) hτ one_pos le_rfl
  choose p h1 h2 h3 _ h4 using fun u => exists_product_poly (σ' := σ') (z := z) (v := v) hc hσ hτ' hS hSU
    (siteInput (fun _ => (q : ℂ)⁻¹ • 1) 1 S u) hn
  refine ⟨∑ u, C (fun _ => a u) * p u, Filt.sum _ fun u _ => (h1 u).const_mul _,
    natDegree_sum_le_of_forall_le _ _ fun u _ => (natDegree_C_mul_le _ _).trans (h2 u), fun hn' => ?_,
    fun t ht w => ?_⟩
  · rw [finset_sum_coeff]
    exact sum_eq_zero fun u _ => by rw [coeff_C_mul, h3 u hn', mul_zero]
  · rw [eval₂_finset_sum]
    conv_rhs => rw [h, Matrix.sum_mul, lam_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [eval₂_mul, eval₂_C, h4 u t ht w, Matrix.smul_mul, lam_smul, Pi.evalRingHom_apply]
    ring

end Terms

/-! ### The coordinates of the corrected density -/

section Main
open Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {U I : Finset V} {v : V → Fin q}
  {c₀ τ' : V → Matrix (Fin q) (Fin q) ℂ} {σ σ' : ℝ} {m : ℕ} {a₀ z : I → Fin q × Fin q}

/-- The product inputs are scalars at the storage sites. -/
theorem supportedOn_gdens (one : V → Fin q × Fin q → ℂ → Matrix (Fin q) (Fin q) ℂ) (t : ℂ) :
    SupportedOn (I \ U) (gdens U I one z t) := by
  have h : gdens U I one z t = (∏ x : V, if x ∈ I ∧ x ∈ U then (q : ℂ)⁻¹ else 1) •
      prodDens (I \ U) (gsite U I one z t) := by
    rw [gdens, prodDens, prodDens, ← productOp_smul']
    refine congrArg productOp (funext fun x => ?_)
    by_cases hx : x ∈ I <;> by_cases hU : x ∈ U <;> simp [hx, hU, gsite]
  rw [h]
  exact (supportedOn_prodDens _ _).smul _

theorem continuous_gdens {one : V → Fin q × Fin q → ℂ → Matrix (Fin q) (Fin q) ℂ}
    (h : ∀ x b, Continuous (one x b)) (z : I → Fin q × Fin q) : Continuous (gdens U I one z) := by
  refine continuous_matrix fun i j => ?_
  simp only [gdens, prodDens_apply]
  split_ifs
  · refine continuous_finset_prod _ fun x _ => ?_
    simp only [gsite]
    split_ifs
    · exact continuous_const
    · exact (h _ _).matrix_elem _ _
  · exact continuous_const

theorem continuous_oldOne (x : V) (b : Fin q × Fin q) : Continuous (oldOne v c₀ σ x b) :=
  continuous_const.add ((continuous_pow 2).smul continuous_const)

theorem continuous_newOne (x : V) (b : Fin q × Fin q) : Continuous (newOne v τ' σ' x b) :=
  (continuous_const.add ((continuous_pow 2).smul continuous_const)).add
    (((continuous_pow 3).mul continuous_const).smul continuous_const)

/-- **The coordinates of the corrected density** (parts (c), (c'), (c''), (e) of the graded transport). Let
`Ω'_t = (1 + ∑ tⁿ W α n) Ξ_t` with terms `W α n` on sets `S α` of at most `s` free sites, that vanish for
`n ≤ 2 #(S α)`. The coordinates of `(Ω'_t + (Ω'_t̄)ᴴ) / 2` in the graded old basis are the values of a
polynomial with real coefficients and constant term one; the coefficient `n` is a sum of functions of at
most `n + s` old labels off the storage sites. -/
theorem exists_coordinates (hc : ∀ x ∈ I, (c₀ x).IsHermitian ∧ trace (c₀ x) = 1) (hσ : σ ≠ 0)
    (hτ' : ∀ x : I, τ' x = nextCenter m (fun y : I => c₀ y) σ a₀ x) {𝒜 : Type*} [Fintype 𝒜]
    {S : 𝒜 → Finset V} {W : 𝒜 → ℕ → Op V q} {n₀ s : ℕ}
    (hS : ∀ α, S α ⊆ I ∧ Disjoint (S α) U ∧ #(S α) ≤ s) (hW : ∀ α n, SupportedOn (S α) (W α n))
    (hW0 : ∀ α n, n ≤ 2 * #(S α) → W α n = 0) {Ω' : ℂ → Op V q}
    (hΩ' : ∀ t, Ω' t = (1 + ∑ n ∈ range n₀, t ^ n • ∑ α, W α n) * gdens U I (newOne v τ' σ') z t) :
    ∃ p : ((I → Fin q × Fin q) → ℂ)[X], p.natDegree < n₀ + 3 * #I + 1 ∧ Filt (freeSites U I) s p ∧
      p.coeff 0 = 1 ∧ (∀ n, star (p.coeff n) = p.coeff n) ∧
      (∀ t : ℂ, t ≠ 0 → ∀ w, p.eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t =
        lam U I m v c₀ σ a₀ w t ((1 / 2 : ℂ) • (Ω' t + (Ω' (star t))ᴴ))) ∧
      ∀ t : ℂ, ∑ w, ((plaw q m a₀ w : ℂ) * p.eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t) •
        gdens U I (oldOne v c₀ σ) w t = (1 / 2 : ℂ) • (Ω' t + (Ω' (star t))ᴴ) := by
  have htr : ∀ x ∈ I, trace (c₀ x) = 1 := fun x hx => (hc x hx).2
  -- the product part
  obtain ⟨p₁, a1, a2, -, a3, a4⟩ := exists_product_poly (σ' := σ') (z := z) (v := v) (n := 0) htr hσ hτ'
    (empty_subset I) (disjoint_empty_left U) 1 (by simp)
  -- the terms
  have hterm : ∀ α n, ∃ p : ((I → Fin q × Fin q) → ℂ)[X], Filt (freeSites U I) s p ∧
      p.natDegree ≤ n + 3 * #I ∧ p.coeff 0 = 0 ∧ ∀ t : ℂ, t ≠ 0 → ∀ w,
        p.eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t =
          t ^ n * lam U I m v c₀ σ a₀ w t (W α n * gdens U I (newOne v τ' σ') z t) := fun α n => by
    by_cases h : n ≤ 2 * #(S α)
    · refine ⟨0, fun k => ?_, by simp, by simp, fun t _ w => ?_⟩
      · rw [coeff_zero]
        exact Submodule.zero_mem _
      · rw [hW0 α n h, Matrix.zero_mul, lam_zero, mul_zero, eval₂_zero]
    · obtain ⟨p, b1, b2, b3, b4⟩ := exists_term_poly (σ' := σ') (z := z) (v := v) htr hσ hτ' (hS α).1
        (hS α).2.1 (hW α n) (not_le.mp h).le
      exact ⟨p, b1.mono (hS α).2.2, b2, b3 (not_le.mp h), b4⟩
  choose P c1 c2 c3 c4 using hterm
  -- the polynomial of `Ω'`
  set p' := p₁ + ∑ n ∈ range n₀, ∑ α, P α n with hp'
  have d1 : Filt (freeSites U I) s p' :=
    (a1.mono (by simp)).add (Filt.sum _ fun n _ => Filt.sum _ fun α _ => c1 α n)
  have d2 : p'.natDegree ≤ n₀ + 3 * #I := by
    refine natDegree_add_le_of_degree_le (a2.trans (by omega)) ?_
    refine natDegree_sum_le_of_forall_le _ _ fun n hn => natDegree_sum_le_of_forall_le _ _ fun α _ => ?_
    have := mem_range.mp hn
    exact (c2 α n).trans (by omega)
  have d3 : p'.coeff 0 = 1 := by
    rw [hp', coeff_add, a3 rfl rfl, finset_sum_coeff, sum_eq_zero fun n _ => by
      rw [finset_sum_coeff]
      exact sum_eq_zero fun α _ => c3 α n, add_zero]
  have d4 : ∀ t : ℂ, t ≠ 0 → ∀ w, p'.eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t =
      lam U I m v c₀ σ a₀ w t (Ω' t) := fun t ht w => by
    rw [hp', eval₂_add, eval₂_finset_sum, hΩ', Matrix.add_mul, lam_add, a4 t ht w, pow_zero, one_mul,
      prodDens_empty, Matrix.sum_mul, lam_sum]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [eval₂_finset_sum, Matrix.smul_mul, lam_smul, Matrix.sum_mul, lam_sum, mul_sum]
    exact sum_congr rfl fun α _ => c4 α n t ht w
  -- the Hermitian part
  set p : ((I → Fin q × Fin q) → ℂ)[X] :=
    C (fun _ => 1 / 2) * (p' + p'.map (starRingEnd ((I → Fin q × Fin q) → ℂ))) with hp
  have hcoeff : ∀ n w, p.coeff n w = 1 / 2 * (p'.coeff n w + star (p'.coeff n w)) := fun n w => by
    rw [hp, coeff_C_mul, coeff_add, coeff_map]
    rfl
  have e1 : ∀ t : ℂ, t ≠ 0 → ∀ w, p.eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t =
      lam U I m v c₀ σ a₀ w t ((1 / 2 : ℂ) • (Ω' t + (Ω' (star t))ᴴ)) := fun t ht w => by
    have h1 : (p'.map (starRingEnd ((I → Fin q × Fin q) → ℂ))).eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t =
        star (p'.eval₂ (Pi.evalRingHom (fun _ => ℂ) w) (star t)) := by
      have h2 := hom_eval₂ p' (Pi.evalRingHom (fun _ => ℂ) w) (starRingEnd ℂ) (star t)
      rw [starRingEnd_apply, starRingEnd_apply, star_star] at h2
      rw [h2, eval₂_map]
      rfl
    rw [hp, eval₂_mul, eval₂_C, eval₂_add, h1, d4 t ht w, d4 (star t) (star_ne_zero.mpr ht) w,
      star_lam fun x hx => (hc x hx).1, ← lam_add, lam_smul, Pi.evalRingHom_apply]
  refine ⟨p, ?_, (d1.add d1.star_map).const_mul _, ?_, fun n => ?_, e1, ?_⟩
  · refine Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans ?_)
    exact natDegree_add_le_of_degree_le d2 (natDegree_map_le.trans d2)
  · funext w
    rw [hcoeff, d3, Pi.one_apply, star_one]
    norm_num
  · funext w
    rw [Pi.star_apply, hcoeff, star_mul', star_add, star_star, add_comm]
    congr 1
    simp
  · -- both sides are continuous, and they agree for `t ≠ 0`
    have hs : ∀ t, SupportedOn (I \ U) (Ω' t) := fun t => by
      rw [hΩ']
      refine ((SupportedOn.one _).add (SupportedOn.sum fun n _ => (SupportedOn.sum fun α _ => ?_).smul _)).mul
        (supportedOn_gdens _ _)
      exact (hW α n).mono fun x hx => mem_sdiff.mpr ⟨(hS α).1 hx, disjoint_left.mp (hS α).2.1 hx⟩
    have hΩc : Continuous Ω' := by
      rw [show Ω' = fun t => (1 + ∑ n ∈ range n₀, t ^ n • ∑ α, W α n) * gdens U I (newOne v τ' σ') z t from
        funext hΩ']
      exact (continuous_const.add (continuous_finset_sum _ fun n _ => (continuous_pow n).smul
        continuous_const)).mul (continuous_gdens continuous_newOne z)
    have h1 : Continuous fun t : ℂ => ∑ w, ((plaw q m a₀ w : ℂ) *
        p.eval₂ (Pi.evalRingHom (fun _ => ℂ) w) t) • gdens U I (oldOne v c₀ σ) w t := by
      refine continuous_finset_sum _ fun w _ => ?_
      exact (continuous_const.mul (p.continuous_eval₂ _)).smul (continuous_gdens continuous_oldOne w)
    have h2 : Continuous fun t : ℂ => (1 / 2 : ℂ) • (Ω' t + (Ω' (star t))ᴴ) :=
      (hΩc.add (hΩc.comp continuous_star).matrix_conjTranspose).const_smul _
    refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) h1 h2 fun t ht => ?_)
    have ht' : t ≠ 0 := ht
    simp only [e1 t ht']
    exact sum_lam_gdens htr hσ ht' (((hs t).add (hs (star t)).conjTranspose).smul _)

end Main

end GradedTransport
end GibbsDepth
