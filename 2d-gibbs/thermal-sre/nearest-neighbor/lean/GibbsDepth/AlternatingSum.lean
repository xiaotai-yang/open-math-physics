import GibbsDepth.Propagator
import GibbsDepth.LiebRobinson
import GibbsDepth.Twirl
import Mathlib.Analysis.Calculus.MeanValue

/-!
# An evolved operator depends on many distant regions only through a product of small factors

This is the estimate in the proof of Lemma 17, "for larger `a`". Select disjoint regions away from the
initial operator, each with a core and a perimeter. In the alternating sum over all ways of conjugating
the Hamiltonian by unitaries on the cores, only terms that use every region survive. Each region
contributes the change of its evolved perimeter terms, which is small by a Lieb-Robinson bound.

* `alternating_ode`: the bound for a linear differential equation whose generator is a sum over a subset
  of a family;
* `alternating_evo`: the bound for Hamiltonian evolutions, in terms of commutation relations only;
* `norm_dev_evo_le`: the bound for `∏ (1 - E_i)` applied to an evolved operator, where `E_i` is the
  normalized partial trace over the core of the region `i`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### A differential equation with a subset of the generators -/

section ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*} [DecidableEq I]

/-- The alternating sum over the subsets of `K`. -/
def altSum (Z : Finset I → E) (K : Finset I) : E := ∑ T ∈ K.powerset, (-1 : ℝ) ^ #(K \ T) • Z T

theorem altSum_empty (Z : Finset I → E) : altSum Z ∅ = Z ∅ := by simp [altSum]

/-- The sign convention does not matter for the norm. -/
theorem norm_altSum (Z : Finset I → E) (K : Finset I) :
    ‖∑ T ∈ K.powerset, (-1 : ℝ) ^ #T • Z T‖ = ‖altSum Z K‖ := by
  have h : ∑ T ∈ K.powerset, (-1 : ℝ) ^ #T • Z T = (-1 : ℝ) ^ #K • altSum Z K := by
    rw [altSum, smul_sum]
    refine sum_congr rfl fun T hT => ?_
    have hsub := mem_powerset.mp hT
    have hle := card_le_card hsub
    rw [smul_smul, card_sdiff_of_subset hsub, ← pow_add,
      show #K + (#K - #T) = 2 * (#K - #T) + #T by omega, pow_add, pow_mul]
    norm_num
  rw [h, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Splitting the alternating sum according to whether `i` is used. -/
theorem altSum_split (Z : Finset I → E) {K : Finset I} {i : I} (hi : i ∈ K) :
    ∑ T ∈ K.powerset with i ∈ T, (-1 : ℝ) ^ #(K \ T) • Z T = altSum Z K + altSum Z (K.erase i) := by
  have h1 : ∑ T ∈ K.powerset with i ∉ T, (-1 : ℝ) ^ #(K \ T) • Z T = -altSum Z (K.erase i) := by
    have hs : (K.powerset.filter fun T => i ∉ T) = (K.erase i).powerset := by
      ext T
      simp only [mem_filter, mem_powerset, subset_erase]
    rw [hs, altSum, ← sum_neg_distrib]
    refine sum_congr rfl fun T hT => ?_
    have hT' := subset_erase.mp (mem_powerset.mp hT)
    have hc : #(K \ T) = #(K.erase i \ T) + 1 := by
      have e : K.erase i \ T = (K \ T).erase i := by
        ext x; simp only [mem_sdiff, mem_erase]; tauto
      rw [e, card_erase_add_one (mem_sdiff.mpr ⟨hi, hT'.2⟩)]
    rw [hc, pow_succ, mul_neg_one, neg_smul]
  have h2 : altSum Z K = ∑ T ∈ K.powerset with i ∈ T, (-1 : ℝ) ^ #(K \ T) • Z T +
      ∑ T ∈ K.powerset with i ∉ T, (-1 : ℝ) ^ #(K \ T) • Z T :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [h2, h1]; abel

/-- The scalar majorant `∏ (e^{ε_i t} - 1)`. -/
def altBound (ε : I → ℝ) (K : Finset I) (t : ℝ) : ℝ := ∏ i ∈ K, (Real.exp (ε i * t) - 1)

theorem altBound_nonneg {ε : I → ℝ} (hε : ∀ i, 0 ≤ ε i) (K : Finset I) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ altBound ε K t :=
  prod_nonneg fun i _ => sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (hε i) ht))

theorem hasDerivAt_altBound (ε : I → ℝ) (K : Finset I) (t : ℝ) :
    HasDerivAt (altBound ε K) (∑ i ∈ K, ε i * (altBound ε K t + altBound ε (K.erase i) t)) t := by
  have h1 : ∀ i ∈ K, HasDerivAt (fun t => Real.exp (ε i * t) - 1) (Real.exp (ε i * t) * ε i) t := by
    intro i _
    have h2 : HasDerivAt (fun t => ε i * t) (ε i) t := by simpa using (hasDerivAt_id t).const_mul (ε i)
    exact h2.exp.sub_const 1
  have h3 := HasDerivAt.fun_finset_prod h1
  refine h3.congr_deriv (sum_congr rfl fun i hi => ?_)
  have h4 : altBound ε K t = (Real.exp (ε i * t) - 1) * altBound ε (K.erase i) t :=
    (mul_prod_erase K (fun i => Real.exp (ε i * t) - 1) hi).symm
  rw [h4, smul_eq_mul]
  change altBound ε (K.erase i) t * _ = _
  ring

/-- **Alternating sums of linear flows.** Let `Z T` solve `Z' = ∑_{i ∈ T} d_i(t) Z` with one common
initial value. Then the alternating sum over the subsets of `K` is at most `∏_{i ∈ K} (e^{ε_i t} - 1)`
times the norm of the initial value, where `ε_i` bounds `d_i`. -/
theorem alternating_ode {d : I → ℝ → E →L[ℝ] E} {Z : Finset I → ℝ → E} {X₀ : E} {ε : I → ℝ}
    (hε : ∀ i, 0 ≤ ε i) {τ : ℝ}
    (hZ : ∀ T t, HasDerivAt (Z T) (∑ i ∈ T, d i t (Z T t)) t) (h0 : ∀ T, Z T 0 = X₀)
    (hd : ∀ i, ∀ t ∈ Set.Icc 0 τ, ‖d i t‖ ≤ ε i) (K : Finset I) :
    ∀ t ∈ Set.Icc 0 τ, ‖altSum (fun T => Z T t) K‖ ≤ altBound ε K t * ‖X₀‖ := by
  induction K using Finset.strongInduction with
  | H K ih =>
    intro t ht
    rcases K.eq_empty_or_nonempty with rfl | hK
    · -- the empty subset solves the trivial equation
      have h1 : ∀ s, HasDerivAt (Z ∅) 0 s := fun s => by simpa using hZ ∅ s
      have h2 : Z ∅ t = Z ∅ 0 :=
        is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
      rw [altSum_empty, h2, h0]
      simp [altBound]
    set W : ℝ → E := fun t => altSum (fun T => Z T t) K with hW
    have hW' : ∀ s, HasDerivAt W (∑ i ∈ K, d i s (W s + altSum (fun T => Z T s) (K.erase i))) s := by
      intro s
      have h1 : HasDerivAt W (∑ T ∈ K.powerset, (-1 : ℝ) ^ #(K \ T) • ∑ i ∈ T, d i s (Z T s)) s :=
        HasDerivAt.fun_sum fun T _ => (hZ T s).const_smul _
      refine h1.congr_deriv ?_
      have h2 : ∀ T ∈ K.powerset, (-1 : ℝ) ^ #(K \ T) • ∑ i ∈ T, d i s (Z T s) =
          ∑ i ∈ K, if i ∈ T then d i s ((-1 : ℝ) ^ #(K \ T) • Z T s) else 0 := by
        intro T hT
        rw [smul_sum, ← sum_filter]
        have h3 : (K.filter fun i => i ∈ T) = T := by
          ext i; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => mem_powerset.mp hT h
        rw [h3]
        exact sum_congr rfl fun i _ => (map_smul _ _ _).symm
      rw [sum_congr rfl h2, sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, ← map_sum, altSum_split _ hi]
    have hW0 : W 0 = 0 := by
      have h1 : W 0 = altSum (fun _ => X₀) K := by simp only [hW, h0]
      obtain ⟨i, hi⟩ := hK
      have h2 := altSum_split (fun _ => X₀) hi
      -- the alternating sum of a constant vanishes
      have h3 : altSum (fun _ : Finset I => X₀) K = (∑ T ∈ K.powerset, (-1 : ℝ) ^ #(K \ T)) • X₀ := by
        rw [altSum, sum_smul]
      have h4 : ∑ T ∈ K.powerset, (-1 : ℝ) ^ #(K \ T) = 0 := by
        have h5 := sum_pow_mul_eq_add_pow (1 : ℝ) (-1) K
        rw [add_neg_cancel, zero_pow (card_pos.mpr ⟨i, hi⟩).ne'] at h5
        rw [← h5]
        refine sum_congr rfl fun T hT => ?_
        rw [one_pow, one_mul, card_sdiff_of_subset (mem_powerset.mp hT)]
      rw [h1, h3, h4, zero_smul]
    have hτ : 0 ≤ τ := ht.1.trans ht.2
    set S := ∑ i ∈ K, ε i with hS
    have hS0 : 0 ≤ S := sum_nonneg fun i _ => hε i
    -- a strict supersolution for every `η > 0`
    have key : ∀ η : ℝ, 0 < η → ‖W t‖ ≤ altBound ε K t * ‖X₀‖ + η * Real.exp ((S + 1) * t) := by
      intro η hη
      set B : ℝ → ℝ := fun t => altBound ε K t * ‖X₀‖ + η * Real.exp ((S + 1) * t) with hB
      have hB' : ∀ s, HasDerivAt B ((∑ i ∈ K, ε i * (altBound ε K s + altBound ε (K.erase i) s)) * ‖X₀‖ +
          η * (Real.exp ((S + 1) * s) * (S + 1))) s := by
        intro s
        have h1 : HasDerivAt (fun t => (S + 1) * t) (S + 1) s := by
          simpa using (hasDerivAt_id s).const_mul (S + 1)
        exact ((hasDerivAt_altBound ε K s).mul_const _).add (h1.exp.const_mul η)
      refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (a := 0) (b := τ) (B := B)
        (fun s _ => (hW' s).continuousAt.continuousWithinAt) (fun s _ => (hW' s).hasDerivWithinAt) ?_
        (fun s _ => (hB' s).continuousAt.continuousWithinAt) (fun s _ => (hB' s).hasDerivWithinAt) ?_ ht
      · rw [hW0, norm_zero]
        exact add_nonneg (mul_nonneg (altBound_nonneg hε K le_rfl) (norm_nonneg _)) (by positivity)
      · intro s hs hsB
        have hs' : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.le⟩
        have hE := Real.exp_pos ((S + 1) * s)
        have h1 : ∀ i ∈ K, ‖d i s (W s + altSum (fun T => Z T s) (K.erase i))‖ ≤
            ε i * (B s + altBound ε (K.erase i) s * ‖X₀‖) := by
          intro i hi
          refine ((d i s).le_opNorm _).trans (mul_le_mul (hd i s hs') ?_ (norm_nonneg _) (hε i))
          refine (norm_add_le _ _).trans (add_le_add hsB.le (ih _ (erase_ssubset hi) s hs'))
        calc ‖∑ i ∈ K, d i s (W s + altSum (fun T => Z T s) (K.erase i))‖
            ≤ ∑ i ∈ K, ε i * (B s + altBound ε (K.erase i) s * ‖X₀‖) :=
              (norm_sum_le _ _).trans (sum_le_sum h1)
          _ = (∑ i ∈ K, ε i * (altBound ε K s + altBound ε (K.erase i) s)) * ‖X₀‖ +
              S * (η * Real.exp ((S + 1) * s)) := by
              rw [hS, sum_mul, sum_mul, ← sum_add_distrib]
              refine sum_congr rfl fun i _ => ?_
              rw [hB]; ring
          _ < _ := by
              have : 0 < η * Real.exp ((S + 1) * s) := mul_pos hη hE
              nlinarith
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hE := Real.exp_pos ((S + 1) * t)
    have := key (δ / Real.exp ((S + 1) * t)) (div_pos hδ hE)
    rwa [div_mul_cancel₀ _ hE.ne'] at this

end ODE

/-! ### Alternating sums of Hamiltonian evolutions -/

section Evolution
variable {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [DecidableEq I]

/-- `X ↦ i [D, X]` as an additive map. -/
def adAdd (D : Matrix n n ℂ) : Matrix n n ℂ →+ Matrix n n ℂ where
  toFun X := Complex.I • (D * X - X * D)
  map_zero' := by simp
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, ← smul_add]; congr 1; abel

/-- `X ↦ i [D, X]` as a real-linear map. -/
def adI (D : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap ((adAdd D).toRealLinearMap (by
    change Continuous fun X => Complex.I • (D * X - X * D)
    fun_prop)).toLinearMap

theorem adI_apply (D X : Matrix n n ℂ) : adI D X = Complex.I • (D * X - X * D) := rfl

theorem norm_adI_le (D : Matrix n n ℂ) : ‖adI D‖ ≤ 2 * ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  rw [adI_apply, norm_smul, Complex.norm_I, one_mul]
  calc ‖D * X - X * D‖ ≤ ‖D * X‖ + ‖X * D‖ := norm_sub_le _ _
    _ ≤ ‖D‖ * ‖X‖ + ‖X‖ * ‖D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

theorem norm_unitary_le {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) : ‖U‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with h | h
  · have : U = 0 := by ext i; exact h.elim i
    rw [this, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hU).le

variable [Fintype I] {R O : Matrix n n ℂ} {B H₀ H₁ : I → Matrix n n ℂ}

/-- The interior Hamiltonians selected by `T`. -/
def pick (H₀ H₁ : I → Matrix n n ℂ) (T : Finset I) (i : I) : Matrix n n ℂ := if i ∈ T then H₁ i else H₀ i

/-- **Alternating sum of evolutions.** Each index carries a perimeter `B i` and two possible interiors
`H₀ i`, `H₁ i`. The interiors commute with the exterior `R`, with the observable `O` and with everything
that belongs to another index. If the evolved perimeter `B i` changes by at most `ε i` when the
interior `H₀ i` is replaced by `H₁ i`, then the alternating sum over all choices is at most
`∏ (e^{2 ε_i t} - 1) ‖O‖`. -/
theorem alternating_evo (hR : R.IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (h₀ : ∀ i, (H₀ i).IsHermitian) (h₁ : ∀ i, (H₁ i).IsHermitian)
    (cR : ∀ T i, Commute (pick H₀ H₁ T i) R) (cO : ∀ T i, Commute (pick H₀ H₁ T i) O)
    (cI : ∀ T i j, i ≠ j → Commute (pick H₀ H₁ T i) (pick H₀ H₁ T j))
    (cB : ∀ T i j, i ≠ j → Commute (pick H₀ H₁ T i) (B j)) {ε : I → ℝ} (hε : ∀ i, 0 ≤ ε i) {t : ℝ}
    (ht : 0 ≤ t)
    (h : ∀ i, ∀ v ∈ Set.Icc 0 t, ‖evo (R + H₁ i) v (B i) - evo (R + H₀ i) v (B i)‖ ≤ ε i) :
    ‖altSum (fun T => evo (R + ∑ i, (B i + pick H₀ H₁ T i)) t O) univ‖ ≤
      altBound (fun i => 2 * ε i) univ t * ‖O‖ := by
  have hp : ∀ T i, (pick H₀ H₁ T i).IsHermitian := fun T i => by
    unfold pick; split_ifs; exacts [h₁ i, h₀ i]
  have hsum : ∀ T, (∑ i, pick H₀ H₁ T i).IsHermitian := fun T => by
    rw [IsHermitian, conjTranspose_sum]; exact sum_congr rfl fun i _ => (hp T i).eq
  -- the disconnected Hamiltonian
  set D : Finset I → Matrix n n ℂ := fun T => R + ∑ i, pick H₀ H₁ T i with hD
  have hDh : ∀ T, (D T).IsHermitian := fun T => hR.add (hsum T)
  have hsplit : ∀ T : Finset I, R + ∑ i, (B i + pick H₀ H₁ T i) = D T + ∑ i, B i := fun T => by
    simp only [hD]; rw [sum_add_distrib]; abel
  have hBh : (∑ i, B i).IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]; exact sum_congr rfl fun i _ => (hB i).eq
  -- under it the observable and each perimeter see at most one interior
  have hDO : ∀ (T : Finset I) (s : ℝ), evo (D T) s O = evo R s O := fun T s => by
    refine evo_add_eq_left s ?_ ?_
    · exact Commute.sum_left _ _ _ fun i _ => cR T i
    · exact Commute.sum_left _ _ _ fun i _ => cO T i
  have hDB : ∀ (T : Finset I) (s : ℝ) (i : I),
      evo (D T) s (B i) = evo (R + pick H₀ H₁ T i) s (B i) := fun T s i => by
    have e : D T = (R + pick H₀ H₁ T i) + ∑ j ∈ univ.erase i, pick H₀ H₁ T j := by
      simp only [hD]; rw [add_assoc, add_sum_erase _ _ (mem_univ i)]
    rw [e]
    refine evo_add_eq_left s ?_ ?_
    · refine Commute.sum_left _ _ _ fun j hj => ?_
      exact (cR T j).add_right (cI T j i (ne_of_mem_erase hj))
    · exact Commute.sum_left _ _ _ fun j hj => cB T j i (ne_of_mem_erase hj)
  -- `Y T s = τ^D_{t-s} τ^H_s O` interpolates between the two evolutions
  set Y : Finset I → ℝ → Matrix n n ℂ := fun T s => evo (D T) (t - s) (evo (D T + ∑ i, B i) s O) with hY
  set g : Finset I → I → ℝ → Matrix n n ℂ := fun T i s => evo (R + pick H₀ H₁ T i) (t - s) (B i) with hg
  have hY' : ∀ T s, HasDerivAt (Y T) (Complex.I • ((∑ i, g T i s) * Y T s - Y T s * ∑ i, g T i s)) s := by
    intro T s
    refine (hasDerivAt_duhamel (D T + ∑ i, B i) (D T) O t s).congr_deriv ?_
    have e1 : D T - (D T + ∑ i, B i) = -∑ i, B i := by abel
    have e2 : evo (D T) (t - s) (∑ i, B i) = ∑ i, g T i s := by
      rw [evo_sum]; exact sum_congr rfl fun i _ => hDB T (t - s) i
    rw [e1]
    have e3 : -(∑ i, B i) * evo (D T + ∑ i, B i) s O - evo (D T + ∑ i, B i) s O * -(∑ i, B i) =
        -((∑ i, B i) * evo (D T + ∑ i, B i) s O - evo (D T + ∑ i, B i) s O * ∑ i, B i) := by
      rw [Matrix.neg_mul, Matrix.mul_neg]; abel
    rw [e3, evo_neg, smul_neg, evo_commutator, e2]
    exact neg_neg _
  -- the second interaction picture removes the common part of the generator
  set A : ℝ → Matrix n n ℂ := fun s => -(Complex.I • ∑ i, g ∅ i s) with hA
  have hgc : ∀ T i, Continuous (g T i) := fun T i =>
    (continuous_evo (R + pick H₀ H₁ T i) (B i)).comp (continuous_const.sub continuous_id)
  have hgh : ∀ T i s, (g T i s).IsHermitian := fun T i s =>
    evo_isHermitian (hR.add (hp T i)) (t - s) (hB i)
  have hAc : Continuous A := ((continuous_finset_sum _ fun i _ => hgc ∅ i).const_smul _).neg
  have hAs : ∀ s, (A s)ᴴ = -A s := by
    intro s
    simp only [hA]
    rw [conjTranspose_neg, conjTranspose_smul, conjTranspose_sum, Complex.star_def, Complex.conj_I,
      neg_smul]
    congr 2
    exact congrArg _ (sum_congr rfl fun i _ => (hgh ∅ i s).eq)
  set Q : ℝ → Matrix n n ℂ := prop A with hQ
  have hQu : ∀ s, Q s ∈ unitary (Matrix n n ℂ) := fun s => prop_mem_unitary hAc hAs s
  have hQ1 : ∀ s, (Q s)ᴴ * Q s = 1 := fun s => (Unitary.mem_iff.mp (hQu s)).1
  have hQ2 : ∀ s, Q s * (Q s)ᴴ = 1 := fun s => (Unitary.mem_iff.mp (hQu s)).2
  have hQd : ∀ s, HasDerivAt Q (Q s * A s) s := hasDerivAt_prop hAc
  have hQad : ∀ s, HasDerivAt (fun s => (Q s)ᴴ) (-(A s * (Q s)ᴴ)) s := by
    intro s
    let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      LinearMap.toContinuousLinearMap ((Matrix.conjTransposeAddEquiv n n ℂ).toAddMonoidHom.toRealLinearMap
        (continuous_id.matrix_conjTranspose)).toLinearMap
    have h1 := L.hasFDerivAt.comp_hasDerivAt s (hQd s)
    have h2 : L (Q s * A s) = -(A s * (Q s)ᴴ) := by
      change (Q s * A s)ᴴ = _
      rw [conjTranspose_mul, hAs, Matrix.neg_mul]
    rw [h2] at h1
    exact h1
  set δ : I → ℝ → Matrix n n ℂ := fun i s =>
    evo (R + H₁ i) (t - s) (B i) - evo (R + H₀ i) (t - s) (B i) with hδ
  have hgδ : ∀ T s, ∑ i, g T i s = ∑ i, g ∅ i s + ∑ i ∈ T, δ i s := by
    intro T s
    have h1 : ∀ i, g T i s = g ∅ i s + if i ∈ T then δ i s else 0 := by
      intro i
      simp only [hg, hδ, pick, notMem_empty, if_false]
      by_cases hi : i ∈ T
      · simp only [hi, if_true]; abel
      · simp only [hi, if_false, add_zero]
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_ite_mem, univ_inter]
  set d : I → ℝ → Matrix n n ℂ →L[ℝ] Matrix n n ℂ := fun i s => adI (Q s * δ i s * (Q s)ᴴ) with hd
  set Z : Finset I → ℝ → Matrix n n ℂ := fun T s => Q s * Y T s * (Q s)ᴴ with hZ
  have hZ' : ∀ T s, HasDerivAt (Z T) (∑ i ∈ T, d i s (Z T s)) s := by
    intro T s
    refine (((hQd s).mul (hY' T s)).mul (hQad s)).congr_deriv ?_
    have e1 : ∑ i ∈ T, d i s (Z T s) =
        Complex.I • (Q s * ((∑ i ∈ T, δ i s) * Y T s - Y T s * ∑ i ∈ T, δ i s) * (Q s)ᴴ) := by
      have e2 : ∀ i, d i s (Z T s) =
          Complex.I • (Q s * (δ i s * Y T s - Y T s * δ i s) * (Q s)ᴴ) := by
        intro i
        simp only [hd, hZ, adI_apply]
        congr 1
        calc Q s * δ i s * (Q s)ᴴ * (Q s * Y T s * (Q s)ᴴ) - Q s * Y T s * (Q s)ᴴ * (Q s * δ i s * (Q s)ᴴ)
            = Q s * δ i s * ((Q s)ᴴ * Q s) * Y T s * (Q s)ᴴ -
              Q s * Y T s * ((Q s)ᴴ * Q s) * δ i s * (Q s)ᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [hQ1, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [sum_congr rfl fun i _ => e2 i, ← smul_sum]
      congr 1
      simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_mul, Finset.mul_sum, sum_sub_distrib]
    rw [e1, hgδ T s]
    set G := ∑ i, g ∅ i s
    set Δ := ∑ i ∈ T, δ i s
    have hX : A s * Y T s + Complex.I • ((G + Δ) * Y T s - Y T s * (G + Δ)) - Y T s * A s =
        Complex.I • (Δ * Y T s - Y T s * Δ) := by
      have a1 : A s * Y T s = Complex.I • (-(G * Y T s)) := by
        simp only [hA]; rw [Matrix.neg_mul, Matrix.smul_mul, smul_neg]
      have a2 : Y T s * A s = Complex.I • (-(Y T s * G)) := by
        simp only [hA]; rw [Matrix.mul_neg, Matrix.mul_smul, smul_neg]
      rw [a1, a2, ← smul_add, ← smul_sub]
      congr 1
      rw [Matrix.add_mul, Matrix.mul_add]; abel
    have hQY : (Q * Y T) s = Q s * Y T s := rfl
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hX, hQY]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    abel
  have hZ0 : ∀ T, Z T 0 = evo R t O := by
    intro T
    simp only [hZ, hY, hQ]
    rw [prop_zero, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, evo_zero, sub_zero, hDO]
  have hdb : ∀ i, ∀ s ∈ Set.Icc 0 t, ‖d i s‖ ≤ 2 * ε i := by
    intro i s hs
    refine (norm_adI_le _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have h1 := h i (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    calc ‖Q s * δ i s * (Q s)ᴴ‖ ≤ ‖Q s‖ * ‖δ i s‖ * ‖(Q s)ᴴ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ε i * 1 := by
          rw [Matrix.l2_opNorm_conjTranspose]
          have h2 := norm_unitary_le (hQu s)
          have h3 := hε i
          exact mul_le_mul (mul_le_mul h2 h1 (norm_nonneg _) zero_le_one) h2 (norm_nonneg _)
            (by positivity)
      _ = ε i := by ring
  have hmain := alternating_ode (fun i => mul_nonneg zero_le_two (hε i)) hZ' hZ0 hdb univ t ⟨ht, le_rfl⟩
  rw [norm_evo hR] at hmain
  -- undo the interaction picture
  have hback : altSum (fun T => evo (R + ∑ i, (B i + pick H₀ H₁ T i)) t O) univ =
      (Q t)ᴴ * altSum (fun T => Z T t) univ * Q t := by
    simp only [altSum, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun T _ => ?_
    rw [hsplit T, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [hZ, hY, sub_self, evo_zero]
    calc _ = ((Q t)ᴴ * Q t) * evo (D T + ∑ i, B i) t O * ((Q t)ᴴ * Q t) := by
          rw [hQ1, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hback]
  calc ‖(Q t)ᴴ * altSum (fun T => Z T t) univ * Q t‖
      ≤ ‖(Q t)ᴴ‖ * ‖altSum (fun T => Z T t) univ‖ * ‖Q t‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖altSum (fun T => Z T t) univ‖ * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        have := norm_unitary_le (hQu t)
        gcongr
    _ ≤ _ := by rw [one_mul, mul_one]; exact hmain

end Evolution

/-! ### Deviations from the partial traces over the cores -/

section Deviation
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [DecidableEq I]

/-- `∏_{i ∈ J} (1 - E_i) A`, where `E_i` is the normalized partial trace over the core `C i`. -/
def dev (C : I → Finset V) (J : Finset I) (A : Op V q) : Op V q :=
  ∑ T ∈ J.powerset, (-1 : ℝ) ^ #T • expect (T.biUnion C) A

/-- Weyl matrices with the labels `W` on the cores in `T`, and the identity elsewhere. -/
def coreU (C : I → Finset V) (W : V → Fin q × Fin q) (T : Finset I) : Op V q :=
  productOp fun x => if x ∈ T.biUnion C then siteWeyl (W x) else 1

theorem coreU_mem_unitary (C : I → Finset V) (W : V → Fin q × Fin q) (T : Finset I) :
    coreU C W T ∈ unitary (Op V q) :=
  productOp_mem_unitary fun x => by
    split_ifs
    · exact siteWeyl_mem_unitary _
    · exact one_mem _

theorem coreU_empty (C : I → Finset V) (W : V → Fin q × Fin q) : coreU C W (∅ : Finset I) = 1 := by
  simp [coreU, productOp_one]

theorem coreU_eq_weyl (C : I → Finset V) (W : V → Fin q × Fin q) (T : Finset I) :
    coreU C W T = weyl ((T.biUnion C).restrict W) := by
  ext i j
  rw [coreU, productOp_apply, weyl, embed_apply]
  set Z := T.biUnion C with hZ
  have h1 : ∏ x, (if x ∈ Z then siteWeyl (W x) else 1) (i x) (j x) =
      (∏ x ∈ Z, siteWeyl (W x) (i x) (j x)) * ∏ x ∈ Zᶜ, (1 : Matrix (Fin q) (Fin q) ℂ) (i x) (j x) := by
    rw [← prod_mul_prod_compl Z]
    congr 1
    · exact prod_congr rfl fun x hx => by rw [if_pos hx]
    · exact prod_congr rfl fun x hx => by rw [if_neg (mem_compl.mp hx)]
  rw [h1]
  by_cases h : AgreeOff Z i j
  · rw [if_pos h]
    have h2 : ∏ x ∈ Zᶜ, (1 : Matrix (Fin q) (Fin q) ℂ) (i x) (j x) = 1 :=
      prod_eq_one fun x hx => by rw [h x (mem_compl.mp hx), Matrix.one_apply_eq]
    rw [h2, mul_one, weylAll, productOp_apply, ← prod_coe_sort Z]
    rfl
  · rw [if_neg h]
    have h3 : ∃ x ∉ Z, i x ≠ j x := by
      by_contra hc
      push Not at hc
      exact h fun x hx => hc x hx
    obtain ⟨x, hx, hne⟩ := h3
    have h4 : (1 : Matrix (Fin q) (Fin q) ℂ) (i x) (j x) = 0 := Matrix.one_apply_ne hne
    have h5 : ∏ x ∈ Zᶜ, (1 : Matrix (Fin q) (Fin q) ℂ) (i x) (j x) = 0 :=
      prod_eq_zero (mem_compl.mpr hx) h4
    rw [h5, mul_zero]

/-- Averaging over the labels of all sites gives the partial trace over the selected cores. -/
theorem average_coreU (C : I → Finset V) (T : Finset I) (A : Op V q) :
    ((q : ℂ) ^ (2 * Fintype.card V))⁻¹ • ∑ W : V → Fin q × Fin q, coreU C W T * A * (coreU C W T)ᴴ =
      expect (T.biUnion C) A := by
  set Z := T.biUnion C with hZ
  rw [← average_weyl Z A]
  have h1 : ∀ W : V → Fin q × Fin q, coreU C W T * A * (coreU C W T)ᴴ =
      weyl (Z.restrict W) * A * (weyl (Z.restrict W))ᴴ := fun W => by rw [coreU_eq_weyl]
  simp only [h1]
  -- the labels outside the cores are free
  let e := Equiv.piEquivPiSubtypeProd (fun x => x ∈ Z) (fun _ : V => Fin q × Fin q)
  have h2 : ∑ W : V → Fin q × Fin q, weyl (Z.restrict W) * A * (weyl (Z.restrict W))ᴴ =
      ∑ p : (Z → Fin q × Fin q) × ({x // x ∉ Z} → Fin q × Fin q),
        weyl p.1 * A * (weyl p.1)ᴴ := by
    refine Fintype.sum_equiv e _ _ fun W => ?_
    rfl
  rw [h2, Fintype.sum_prod_type]
  simp only [sum_const, card_univ]
  rw [← smul_sum, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases isEmpty_or_nonempty V with hV | hV
    · have h3 : Z = ∅ := by ext x; exact hV.elim x
      simp [h3]
    · have h4 : IsEmpty (Word V 0) := ⟨fun w => (w (Classical.arbitrary V)).elim0⟩
      ext i; exact h4.elim i
  · congr 1
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h5 : Fintype.card ({x // x ∉ Z} → Fin q × Fin q) = q ^ (2 * (Fintype.card V - #Z)) := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul, Fintype.card_subtype_compl,
        Fintype.card_coe]
    have h6 : 2 * Fintype.card V = 2 * (Fintype.card V - #Z) + 2 * #Z := by
      have := card_le_univ Z; omega
    rw [h5, h6, pow_add, Nat.cast_pow, mul_inv]
    field_simp

/-- A deviation is an average of alternating sums over unitary conjugations. -/
theorem dev_eq_average (C : I → Finset V) (J : Finset I) (A : Op V q) :
    dev C J A = ((q : ℂ) ^ (2 * Fintype.card V))⁻¹ • ∑ W : V → Fin q × Fin q,
      ∑ T ∈ J.powerset, (-1 : ℝ) ^ #T • (coreU C W T * A * (coreU C W T)ᴴ) := by
  rw [dev, sum_comm, smul_sum]
  refine sum_congr rfl fun T _ => ?_
  have e : ∀ X : Op V q, (-1 : ℝ) ^ #T • X = (((-1 : ℝ) ^ #T : ℝ) : ℂ) • X := fun X =>
    (Complex.coe_smul _ X).symm
  rw [← average_coreU C T A]
  simp only [e]
  rw [smul_comm, smul_sum (r := (((-1 : ℝ) ^ #T : ℝ) : ℂ))]

/-- A uniform bound on the alternating sums bounds the deviation. -/
theorem norm_dev_le (C : I → Finset V) (J : Finset I) (A : Op V q) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ W : V → Fin q × Fin q,
      ‖∑ T ∈ J.powerset, (-1 : ℝ) ^ #T • (coreU C W T * A * (coreU C W T)ᴴ)‖ ≤ b) :
    ‖dev C J A‖ ≤ b := by
  rw [dev_eq_average, norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
  have h1 : ‖∑ W : V → Fin q × Fin q, ∑ T ∈ J.powerset,
      (-1 : ℝ) ^ #T • (coreU C W T * A * (coreU C W T)ᴴ)‖ ≤ (q : ℝ) ^ (2 * Fintype.card V) * b := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ b fun W _ => h W).trans_eq ?_)
    rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← sq, ← pow_mul]
    push_cast; rfl
  rcases eq_or_lt_of_le (pow_nonneg (Nat.cast_nonneg q) (2 * Fintype.card V) : (0 : ℝ) ≤ _) with h0 | h0
  · rw [← h0, _root_.inv_zero, zero_mul]; exact hb
  · rw [inv_mul_le_iff₀ h0]; exact h1

/-- Unitary conjugation of an evolution. -/
theorem conj_evo {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) (H X : Matrix n n ℂ) (t : ℝ) :
    U * evo H t X * Uᴴ = evo (U * H * Uᴴ) t (U * X * Uᴴ) := by
  have h1 : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have h2 : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  let u : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, h2, h1⟩
  have he : ∀ c : ℂ, NormedSpace.exp (c • (U * H * Uᴴ)) = U * NormedSpace.exp (c • H) * Uᴴ := by
    intro c
    have e : c • (U * H * Uᴴ) = (↑u : Matrix n n ℂ) * (c • H) * (↑u⁻¹ : Matrix n n ℂ) := by
      change _ = U * (c • H) * Uᴴ
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [e, Matrix.exp_units_conj]
    rfl
  rw [evo, evo, he, he]
  calc U * (NormedSpace.exp ((Complex.I * t) • H) * X * NormedSpace.exp (-(Complex.I * t) • H)) * Uᴴ
      = U * NormedSpace.exp ((Complex.I * t) • H) * (Uᴴ * U) * X * (Uᴴ * U) *
          NormedSpace.exp (-(Complex.I * t) • H) * Uᴴ := by
        rw [h1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem conj_of_commute {n : Type*} [Fintype n] [DecidableEq n] {U X : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) (h : Commute U X) : U * X * Uᴴ = X := by
  have h2 : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  rw [h.eq, Matrix.mul_assoc, h2, Matrix.mul_one]

theorem coreU_supportedOn (C : I → Finset V) (W : V → Fin q × Fin q) (T : Finset I) :
    SupportedOn (T.biUnion C) (coreU C W T) := by
  rw [coreU_eq_weyl]; exact supportedOn_weyl _

/-- Splitting off one core. -/
theorem coreU_split {C : I → Finset V} (hC : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (W : V → Fin q × Fin q) {T : Finset I} {i : I} (hi : i ∈ T) :
    coreU C W T = coreU C W {i} * coreU C W (T.erase i) := by
  rw [coreU, coreU, coreU, productOp_mul]
  congr 1
  funext x
  by_cases h1 : x ∈ C i
  · have h2 : x ∈ T.biUnion C := mem_biUnion.mpr ⟨i, hi, h1⟩
    have h3 : x ∉ (T.erase i).biUnion C := by
      rw [mem_biUnion]
      rintro ⟨j, hj, hx⟩
      exact disjoint_left.mp (hC i j (ne_of_mem_erase hj).symm) h1 hx
    have h4 : x ∈ ({i} : Finset I).biUnion C := by rwa [singleton_biUnion]
    rw [if_pos h2, if_pos h4, if_neg h3, Matrix.mul_one]
  · have h4 : x ∉ ({i} : Finset I).biUnion C := by rwa [singleton_biUnion]
    rw [if_neg h4, Matrix.one_mul]
    by_cases h2 : x ∈ T.biUnion C
    · obtain ⟨j, hj, hx⟩ := mem_biUnion.mp h2
      have hji : j ≠ i := by rintro rfl; exact h1 hx
      rw [if_pos h2, if_pos (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hji, hj⟩, hx⟩)]
    · have h3 : x ∉ (T.erase i).biUnion C := fun h =>
        h2 (biUnion_subset_biUnion_of_subset_left C (erase_subset i T) h)
      rw [if_neg h2, if_neg h3]

variable [Fintype I]

/-- **Many distant cores.** Let `C i ⊆ Λ i` with pairwise disjoint `Λ i`, all of them away from the
observable `O`. Write the Hamiltonian as `R + ∑ (B i + Hin i)`, with `Hin i` inside `Λ i`, the perimeter
`B i` away from all cores and from the other regions, and `R` outside of all regions. If the evolution of
`B i` with the Hamiltonian `R + Hin i` commutes with every unitary on the core `C i` up to `ε i`, for the
times between `0` and `t`, then `∏ (1 - E_i)` of the evolved observable is at most
`∏ (e^{2 ε_i |t|} - 1) ‖O‖`. -/
theorem norm_dev_evo_le {C Λ P : I → Finset V} (hCΛ : ∀ i, C i ⊆ Λ i)
    (hΛ : ∀ i j, i ≠ j → Disjoint (Λ i) (Λ j)) {R O : Op V q} {B Hin : I → Op V q}
    (hR : R.IsHermitian) (hB : ∀ i, (B i).IsHermitian) (hH : ∀ i, (Hin i).IsHermitian)
    (sR : SupportedOn (univ.biUnion Λ)ᶜ R) (sO : SupportedOn (univ.biUnion Λ)ᶜ O)
    (sB : ∀ i, SupportedOn (P i) (B i)) (sH : ∀ i, SupportedOn (Λ i) (Hin i))
    (hPC : ∀ i j, Disjoint (C j) (P i)) (hPΛ : ∀ i j, i ≠ j → Disjoint (Λ j) (P i))
    {ε : I → ℝ} (hε : ∀ i, 0 ≤ ε i) {t : ℝ}
    (h : ∀ i, ∀ U ∈ unitary (Op V q), SupportedOn (C i) U → ∀ v, |v| ≤ |t| →
      ‖evo (R + Hin i) v (B i) * U - U * evo (R + Hin i) v (B i)‖ ≤ ε i) :
    ‖dev C univ (evo (R + ∑ i, (B i + Hin i)) t O)‖ ≤ altBound (fun i => 2 * ε i) univ |t| * ‖O‖ := by
  -- reduce to nonnegative times
  wlog ht : 0 ≤ t generalizing t R B Hin with key
  · push Not at ht
    have h1 := key (t := -t) (R := -R) (B := fun i => -B i) (Hin := fun i => -Hin i) hR.neg
      (fun i => (hB i).neg) (fun i => (hH i).neg) sR.neg (fun i => (sB i).neg) (fun i => (sH i).neg)
      (fun i U hU hs v hv => by
        rw [abs_neg] at hv
        have h2 := h i U hU hs (-v) (by rwa [abs_neg])
        have e : evo (-R + -Hin i) v (-B i) = -evo (R + Hin i) (-v) (B i) := by
          rw [← neg_add, evo_neg, evo_neg_ham]
        rw [e, Matrix.neg_mul, Matrix.mul_neg, ← neg_sub', norm_neg]
        exact h2) (by linarith)
    rw [abs_neg] at h1
    have e : -R + ∑ i, (-B i + -Hin i) = -(R + ∑ i, (B i + Hin i)) := by
      rw [neg_add, ← sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun i _ => by rw [neg_add]
    rw [e, evo_neg_ham, neg_neg] at h1
    exact h1
  have hC : ∀ i j, i ≠ j → Disjoint (C i) (C j) := fun i j hij =>
    (hΛ i j hij).mono (hCΛ i) (hCΛ j)
  rw [abs_of_nonneg ht] at h ⊢
  refine norm_dev_le C univ _ (mul_nonneg (altBound_nonneg (fun i => mul_nonneg zero_le_two (hε i))
    univ ht) (norm_nonneg _)) fun W => ?_
  set U : Finset I → Op V q := coreU C W with hU
  have hUu : ∀ T, U T ∈ unitary (Op V q) := coreU_mem_unitary C W
  have hUs : ∀ T, SupportedOn (T.biUnion C) (U T) := coreU_supportedOn C W
  have hsubΛ : ∀ T : Finset I, T.biUnion C ⊆ univ.biUnion Λ := fun T x hx => by
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j, mem_univ j, hCΛ j hj⟩
  have hdc : ∀ T : Finset I, Disjoint (T.biUnion C) (univ.biUnion Λ)ᶜ := fun T =>
    disjoint_compl_right.mono_left (hsubΛ T)
  set H₁ : I → Op V q := fun i => U {i} * Hin i * (U {i})ᴴ with hH₁
  have hU1 : ∀ i, SupportedOn (C i) (U {i}) := fun i => by
    have := hUs {i}; rwa [singleton_biUnion] at this
  have sH₁ : ∀ i, SupportedOn (Λ i) (H₁ i) := fun i =>
    (((hU1 i).mono (hCΛ i)).mul (sH i)).mul ((hU1 i).mono (hCΛ i)).conjTranspose
  have hpick : ∀ T i, SupportedOn (Λ i) (pick Hin H₁ T i) := fun T i => by
    unfold pick; split_ifs; exacts [sH₁ i, sH i]
  have hh₁ : ∀ i, (H₁ i).IsHermitian := fun i => by
    change (U {i} * Hin i * (U {i})ᴴ)ᴴ = U {i} * Hin i * (U {i})ᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hH i).eq,
      Matrix.mul_assoc]
  have hΛc : ∀ i, Disjoint (Λ i) (univ.biUnion Λ)ᶜ := fun i =>
    disjoint_compl_right.mono_left fun x hx => mem_biUnion.mpr ⟨i, mem_univ i, hx⟩
  -- conjugation by the core unitaries selects the interiors
  have hconj : ∀ T : Finset I, U T * (R + ∑ i, (B i + Hin i)) * (U T)ᴴ =
      R + ∑ i, (B i + pick Hin H₁ T i) := by
    intro T
    have e1 : U T * R * (U T)ᴴ = R := conj_of_commute (hUu T) ((hUs T).commute sR (hdc T))
    have e2 : ∀ i, U T * B i * (U T)ᴴ = B i := fun i =>
      conj_of_commute (hUu T) ((hUs T).commute (sB i) (by
        rw [disjoint_biUnion_left]; exact fun j _ => hPC i j))
    have e3 : ∀ (T' : Finset I) (i : I), i ∉ T' → U T' * Hin i * (U T')ᴴ = Hin i := fun T' i hi =>
      conj_of_commute (hUu T') ((hUs T').commute (sH i) (by
        rw [disjoint_biUnion_left]
        exact fun j hj => (hΛ j i (by rintro rfl; exact hi hj)).mono_left (hCΛ j)))
    have e4 : ∀ i, U T * Hin i * (U T)ᴴ = pick Hin H₁ T i := by
      intro i
      unfold pick
      split_ifs with hi
      · have hs : U T = U {i} * U (T.erase i) := coreU_split hC W hi
        rw [hs, conjTranspose_mul]
        calc U {i} * U (T.erase i) * Hin i * ((U (T.erase i))ᴴ * (U {i})ᴴ)
            = U {i} * (U (T.erase i) * Hin i * (U (T.erase i))ᴴ) * (U {i})ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [e3 _ i (notMem_erase i T)]
      · exact e3 T i hi
    rw [Matrix.mul_add, Matrix.add_mul, e1, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_add, Matrix.add_mul, e2, e4]
  have hterm : ∀ T : Finset I, U T * evo (R + ∑ i, (B i + Hin i)) t O * (U T)ᴴ =
      evo (R + ∑ i, (B i + pick Hin H₁ T i)) t O := fun T => by
    rw [conj_evo (hUu T), hconj, conj_of_commute (hUu T) ((hUs T).commute sO (hdc T))]
  have hsign : ‖∑ T ∈ (univ : Finset I).powerset, (-1 : ℝ) ^ #T • (U T *
      evo (R + ∑ i, (B i + Hin i)) t O * (U T)ᴴ)‖ =
      ‖altSum (fun T => evo (R + ∑ i, (B i + pick Hin H₁ T i)) t O) univ‖ := by
    simp only [hterm]
    exact norm_altSum (fun T => evo (R + ∑ i, (B i + pick Hin H₁ T i)) t O) univ
  rw [hsign]
  have hUR : ∀ i, U {i} * (R + Hin i) * (U {i})ᴴ = R + H₁ i := fun i => by
    rw [Matrix.mul_add, Matrix.add_mul,
      conj_of_commute (hUu {i}) ((hUs {i}).commute sR (hdc {i}))]
  refine alternating_evo hR hB hH hh₁ (fun T i => (hpick T i).commute sR (hΛc i))
    (fun T i => (hpick T i).commute sO (hΛc i)) (fun T i j hij => (hpick T i).commute (hpick T j) (hΛ i j hij))
    (fun T i j hij => (hpick T i).commute (sB j) (hPΛ j i hij.symm)) hε ht fun i v hv => ?_
  -- the change of an evolved perimeter is a commutator with the core unitary
  have hB1 : U {i} * B i * (U {i})ᴴ = B i := conj_of_commute (hUu {i}) ((hU1 i).commute (sB i) (hPC i i))
  have e1 : evo (R + H₁ i) v (B i) = U {i} * evo (R + Hin i) v (B i) * (U {i})ᴴ := by
    rw [conj_evo (hUu {i}), hUR, hB1]
  have hUU : U {i} * (U {i})ᴴ = 1 := (Unitary.mem_iff.mp (hUu {i})).2
  have e2 : evo (R + H₁ i) v (B i) - evo (R + Hin i) v (B i) =
      -((evo (R + Hin i) v (B i) * U {i} - U {i} * evo (R + Hin i) v (B i)) * (U {i})ᴴ) := by
    rw [e1, Matrix.sub_mul, Matrix.mul_assoc (evo (R + Hin i) v (B i)), hUU, Matrix.mul_one]; abel
  rw [e2, norm_neg]
  calc _ ≤ ‖evo (R + Hin i) v (B i) * U {i} - U {i} * evo (R + Hin i) v (B i)‖ * ‖(U {i})ᴴ‖ :=
        norm_mul_le _ _
    _ ≤ ε i * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul (h i _ (hUu {i}) (hU1 i) v (by rw [abs_of_nonneg hv.1]; exact hv.2))
          (norm_unitary_le (hUu {i})) (norm_nonneg _) (hε i)
    _ = ε i := mul_one _

end Deviation

end GibbsDepth
