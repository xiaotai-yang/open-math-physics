import GibbsDepth.GradedTransportHist
import GibbsDepth.GradedTransportNorms

/-!
# Graded transport: the levels of the transport on one patch (towards Lemma 26, part (b), with a formal parameter)

For the concrete objects of `GradedTransportHist`:
* `patch_siteData`, `patch_reach`, `patch_start`: the hypotheses of the transport of power series.
* `levS`, `cleared`: the levels of the transport on the patch, and the region that a level clears.
* `supportedOn_levS`, `few_levS`, `scalar_levS`: a term of the level `j + 1` lives outside the cleared region,
  meets few sites, and is a scalar if its degree is low.

Part (b) also needs the trace identity for the corrected density `omegaS`, a bound for the kept part and its
splitting into clusters. This is not done yet.
-/

noncomputable section
open Matrix Finset PowerSeries
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace GradedTransport
open Transport ProductLaws

section Patch
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {E : Type*} {C c : ℝ} {dist : V → V → ℕ}
  {X : ℕ} {gate : E → Gate V q} {len : E → ℕ} {l : List E} {mark : E → Prop} [DecidablePred mark]
  {D U I : Finset V} {v : V → Fin q} {τ' : V → Matrix (Fin q) (Fin q) ℂ} {σ' : ℝ}

/-! ### Numbers -/

theorem one_le_s8 (X : ℕ) : 1 ≤ s8 X := le_max_left _ _

theorem rpow_le_s8 (X : ℕ) : (X : ℝ) ^ (1 / 8 : ℝ) ≤ s8 X :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)

theorem one_le_wlen (X d : ℕ) : 1 ≤ wlen X d := (one_le_s8 X).trans (le_max_left _ _)

theorem wlen_mono (X : ℕ) : Monotone (wlen X) := fun _ _ h => max_le_max le_rfl h

theorem max_wlen (X d : ℕ) : max ((X : ℝ) ^ (1 / 8 : ℝ)) (wlen X d) = wlen X d :=
  max_eq_right ((rpow_le_s8 X).trans (by exact_mod_cast le_max_left _ _))

theorem one_le_deg (h1 : ∀ e ∈ l, 1 ≤ len e) : ∀ e ∈ l, 1 ≤ deg X len e := fun e he => by
  rw [deg]
  split_ifs
  · exact le_rfl
  · exact h1 e he

theorem len_le_wlen (e : E) (d : ℕ) (h : deg X len e ≤ d) : len e ≤ wlen X d := by
  rw [deg] at h
  split_ifs at h with hs
  · have : (len e : ℝ) ≤ s8 X := hs.le.trans (rpow_le_s8 X)
    exact (by exact_mod_cast this : len e ≤ s8 X).trans (le_max_left _ _)
  · exact h.trans (le_max_right _ _)

/-! ### The one-site series -/

theorem newCoef_isHermitian (H : PatchHyp C c dist X gate len l mark D U I v τ' σ')
    (z : I → Fin q × Fin q) (x : V) (n : ℕ) : (newCoef U I v τ' σ' z x n).IsHermitian := by
  have hP : (pureP v x).IsHermitian := by
    rw [pureP, Matrix.IsHermitian, conjTranspose_single, star_one]
  rw [newCoef]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]
    congr 1
    simp
  · exact isHermitian_zero
  · exact hP
  · exact (H.herm x h3).sub hP
  · have := simplex_isHermitian (z ⟨x, h3⟩)
    rw [Matrix.IsHermitian, conjTranspose_smul, this.eq]
    congr 1
    simp
  · exact isHermitian_zero
  · exact isHermitian_one
  · exact isHermitian_zero

variable [NeZero q]

theorem trace_newCoef (H : PatchHyp C c dist X gate len l mark D U I v τ' σ') (z : I → Fin q × Fin q)
    {x : V} (hx : x ∈ I) (n : ℕ) : trace (newCoef U I v τ' σ' z x n) = if n = 0 then 1 else 0 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hP : trace (pureP v x) = 1 := by rw [pureP, trace_single_eq_same]
  rw [newCoef]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hq]
  · exact trace_zero _ _
  · exact hP
  · rw [trace_sub, H.trace_eq x hx, hP, sub_self]
  · rw [trace_smul, trace_simplex, smul_zero]
  · exact trace_zero _ _

theorem pureP_posSemidef (v : V → Fin q) (x : V) : (pureP v x).PosSemidef := by
  have e : pureP v x = vecMulVec (Pi.single (v x) 1) (star (Pi.single (v x) (1 : ℂ))) := by
    ext i j
    rw [pureP, vecMulVec_apply, Matrix.single_apply]
    by_cases hi : v x = i <;> by_cases hj : v x = j
    · subst hi; subst hj; simp
    · subst hi; simp [hj, Pi.single_apply, Ne.symm hj]
    · subst hj; simp [hi, Pi.single_apply, Ne.symm hi]
    · simp [hi, hj, Pi.single_apply, Ne.symm hi]
  rw [e]
  exact posSemidef_vecMulVec_self_star _

theorem newCoef_zero_posSemidef (z : I → Fin q × Fin q) {x : V} (hx : x ∈ I) :
    (newCoef U I v τ' σ' z x 0).PosSemidef := by
  rw [newCoef]
  by_cases h1 : x ∈ U
  · rw [if_pos h1, if_pos rfl]
    refine Matrix.PosSemidef.smul PosSemidef.one ?_
    have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    have h2 := Complex.zero_le_real.mpr this
    rwa [Complex.ofReal_inv, Complex.ofReal_natCast] at h2
  · rw [if_neg h1, dif_pos hx, if_pos rfl]
    exact pureP_posSemidef v x

/-! ### The data of the transport -/

variable (C c dist X gate len l mark D U I v τ' σ') in
/-- The data of the transport of power series on the patch. -/
theorem patch_siteData (H : PatchHyp C c dist X gate len l mark D U I v τ' σ')
    (z : I → Fin q × Fin q) :
    SiteData I (gramS gate (deg X len) l) (gramInvS gate (deg X len) l) (xiS U I v τ' σ' z)
      (fun x => gramS gate (deg X len) (l.filter fun e => decide (x ∉ (gate e).supp)))
      (fun x => siteS x (newCoef U I v τ' σ' z x)) := by
  have hdg := one_le_deg (X := X) H.weak.len_pos
  have hdgf : ∀ p : E → Bool, ∀ e ∈ l.filter p, 1 ≤ deg X len e := fun p e he =>
    hdg e (List.mem_of_mem_filter he)
  exact
    { inv := gramS_mul_gramInvS hdg
      miss := fun x _ => sSupp_gramS_miss x l
      const := fun x _ => by
        rw [map_sub, coeff_one, if_pos rfl, coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
          coeff_zero_gramInvS hdg, coeff_zero_gramS (hdgf _), Matrix.one_mul, sub_self]
      tr := fun x hx => pt_siteS (trace_newCoef H z hx)
      supp := fun x _ => sSupp_siteS x _
      split := fun x hx => by
        obtain ⟨h1, h2⟩ := prodS_split (fun y => sSupp_siteS y (newCoef U I v τ' σ' z y))
          I.nodup_toList (mem_toList.mpr hx)
        exact ⟨_, h1, h2⟩ }

/-- The support of the coefficient `d` of `K_x`: a ball around `x`. -/
theorem supportedOn_coeff_K (H : PatchHyp C c dist X gate len l mark D U I v τ' σ') (x : V) (d : ℕ) :
    SupportedOn (near dist {x} (2 * C * wlen X d)) (coeff d (1 - gramInvS gate (deg X len) l *
      gramS gate (deg X len) (l.filter fun e => decide (x ∉ (gate e).supp)))) := by
  have h1 := WeakList.supportedOn_coeff_ratio H.weak H.tri (one_le_deg (X := X) H.weak.len_pos)
    (w := wlen X) (one_le_wlen X) (fun e _ d => len_le_wlen e d)
    (keep := fun e => decide (x ∉ (gate e).supp)) d (Z := {x}) fun e _ hk => by
      refine .inl (Finset.not_disjoint_iff.mpr ⟨x, ?_, mem_singleton_self x⟩)
      simpa using hk
  rw [max_wlen] at h1
  have h2 := h1.neg
  rwa [← map_neg, neg_sub] at h2

theorem patch_reach (H : PatchHyp C c dist X gate len l mark D U I v τ' σ') :
    Reach (depth dist D X) I (gramInvS gate (deg X len) l)
      (fun x => gramS gate (deg X len) (l.filter fun e => decide (x ∉ (gate e).supp)))
      fun d => 2 * C * wlen X d := fun x _ d => by
  have hC := H.one_le_C
  exact (supportedOn_coeff_K H x d).mono (near_singleton_subset_ball H.tri D X x (by positivity))

theorem patch_start (H : PatchHyp C c dist X gate len l mark D U I v τ' σ') :
    DepBound (depth dist D X) (gramInvS gate (deg X len) l *
      gramS gate (deg X len) (l.filter fun e => decide (¬ mark e)) - 1) fun d => 3 * C * wlen X d :=
  fun d => by
  have hC : 0 ≤ C := zero_le_one.trans H.one_le_C
  have h1 := WeakList.supportedOn_coeff_ratio H.weak H.tri (one_le_deg (X := X) H.weak.len_pos)
    (w := wlen X) (one_le_wlen X) (fun e _ d => len_le_wlen e d)
    (keep := fun e => decide (¬ mark e)) d (Z := near dist D (C * wlen X d)) fun e he hk => by
      refine .inr ((H.marked e (List.mem_of_mem_filter he) (by simpa using hk)).trans
        (near_mono (subset_refl D) ?_))
      have := len_le_wlen (X := X) (len := len) e d (by
        have := (List.mem_filter.mp he).2
        simp only [decide_eq_true_eq] at this
        omega)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) hC
  rw [max_wlen] at h1
  refine h1.mono fun y hy => mem_ball.mpr ((depth_le_of_mem_near ((near_near H.tri D _ _) hy)).trans
    (le_of_eq ?_))
  ring

/-! ### The levels -/

omit [NeZero q] in
theorem lvlR_mono (hC : 0 ≤ C) (X : ℕ) : Monotone (lvlR C X) := fun j j' h => by
  rw [lvlR, lvlR]
  have : (j : ℝ) ≤ j' := by exact_mod_cast h
  have h2 : 0 ≤ 5 * C * (s8 X : ℝ) := by positivity
  nlinarith

theorem lvlN_spec (X n₀ : ℕ) : n₀ ≤ lvlN X n₀ * s8 X := by
  have h := Nat.lt_mul_div_succ n₀ (one_le_s8 X)
  rw [lvlN, mul_comm]
  exact h.le

/-- **Before level `j + 1` the terms of degree at most `θ (j+1)` live inside the cleared region.** -/
theorem bnd_lt_lvlR (hC : 1 ≤ C) (X : ℕ) (j : ℕ) {i : ℕ} (hi : i ≤ (j + 1) * s8 X) :
    bnd (fun d => 3 * C * wlen X d) (lvlR C X) (fun d => 2 * C * wlen X d) (fun j => j * s8 X) j i <
      lvlR C X (j + 1) := by
  have hs : (1 : ℝ) ≤ s8 X := by exact_mod_cast one_le_s8 X
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  -- the bound for all earlier levels at once
  suffices h : ∀ j' ≤ j, bnd (fun d => 3 * C * wlen X d) (lvlR C X) (fun d => 2 * C * wlen X d)
      (fun j => j * s8 X) j' i < lvlR C X (j + 1) from h j le_rfl
  intro j' hj'
  induction j' with
  | zero =>
    have h1 : (wlen X i : ℝ) ≤ (j + 1) * s8 X := by
      have : wlen X i ≤ (j + 1) * s8 X := max_le (by nlinarith [one_le_s8 X]) hi
      exact_mod_cast this
    rw [bnd, lvlR]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 3 * C), mul_pos (by linarith : 0 < C)
      (by positivity : (0 : ℝ) < ((j : ℝ) + 1) * s8 X)]
  | succ j' ih =>
    rw [bnd]
    refine max_lt (ih (by omega)) ?_
    obtain ⟨m, rfl⟩ : ∃ m, j = j' + 1 + m := ⟨j - (j' + 1), by omega⟩
    have h1 : (wlen X (i - (j' * s8 X + 1)) : ℝ) ≤ (m + 2) * s8 X := by
      have : wlen X (i - (j' * s8 X + 1)) ≤ (m + 2) * s8 X :=
        max_le (by nlinarith [one_le_s8 X]) (by
          have : i ≤ j' * s8 X + (m + 2) * s8 X := hi.trans (le_of_eq (by ring))
          omega)
      exact_mod_cast this
    rw [lvlR, lvlR]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * C), mul_pos (by linarith : 0 < C)
      (by positivity : (0 : ℝ) < s8 X), mul_nonneg (mul_nonneg (by linarith : 0 ≤ C)
      (Nat.cast_nonneg m)) (by linarith : (0 : ℝ) ≤ s8 X)]

/-- The number condition of the levels: all kept terms stay within the distance `X` of `D`. -/
def Fits (C : ℝ) (X n₀ : ℕ) : Prop := lvlR C X (lvlN X n₀) + 3 * C * wlen X n₀ ≤ X

omit [NeZero q] in
theorem lvlR_nonneg (hC : 0 ≤ C) (X j : ℕ) : 0 ≤ lvlR C X j := by
  rw [lvlR]
  positivity

/-- The region cleared at the level `j`. -/
def cleared (C : ℝ) (dist : V → V → ℕ) (X : ℕ) (D I : Finset V) (j : ℕ) : Finset V :=
  I.filter fun y => depth dist D X y < lvlR C X j

/-- The levels of the transport on the patch. -/
def levS (C : ℝ) (dist : V → V → ℕ) (X : ℕ) (gate : E → Gate V q) (len : E → ℕ) (l : List E)
    (mark : E → Prop) [DecidablePred mark] (D U I : Finset V) (v : V → Fin q)
    (τ' : V → Matrix (Fin q) (Fin q) ℂ) (σ' : ℝ) (n₀ : ℕ) (z : I → Fin q × Fin q) (j : ℕ) :
    (Op V q)⟦X⟧ :=
  lev (gramInvS gate (deg X len) l)
    (fun x => gramS gate (deg X len) (l.filter fun e => decide (x ∉ (gate e).supp)))
    (fun x => siteS x (newCoef U I v τ' σ' z x))
    (fun j => (cleared C dist X D I j).toList) (fun j => j * s8 X) n₀
    (gramInvS gate (deg X len) l * gramS gate (deg X len) (l.filter fun e => decide (¬ mark e)) - 1) j

theorem keptS_eq (n₀ : ℕ) (z : I → Fin q × Fin q) :
    keptS C dist X gate len l mark D U I v τ' σ' n₀ z =
      ∑ j ∈ range (lvlN X n₀ + 1), lo (j * s8 X) (levS C dist X gate len l mark D U I v τ' σ' n₀ z j) :=
  rfl

omit [NeZero q] in
theorem cleared_sub (j : ℕ) : cleared C dist X D I j ⊆ I := filter_subset _ _

variable {n₀ : ℕ} {z : I → Fin q × Fin q}

theorem depBound_levS (H : PatchHyp C c dist X gate len l mark D U I v τ' σ') (j : ℕ) :
    DepBound (depth dist D X) (levS C dist X gate len l mark D U I v τ' σ' n₀ z j)
      (bnd (fun d => 3 * C * wlen X d) (lvlR C X) (fun d => 2 * C * wlen X d) (fun j => j * s8 X) j) := by
  have hC : 0 ≤ C := zero_le_one.trans H.one_le_C
  have hm : ∀ a : ℝ, 0 ≤ a → Monotone fun d => a * C * (wlen X d : ℝ) := fun a ha d d' h =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast wlen_mono X h) (by positivity)
  exact depBound_lev (patch_siteData C c dist X gate len l mark D U I v τ' σ' H z) (hm 2 (by norm_num))
    (fun d => by positivity) (patch_reach H) (fun j x hx => cleared_sub j (mem_toList.mp hx))
    (fun j x hx => (mem_filter.mp (mem_toList.mp hx)).2.le) _ _ (hm 3 (by norm_num)) (patch_start H) j

/-- A term of the level `j + 1` lives outside the cleared region. -/
theorem supportedOn_levS (H : PatchHyp C c dist X gate len l mark D U I v τ' σ') (j n : ℕ) :
    SupportedOn (cleared C dist X D I (j + 1))ᶜ
      (coeff n (levS C dist X gate len l mark D U I v τ' σ' n₀ z (j + 1))) :=
  supportedOn_coeff_lev (patch_siteData C c dist X gate len l mark D U I v τ' σ' H z)
    (Q := cleared C dist X D I) cleared_sub (fun _ _ hx => mem_toList.mp hx)
    (fun _ _ hx => mem_toList.mpr hx) _ _ _ j n

omit [NeZero q] in
theorem lvlR_le_of_fits (hC : 1 ≤ C) (hfit : Fits C X n₀) {j : ℕ} (hj : j ≤ lvlN X n₀) :
    lvlR C X j ≤ X := by
  have h1 := lvlR_mono (zero_le_one.trans hC) X hj
  have h2 : 0 ≤ 3 * C * (wlen X n₀ : ℝ) := by positivity
  rw [Fits] at hfit
  linarith

/-- The sites of depth below the clearing radius of a level are cleared. -/
theorem ball_subset_cleared (H : PatchHyp C c dist X gate len l mark D U I v τ' σ')
    (hfit : Fits C X n₀) {j : ℕ} (hj : j ≤ lvlN X n₀) {ρ : ℝ} (hρ : ρ < lvlR C X j) :
    ball (depth dist D X) ρ ⊆ cleared C dist X D I j := fun y hy =>
  mem_filter.mpr ⟨ball_subset_of_near H.near_sub (hρ.le.trans (lvlR_le_of_fits H.one_le_C hfit hj)) hy,
    (mem_ball.mp hy).trans_lt hρ⟩

/-- The travel bound of the depth: in the degree `n` nothing is deeper than this. -/
def travel (C : ℝ) (X n : ℕ) : ℝ := 3 * C * s8 X + (3 * C + 2 * C * s8 X) * n

theorem depBound_levS_travel (H : PatchHyp C c dist X gate len l mark D U I v τ' σ') (j : ℕ) :
    DepBound (depth dist D X) (levS C dist X gate len l mark D U I v τ' σ' n₀ z j) (travel C X) := by
  have hC : 1 ≤ C := H.one_le_C
  have hs : (1 : ℝ) ≤ s8 X := by exact_mod_cast one_le_s8 X
  have hC0 : 0 ≤ C := by linarith
  refine depBound_lev_travel (patch_siteData C c dist X gate len l mark D U I v τ' σ' H z)
    (patch_reach H) (fun j x hx => cleared_sub j (mem_toList.mp hx)) _ _ (b := travel C X)
    (fun n n' h => ?_) (fun i d hd => ?_) ((patch_start H).mono fun n => ?_) j
  · have : (n : ℝ) ≤ n' := by exact_mod_cast h
    rw [travel, travel]
    have h2 : 0 ≤ 3 * C + 2 * C * (s8 X : ℝ) := by positivity
    nlinarith
  · have h1 : (wlen X d : ℝ) ≤ s8 X * d := by
      have : wlen X d ≤ s8 X * d := max_le (by nlinarith [one_le_s8 X]) (by nlinarith [one_le_s8 X])
      exact_mod_cast this
    have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    simp only [travel]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * C), mul_nonneg hC0 h2]
  · have h1 : (wlen X n : ℝ) ≤ s8 X + n := by
      have : wlen X n ≤ s8 X + n := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      exact_mod_cast this
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [travel]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 3 * C),
      mul_nonneg (mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ s8 X)) h2]

/-- **Terms of low degree are scalars.** -/
theorem scalar_levS (H : PatchHyp C c dist X gate len l mark D U I v τ' σ') (hfit : Fits C X n₀)
    {j : ℕ} (hj : j + 1 ≤ lvlN X n₀) {n : ℕ} (hn : travel C X n < lvlR C X (j + 1)) :
    SupportedOn ∅ (coeff n (levS C dist X gate len l mark D U I v τ' σ' n₀ z (j + 1))) := by
  have h1 := (depBound_levS_travel (n₀ := n₀) (z := z) H (j + 1) n).mono
    (ball_subset_cleared H hfit hj hn)
  have h2 := h1.inter (supportedOn_levS H j n)
  rwa [inter_compl] at h2

/-- The number of sites that one degree of a step can add. -/
def siteBound (C : ℝ) (X : ℕ) : ℕ := ⌊C * (1 + 2 * C * s8 X) ^ 2⌋₊

/-- The number of sites of a cluster. -/
def clusterBound (C : ℝ) (X : ℕ) : ℕ := siteBound C X * s8 X

theorem card_near_singleton_le (H : PatchHyp C c dist X gate len l mark D U I v τ' σ') (x : V) :
    #(near dist {x} (2 * C * s8 X)) ≤ siteBound C X := by
  have hC : 0 ≤ C := zero_le_one.trans H.one_le_C
  have hρ : 0 ≤ 2 * C * (s8 X : ℝ) := by positivity
  refine Nat.le_floor ?_
  have h1 : near dist {x} (2 * C * s8 X) ⊆ ({y | dist x y ≤ ⌊2 * C * (s8 X : ℝ)⌋₊} : Finset V) :=
    fun y hy => by
      obtain ⟨x', hx', h⟩ := mem_near.mp hy
      rw [mem_singleton.mp hx'] at h
      exact mem_filter.mpr ⟨mem_univ _, Nat.le_floor h⟩
  have h2 := H.growth x ⌊2 * C * (s8 X : ℝ)⌋₊
  refine (Nat.cast_le.mpr (card_le_card h1)).trans (h2.trans ?_)
  have h3 := Nat.floor_le hρ
  gcongr

/-- **A kept term of the level `j + 1` meets few sites outside the cleared region.** -/
theorem few_levS (H : PatchHyp C c dist X gate len l mark D U I v τ' σ') (hfit : Fits C X n₀)
    {j : ℕ} (hj : j + 1 ≤ lvlN X n₀) {n : ℕ} (hn : n ≤ (j + 1) * s8 X) :
    coeff n (levS C dist X gate len l mark D U I v τ' σ' n₀ z (j + 1)) ∈
      fewOn q (cleared C dist X D I (j + 1))ᶜ (clusterBound C X) := by
  set Z := (cleared C dist X D I (j + 1))ᶜ with hZ
  have HD := patch_siteData C c dist X gate len l mark D U I v τ' σ' H z
  have hstart : FewBelow Z (siteBound C X) (j * s8 X + 1) ((j + 1) * s8 X)
      (hi (j * s8 X) (levS C dist X gate len l mark D U I v τ' σ' n₀ z j)) := fun i hi' => by
    refine fewOn_mono Z (Nat.zero_le _) (mem_fewOn (((depBound_levS (n₀ := n₀) (z := z) H j).hi
      (j * s8 X) i).mono (ball_subset_cleared H hfit hj (bnd_lt_lvlR H.one_le_C X j hi'))) ?_)
    rw [hZ, inter_compl, card_empty]
  have h := fewBelow_sweeps HD (Z := Z) (β := siteBound C X) (m := j * s8 X + 1) (θ := (j + 1) * s8 X)
    (L := (cleared C dist X D I (j + 1)).toList) (fun x hx => cleared_sub _ (mem_toList.mp hx))
    (fun x _ d hd => ⟨_, supportedOn_coeff_K H x d, by
      have hd' : d ≤ s8 X := by
        have : (j + 1) * s8 X = j * s8 X + s8 X := by ring
        omega
      have e : wlen X d = s8 X := max_eq_left hd'
      rw [e]
      exact (card_le_card inter_subset_left).trans (card_near_singleton_le H x)⟩) n₀
    (zeroBelow_hi _ _) hstart
  rw [levS, lev, trunc, coeff_mk]
  split_ifs
  · refine fewOn_mono Z (Nat.mul_le_mul_left _ ?_) (h n hn)
    have : (j + 1) * s8 X = j * s8 X + s8 X := by ring
    omega
  · exact zero_mem _

end Patch

end GradedTransport
end GibbsDepth
