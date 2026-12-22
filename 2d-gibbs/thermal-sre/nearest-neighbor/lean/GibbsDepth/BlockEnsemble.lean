import GibbsDepth.ScaleForm
import GibbsDepth.BlockGrouping
import GibbsDepth.Weights
import GibbsDepth.LocalStability
import GibbsDepth.PolarLog

/-!
# From an exact branch sum to a mixture of block unitaries (Corollary 1, last step)

At a length where all weak changes are negligible, an exact resolution of the form (13) gives a mixture of
three layers of arbitrary block unitaries. The probabilities are those of the exact ensemble (15). Only the
vectors are approximated, by dropping the weak changes and the remaining thermal corrections.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

namespace BlockEnsemble

section Words
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The input of a branch is a uniform mixture of basis words. -/
theorem inputDens_eq_sum [NeZero q] (w : Word V q) (R : Finset V) : inputDens w R =
    ∑ v : Word V q, (((if ∀ x, x ∉ R → v x = w x then ((q : ℝ)⁻¹) ^ #R else 0 : ℝ)) : ℂ) • wordState v := by
  ext i j
  have hr : (∑ v : Word V q, (((if ∀ x, x ∉ R → v x = w x then ((q : ℝ)⁻¹) ^ #R else 0 : ℝ)) : ℂ) •
      wordState v) i j =
      if i = j then (((if ∀ x, x ∉ R → i x = w x then ((q : ℝ)⁻¹) ^ #R else 0 : ℝ)) : ℂ) else 0 := by
    rw [Matrix.sum_apply, sum_eq_single i]
    · by_cases h : i = j
      · subst h; simp [wordState]
      · simp [wordState, h]
    · intro v _ hv
      simp [wordState, Matrix.single_apply, hv]
    · intro h; exact absurd (mem_univ i) h
  rw [hr, inputDens, productOp_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    by_cases h : ∀ x, x ∉ R → i x = w x
    · rw [if_pos h]
      have e : ∀ x, (if x ∈ R then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) else
          Matrix.single (w x) (w x) 1) (i x) (i x) = if x ∈ R then (q : ℂ)⁻¹ else 1 := by
        intro x
        by_cases hx : x ∈ R
        · simp [hx]
        · simp [hx, h x hx]
      rw [prod_congr rfl fun x _ => e x, prod_ite_mem, univ_inter, prod_const]
      push_cast; rfl
    · rw [if_neg h]
      push Not at h
      obtain ⟨x, hx, hne⟩ := h
      rw [Complex.ofReal_zero]
      refine prod_eq_zero (mem_univ x) ?_
      rw [if_neg hx, Matrix.single_apply_of_row_ne (Ne.symm hne)]
  · rw [if_neg hij]
    obtain ⟨x, hx⟩ : ∃ x, i x ≠ j x := by
      by_contra h; push Not at h; exact hij (funext h)
    refine prod_eq_zero (mem_univ x) ?_
    by_cases hR : x ∈ R
    · rw [if_pos hR, Matrix.smul_apply, one_apply_ne hx, smul_zero]
    · rw [if_neg hR, Matrix.single_apply]
      refine if_neg fun h => hx ?_
      rw [← h.1, ← h.2]

/-- The product of one-site operators on the sites of a list. -/
theorem prod_site_ops (M : V → Matrix (Fin q) (Fin q) ℂ) (l : List V) (hl : l.Nodup) :
    (l.map fun x => productOp fun y => if y = x then M x else 1).prod =
      productOp fun y => if y ∈ l then M y else 1 := by
  induction l with
  | nil => simp [productOp_one]
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, ih hl', productOp_mul]
    congr 1
    funext y
    by_cases h1 : y = x
    · subst h1; simp [hx]
    · by_cases h2 : y ∈ l <;> simp [h1, h2]

end Words

section Torus
variable {L q : ℕ} [NeZero L]

/-- A product of one-site unitaries is a layer of blocks of diameter zero. -/
theorem isBlockLayer_productOp {M : Site L → Matrix (Fin q) (Fin q) ℂ}
    (hM : ∀ x, M x ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) : IsBlockLayer 0 (productOp M) := by
  refine ⟨(univ : Finset (Site L)).toList.map fun x => ({x}, productOp fun y => if y = x then M x else 1),
    ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (nodup_toList _).imp fun h => ?_
    rw [disjoint_singleton]; exact h
  · intro g hg
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hg
    refine ⟨?_, LocalStability.supportedOn_productOp fun y hy => ?_, productOp_mem_unitary fun y => ?_⟩
    · intro a ha b hb
      rw [mem_singleton] at ha hb
      rw [ha, hb, Site.dist_self]
    · exact if_neg (by simpa using hy)
    · dsimp only
      split_ifs
      · exact hM x
      · exact one_mem _
  · rw [List.map_map]
    have := prod_site_ops M (univ : Finset (Site L)).toList (nodup_toList _)
    simp only [mem_toList, mem_univ, if_true] at this
    exact this.symm

/-- A basis word is prepared from the word of zeros by one-site gates. -/
theorem exists_word_rotation [NeZero q] (v : Word (Site L) q) : ∃ X : Op (Site L) q,
    IsBlockLayer 0 X ∧ X *ᵥ Pi.single 0 1 = Pi.single v 1 := by
  refine ⟨productOp fun x => siteShift (v x), isBlockLayer_productOp fun x => siteShift_mem_unitary _, ?_⟩
  ext i
  rw [mulVec_single_one, col_apply, productOp_apply]
  simp only [siteShift, of_apply, Pi.zero_apply, zero_add]
  rw [Pi.single_apply]
  by_cases h : i = v
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨x, hx⟩ : ∃ x, i x ≠ v x := by
      by_contra h'; push Not at h'; exact h (funext h')
    exact prod_eq_zero (mem_univ x) (if_neg hx)

/-- A layer of unitary gates is a block layer. -/
theorem isBlockLayer_gprod {r : ℕ} {l : List (Gate (Site L) q)} (h : DisjointLayer l)
    (hd : ∀ g ∈ l, DiamLE g.supp r) (hu : ∀ g ∈ l, g.IsUnitary) : IsBlockLayer r (gprod l) := by
  refine ⟨l.map fun g => (g.supp, g.op), ?_, ?_, ?_⟩
  · rw [List.pairwise_map]; exact h
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact ⟨hd g' hg', g'.supp_op, hu g' hg'⟩
  · rw [List.map_map]; rfl

/-! ### Scalars and the number of weak gates -/

/-- Gates without support only contribute a scalar. -/
theorem gprod_eq_smul_filter (l : List (Gate (Site L) q)) [NeZero q] : ∃ c : ℂ, c ≠ 0 ∧
    gprod l = c • gprod (l.filter fun g => decide g.supp.Nonempty) := by
  induction l with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons g l ih =>
    obtain ⟨c, hc, h⟩ := ih
    by_cases hg : g.supp.Nonempty
    · refine ⟨c, hc, ?_⟩
      rw [List.filter_cons_of_pos (by simpa using hg), gprod_cons, gprod_cons, h, mul_smul_comm]
    · have he : g.supp = ∅ := not_nonempty_iff_eq_empty.mp hg
      have h1 := (he ▸ g.supp_op : SupportedOn ∅ g.op).eq_smul_one
      set a := ((q : ℂ) ^ Fintype.card (Site L))⁻¹ * trace g.op with ha
      have ha0 : a ≠ 0 := by
        intro h0
        have h2 := g.op_inv
        rw [h1, h0, zero_smul, Matrix.zero_mul] at h2
        have h3 := congrFun (congrFun h2 (0 : Word (Site L) q)) 0
        simp at h3
      refine ⟨a * c, mul_ne_zero ha0 hc, ?_⟩
      rw [List.filter_cons_of_neg (by simpa using hg), gprod_cons, h, h1, smul_mul_assoc, one_mul,
        smul_smul]

/-- Counting gates through their sites. -/
theorem length_filter_le (l : List (Gate (Site L) q)) :
    (l.filter fun g => decide g.supp.Nonempty).length ≤
      ∑ x : Site L, (l.filter fun g => decide (x ∈ g.supp)).length := by
  induction l with
  | nil => simp
  | cons g l ih =>
    have e : ∀ x : Site L, ((g :: l).filter fun g => decide (x ∈ g.supp)).length =
        (if x ∈ g.supp then 1 else 0) + (l.filter fun g => decide (x ∈ g.supp)).length := by
      intro x
      by_cases hx : x ∈ g.supp
      · rw [List.filter_cons_of_pos (by simpa using hx), if_pos hx, List.length_cons, add_comm]
      · rw [List.filter_cons_of_neg (by simpa using hx), if_neg hx, zero_add]
    rw [sum_congr rfl fun x _ => e x, sum_add_distrib]
    by_cases hg : g.supp.Nonempty
    · rw [List.filter_cons_of_pos (by simpa using hg), List.length_cons, add_comm]
      refine add_le_add ?_ ih
      obtain ⟨x, hx⟩ := hg
      calc 1 = if x ∈ g.supp then 1 else 0 := (if_pos hx).symm
        _ ≤ _ := single_le_sum (f := fun x => if x ∈ g.supp then 1 else 0) (fun _ _ => Nat.zero_le _)
            (mem_univ x)
    · rw [List.filter_cons_of_neg (by simpa using hg)]
      exact ih.trans (Nat.le_add_left _ _)

end Torus

end BlockEnsemble

open BlockEnsemble

section Main
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- A finite mixture of pure states, each prepared from the word of zeros by three layers of arbitrary
unitaries on disjoint blocks of diameter at most `D`, is within trace distance `ε` of `ρ`. The circuits act
on the original spins only. -/
def BlockPreparable (D : ℕ) (ε : ℝ) (ρ : Op (Site L) q) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (U : Fin n → Op (Site L) q),
    (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 ∧
    (∀ z, ∃ B₁ B₂ B₃ : Op (Site L) q, IsBlockLayer D B₁ ∧ IsBlockLayer D B₂ ∧ IsBlockLayer D B₃ ∧
      U z = B₁ * B₂ * B₃) ∧
    dtr ρ (∑ z, (p z : ℂ) • (U z * wordState 0 * (U z)ᴴ)) ≤ ε

omit [NeZero q] in
theorem normalize_smul {n : Type*} [Fintype n] {c : ℂ} (hc : c ≠ 0) (v : n → ℂ) :
    ket (normalize (c • v)) = ket (normalize v) := by
  have h : normalize (c • v) = (((‖c‖ : ℝ) : ℂ)⁻¹ * c) • normalize v := by
    rw [normalize, normalize, vnorm_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    rw [mul_inv]; ring
  rw [h, ket_phase]
  rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]

omit [NeZero q] in
theorem normalize_of_unit {n : Type*} [Fintype n] {v : n → ℂ} (h : vnorm v = 1) : normalize v = v := by
  rw [normalize, h, Complex.ofReal_one, inv_one, one_smul]

/-- One branch: up to a phase, the normalized vector is within `2δ` of the output of its unitary gates. -/
theorem branch_vector {k r : ℕ} {η τ : ℝ} (hη : 0 ≤ η) {T Ti : Op (Site L) q} (hT : Ti * T = 1)
    (hτ : ‖Ti - 1‖ ≤ τ) {G : List (List (Gate (Site L) q))} (hG : IsBranch k r η G)
    (v : Word (Site L) q) :
    ∃ B₁ B₂ B₃ : Op (Site L) q, IsBlockLayer (24 * (1 + k * r)) B₁ ∧ IsBlockLayer (24 * (1 + k * r)) B₂ ∧
      IsBlockLayer (24 * (1 + k * r)) B₃ ∧
      trNorm (ket (normalize (T *ᵥ (gprod G.flatten *ᵥ Pi.single v 1))) -
        B₁ * B₂ * B₃ * wordState 0 * (B₁ * B₂ * B₃)ᴴ) ≤
      4 * ((1 + τ) * Real.exp (k * L ^ 2 * (2 * (k * r) + 1) ^ 2 * η) - 1) := by
  classical
  obtain ⟨ws, us, hsplit, hus, huu, hwl, hws⟩ := hG.exists_weak_mul_unitary
  obtain ⟨X, hX, hXv⟩ := exists_word_rotation (L := L) (q := q) v
  -- the frame as three block layers
  have hlay : List.Forall₂ (fun U r => IsBlockLayer (L := L) (q := q) r U) (us.map gprod ++ [X])
      (us.map (fun _ => r) ++ [0]) := by
    refine List.rel_append (R := fun (U : Op (Site L) q) (r : ℕ) => IsBlockLayer r U) ?_
      (List.Forall₂.cons hX List.Forall₂.nil)
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro l hl
    exact isBlockLayer_gprod (hus.2 l hl).1 (hus.2 l hl).2 fun g hg =>
      huu g (List.mem_flatten.mpr ⟨l, hl, hg⟩)
  obtain ⟨B₁, B₂, B₃, h₁, h₂, h₃, hB⟩ := box_grouping hlay
  have hsum : (us.map (fun _ => r) ++ [0]).sum ≤ k * r := by
    rw [List.sum_append, List.sum_singleton, add_zero, List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right r hus.1
  have hD : 2 * (12 * (1 + (us.map (fun _ => r) ++ [0]).sum)) ≤ 24 * (1 + k * r) := by omega
  refine ⟨B₁, B₂, B₃, h₁.isBlockLayer.mono hD, h₂.isBlockLayer.mono hD, h₃.isBlockLayer.mono hD, ?_⟩
  rw [List.prod_append, List.prod_singleton, ← gprod_flatten] at hB
  rw [← hB]
  set U := gprod us.flatten with hU
  have hUu : U ∈ unitary (Op (Site L) q) := gprod_mem_unitary huu
  set u := U *ᵥ (Pi.single v 1 : Word (Site L) q → ℂ) with hu
  have hu1 : vnorm u = 1 := by
    rw [hu, vnorm_unitary_mulVec hUu]; simp [vnorm]
  have hword : U * X * wordState 0 * (U * X)ᴴ = ket u := by
    have h0 : wordState (0 : Word (Site L) q) = ket (Pi.single 0 1) := by
      ext i j
      simp only [wordState, ket, vecMulVec_apply, Pi.star_apply, Matrix.single_apply, Pi.single_apply,
        @eq_comm _ i, @eq_comm _ j]
      by_cases hi : (0 : Word (Site L) q) = i <;> by_cases hj : (0 : Word (Site L) q) = j <;>
        simp [hi, hj]
    rw [h0, mul_ket_mul, ← mulVec_mulVec, hXv]
  rw [hword]
  -- the weak gates
  obtain ⟨c, hc, hcW⟩ := gprod_eq_smul_filter (ws.flatten)
  set l := ws.flatten.filter fun g => decide g.supp.Nonempty with hl
  have hlen : (l.length : ℝ) ≤ k * L ^ 2 * (2 * (k * r) + 1) ^ 2 := by
    have key : ∀ ws' : List (List (Gate (Site L) q)), (∀ w ∈ ws', ∀ x,
        (w.filter fun g => decide (x ∈ g.supp)).length ≤ (2 * (k * r) + 1) ^ 2) →
        (ws'.flatten.filter fun g => decide g.supp.Nonempty).length ≤
          ws'.length * (L ^ 2 * (2 * (k * r) + 1) ^ 2) := by
      intro ws' h
      induction ws' with
      | nil => simp
      | cons w ws' ih =>
        rw [List.flatten_cons, List.filter_append, List.length_append, List.length_cons, add_mul, one_mul,
          add_comm]
        refine add_le_add (ih fun w' hw' => h w' (List.mem_cons_of_mem _ hw')) ?_
        refine (length_filter_le w).trans ?_
        calc _ ≤ ∑ _x : Site L, (2 * (k * r) + 1) ^ 2 :=
              sum_le_sum fun x _ => h w List.mem_cons_self x
          _ = _ := by
              rw [sum_const, card_univ, smul_eq_mul]
              congr 1
              simp [Site, sq, ZMod.card]
    have h1 := key ws fun w hw x => (hws w hw).2.2 x
    have h2 : ws.length ≤ k := hwl.le.trans hG.1.1
    have h3 := h1.trans (Nat.mul_le_mul_right _ h2)
    calc (l.length : ℝ) ≤ ((k * (L ^ 2 * (2 * (k * r) + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast h3
      _ = _ := by push_cast; ring
  have hsize : (l.map Gate.size).sum ≤ k * L ^ 2 * (2 * (k * r) + 1) ^ 2 * η := by
    have h1 : (l.map Gate.size).sum ≤ l.length * η := by
      have : ∀ g ∈ l, g.size ≤ η := by
        intro g hg
        obtain ⟨w, hw, hgw⟩ := List.mem_flatten.mp (List.mem_of_mem_filter hg)
        exact ((hws w hw).2.1 g hgw).1
      calc _ ≤ (l.map fun _ => η).sum := List.sum_le_sum this
        _ = _ := by rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right hlen hη)
  set e := Real.exp (k * L ^ 2 * (2 * (k * r) + 1) ^ 2 * η) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have hli : ‖ginv l - 1‖ ≤ e - 1 := (norm_ginv_sub_one_le l).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr hsize) 1)
  -- the vector
  have hvec : T *ᵥ (gprod G.flatten *ᵥ Pi.single v 1) = c • ((T * gprod l) *ᵥ u) := by
    rw [hsplit, hcW, hu, mulVec_mulVec, mulVec_mulVec, ← smul_mulVec]
    congr 1
    simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  have hinv : (ginv l * Ti) * (T * gprod l) = 1 := by
    calc _ = ginv l * (Ti * T) * gprod l := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT, Matrix.mul_one, ginv_mul_gprod]
  have hclose : ‖(1 : Op (Site L) q) * (ginv l * Ti) - 1‖ ≤ (1 + τ) * e - 1 := by
    have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hτ
    have h1 : (1 : Op (Site L) q) * (ginv l * Ti) - 1 =
        (ginv l - 1) * (Ti - 1) + (ginv l - 1) + (Ti - 1) := by noncomm_ring
    rw [h1]
    calc _ ≤ ‖ginv l - 1‖ * ‖Ti - 1‖ + ‖ginv l - 1‖ + ‖Ti - 1‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_mul_le _ _) le_rfl)) le_rfl)
      _ ≤ (e - 1) * τ + (e - 1) + τ := by
          have h2 : 0 ≤ e - 1 := by linarith
          gcongr
      _ = _ := by ring
  have hu0 : (T * gprod l) *ᵥ u ≠ 0 := by
    intro h0
    have h1 := congrArg ((ginv l * Ti) *ᵥ ·) h0
    simp only [mulVec_mulVec, hinv, one_mulVec, mulVec_zero] at h1
    rw [h1, vnorm_zero] at hu1
    exact zero_ne_one hu1
  have hrep := normalize_replace hinv hclose u hu0
  rw [one_mulVec, normalize_of_unit hu1] at hrep
  rw [hvec, normalize_smul hc]
  refine (trNorm_ket_sub_le (vnorm_normalize hu0) hu1).trans ?_
  linarith

/-- **Corollary 1, last step.** Suppose the Gibbs operator is `T A T†` with an exact branch sum `A` whose
weak changes have size at most `η`, and `T⁻¹` is within `τ` of the identity. Then the Gibbs state is within
`2 [(1 + τ) exp(k L² (2 k r + 1)² η) - 1]` of a mixture of three layers of block unitaries of diameter
`24 (1 + k r)`. -/
theorem blockPreparable_of_branchSum {k r : ℕ} {η τ : ℝ} (hη : 0 ≤ η) {K T Ti A : Op (Site L) q}
    (hT : Ti * T = 1) (hτ : ‖Ti - 1‖ ≤ τ) (hK : NormedSpace.exp (-K) = T * A * Tᴴ)
    (hA : BranchSum k r η A) :
    BlockPreparable (24 * (1 + k * r))
      (2 * ((1 + τ) * Real.exp (k * L ^ 2 * (2 * (k * r) + 1) ^ 2 * η) - 1))
      ((trace (NormedSpace.exp (-K)))⁻¹ • NormedSpace.exp (-K)) := by
  classical
  obtain ⟨Z, _, c, G, w, R, hc, hG, -, hsum⟩ := hA
  -- resolve the mixed inputs
  let a : Z × Word (Site L) q → ℝ := fun z =>
    c z.1 * if ∀ x, x ∉ R z.1 → z.2 x = w z.1 x then ((q : ℝ)⁻¹) ^ #(R z.1) else 0
  let ψ : Z × Word (Site L) q → Word (Site L) q → ℂ := fun z => gprod (G z.1).flatten *ᵥ Pi.single z.2 1
  have ha : ∀ z, 0 ≤ a z := fun z => mul_nonneg (hc _) (by split_ifs <;> positivity)
  have hword : ∀ v : Word (Site L) q, wordState v = ket (Pi.single v 1) := by
    intro v
    ext i j
    simp only [wordState, ket, vecMulVec_apply, Pi.star_apply, Matrix.single_apply, Pi.single_apply,
      @eq_comm _ i v, @eq_comm _ j v]
    by_cases hi : v = i <;> by_cases hj : v = j <;> simp [hi, hj]
  have hA' : A = ∑ z, (a z : ℂ) • ket (ψ z) := by
    rw [hsum, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [inputDens_eq_sum, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hword, mul_ket_mul]
    simp only [a, ψ, Complex.ofReal_mul]
  have hne : ∑ z, (a z : ℂ) • ket (ψ z) ≠ 0 := by
    intro h0
    rw [hA', h0, Matrix.mul_zero, Matrix.zero_mul] at hK
    have h1 : NormedSpace.exp (-K) * NormedSpace.exp K = 1 := by
      have := PolarLog.ex_neg_mul 1 K
      rwa [PolarLog.ex, PolarLog.ex, neg_smul, one_smul] at this
    rw [hK, Matrix.zero_mul] at h1
    have h2 := congrFun (congrFun h1 (0 : Word (Site L) q)) 0
    simp at h2
  obtain ⟨-, hp0, hp1, hρ⟩ := transformed_ensemble hT ha ψ hne
  rw [← hA', ← hK] at hρ
  set p : Z × Word (Site L) q → ℝ := fun z => a z * vnorm (T *ᵥ ψ z) ^ 2 /
    ∑ w, a w * vnorm (T *ᵥ ψ w) ^ 2 with hp
  -- the circuits
  have hb := fun z : Z × Word (Site L) q => branch_vector hη hT hτ (hG z.1) z.2
  choose B₁ B₂ B₃ h₁ h₂ h₃ hclose using hb
  let ι := Fintype.equivFin (Z × Word (Site L) q)
  refine ⟨_, fun i => p (ι.symm i), fun i => B₁ (ι.symm i) * B₂ (ι.symm i) * B₃ (ι.symm i),
    fun i => hp0 _, ?_, fun i => ⟨_, _, _, h₁ _, h₂ _, h₃ _, rfl⟩, ?_⟩
  · rw [ι.symm.sum_comp p]; exact hp1
  · rw [ι.symm.sum_comp fun z => (p z : ℂ) • (B₁ z * B₂ z * B₃ z * wordState 0 * (B₁ z * B₂ z * B₃ z)ᴴ),
      hρ, dtr, ← sum_sub_distrib]
    set δ := (1 + τ) * Real.exp (k * L ^ 2 * (2 * (k * r) + 1) ^ 2 * η) - 1 with hδ
    have h4 : trNorm (∑ z, ((p z : ℂ) • ket (normalize (T *ᵥ ψ z)) -
        (p z : ℂ) • (B₁ z * B₂ z * B₃ z * wordState 0 * (B₁ z * B₂ z * B₃ z)ᴴ))) ≤
        ∑ z, p z * (4 * δ) := by
      refine (trNorm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
      rw [← smul_sub, trNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hp0 z)]
      exact mul_le_mul_of_nonneg_left (hclose z) (hp0 z)
    rw [← sum_mul, hp1, one_mul] at h4
    linarith

end Main

end GibbsDepth
